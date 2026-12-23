import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Triangulated properties on a finite cover

Let a finite family of exact functors on a triangulated category detect zero objects. Then a
triangulated property follows from maps to objects with this property that are invertible for one
member of the family at a time.

## Main results

* `CategoryTheory.Triangulated.prop_of_maps`
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated

variable {T : Type u₁} [Category.{v₁} T] [Preadditive T] [HasShift T ℤ] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {ι : Type*} {B : ι → Type u₂} [∀ i, Category.{v₂} (B i)] [∀ i, Preadditive (B i)]
  [∀ i, HasShift (B i) ℤ] [∀ i, HasZeroObject (B i)]
  [∀ i, ∀ n : ℤ, (shiftFunctor (B i) n).Additive] [∀ i, Pretriangulated (B i)]
  (l : ∀ i, T ⥤ B i) [∀ i, (l i).CommShift ℤ] [∀ i, (l i).IsTriangulated]

/-- Let a finite family of exact functors detect zero objects. A triangulated property `P` holds on
a triangulated class of objects as soon as these have maps to objects with `P` that one of the
functors inverts, with targets that vanish where the source does. -/
theorem prop_of_maps [Finite ι] (Q P : ObjectProperty T) [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hcover : ∀ M, (∀ i, IsZero ((l i).obj M)) → IsZero M)
    (h : ∀ i M, Q M → ∃ (N : T) (f : M ⟶ N), Q N ∧ P N ∧ IsIso ((l i).map f) ∧
      ∀ j, IsZero ((l j).obj M) → IsZero ((l j).obj N)) {M : T} (hM : Q M) : P M := by
  suffices main : ∀ (t : List ι) (M : T), Q M → (∀ j, j ∉ t → IsZero ((l j).obj M)) → P M by
    have := Fintype.ofFinite ι
    exact main Finset.univ.toList M hM fun j hj => absurd (by simp) hj
  intro t
  induction t with
  | nil => exact fun M _ h => P.prop_of_isZero (hcover M fun i => h i List.not_mem_nil)
  | cons j t ih =>
    intro M hM ht
    obtain ⟨N, f, hN, hN', hf, hz⟩ := h j M hM
    obtain ⟨F, a, δ, hT⟩ := distinguished_cocone_triangle₁ f
    refine P.ext_of_isTriangulatedClosed₂ _ hT (ih F ?_ fun i hi => ?_) hN'
    · exact Q.ext_of_isTriangulatedClosed₁ _ hT hM hN
    · rcases eq_or_ne i j with rfl | hij
      · exact (Triangle.isZero₁_iff_isIso₂ _ ((l i).map_distinguished _ hT)).2 hf
      · have hi' : IsZero ((l i).obj M) := ht i (by simp [hi, hij])
        exact Triangle.isZero₁_of_isZero₂₃ _ ((l i).map_distinguished _ hT) hi' (hz i hi')

end CategoryTheory.Triangulated
