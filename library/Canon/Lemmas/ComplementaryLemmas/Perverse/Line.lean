import Canon.AlgebraicGeometry.Perverse.SixFunctor.SchemeCategory
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart

/-!
# Maps from a line to its shifts, and maps to the point

In a category of schemes over a field there is one map from every object to the point. A line has a
map to the shift by `i` of its own shift by `n` exactly when `i = -n`. A line lies in the heart of a
t-structure whose lower half is given by the maps from the line.
-/

universe v u w

open CategoryTheory Limits Pretriangulated Triangulated

namespace ComplementaryLemmas.Perverse

section Point

variable {C : Type u} [Category.{v} C] (S : SchemeCategory.{v, u, w} C)

/-- Two maps to the point are equal. -/
theorem SchemeCategory.hom_point_ext {X : C} (f g : X ⟶ S.point) : f = g := by
  apply S.scheme.map_injective
  ext1
  rw [← cancel_mono (S.scheme.obj S.point).hom, Over.w, Over.w]

end Point

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasShift T ℤ] {E : T}

/-- A line has a map to the shift by `i` of its shift by `n` if and only if `i = -n`. -/
theorem IsLine.exists_ne_zero_iff (hE : IsLine E) {K : T} {n : ℤ} (e : K ≅ E⟦n⟧) (i : ℤ) :
    (∃ f : E ⟶ K⟦i⟧, f ≠ 0) ↔ i = -n := by
  let e' : K⟦i⟧ ≅ E⟦n + i⟧ :=
    (shiftFunctor T i).mapIso e ≪≫ ((shiftFunctorAdd T n i).app E).symm
  constructor
  · rintro ⟨f, hf⟩
    by_contra h
    refine hf ?_
    rw [← cancel_mono e'.hom, zero_comp]
    exact hE.eq_zero _ _ (by omega)
  · intro h
    let u : K⟦i⟧ ≅ E := e' ≪≫ (shiftFunctorZero' T (n + i) (by omega)).app E
    refine ⟨u.inv, fun h0 => hE.not_isZero ((IsZero.iff_id_eq_zero _).2 ?_)⟩
    rw [← u.inv_hom_id, h0, zero_comp]

variable [HasZeroObject T] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- A line lies in the heart of a t-structure if the objects `K` of its lower half are those for
which the line has no maps to the shifts of `K` by positive integers. -/
theorem IsLine.mem_heart (hE : IsLine E) (t : TStructure T)
    (ht : ∀ K, t.le 0 K ↔ ∀ i : ℤ, 0 < i → ∀ f : E ⟶ K⟦i⟧, f = 0) : t.heart E := by
  have h₀ : t.le 0 E := (ht E).2 fun i hi f => hE.eq_zero i f hi.ne'
  have : t.IsLE E 0 := ⟨h₀⟩
  refine ⟨h₀, ?_⟩
  obtain ⟨A, B, hA, hB, f, g, h, hT⟩ := t.exists_triangle E (-1) 0 (by simp)
  have : t.IsGE B 0 := ⟨hB⟩
  have hA' : IsZero A := by
    refine hE.isZero_of_eq_zero A fun i u => ?_
    rcases lt_or_ge i 0 with hi | hi
    · have hT' := Triangle.shift_distinguished _ hT (i - 1)
      let e : A⟦i⟧ ≅ A⟦i - 1⟧⟦(1 : ℤ)⟧ := (shiftFunctorAdd' T (i - 1) 1 i (by simp)).app A
      have h₁ (w : E ⟶ E⟦i - 1⟧⟦(1 : ℤ)⟧) : w = 0 := by
        let e' : E⟦i⟧ ≅ E⟦i - 1⟧⟦(1 : ℤ)⟧ := (shiftFunctorAdd' T (i - 1) 1 i (by simp)).app E
        rw [← cancel_mono e'.inv, zero_comp]
        exact hE.eq_zero i _ hi.ne
      obtain ⟨w, v, hv⟩ : ∃ (w : B⟦i - 1⟧ ⟶ A⟦i - 1⟧⟦(1 : ℤ)⟧) (v : E ⟶ B⟦i - 1⟧),
          u ≫ e.hom = v ≫ w :=
        ⟨_, Triangle.coyoneda_exact₁ _ hT' (u ≫ e.hom) (h₁ _)⟩
      have : t.IsGE (B⟦i - 1⟧) (1 - i) := t.isGE_shift B 0 (i - 1) (1 - i)
      rw [← cancel_mono e.hom, hv, t.zero v 0 (1 - i), zero_comp, zero_comp]
    · let e : A⟦i⟧ ≅ A⟦(-1 : ℤ)⟧⟦i + 1⟧ := (shiftFunctorAdd' T (-1) (i + 1) i (by simp)).app A
      have := (ht (A⟦(-1 : ℤ)⟧)).1 (t.le_shift (-1) (-1) 0 (by simp) A hA) (i + 1) (by omega)
        (u ≫ e.hom)
      rw [← cancel_mono e.hom, this, zero_comp]
  have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ hT).1 hA'
  exact (t.ge 0).prop_of_iso (asIso g).symm hB

end ComplementaryLemmas.Perverse
