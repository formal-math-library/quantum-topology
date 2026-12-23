import Canon.Lemmas.CategoryTheory.Triangulated.NilpotentTelescopes

/-!
# Objects that are detected by another one

Let `y` and `y'` be compact objects of a triangulated category with coproducts. If every object
without maps from `y'` has no maps from `y`, then `y` is a retract of an iterated extension of
coproducts of copies of `y'`. No shifts of `y'` are needed.

## Main results

* `CategoryTheory.Triangulated.CompactThick.exists_stepTo_eq_zero_of_forall`: sequences that kill
  the maps from the detecting object kill the detected one.
* `CategoryTheory.Triangulated.CompactThick.prop_of_forall_eq_zero`: **the detected object has the
  properties of the detecting one**.
-/

open CategoryTheory Limits Pretriangulated
open scoped ZeroObject

universe w v u

namespace CategoryTheory.Triangulated.CompactThick

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Telescope

variable [HasCoproducts.{w} C] {W : ℕ → C} {s : ∀ n, W n ⟶ W (n + 1)}

/-- Maps from compact objects to the coproduct of a sequence are determined by their composition
with the telescope. -/
theorem eq_zero_of_comp_telescopeMap {X : C} (hX : factorsFiniteSums.{w} C X)
    {g : X ⟶ ∐ fun n : ULift.{w} ℕ => W n.down} (hg : g ≫ telescopeMap.{w} W s = 0) : g = 0 := by
  obtain ⟨a, ha⟩ := hX _ g
  rw [← ha, sigmaRestrict, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun ⟨k⟩ _ => ?_
  rw [← Category.assoc, ← telescopeMap_telescopeTo W s k, ← Category.assoc g, hg, zero_comp,
    zero_comp]

end Telescope

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasCoproducts.{w} C]

/-- A compact object at the start of a sequence is killed by finitely many steps, if each step kills
all maps from an object that detects it. -/
theorem exists_stepTo_eq_zero_of_forall {W : ℕ → C} {s : ∀ n, W n ⟶ W (n + 1)} {y' : C}
    (hy : factorsFiniteSums.{w} C (W 0)) (hy' : factorsFiniteSums.{w} C y')
    (h : ∀ M : C, (∀ f : y' ⟶ M, f = 0) → ∀ f : W 0 ⟶ M, f = 0)
    (hs : ∀ n (f : y' ⟶ W n), f ≫ s n = 0) : ∃ n, stepTo W s 0 n = 0 := by
  let Y := fun n : ULift.{w} ℕ => W n.down
  let d : ∐ Y ⟶ ∐ Y := telescopeMap.{w} W s
  obtain ⟨Z, φ, δ, hT⟩ := distinguished_cocone_triangle d
  have hφ (n : ℕ) : Sigma.ι Y ⟨n⟩ ≫ φ = s n ≫ Sigma.ι Y ⟨n + 1⟩ ≫ φ := by
    have h0 : d ≫ φ = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have h1 : Sigma.ι Y ⟨n⟩ ≫ d = Sigma.ι Y ⟨n⟩ - s n ≫ Sigma.ι Y ⟨n + 1⟩ := Sigma.ι_desc _ _
    rw [← sub_eq_zero, ← Category.assoc (s n), ← Preadditive.sub_comp, ← h1, Category.assoc, h0,
      comp_zero]
  have hZ (f : y' ⟶ Z) : f = 0 := by
    have hδ : f ≫ δ = 0 := by
      have h0 : (f ≫ δ) ≫ d⟦(1 : ℤ)⟧' = 0 :=
        (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (comp_distTriang_mor_zero₃₁ _ hT)).trans
          comp_zero)
      refine (shiftFunctor C (-1 : ℤ)).map_injective ?_
      rw [Functor.map_zero, ← cancel_mono (shiftShiftNeg (∐ Y) (1 : ℤ)).hom, zero_comp]
      refine eq_zero_of_comp_telescopeMap (s := s)
        ((factorsFiniteSums.{w} C).le_shift (-1) _ hy') ?_
      have h1 : ((shiftFunctor C (1 : ℤ)).map d)⟦(-1 : ℤ)⟧' ≫ (shiftShiftNeg (∐ Y) (1 : ℤ)).hom =
          (shiftShiftNeg (∐ Y) (1 : ℤ)).hom ≫ d := (shiftEquiv C (1 : ℤ)).unitIso.inv.naturality d
      rw [Category.assoc, ← h1, ← Functor.map_comp_assoc, h0, Functor.map_zero, zero_comp]
    obtain ⟨g, rfl⟩ : ∃ g : y' ⟶ ∐ Y, f = g ≫ φ := Triangle.coyoneda_exact₃ _ hT f hδ
    obtain ⟨a, ha⟩ := hy' Y g
    rw [← ha, sigmaRestrict, Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun ⟨k⟩ _ => ?_
    rw [Category.assoc, Category.assoc, hφ, ← Category.assoc, ← Category.assoc, hs, zero_comp]
  obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ hT (Sigma.ι Y ⟨0⟩) (h Z hZ _)
  exact exists_stepTo_eq_zero_of_comp W s hy hx.symm

variable [IsTriangulated C] [LocallySmall.{w} C]

/-- **A detected object is built from the detecting one**, without shifts: it has every property of
it that passes to coproducts, extensions and retracts. -/
theorem prop_of_forall_eq_zero (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulatedClosed₂] [P.IsStableUnderRetracts]
    (hsum : ∀ (J : Type w) (X : J → C), (∀ j, P (X j)) → P (∐ X)) {y y' : C}
    (hy : factorsFiniteSums.{w} C y) (hy' : factorsFiniteSums.{w} C y')
    (h : ∀ M : C, (∀ f : y' ⟶ M, f = 0) → ∀ f : y ⟶ M, f = 0) (hP : P y') : P y := by
  have hK (X : C) : ∃ (Z : C) (t : X ⟶ Z), (∀ f : y' ⟶ X, f ≫ t = 0) ∧ ∃ (F : C) (u : F ⟶ X)
      (v : Z ⟶ F⟦(1 : ℤ)⟧), Triangle.mk u t v ∈ distTriang C ∧ P F := by
    let a : (∐ fun _ : Shrink.{w} (y' ⟶ X) => y') ⟶ X := Sigma.desc fun f => (equivShrink _).symm f
    obtain ⟨Z, t, v, hT⟩ := distinguished_cocone_triangle a
    refine ⟨Z, t, fun f => ?_, _, a, v, hT, hsum _ _ fun _ => hP⟩
    have h0 : a ≫ t = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have h1 : f = Sigma.ι (fun _ : Shrink.{w} (y' ⟶ X) => y') (equivShrink _ f) ≫ a := by
      rw [Sigma.ι_desc, Equiv.symm_apply_apply]
    rw [h1, Category.assoc, h0, comp_zero]
  choose K t ht hF using hK
  let W (n : ℕ) : C := n.rec y fun _ => K
  let s (n : ℕ) : W n ⟶ W (n + 1) := t (W n)
  obtain ⟨n, hn⟩ := exists_stepTo_eq_zero_of_forall (W := W) (s := s) hy hy' h fun n => ht (W n)
  have key (n : ℕ) : ∃ (F : C) (u : F ⟶ y) (v : W n ⟶ F⟦(1 : ℤ)⟧),
      Triangle.mk u (stepTo W s 0 n) v ∈ distTriang C ∧ P F := by
    induction n with
    | zero =>
      refine ⟨(0 : C), 0, (0 : y ⟶ (0 : C)⟦(1 : ℤ)⟧), ?_,
        P.prop_of_retract ⟨0, 0, (isZero_zero C).eq_of_src _ _⟩ hP⟩
      rw [stepTo_self]
      exact contractible_distinguished₁ y
    | succ n ih =>
      obtain ⟨F, u, v, hT, hF₁⟩ := ih
      obtain ⟨G, u', v', hT', hG⟩ := hF (W n)
      obtain ⟨F', u'', v'', hT''⟩ := distinguished_cocone_triangle₁ (stepTo W s 0 (n + 1))
      have o := Triangulated.someOctahedron' (stepTo_comp W s n.zero_le) hT hT' hT''
      exact ⟨F', u'', v'', hT'', P.ext_of_isTriangulatedClosed₂ _ o.mem hF₁ hG⟩
  obtain ⟨F, u, v, hT, hF⟩ := key n
  obtain ⟨l, hl⟩ := Triangle.coyoneda_exact₂ _ hT (𝟙 y) ((congrArg (𝟙 y ≫ ·) hn).trans comp_zero)
  exact P.prop_of_retract ⟨l, u, hl.symm⟩ hF

end CategoryTheory.Triangulated.CompactThick
