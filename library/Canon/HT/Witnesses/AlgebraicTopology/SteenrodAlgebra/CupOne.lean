import Canon.AlgebraicTopology.SteenrodAlgebra.CupOne
import Canon.AlgebraicTopology.SteenrodAlgebra.CupOne.Sanity

open CategoryTheory Limits MonoidalCategory CategoryTheory.Pretriangulated
open CategoryTheory.CupOneModels

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.SteenrodAlgebra.CupOne

/-- The integer `2` on the sphere `𝟙 = ℤ[0]` of `K(Ab)`, as a map `𝟙⟦0⟧ → 𝟙`. -/
def twoUnit : (𝟙_ KAb)⟦(0 : ℤ)⟧ ⟶ 𝟙_ KAb :=
  (shiftFunctorZero KAb ℤ).hom.app _ ≫ ((2 : ℤ) • 𝟙 _)

/-- Homotopic maps `ℤ[0] → ℤ[0]` are equal (there is no room for a homotopy). -/
theorem eq_of_homotopy_unit {f g : 𝟙_ Ch ⟶ 𝟙_ Ch} (h : Homotopy f g) : f = g := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  by_cases hi : i = 0
  · subst hi
    rw [h.comm 0, dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)]
    have h₁ : h.hom 1 0 = 0 := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{0} ℤ)) 1 (by decide)).eq_of_src _ _
    have h₂ : h.hom 0 (-1) = 0 := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{0} ℤ)) (-1) (by decide)).eq_of_tgt _ _
    rw [h₁, h₂, comp_zero, zero_comp, zero_add, zero_add]
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _

/-- `2 ≠ 0` on a module isomorphic to `ℤ`. -/
theorem two_smul_id_ne {M : ModuleCat.{0} ℤ} (e : M ≅ 𝟙_ (ModuleCat.{0} ℤ)) :
    (2 : ℤ) • 𝟙 M ≠ 0 := by
  intro h
  have h1 := congrArg (fun φ => e.inv ≫ φ ≫ e.hom) h
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Iso.inv_hom_id,
    zero_comp, comp_zero] at h1
  have h2 := congrArg (fun φ => φ.hom (1 : ℤ)) h1
  exact two_ne_zero (α := ℤ) h2

/-- The attaching map of `mooreTwo` is not zero: `2 ≠ 0` in `[𝟙, 𝟙] = ℤ`. -/
theorem twoUnit_ne_zero : twoUnit ≠ 0 := by
  intro h0
  have h1 : (2 : ℤ) • 𝟙 (𝟙_ KAb) = 0 := by
    rw [← cancel_epi ((shiftFunctorZero KAb ℤ).hom.app _), comp_zero]
    have h0' := h0
    unfold twoUnit at h0'
    exact h0'
  have h2 : Q.map ((2 : ℤ) • 𝟙 (𝟙_ Ch)) = Q.map 0 := by
    rw [Functor.map_zsmul, CategoryTheory.Functor.map_id, Functor.map_zero]
    exact h1
  have h3 := eq_of_homotopy_unit (HomotopyCategory.homotopyOfEq _ _ h2)
  have h4 := congrArg (fun φ => φ.f 0) h3
  simp only [HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f,
    HomologicalComplex.zero_f] at h4
  exact two_smul_id_ne (M := (𝟙_ Ch).X 0)
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{0} ℤ))) h4

/-- The two-cell object `C(2) = 𝟙 ∪₂ e¹` of `K(Ab)`: the cofibre of `2 : 𝟙 → 𝟙` (the mod-2
Moore object, the complex `ℤ →2 ℤ`), with its bottom-cell inclusion and pinch map; the attaching
map is not zero (`twoUnit_ne_zero`). The source's own `Cσ` needs the Hopf map, which `K(Ab)` lacks.
-/
def mooreTwo : TwoCellSpectrum (D := KAb) 0 twoUnit := cofibre 0 twoUnit

/-- `K(Ab)` has no Hopf map: every `σ : 𝟙⟦7⟧ → 𝟙` is zero (a chain map `ℤ[-7] → ℤ[0]` has no
non-zero component), so every `ThreeCellSpectrum` of `K(Ab)` is the degenerate one at `σ = 0`. -/
theorem hom_shift_seven_unit_eq_zero (σ : (𝟙_ KAb)⟦(7 : ℤ)⟧ ⟶ 𝟙_ KAb) : σ = 0 := by
  let e := (Q.commShiftIso (7 : ℤ)).app (𝟙_ Ch)
  obtain ⟨f, hf⟩ := Q.map_surjective (e.hom ≫ σ)
  suffices h : f = 0 by
    refine (cancel_epi e.hom).1 ?_
    rw [← hf, h, Functor.map_zero]
    exact comp_zero.symm
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  by_cases hi : i = 0
  · subst hi
    exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{0} ℤ)) 7 (by decide)).eq_of_src _ _
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_tgt _ _

end HT.Witnesses.AlgebraicTopology.SteenrodAlgebra.CupOne

end
