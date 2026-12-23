import Canon.AlgebraicTopology.Spectrum.Symmetric.StableModel.RInfinity

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.SymmetricSpectrum

section

variable [toSymmetricSequence.{u}.IsRightAdjoint]

/-- Characterisation: `r_X` factors as `λ*_X : X → RX` followed by the colimit map of `RX`.
Catalogue: ht-con-the-shift-construction-rx-and-its-colimit-r-x. -/
theorem RInfinity.r_eq {X : SymmetricSpectrum.{u}} (C : RInfinity X) :
    C.r = C.lambdaStar X ≫ C.ι 1 :=
  (C.ι_comp 0).symm

/-- Characterisation: maps out of `R^∞X` are determined by their restrictions to the `RⁿX`.
Catalogue: ht-con-the-shift-construction-rx-and-its-colimit-r-x. -/
theorem RInfinity.hom_ext {X Z : SymmetricSpectrum.{u}} (C : RInfinity X) {m m' : C.obj ⟶ Z}
    (h : ∀ n, C.ι n ≫ m = C.ι n ≫ m') : m = m' := by
  obtain ⟨k, -, hk⟩ := C.isColimit Z (fun n => C.ι n ≫ m)
    (fun n => by rw [← Category.assoc, C.ι_comp])
  exact (hk m fun _ => rfl).trans (hk m' fun n => (h n).symm).symm

/-- Characterisation: `λ*` remembers the structure maps: if `λ*_Y` is the zero map, then every
`σₚ : Yₚ ∧ S¹ → Yₚ₊₁` is constant at the basepoint.
Catalogue: ht-con-the-shift-construction-rx-and-its-colimit-r-x. -/
theorem RInfinity.σ_eq_of_lambdaStar_zero {X : SymmetricSpectrum.{u}} (C : RInfinity X)
    (Y : SymmetricSpectrum.{u})
    (h : ∀ p, Hom.app (C.lambdaStar Y) p = toUnit _ ≫ (C.R Y).obj.base p) (p : ℕ) :
    Y.σ p = toUnit _ ≫ Y.base (p + 1) := by
  rw [← C.lambdaStar_adj Y p, h p]
  simp only [tensorHom_def', comp_whiskerRight, Category.assoc, (C.R Y).ev.base_left,
    comp_toUnit_assoc]

/-- Characterisation: the fibrations of an `S` model structure are exactly the `S`-fibrations.
Catalogue: ht-con-the-s-model-structure-on-sp. -/
theorem SModelStructure.fibrations_eq (S : SModelStructure.{u}) :
    @HomotopicalAlgebra.fibrations _ _ S.model.categoryWithFibrations = sFibrations := by
  obtain ⟨M, hc, hw⟩ := S
  rw [← HomotopicalAlgebra.trivialCofibrations_rlp, HomotopicalAlgebra.trivialCofibrations, hc,
    hw]
  rfl

/-- Characterisation: in an `S` model structure, the maps with the right lifting property with
respect to all `S`-cofibrations are the `S`-fibrations that are stable equivalences.
Catalogue: ht-con-the-s-model-structure-on-sp. -/
theorem SModelStructure.rlp_sCofibrations (S : SModelStructure.{u}) :
    sCofibrations.{u}.rlp = sFibrations ⊓ fun _ _ f => IsStableEquivalence f := by
  obtain ⟨M, hc, hw⟩ := S
  rw [← hc, HomotopicalAlgebra.cofibrations_rlp, HomotopicalAlgebra.trivialFibrations,
    ← HomotopicalAlgebra.trivialCofibrations_rlp, HomotopicalAlgebra.trivialCofibrations, hc, hw]
  rfl

end

end SSet.SymmetricSpectrum

