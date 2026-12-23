import Canon.AlgebraicTopology.Chromatic.KnLocalSphere
import Canon.AlgebraicTopology.Chromatic.KnLocalSphere.Sanity
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Abelian

open CategoryTheory Limits Opposite Pretriangulated

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Chromatic.KnLocalSphere

/-- `K(Ab)`: cochain complexes of abelian groups up to homotopy (Mathlib's pretriangulation). -/
abbrev KAb : Type 1 := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)

/-- `ℤ[0]` as a cochain complex. -/
def E' : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ)

/-- `E = ℤ[0]` in `K(Ab)`. -/
def E : KAb := (HomotopyCategory.quotient _ _).obj E'

/-- `F ↦ E^{hF}`, constant at `E`, on the subgroups of `G = Multiplicative ℤ`. -/
def hfp : (Subgroup (Multiplicative ℤ))ᵒᵖ ⥤ KAb := (Functor.const _).obj E

/-- The Adams operation `ψ` acting on `E' = ℤ[0]` by `3`. -/
def ψ : E' ⟶ E' := (3 : ℤ) • 𝟙 E'

/-- `S = fib(ψ - 1 : E → E) = Cone(ψ - 1)⟦-1⟧`, the homotopy fixed points of `ψ` on `E`. -/
def S : KAb :=
  ((HomotopyCategory.quotient _ _).obj (CochainComplex.mappingCone (ψ - 𝟙 E')))⟦(-1 : ℤ)⟧

/-- `E` is a finite wedge: the single summand `E^{h⊥}⟦0⟧ ≅ E`. -/
theorem isFiniteFixedPointWedge_E : IsFiniteFixedPointWedge hfp E := by
  let ι₀ : (shiftFunctor KAb (0 : ℤ)).obj (hfp.obj (op ⊥)) ⟶ E := (shiftFunctorZero KAb ℤ).hom.app E
  refine ⟨1, fun _ => ⊥, fun _ => 0, fun _ => ι₀, fun _ => inferInstance, ⟨Cofan.IsColimit.mk _
      (fun t => (shiftFunctorZero KAb ℤ).inv.app E ≫ t.inj 0) ?_ ?_⟩⟩
  · intro t i
    fin_cases i
    simp [ι₀, hfp]
  · intro t m hm
    rw [← hm 0]
    exact (Iso.inv_hom_id_app_assoc (shiftFunctorZero KAb ℤ) E m).symm

/-- `E = ℤ[0]` is not zero: its `H⁰` is `ℤ`. -/
theorem not_isZero_E : ¬ IsZero E := by
  intro h
  have h₁ := (HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).map_isZero h
  have h₂ : IsZero (ModuleCat.of ℤ ℤ) :=
    (h₁.of_iso ((HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
      0).app E').symm).of_iso
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)).symm
  have := congrArg (fun f => ModuleCat.Hom.hom f (1 : ℤ)) (h₂.eq_of_src (𝟙 _) 0)
  simp at this

/-- A finite resolution of length `1` of `S = fib(ψ - 1)` in `K(Ab)`, by the pieces
`E₀ = E₁ = E = ℤ[0]`: the shape of Barthel–… (4.4), `L_{K(1)}S⁰ → K^{hμ} --ψ-1--> K^{hμ}`. -/
theorem finiteResolution : Nonempty (FiniteResolution hfp S 1) :=
  KnLocalSphereSanity.finiteResolution_of_fiberSequence hfp _ _ _
    (inv_rot_of_distTriang _
      (HomotopyCategory.mappingCone_triangleh_distinguished (ψ - 𝟙 E')))
    isFiniteFixedPointWedge_E isFiniteFixedPointWedge_E

end HT.Witnesses.AlgebraicTopology.Chromatic.KnLocalSphere
