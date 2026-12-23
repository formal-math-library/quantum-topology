import Canon.Lemmas.Algebra.Homology.ExtendQuasiIso
import Canon.Lemmas.Algebra.Homology.TopRowSections
import Canon.Lemmas.ClassicalLanglands.Fourier.CechComparison
import Canon.Lemmas.ClassicalLanglands.Fourier.InducedDeRhamSections
import Canon.Lemmas.ClassicalLanglands.Fourier.TopForm
import Canon.Lemmas.ClassicalLanglands.Fourier.TransformTerms
import Canon.Lemmas.SatakeTheory.RankOne.ComplexTransformations
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The total de Rham complex of induced D-modules on affine sections

For a complex `M` of quasi-coherent modules on `X` the complex of the `p^* Mᵃ ⊗ P` maps into the
top forms of `DR(p^*(D ⊗ M) ⊗ P)`. On an affine open over an affine open of `X` with a frame of
operators this is a quasi-isomorphism of complexes of sections, also for unbounded `M`.

## Main results

* `ClassicalLanglands.ConnectionAlong.inducedTopInclusion`: the natural map.
* `ClassicalLanglands.ConnectionAlong.quasiIso_sections_inducedTopInclusion`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
open AlgebraicGeometry.Scheme.Modules (qcProp)
open SatakeTheory.RankOne (throughUnit)

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Z S : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X}
  {q : Z ⟶ S} {P : Z.left.Modules} [P.IsQuasicoherent] [CharZero k] [Smooth X.hom]

namespace ConnectionAlong

variable (C : ConnectionAlong p q P) {n : ℕ} (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))

/-- `p^* M ⊗ P` in the top degree of `DR(p^*(D ⊗ M) ⊗ P)`, naturally in `M`. -/
def inducedTopMapQc : relativeTensorQuasicoherent p P ⋙ restrictQuasicoherent q.left ⟶
    induceQuasicoherent X ⋙
      (isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n ⋙ HomologicalComplex.eval _ _ 0 :=
  throughUnit (induceQuasicoherentAdjunction X).unit (C.deRhamTopMap F hF)

/-- The complex of the `p^* Mᵃ ⊗ P` maps into the total de Rham complex of the induced complex. -/
def inducedTopInclusion :
    (relativeTensorQuasicoherent p P ⋙ restrictQuasicoherent q.left).mapHomologicalComplex
        (ComplexShape.up ℤ) ⟶
      (induceQuasicoherent X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        C.totalDeRham n :=
  SatakeTheory.RankOne.throughUnitComplex (induceQuasicoherentAdjunction X).unit
    (C.deRhamTopInclusion F hF)

variable {U : X.left.Opens} {W : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U) (hU : IsAffineOpen U)
  (hW : IsAffineOpen W) (Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n)
  (hΦ : ∀ r, Φ.coeff r = mulOn X U r) (hv : ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1)

include h hU hW Φ hΦ hv in
/-- One column: on sections the top forms resolve the de Rham complex of an induced module. -/
theorem quasiIso_sections_inducedTopMapQc (M : (qcProp X.left).FullSubcategory)
    (χ : (HomologicalComplex.single Ab.{u} (ComplexShape.up ℤ) 0).obj
        ((sectionsAt (R := pulledBackSheaf q.left) W).obj
          ((relativeTensorQuasicoherent p P ⋙ restrictQuasicoherent q.left).obj M)) ⟶
      ((sectionsAt (R := pulledBackSheaf q.left) W).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((C.deRhamFunctor n).obj ((induceAction X).obj M.obj)))
    (hχ : χ.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
      (sectionsAt (R := pulledBackSheaf q.left) W).map ((C.inducedTopMapQc F hF).app M)) :
    QuasiIso χ := by
  let N := (induceAction X).obj M.obj
  let D := C.tensor N
  let G := sectionsAt (R := pulledBackSheaf q.left) W
  have : M.obj.IsQuasicoherent := M.property
  let u : Set.powersetCard (Fin n) n :=
    ⟨Finset.univ, Set.powersetCard.mem_iff.2 (Fintype.card_fin n)⟩
  let top : Γ(relativeTensor p M.obj P, W) → RelativeForm p (tensorSheaf p P N) n W := fun x =>
    RelativeForm.mapValues (inducedTensorUnit p P M.obj)
      (RelativeForm.ofFrame F hF fun _ => x)
  refine CochainComplex.quasiIso_single_map_extend G D.deRhamComplexNat
    (fun i hi => isZero_formsModule_of_lt F hF hi _) χ top (fun x => ?_)
    (fun i hi η hη => C.exists_formsD_eq F hF h Φ hΦ hv M.obj hU hW hi η hη)
    (fun (x : Γ(relativeTensor p M.obj P, W)) θ hθ => ?_)
    (fun (η : RelativeForm p (tensorSheaf p P N) n W) => ?_)
  · let e := D.deRhamComplexNat.extendXIso
      (ComplexShape.embeddingUpIntGE (-(n : ℤ))) (i := n) (i' := 0) (by simp)
    let A := G.obj ((relativeTensorQuasicoherent p P ⋙ restrictQuasicoherent q.left).obj M)
    let s := HomologicalComplex.singleObjXSelf (V := Ab.{u}) (ComplexShape.up ℤ) 0 A
    refine (congrArg (G.map e.hom).hom (ConcreteCategory.congr_hom hχ (s.inv.hom x))).trans ?_
    refine (congrArg (fun z => (G.map e.hom).hom ((G.map ((C.inducedTopMapQc F hF).app M)).hom z))
      (ConcreteCategory.congr_hom s.inv_hom_id x)).trans ?_
    refine (congr(($(Iso.inv_hom_id e)).val.app (op W)
      (RelativeForm.ofFrame (p := p) (V := W) (N := tensorSheaf p P N) F hF
        (fun _ : Set.powersetCard (Fin n) n =>
          ((inducedTensorUnit p P M.obj).app W).hom x)))).trans ?_
    refine (RelativeForm.frameEquiv F hF).injective (funext fun s => ?_)
    change (RelativeForm.ofFrame (p := p) F hF
        fun _ => ((inducedTensorUnit p P M.obj).app W).hom x).frameValues F s =
      (RelativeForm.mapValues (inducedTensorUnit p P M.obj)
        (RelativeForm.ofFrame (p := p) F hF fun _ => x)).frameValues F s
    rw [RelativeForm.frameValues_mapValues, frameValues_ofFrame_const, frameValues_ofFrame_const]
  · have h0 := C.eq_zero_of_inducedUnit_eq_formsD F hF h Φ hΦ hv M.obj hU hW
      (RelativeForm.ofFrame F hF fun _ => x) θ hθ.symm
    exact (frameValues_ofFrame_const F hF p x u).symm.trans
      (congrArg (fun ζ => RelativeForm.frameValues F ζ u) h0)
  · obtain ⟨ζ, θ, hζ⟩ := C.exists_inducedUnit_add_formsD F hF h Φ hΦ hv M.obj hU hW η
    refine ⟨ζ.frameValues F u, -θ, ?_⟩
    change top _ = η + D.formsD ((ComplexShape.up ℕ).prev n) n W (-θ)
    have hc : RelativeForm.ofFrame F hF (fun _ => ζ.frameValues F u) = ζ :=
      (RelativeForm.frameEquiv F hF).injective (funext fun s => by
        obtain rfl : s = u := Subtype.ext (powersetCard_eq_univ s)
        exact frameValues_ofFrame_const F hF p _ _)
    rw [map_neg, hζ, add_neg_cancel_right]
    exact congrArg (RelativeForm.mapValues (inducedTensorUnit p P M.obj)) hc

include h hU hW Φ hΦ hv in
/-- **The top forms resolve the total de Rham complex of an induced complex on affine sections.** -/
theorem quasiIso_sections_inducedTopInclusion
    (M : CochainComplex (qcProp X.left).FullSubcategory ℤ) :
    QuasiIso (((sectionsAt (R := pulledBackSheaf q.left) W).mapHomologicalComplex
      (ComplexShape.up ℤ)).map ((C.inducedTopInclusion F hF).app M)) := by
  refine SatakeTheory.RankOne.quasiIso_map_throughUnitComplex _
    (sectionsAt (R := pulledBackSheaf q.left) W) _ _ M (-(n : ℤ)) (by omega) (fun N b hb => ?_)
    fun N χ hχ => C.quasiIso_sections_inducedTopMapQc F hF h hU hW Φ hΦ hv N χ hχ
  exact C.isZero_deRhamFunctor_X F hF _ b fun hb' => by rw [Finset.mem_Icc] at hb'; omega

end ConnectionAlong

end ClassicalLanglands

end
