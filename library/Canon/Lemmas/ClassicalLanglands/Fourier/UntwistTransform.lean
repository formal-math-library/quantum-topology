import Canon.Lemmas.Algebra.Homology.TopRowSections
import Canon.Lemmas.ClassicalLanglands.Fourier.TopForm
import Canon.Lemmas.ClassicalLanglands.Fourier.UntwistQuasiIso
import Canon.Lemmas.SatakeTheory.RankOne.ComplexTransformations
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Untwisting the total de Rham complex of a complex of induced D-modules

Let `D` be an affine open of `Y` with affine inverse image in `Z` and a monomial presentation.
For any, possibly unbounded, complex `M` of induced D-modules the comparison into the top forms
is a quasi-isomorphism from the sections over `D` of the complex of the `p'^* Mᵃ ⊗ P₀` to the
sections over `ρ⁻¹D` of `DR(p^* M ⊗ P)`.

## Main results

* `ClassicalLanglands.ConnectionAlong.quasiIso_sections_deRhamTopInclusion`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
open AlgebraicGeometry.Scheme.Modules (qcProp affineSections)
open SatakeTheory.RankOne (quasiIso_of_columnInclusion)

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y Z S : Over (Spec (CommRingCat.of k))} (p : Y ⟶ X) (ρ : Z ⟶ Y)
  {P₀ : Y.left.Modules} {P : Z.left.Modules} (ι : P₀ ⟶ (Scheme.Modules.pushforward ρ.left).obj P)
  [P₀.IsQuasicoherent] [P.IsQuasicoherent] {q : Z ⟶ S}

namespace ConnectionAlong

variable {U : X.left.Opens} {W : Y.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U) {n : ℕ}
  (Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n)
  (hΦ : ∀ r, Φ.coeff r = mulOn X U r) (F : Fin n → vectorFields X ⊤)
  (hF : ∀ V : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, V) =>
    ∑ j, a j • restrictVectorField (le_top : V ≤ ⊤) (F j))
  (hv : ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1)
  (C : ConnectionAlong (ρ ≫ p) q P) [CharZero k] [Smooth X.hom]

/-- The comparison of one term into the top forms, on sections over an open. -/
def pushTopSections (N : DModule X) :
    (affineSections W).obj ((relativeTensorQuasicoherent p P₀).obj
        ((forgetQuasicoherent X).obj N)) ⟶
      (sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W)).obj
        (((C.deRhamFunctor n).obj N.obj).X 0) :=
  AddCommGrpCat.ofHom ((pushComparison p ρ ι ((forgetAction X).obj N.obj)).app W).hom ≫
    (sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W)).map ((C.deRhamTopMap F hF).app N)

omit [CharZero k] [Smooth X.hom] in
/-- The comparison into the top forms is natural. -/
theorem pushTopSections_naturality {N N' : DModule X} (f : N ⟶ N') :
    (affineSections W).map ((relativeTensorQuasicoherent p P₀).map
        ((forgetQuasicoherent X).map f)) ≫ C.pushTopSections p ρ ι F hF N' =
      C.pushTopSections p ρ ι F hF N ≫ (sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W)).map
        (((C.deRhamFunctor n).map ((isQuasicoherentDModule X).ι.map f)).f 0) := by
  let G := sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W)
  have hn := (C.deRhamTopMap F hF).naturality f
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z => ?_)
  have hp := congr((Scheme.Modules.Hom.app $(pushComparison_naturality p ρ ι
    ((forgetAction X).map f.hom)) W) z)
  refine (congrArg (G.map ((C.deRhamTopMap F hF).app N')).hom hp).trans ?_
  exact ConcreteCategory.congr_hom ((G.map_comp _ _).symm.trans ((congrArg G.map hn).trans
    (G.map_comp _ _))) ((pushComparison p ρ ι ((forgetAction X).obj N.obj)).app W z)

include h Φ hΦ hv in
/-- One column: the comparison into the top forms of one induced D-module. -/
theorem quasiIso_sections_pushTopSections
    (hι : IsMonomialPresentation p ρ ι h Φ hΦ F hv C)
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (hρW : IsAffineOpen (ρ.left ⁻¹ᵁ W))
    (M : (qcProp X.left).FullSubcategory)
    (χ : (HomologicalComplex.single Ab.{u} (ComplexShape.up ℤ) 0).obj
        ((affineSections W).obj ((relativeTensorQuasicoherent p P₀).obj
          ((forgetQuasicoherent X).obj ((induceQuasicoherent X).obj M)))) ⟶
      ((sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((C.deRhamFunctor n).obj ((induceAction X).obj M.obj)))
    (hχ : χ.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
      C.pushTopSections p ρ ι F hF ((induceQuasicoherent X).obj M)) :
    QuasiIso χ := by
  refine quasiIso_sections_of_pushComparison p ρ ι h Φ hΦ F hF hv C M hι hU hW hρW χ fun y => ?_
  let N := (induceAction X).obj M.obj
  let G := sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W)
  let e := (C.tensor N).deRhamComplexNat.extendXIso
    (ComplexShape.embeddingUpIntGE (-(n : ℤ))) (i := n) (i' := 0) (by simp)
  let A : Ab.{u} := (affineSections W).obj ((relativeTensorQuasicoherent p P₀).obj
    ((forgetQuasicoherent X).obj ((induceQuasicoherent X).obj M)))
  let s := HomologicalComplex.singleObjXSelf (V := Ab.{u}) (ComplexShape.up ℤ) 0 A
  refine (congrArg (G.map e.hom).hom (ConcreteCategory.congr_hom hχ (s.inv.hom y))).trans ?_
  refine (congrArg (fun z => (G.map e.hom).hom
      ((C.pushTopSections p ρ ι F hF ((induceQuasicoherent X).obj M)).hom z))
    (ConcreteCategory.congr_hom s.inv_hom_id y)).trans ?_
  exact congr(($(Iso.inv_hom_id e)).val.app (op (ρ.left ⁻¹ᵁ W))
    (RelativeForm.ofFrame (p := ρ ≫ p) (V := ρ.left ⁻¹ᵁ W)
      (N := tensorSheaf (ρ ≫ p) P N) F hF
      (fun _ : Set.powersetCard (Fin n) n =>
        ((pushComparison p ρ ι ((forgetAction X).obj N)).app W y :
          Γ(tensorSheaf (ρ ≫ p) P N, ρ.left ⁻¹ᵁ W)))))

include h Φ hΦ hv in
/-- **Untwisting on sections, for a complex of induced D-modules**: the comparison into the top
forms is a quasi-isomorphism. -/
theorem quasiIso_sections_deRhamTopInclusion
    (hι : IsMonomialPresentation p ρ ι h Φ hΦ F hv C)
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (hρW : IsAffineOpen (ρ.left ⁻¹ᵁ W))
    (M : CochainComplex (qcProp X.left).FullSubcategory ℤ)
    (φ : ((forgetQuasicoherent X ⋙ relativeTensorQuasicoherent p P₀ ⋙
        affineSections W).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((induceQuasicoherent X).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ⟶
      ((sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((C.totalDeRham n).obj
          (((induceQuasicoherent X).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)))
    (hφ : ∀ a, φ.f a = AddCommGrpCat.ofHom
        ((pushComparison p ρ ι ((forgetAction X).obj ((induceAction X).obj (M.X a).obj))).app W).hom
        ≫
      (sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W)).map
      (((C.deRhamTopInclusion F hF).app
        (((induceQuasicoherent X).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)).f a)) :
    QuasiIso φ := by
  refine quasiIso_of_columnInclusion (I := induceQuasicoherent X)
    (G := sectionsAt (R := pulledBackSheaf q.left) (ρ.left ⁻¹ᵁ W))
    (E := forgetQuasicoherent X ⋙ relativeTensorQuasicoherent p P₀ ⋙ affineSections W)
    (C.deRhamTopMap F hF)
    (fun M => C.isZero_deRhamFunctor_obj_X_one F hF M.obj)
    (fun N => AddCommGrpCat.ofHom ((pushComparison p ρ ι ((forgetAction X).obj N.obj)).app W).hom)
    (C.pushTopSections_naturality p ρ ι F hF) M (-(n : ℤ)) (by omega) (fun N b hb => ?_) φ hφ
    fun N χ hχ => C.quasiIso_sections_pushTopSections p ρ ι h Φ hΦ F hF hv hι hU hW hρW N χ hχ
  rcases hb with hb | hb
  · exact (C.tensor _).deRhamComplexNat.isZero_extend_X _ b fun i hi => by
      simp only [ComplexShape.embeddingUpIntGE_f] at hi
      omega
  · obtain ⟨i, hi⟩ : ∃ i, (ComplexShape.embeddingUpIntGE (-(n : ℤ))).f i = b :=
      ⟨(b + n).toNat, by simp only [ComplexShape.embeddingUpIntGE_f]; omega⟩
    exact (isZero_formsModule_of_lt F hF (by
        simp only [ComplexShape.embeddingUpIntGE_f] at hi; omega) _).of_iso
      ((C.tensor _).deRhamComplexNat.extendXIso _ hi)

end ConnectionAlong

end ClassicalLanglands

end
