/-
The outer arc and the algebra of the inner arcs on the annulus.
-/
import Canon.Lemmas.ConformalNet.Dual.AnnulusGluing
import Canon.Lemmas.ConformalNet.Dual.AnnulusStandard
import Canon.Lemmas.ConformalNet.Dual.BoundaryRep
import Canon.Lemmas.ConformalNet.FusionActions
import Canon.Lemmas.VonNeumann.ConnesFusion.TensorProduct

/-!
# The outer arc and the algebra of the inner arcs

The algebra of the two inner arcs on the fusion of the annulus commutes with both actions of the
outer arc.

## Main results

* `ConformalNet.Net.IsEvaluation.annulus_commute_outer`: the outer arcs commute with the algebra.
-/

open VonNeumannAlgebra HilbertTensor

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval (standard isUpper_leftPart isUpper_rightPart)

namespace Net.IsEvaluation

variable {A T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
  {s : BicolouredNet trivial T} (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
  (hA : A.IsConformal) {C : CircleRep A}
  {SL : StandardForm (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg)}
  {Tn : StandardForm (T.alg gluingInterval).alg}
  {Y : Bimodule (T.alg gluingInterval).alg
    (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg)}
  (a : Bimodule.Adjunction SL Tn (IsCoevaluation.annulusBimodule hs hA C) Y)
  (W : Y.space ≃ₗᵢ[ℂ] C.space)
  (hW : ∀ n v, W (Y.left n v) = (hr.vacuumSector hA C).secondBimodule.left n (W v))
  (hW' : ∀ x v, W ((Y.right (rightFactor _ x)).unop v) =
    C.act outerArc separated_innerArc_outerArc.right_length
      (A.map outerArcReflect x) (W v))
  (hWi : ∀ x v, W ((Y.right (leftFactor _ x)).unop v) =
    C.act innerArc separated_innerArc_outerArc.left_length
      (A.map innerArcReflect x) (W v))

variable {M : VonNeumannAlgebra a.fusion.toBimodule.space} {Gc : BicolouredNet trivial trivial}
  {θ' : ∀ I, (Gc.alg I).Elements →ₗ[ℂ] M.toStarSubalgebra} (φG : BicolouredNet.Fusion s r Gc)
  (hfirst : ∀ x, (annulusGluing hr hs hA a W hW hW').ActsOnFirst
    ((hs.vacuumSector hA C).upper _ isUpper_leftPart x) (θ' _ (φG.left standard x)).1)
  (hsecond : ∀ y, (annulusGluing hr hs hA a W hW hW').ActsOnSecond
    ((hr.vacuumSector hA C).upper _ isUpper_rightPart y) (θ' _ (φG.right standard y)).1)
  (hgen : M.IsGeneratedBy (Set.range (fun x => (θ' _ (φG.left standard x)).1) ∪
    Set.range fun y => (θ' _ (φG.right standard y)).1))

-- the linter scans the whole proof term once for every variable
set_option linter.unusedSectionVars false in
include hWi hfirst hsecond hgen in
/-- **The outer arc commutes with the algebra of the inner arcs**, from both sides. -/
theorem annulus_commute_outer (y : (A.alg outerArc).Elements) (m : M.toStarSubalgebra) :
    Commute m.1 (a.fusion.toBimodule.left (rightFactor _ y)) ∧
      Commute m.1 (a.fusion.toBimodule.right (rightFactor _ y)).unop := by
  let F := a.fusion.toBimodule
  have hlr : ∀ u v, Commute (F.left u) (F.right v).unop := fun u v => F.left_right_comm u v
  have hcomm : ∀ (u : (A.alg innerArc).Elements) (v : (A.alg outerArc).Elements),
      Commute (leftFactor (A.alg outerArc).alg u) (rightFactor (A.alg innerArc).alg v) :=
    fun u v => commute_leftFactor_rightFactor u v
  have hstar : ∀ u : (A.alg innerArc).Elements,
      star (F.right (leftFactor (A.alg outerArc).alg u)).unop =
        (F.right (leftFactor (A.alg outerArc).alg (star u))).unop := fun u =>
    congrArg MulOpposite.unop ((StarHomClass.map_star F.right _).symm.trans
      (congrArg F.right (star_leftFactor _ u)))
  have key : ∀ b : F.space →L[ℂ] F.space,
      (∀ u, Commute (F.left (leftFactor _ u)) b) →
      (∀ u, Commute (F.right (leftFactor _ u)).unop b) →
      b ∈ (generated (Set.range (fun x => (θ' _ (φG.left standard x)).1) ∪
        Set.range fun y => (θ' _ (φG.right standard y)).1)).commutant := fun b hl hr' => by
    refine mem_commutant_generated_iff.2 fun g hg => ?_
    rcases hg with ⟨x, rfl⟩ | ⟨z, rfl⟩
    · show (θ' _ (φG.left standard x)).1 * b = b * (θ' _ (φG.left standard x)).1 ∧
        star (θ' _ (φG.left standard x)).1 * b = b * star (θ' _ (φG.left standard x)).1
      rw [eq_left_of_actsOnFirst hr hs hA a W hW hW' x (hfirst x), ← StarHomClass.map_star]
      refine ⟨(hl _).eq, ?_⟩
      show F.left (star (leftFactor _ _)) * b = b * F.left (star (leftFactor _ _))
      rw [star_leftFactor]
      exact (hl _).eq
    · show (θ' _ (φG.right standard z)).1 * b = b * (θ' _ (φG.right standard z)).1 ∧
        star (θ' _ (φG.right standard z)).1 * b = b * star (θ' _ (φG.right standard z)).1
      rw [eq_right_of_actsOnSecond hr hs hA a W hW hW' hWi z (hsecond z)]
      refine ⟨(hr' _).eq, ?_⟩
      refine Eq.trans (congrArg (fun g => g * b) (hstar _)) (Eq.trans (hr' _).eq
        (congrArg (fun g => b * g) (hstar _).symm))
  have hm : (m.1 : F.space →L[ℂ] F.space) ∈ generated _ := hgen.2 (subset_generated _) m.2
  exact ⟨mem_commutant_iff.1 (key _ (fun u => (hcomm u y).map F.left)
      (fun u => (hlr (rightFactor _ y) (leftFactor _ u)).symm)) _ hm,
    mem_commutant_iff.1 (key _ (fun u => hlr (leftFactor _ u) (rightFactor _ y))
      (fun u => ((hcomm u y).map F.right).unop)) _ hm⟩

end Net.IsEvaluation

end ConformalNet
