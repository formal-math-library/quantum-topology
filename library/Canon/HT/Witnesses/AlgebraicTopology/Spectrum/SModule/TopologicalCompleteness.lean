import Canon.AlgebraicTopology.Spectrum.SModule.TopologicalCompleteness
import Mathlib.Topology.Category.CompHaus.Basic
import Mathlib.Topology.CompactOpen

open CategoryTheory MonoidalCategory Enriched

namespace HT.Witnesses.AlgebraicTopology.Spectrum.SModule.TopologicalCompleteness

/-- The unit interval `TopCat.I` is compact. -/
instance compactSpace_I : CompactSpace TopCat.I.{0} :=
  inferInstanceAs (CompactSpace (ULift unitInterval))

/-- The unit interval `TopCat.I` is Hausdorff. -/
instance t2Space_I : T2Space TopCat.I.{0} :=
  inferInstanceAs (T2Space (ULift unitInterval))

/-- Compact Hausdorff spaces enriched over spaces by the compact-open topology. -/
instance compactOpenEnrichment : EnrichedOrdinaryCategory TopCat.{0} CompHaus.{0} where
  Hom X Y := TopCat.of C(X, Y)
  id X := TopCat.ofHom (ContinuousMap.const _ (ContinuousMap.id X))
  comp X Y Z := TopCat.ofHom ⟨fun p => p.2.comp p.1, ContinuousMap.continuous_comp'⟩
  id_comp X Y := by ext; rfl
  comp_id X Y := by ext; rfl
  assoc W X Y Z := by ext; rfl
  homEquiv :=
    { toFun f := TopCat.ofHom (ContinuousMap.const _ (ConcreteCategory.hom f))
      invFun φ := ConcreteCategory.ofHom (φ PUnit.unit)
      left_inv _ := rfl
      right_inv _ := by ext; rfl }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := by ext; rfl

/-- The cylinder `I × A` of a compact Hausdorff space. -/
abbrev cyl (A : CompHaus.{0}) : CompHaus.{0} := CompHaus.of (TopCat.I.{0} × A)

/-- The unit `s ↦ (a ↦ (s, a))` of the tensor `I ⊙ A = I × A`. -/
def cylUnit (A : CompHaus.{0}) : TopCat.I.{0} ⟶ (A ⟶[TopCat.{0}] cyl A) :=
  TopCat.ofHom (ContinuousMap.id (TopCat.I.{0} × A)).curry

/-- `I × A` is the tensor of the unit interval with `A`. -/
lemma isTensor_cyl (A : CompHaus.{0}) : IsTensor TopCat.I.{0} A (cyl A) (cylUnit A) := by
  intro A' x μ
  let m : C(TopCat.I.{0} × A', C(A, x)) := μ.hom
  let F : C(A' × (TopCat.I.{0} × A), x) :=
    ⟨fun p => m (p.2.1, p.1) p.2.2,
      continuous_eval.comp ((m.continuous.comp
        (continuous_snd.fst.prodMk continuous_fst)).prodMk continuous_snd.snd)⟩
  refine ⟨TopCat.ofHom F.curry, ?_, ?_⟩
  · ext; rfl
  · intro g hg
    apply TopCat.hom_ext; apply ContinuousMap.ext; intro a'
    refine ContinuousMap.ext fun p => ?_
    exact congrArg (fun φ : TopCat.I.{0} ⊗ A' ⟶ (A ⟶[TopCat.{0}] x) =>
      (show C(A, x) from φ (p.1, a')) p.2) hg

/-- The unit interval as a compact Hausdorff space. -/
abbrev interval : CompHaus.{0} := CompHaus.of unitInterval

/-- The constant map at `0` of the unit interval. -/
def constZero : interval ⟶ interval :=
  CompHausLike.ofHom _ (ContinuousMap.const _ 0)

/-- The straight-line contraction `h(s, a) = (1 - s) a` of the unit interval, a homotopy in
compact Hausdorff spaces (enriched and tensored over spaces by the compact-open topology) from
the identity to the constant map at `0`. -/
def tensorHomotopy_interval_contraction :
    TensorHomotopy (isTensor_cyl interval) (𝟙 interval) constZero where
  hom := CompHausLike.ofHom _ ⟨fun p => unitInterval.symm p.1.down * p.2, by fun_prop⟩
  hom_zero := by
    apply TopCat.hom_ext; apply ContinuousMap.ext; intro u
    refine ContinuousMap.ext fun a => ?_
    change unitInterval.symm 0 * a = a
    rw [unitInterval.symm_zero, one_mul]
  hom_one := by
    apply TopCat.hom_ext; apply ContinuousMap.ext; intro u
    refine ContinuousMap.ext fun a => ?_
    change unitInterval.symm 1 * a = 0
    rw [unitInterval.symm_one, zero_mul]

end HT.Witnesses.AlgebraicTopology.Spectrum.SModule.TopologicalCompleteness
