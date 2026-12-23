import Canon.Lemmas.ClassicalLanglands.Picard.Functor.DegreeLocal
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.FibreDegree
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.Coproduct
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.Transformation

/-!
# The Picard stack of a curve and the Picard schemes of each degree

On a smooth projective curve a rigidified family of line bundles has one fibre degree near every
point of the base, so its functor is represented by the sum of schemes `P d` representing the
parts of degree `d`, and the Picard stack is the product of `∐ P` and `B𝔾ₘ`.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.exists_hasFibreDegree_near`.
* `ClassicalLanglands.Picard.TwoChartCover.picardStack_isEquivalentTo_sigma`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ClassicalLanglands.Picard.TwoChartCover

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- Near every point of the base a rigidified family has one fibre degree. -/
theorem exists_hasFibreDegree_near (C : TwoChartCover X.hom)
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) {S : Over (Spec (CommRingCat.of k))}
    (L : RigidifiedLineBundle x S) (q : S.left) :
    ∃ (U : Over (Spec (CommRingCat.of k))) (j : U ⟶ S) (d : ℤ),
      IsOpenImmersion j.left ∧ q ∈ Set.range j.left ∧
        HasFibreDegree (L.pullback j).bundle.1 d := by
  obtain ⟨V, hV, hqV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Opens.mem_top q)
  let Y : Over (Spec (CommRingCat.of k)) := Over.mk (V.ι ≫ S.hom)
  have : IsAffine Y.left := hV
  obtain ⟨R, _, _, ⟨e⟩⟩ := nonempty_iso_specOver Y
  let ι₀ : Y ⟶ S := Over.homMk V.ι
  let j₀ : specOver k R ⟶ S := e.inv ≫ ι₀
  have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
  have : IsOpenImmersion ι₀.left := inferInstanceAs (IsOpenImmersion V.ι)
  obtain ⟨p, hp⟩ : ∃ p, j₀.left p = q := by
    refine ⟨e.hom.left ⟨q, hqV⟩, ?_⟩
    change (e.hom.left ≫ e.inv.left ≫ ι₀.left) ⟨q, hqV⟩ = q
    rw [← Over.comp_left, ← Over.comp_left, ← Category.assoc, e.hom_inv_id, Category.id_comp]
    rfl
  let a : C.toTwoChartCurve.BundleClass R := C.bundleClass (L.pullback j₀).bundle
  let K := (show PrimeSpectrum R from p).asIdeal.ResidueField
  obtain ⟨r, hr, hdeg⟩ := TwoChartCurve.exists_euler_baseChange_eq_near a (K := K)
    ((TwoChartCurve.BundleClass.baseChange K a).euler -
      (1 : C.toTwoChartCurve.BundleClass K).euler) (by omega)
  let R' := Localization.Away r
  let i : specOver k R' ⟶ specOver k R := specOverMap (IsScalarTower.toAlgHom k R R')
  have : IsOpenImmersion i.left := IsOpenImmersion.of_isLocalization (R := R) r
  refine ⟨specOver k R', i ≫ j₀, (TwoChartCurve.BundleClass.baseChange K a).euler -
    (1 : C.toTwoChartCurve.BundleClass K).euler, ?_, ?_, ?_⟩
  · rw [Over.comp_left, Over.comp_left]
    infer_instance
  · rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    refine ⟨p, ?_, hp⟩
    refine (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).ge ?_
    exact fun h ↦ hr (Ideal.algebraMap_residueField_eq_zero.2 h)
  · refine HasFibreDegree.of_iso ((C.hasFibreDegree_iff ((L.pullback j₀).pullback i).bundle _).2
      fun K' _ _ _ _ ↦ ?_) (pullbackWhiskerIso i j₀ L.bundle.1)
    let : Algebra R K' := ((algebraMap R' K').comp (algebraMap R R')).toAlgebra
    have : IsScalarTower R R' K' := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower k R K' := .of_algebraMap_eq fun z ↦ by
      rw [IsScalarTower.algebraMap_apply k R' K', IsScalarTower.algebraMap_apply k R R']
      rfl
    rw [show C.bundleClass ((L.pullback j₀).pullback i).bundle =
        TwoChartCurve.BundleClass.baseChange R' a from C.bundleClass_pullback R' _,
      TwoChartCurve.BundleClass.baseChange_baseChange]
    exact hdeg K' ((IsLocalization.Away.algebraMap_isUnit r).map (algebraMap R' K')).ne_zero

/-- The Picard stack of a curve is the product of the sum of the Picard schemes of each degree
and the classifying stack of `𝔾ₘ`. -/
theorem picardStack_isEquivalentTo_sigma (C : TwoChartCover X.hom)
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) (P : ℤ → Over (Spec (CommRingCat.of k)))
    (r : ∀ d, (picardDegreeFunctor x d).RepresentableBy (P d)) :
    (picardStack X).IsEquivalentTo
      (Pseudofunctor.discreteProd (yoneda.obj (∐ P)) (classifyingStackGm _)) := by
  obtain ⟨ρ⟩ := nonempty_representableBy_sigma P x (surjective_app_snd_left x) r
    fun S L q ↦ C.exists_hasFibreDegree_near x L q
  exact picardStack_isEquivalentTo_discreteProd x (surjective_app_snd_left x) ρ

end ClassicalLanglands.Picard.TwoChartCover

end
