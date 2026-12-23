/-
The invariant measure on GL(2) over a local field modulo the centre.
-/
import Canon.Lemmas.ComplementaryLemmas.DepthZero.IntegralMatrices
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.ModularCharacter

/-!
# The invariant measure on `GL(2, F)` modulo the centre

Let `F` be a local field and `G = GL(2, F)`. There is a left invariant Borel measure on `G` modulo
its centre that is one on the image of `GL(2, 𝒪_F)`. It is a Haar measure and also right invariant.

## Main definitions

* `ComplementaryLemmas.DepthZero.integersMod F`: the image of `GL(2, 𝒪_F)` modulo the centre.

## Main results

* `ComplementaryLemmas.DepthZero.exists_measure`
* `ComplementaryLemmas.DepthZero.isMulRightInvariant`
-/

open Matrix ValuativeRel Topology Uniformity MeasureTheory

namespace ComplementaryLemmas.DepthZero

section

variable {F : Type*} [Field F] [ValuativeRel F]

/-- A homomorphism from `GL(2, F)` to the positive numbers that is trivial on scalars and on
integral matrices is trivial. -/
theorem eq_one_of_cartan {f : GL (Fin 2) F →* NNReal} (hK : ∀ k, f (incl k) = 1)
    (hZ : ∀ a, f (GeneralLinearGroup.scalar (Fin 2) a) = 1) (g : GL (Fin 2) F) : f g = 1 := by
  obtain ⟨a, t, k₁, k₂, -, rfl⟩ := exists_cartan g
  have h : incl (swap 1) * diag t * incl (swap 1) * diag t =
      GeneralLinearGroup.scalar (Fin 2) t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swap, val_diag, mul_apply]
  have h' := congrArg f h
  rw [map_mul, map_mul, map_mul, hK, one_mul, mul_one, hZ] at h'
  rw [map_mul, map_mul, map_mul, hK, hK, hZ, one_mul, one_mul, mul_one]
  exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 ((pow_two _).trans h')

variable (F) in
/-- The image of `GL(2, 𝒪_F)` modulo the centre. -/
noncomputable def integersMod : Subgroup (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)) :=
  (incl (F := F)).range.map (QuotientGroup.mk' _)

end

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem polishSpace : PolishSpace F := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  have := totallySeparatedSpace F
  have : Countable (WithZero (Multiplicative ℤ)) := inferInstanceAs (Countable (Option ℤ))
  have : Countable (ValueGroupWithZero F) :=
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).toEquiv.injective.countable
  have : (𝓝 (0 : F)).IsCountablyGenerated := Filter.HasCountableBasis.isCountablyGenerated
    ⟨IsValuativeTopology.hasBasis_nhds_zero' F, Set.to_countable _⟩
  have : (𝓤 F).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : SigmaCompactSpace F := by
    rw [← isSigmaCompact_univ_iff]
    convert isSigmaCompact_iUnion_of_isCompact _
      (IsNonarchimedeanLocalField.isCompact_closedBall F)
    exact (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2
      ⟨valuation F x, le_refl (valuation F x)⟩).symm
  have : CompleteSpace F := inferInstance
  have : SecondCountableTopology F := by
    let := UniformSpace.metricSpace F
    infer_instance
  exact {}

instance : PolishSpace (GL (Fin 2) F) := by
  have := polishSpace F
  have : PolishSpace (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (PolishSpace (Fin 2 → Fin 2 → F))
  have : PolishSpace (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.polishSpace
  exact Units.isClosedEmbedding_embedProduct.polishSpace

theorem isCompact_integersMod :
    IsCompact (integersMod F : Set (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F))) :=
  (isCompact_range_incl F).image QuotientGroup.continuous_mk

theorem isOpen_integersMod :
    IsOpen (integersMod F : Set (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F))) :=
  QuotientGroup.isOpenMap_coe _ (isOpen_range_incl F)

theorem nonempty_interior :
    (interior (integersMod F : Set (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)))).Nonempty :=
  ⟨1, (isOpen_integersMod F).subset_interior_iff.2 subset_rfl (one_mem _)⟩

variable {F} [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]

instance : BorelSpace (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)) := by
  have : IsClosed (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F)) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  infer_instance

variable (F) in
/-- There is an invariant measure that is one on the image of `GL(2, 𝒪_F)`. -/
theorem exists_measure : ∃ μ : Measure (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)),
    μ.IsMulLeftInvariant ∧ μ (integersMod F) = 1 :=
  ⟨Measure.haarMeasure ⟨⟨_, isCompact_integersMod F⟩, nonempty_interior F⟩, inferInstance,
    Measure.haarMeasure_self⟩

variable (μ : Measure (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F))) [μ.IsMulLeftInvariant]

theorem isHaarMeasure (hμ : μ (integersMod F) = 1) : μ.IsHaarMeasure :=
  Measure.isHaarMeasure_of_isCompact_nonempty_interior μ _ (isCompact_integersMod F)
    (nonempty_interior F) (hμ ▸ one_ne_zero) (hμ ▸ ENNReal.one_ne_top)

theorem isMulRightInvariant (hμ : μ (integersMod F) = 1) : μ.IsMulRightInvariant := by
  have := isHaarMeasure μ hμ
  have := (isCompact_integersMod F).locallyCompactSpace_of_mem_nhds_of_group
    ((isOpen_integersMod F).mem_nhds (one_mem _))
  have h (q : GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)) :
      μ.map (· * q) = Measure.modularCharacter q • μ := by
    refine (Measure.isMulLeftInvariant_eq_smul _ μ).trans ?_
    rw [← Measure.modularCharacterFun_eq_haarScalarFactor]
    rfl
  refine ⟨fun q => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have h1 := eq_one_of_cartan (f := Measure.modularCharacter.comp
    (QuotientGroup.mk' (Subgroup.center (GL (Fin 2) F)))) (fun k => ?_) (fun a => ?_) g
  · rw [h]
    exact (congrArg (· • μ) h1).trans (one_smul _ _)
  · have hk : (incl k : GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)) ∈ integersMod F :=
      ⟨_, ⟨k, rfl⟩, rfl⟩
    have hs : (· * (incl k : GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F))) ⁻¹'
        (integersMod F : Set (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F))) = integersMod F :=
      Set.ext fun x => Subgroup.mul_mem_cancel_right _ hk
    have h' := congrArg (fun ν => ν (integersMod F)) (h (incl k))
    rw [Measure.map_apply (continuous_mul_const _).measurable (isOpen_integersMod F).measurableSet,
      hs, Measure.smul_apply, hμ, ENNReal.smul_def, smul_eq_mul, mul_one] at h'
    exact ENNReal.coe_eq_one.1 h'.symm
  · have ha : GeneralLinearGroup.scalar (Fin 2) a ∈ Subgroup.center (GL (Fin 2) F) := by
      rw [GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨a, rfl⟩
    exact (congrArg Measure.modularCharacter ((QuotientGroup.eq_one_iff _).2 ha)).trans (map_one _)

end ComplementaryLemmas.DepthZero
