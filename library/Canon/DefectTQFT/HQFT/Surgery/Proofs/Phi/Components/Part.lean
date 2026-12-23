/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.Connected

/-!
# Open and closed parts of cobordisms

An open and closed part of a cobordism over a point is a cobordism between the parts of its two
bases, and the cobordism is the disjoint union of the part and of its complement.

## Main definitions

* `ShortProofs.SurgeryHQFT.partCobordism`, `ShortProofs.SurgeryHQFT.partUnion`: the part and the
  union.
-/

open Set Topology DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable (Z : XCobordism.{0} PUnit.{1} PUnit.unit 2) (V : TopologicalSpace.Opens Z.W)
  (hV : IsClosed (V : Set Z.W))

/-- The part of the incoming base in a part of a cobordism. -/
def partBase₀ : TopologicalSpace.Opens Z.xBase₀.M :=
  ⟨Z.incl₀ ⁻¹' (V : Set Z.W), V.2.preimage Z.isClosedEmbedding₀.continuous⟩

/-- The part of the outgoing base in a part of a cobordism. -/
def partBase₁ : TopologicalSpace.Opens Z.xBase₁.M :=
  ⟨Z.incl₁ ⁻¹' (V : Set Z.W), V.2.preimage Z.isClosedEmbedding₁.continuous⟩

variable {Z V}

/-- The restriction of an embedded surface to an open part is embedded in the part, with the
derivative of the whole. -/
theorem mfderiv_restrict_part {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] {f : M → Z.W}
    (hf : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ f) {U : TopologicalSpace.Opens M}
    (hU : ∀ m : ↥U, f m.1 ∈ V) :
    ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ (fun m : ↥U => (⟨f m.1, hU m⟩ : ↥V)) ∧
      ∀ m : ↥U, mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun m : ↥U => (⟨f m.1, hU m⟩ : ↥V)) m =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) f m.1 := by
  have hg : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ (fun m : ↥U => (⟨f m.1, hU m⟩ : ↥V)) :=
    Manifold.contMDiff_opens_iff.2 (hf.comp contMDiff_subtype_val)
  refine ⟨hg, fun m => ?_⟩
  have h := mfderiv_comp (I := 𝓡 2) (I' := 𝓡∂ (2 + 1)) (I'' := 𝓡∂ (2 + 1)) m
    (g := (Subtype.val : ↥V → Z.W)) (f := fun m : ↥U => (⟨f m.1, hU m⟩ : ↥V))
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((hg m).mdifferentiableAt (by simp))
  have h' := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓡∂ (2 + 1)) m (g := f)
    (f := (Subtype.val : ↥U → M)) ((hf m.1).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have heq := h.symm.trans h'
  rw [Manifold.mfderiv_opens_subtype_val, Manifold.mfderiv_opens_subtype_val] at heq
  exact (ContinuousLinearMap.id_comp _).symm.trans (heq.trans (ContinuousLinearMap.comp_id _))

/-- An embedded surface restricts to an embedding of its part in the part. -/
theorem isClosedEmbedding_restrict_part {M : Type} [TopologicalSpace M] [CompactSpace M]
    {f : M → Z.W} (hf : IsClosedEmbedding f) (hV : IsClosed (V : Set Z.W))
    {U : TopologicalSpace.Opens M} (hU : (U : Set M) = f ⁻¹' V) :
    IsClosedEmbedding
      (fun m : ↥U => (⟨f m.1, (Set.ext_iff.1 hU m.1).1 m.2⟩ : ↥V)) := by
  have : CompactSpace ↥U :=
    isCompact_iff_compactSpace.1 (hU ▸ (hV.preimage hf.continuous).isCompact)
  exact ((hf.continuous.comp continuous_subtype_val).subtype_mk _).isClosedEmbedding
    fun _ _ h => Subtype.ext (hf.injective (congrArg Subtype.val h))

variable (Z V)

/-- An open and closed part of a cobordism over a point. -/
def partCobordism : XCobordism.{0} PUnit.{1} PUnit.unit 2 where
  W := ↥V
  compactSpace := isCompact_iff_compactSpace.1 hV.isCompact
  orientation :=
    { sign := fun y => Z.orientation.sign y.1
      eventually_coherent := fun y₀ => by
        filter_upwards [continuous_subtype_val.continuousAt.eventually
          (Z.orientation.eventually_coherent y₀.1),
          continuous_subtype_val.continuousAt.eventually
            (chart_source_mem_nhds (EuclideanHalfSpace (2 + 1)) y₀.1)] with y hy hsrc
        rw [tangentCoordChange_val V y₀ y hsrc]
        exact hy }
  base₀ := (restrictManifold Z.xBase₀ (partBase₀ Z V)
    (hV.preimage Z.isClosedEmbedding₀.continuous)).toPointedClosedManifold
  base₁ := (restrictManifold Z.xBase₁ (partBase₁ Z V)
    (hV.preimage Z.isClosedEmbedding₁.continuous)).toPointedClosedManifold
  incl₀ m := ⟨Z.incl₀ m.1, m.2⟩
  incl₁ m := ⟨Z.incl₁ m.1, m.2⟩
  isClosedEmbedding₀ :=
    isClosedEmbedding_restrict_part Z.isClosedEmbedding₀ hV (U := partBase₀ Z V) rfl
  isClosedEmbedding₁ :=
    isClosedEmbedding_restrict_part Z.isClosedEmbedding₁ hV (U := partBase₁ Z V) rfl
  contMDiff₀ := (mfderiv_restrict_part Z.contMDiff₀ fun m : ↥(partBase₀ Z V) => m.2).1
  contMDiff₁ := (mfderiv_restrict_part Z.contMDiff₁ fun m : ↥(partBase₁ Z V) => m.2).1
  disjoint_range := by
    rw [disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact disjoint_left.1 Z.disjoint_range ⟨a.1, rfl⟩ ⟨b.1, congrArg Subtype.val hb⟩
  range_union := by
    ext y
    change _ ↔ (𝓡∂ (2 + 1)).IsBoundaryPoint y
    rw [(𝓡∂ (2 + 1)).isBoundaryPoint_iff_isBoundaryPoint_val]
    change _ ↔ (y : Z.W) ∈ (𝓡∂ (2 + 1)).boundary Z.W
    rw [← Z.range_union]
    constructor
    · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
      exacts [Or.inl ⟨m.1, rfl⟩, Or.inr ⟨m.1, rfl⟩]
    · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
      exacts [Or.inl ⟨⟨m, show Z.incl₀ m ∈ V by rw [hm]; exact y.2⟩, Subtype.ext hm⟩,
        Or.inr ⟨⟨m, show Z.incl₁ m ∈ V by rw [hm]; exact y.2⟩, Subtype.ext hm⟩]
  orientation₀ m := by
    have h := (mfderiv_restrict_part Z.contMDiff₀ fun m : ↥(partBase₀ Z V) => m.2).2 m
    exact lt_of_eq_of_lt (congrArg (fun A => _ * boundaryOrientationDet A) h) (Z.orientation₀ m.1)
  orientation₁ m := by
    have h := (mfderiv_restrict_part Z.contMDiff₁ fun m : ↥(partBase₁ Z V) => m.2).2 m
    exact lt_of_lt_of_eq (Z.orientation₁ m.1)
      (congrArg (fun A => _ * boundaryOrientationDet A) h).symm
  charMap := ContinuousMap.const _ PUnit.unit
  charMap_basepoint₀ _ _ := rfl
  charMap_basepoint₁ _ _ := rfl

/-- The inclusion of a part preserves the chart signs. -/
theorem isPreserving_partCobordism_val :
    (partCobordism Z V hV).orientation.IsPreserving Z.orientation
      (Subtype.val : ↥V → Z.W) := fun y => by
  refine ((partCobordism Z V hV).orientation.preservesAt_toOrientation_iff
    Z.orientation y).1 ?_
  exact Z.orientation.toOrientation.restrictOpens_preserves V y

/-- The complementary part. -/
def otherPart : TopologicalSpace.Opens Z.W := ⟨(V : Set Z.W)ᶜ, hV.isOpen_compl⟩

/-- The complementary part is closed. -/
theorem isClosed_otherPart : IsClosed (otherPart Z V hV : Set Z.W) := isClosed_compl_iff.2 V.2

/-- **A cobordism is the disjoint union of an open and closed part and of the other part.** -/
def partUnion : XCobordism.DisjointUnion (partCobordism Z V hV)
    (partCobordism Z (otherPart Z V hV) (isClosed_otherPart Z V hV)) Z where
  i := Subtype.val
  j := Subtype.val
  isLocalDiffeomorph_i := Manifold.isLocalDiffeomorph_subtype_val V
  isLocalDiffeomorph_j := Manifold.isLocalDiffeomorph_subtype_val (otherPart Z V hV)
  injective_i := Subtype.val_injective
  injective_j := Subtype.val_injective
  isPreserving_i := isPreserving_partCobordism_val Z V hV
  isPreserving_j := isPreserving_partCobordism_val Z _ _
  isCompl_range := (congrArg₂ IsCompl (Subtype.range_coe (s := (V : Set Z.W)))
    (Subtype.range_coe (s := (V : Set Z.W)ᶜ))).mpr isCompl_compl
  charMap_i _ := Subsingleton.elim _ _
  charMap_j _ := Subsingleton.elim _ _
  base₀ :=
    { restrictUnion Z.xBase₀ (partBase₀ Z V) (hV.preimage Z.isClosedEmbedding₀.continuous) with
      charMap_i := fun _ => Subsingleton.elim _ _
      charMap_j := fun _ => Subsingleton.elim _ _ }
  base₁ :=
    { restrictUnion Z.xBase₁ (partBase₁ Z V) (hV.preimage Z.isClosedEmbedding₁.continuous) with
      charMap_i := fun _ => Subsingleton.elim _ _
      charMap_j := fun _ => Subsingleton.elim _ _ }
  incl₀_i _ := rfl
  incl₀_j _ := rfl
  incl₁_i _ := rfl
  incl₁_j _ := rfl

end ShortProofs.SurgeryHQFT

end
