/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.Connected
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Open and closed parts of X-cobordisms

An open and closed part of an X-cobordism is an X-cobordism between the parts of the bases that
lie in it, and the X-cobordism is the disjoint union of the part and of its complement.

## Main definitions

* `FurtherProofs.HQFTComparison.restrictCobordism`: parts of X-cobordisms.
* `FurtherProofs.HQFTComparison.restrictCobordismUnion`: the decomposition.
-/

open Set Topology HQFT FieldTheoryResults.SurgeryHQFT FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace FurtherProofs.HQFTComparison

section Opens

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A smooth map that carries an open subset into another has the same differential between
them. -/
theorem mfderiv_opens_restrict {f : M → M'}
    {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens M'} {g : U → V}
    (hg : ∀ u, (g u : M') = f u) (hf : ContMDiff I I' 1 f) (u : U) :
    (show E →L[ℝ] E' from mfderiv I I' g u) = (show E →L[ℝ] E' from mfderiv I I' f u) := by
  have hgs : ContMDiff I I' 1 g := by
    rw [Manifold.contMDiff_opens_iff, show (fun y => (g y : M')) = f ∘ Subtype.val from funext hg]
    exact hf.comp contMDiff_subtype_val
  have h : (show E →L[ℝ] E' from mfderiv I I' ((Subtype.val : V → M') ∘ g) u) =
      (show E →L[ℝ] E' from mfderiv I I' (f ∘ (Subtype.val : U → M)) u) :=
    congrArg (fun φ : U → M' => (show E →L[ℝ] E' from mfderiv I I' φ u))
      (show ((Subtype.val : V → M') ∘ g) = f ∘ Subtype.val from funext hg)
  rw [mfderiv_comp u ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (hgs.mdifferentiableAt one_ne_zero),
    mfderiv_comp u (hf.mdifferentiableAt one_ne_zero)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
    Manifold.mfderiv_opens_subtype_val V, Manifold.mfderiv_opens_subtype_val U] at h
  exact ContinuousLinearMap.ext fun v => congrArg (fun L => L v) h

end Opens

variable {X : Type v'} [TopologicalSpace X] {x : X} {n : ℕ} (Z : XCobordism.{0} X x n)
  (V : TopologicalSpace.Opens Z.W) (hV : IsClosed (V : Set Z.W))

/-- The part of the incoming base in an open part of a cobordism. -/
def basePart₀ : TopologicalSpace.Opens Z.base₀.M :=
  ⟨Z.incl₀ ⁻¹' V, V.2.preimage Z.isClosedEmbedding₀.continuous⟩

/-- The part of the outgoing base in an open part of a cobordism. -/
def basePart₁ : TopologicalSpace.Opens Z.base₁.M :=
  ⟨Z.incl₁ ⁻¹' V, V.2.preimage Z.isClosedEmbedding₁.continuous⟩

/-- An open and closed part of an X-cobordism. -/
def restrictCobordism : XCobordism.{0} X x n where
  W := ↥V
  compactSpace := isCompact_iff_compactSpace.1 hV.isCompact
  orientation :=
    { sign := fun y => Z.orientation.sign y.1
      eventually_coherent := fun y₀ => by
        filter_upwards [continuous_subtype_val.continuousAt.eventually
          (Z.orientation.eventually_coherent y₀.1),
          continuous_subtype_val.continuousAt.eventually
            (chart_source_mem_nhds (EuclideanHalfSpace (n + 1)) y₀.1)] with y hy hsrc
        rw [tangentCoordChange_val V y₀ y hsrc]
        exact hy }
  base₀ := (restrictManifold Z.xBase₀ (basePart₀ Z V)
    (hV.preimage Z.isClosedEmbedding₀.continuous)).toPointedClosedManifold
  base₁ := (restrictManifold Z.xBase₁ (basePart₁ Z V)
    (hV.preimage Z.isClosedEmbedding₁.continuous)).toPointedClosedManifold
  incl₀ a := ⟨Z.incl₀ a.1, a.2⟩
  incl₁ a := ⟨Z.incl₁ a.1, a.2⟩
  isClosedEmbedding₀ := by
    refine Continuous.isClosedEmbedding
      ((Z.isClosedEmbedding₀.continuous.comp continuous_subtype_val).subtype_mk _) ?_
    exact fun a b h => Subtype.ext (Z.isClosedEmbedding₀.injective (congrArg Subtype.val h))
  isClosedEmbedding₁ := by
    refine Continuous.isClosedEmbedding
      ((Z.isClosedEmbedding₁.continuous.comp continuous_subtype_val).subtype_mk _) ?_
    exact fun a b h => Subtype.ext (Z.isClosedEmbedding₁.injective (congrArg Subtype.val h))
  contMDiff₀ := Manifold.contMDiff_opens_iff.2 (Z.contMDiff₀.comp contMDiff_subtype_val)
  contMDiff₁ := Manifold.contMDiff_opens_iff.2 (Z.contMDiff₁.comp contMDiff_subtype_val)
  disjoint_range := disjoint_left.2 fun _ ⟨a, ha⟩ ⟨b, hb⟩ =>
    disjoint_left.1 Z.disjoint_range (mem_range_self a.1)
      ⟨b.1, (congrArg Subtype.val hb).trans (congrArg Subtype.val ha).symm⟩
  range_union := by
    ext y
    have hy : y ∈ (𝓡∂ (n + 1)).boundary ↥V ↔ (y : Z.W) ∈ range Z.incl₀ ∪ range Z.incl₁ := by
      rw [Z.range_union]
      exact (𝓡∂ (n + 1)).isBoundaryPoint_iff_isBoundaryPoint_val
    rw [hy]
    constructor
    · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
      exacts [Or.inl (mem_range_self a.1), Or.inr (mem_range_self a.1)]
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      exacts [Or.inl ⟨⟨a, show Z.incl₀ a ∈ V from ha ▸ y.2⟩, Subtype.ext ha⟩,
        Or.inr ⟨⟨a, show Z.incl₁ a ∈ V from ha ▸ y.2⟩, Subtype.ext ha⟩]
  orientation₀ a := by
    have h := mfderiv_opens_restrict (I := 𝓡 n) (I' := 𝓡∂ (n + 1)) (f := Z.incl₀)
      (U := basePart₀ Z V) (V := V) (g := fun b => ⟨Z.incl₀ b.1, b.2⟩) (fun _ => rfl)
      (Z.contMDiff₀.of_le (by simp)) a
    exact (congrArg boundaryOrientationDet h).symm ▸ Z.orientation₀ a.1
  orientation₁ a := by
    have h := mfderiv_opens_restrict (I := 𝓡 n) (I' := 𝓡∂ (n + 1)) (f := Z.incl₁)
      (U := basePart₁ Z V) (V := V) (g := fun b => ⟨Z.incl₁ b.1, b.2⟩) (fun _ => rfl)
      (Z.contMDiff₁.of_le (by simp)) a
    exact (congrArg boundaryOrientationDet h).symm ▸ Z.orientation₁ a.1
  charMap := Z.charMap.comp ⟨Subtype.val, continuous_subtype_val⟩
  charMap_basepoint₀ p hp := Z.charMap_basepoint₀ p.1 hp
  charMap_basepoint₁ p hp := Z.charMap_basepoint₁ p.1 hp

/-- The inclusion of a part preserves the orientation. -/
theorem isPreserving_restrictCobordism_val :
    (restrictCobordism Z V hV).orientation.IsPreserving Z.orientation
      (Subtype.val : ↥V → Z.W) := fun y => by
  refine ((restrictCobordism Z V hV).orientation.preservesAt_toOrientation_iff
    Z.orientation y).1 ?_
  exact Z.orientation.toOrientation.restrictOpens_preserves V y

/-- An X-cobordism is the disjoint union of an open and closed part and of its complement. -/
def restrictCobordismUnion : (restrictCobordism Z V hV).DisjointUnion
    (restrictCobordism Z ⟨(V : Set Z.W)ᶜ, hV.isOpen_compl⟩ (isClosed_compl_iff.2 V.2)) Z where
  i := Subtype.val
  j := Subtype.val
  isLocalDiffeomorph_i := Manifold.isLocalDiffeomorph_subtype_val V
  isLocalDiffeomorph_j :=
    Manifold.isLocalDiffeomorph_subtype_val ⟨(V : Set Z.W)ᶜ, hV.isOpen_compl⟩
  injective_i := Subtype.val_injective
  injective_j := Subtype.val_injective
  isPreserving_i := isPreserving_restrictCobordism_val Z V hV
  isPreserving_j := isPreserving_restrictCobordism_val Z _ _
  isCompl_range := (congrArg₂ IsCompl (Subtype.range_coe (s := (V : Set Z.W)))
    (Subtype.range_coe (s := (V : Set Z.W)ᶜ))).mpr isCompl_compl
  charMap_i _ := rfl
  charMap_j _ := rfl
  base₀ := restrictUnion Z.xBase₀ (basePart₀ Z V)
    (hV.preimage Z.isClosedEmbedding₀.continuous)
  base₁ := restrictUnion Z.xBase₁ (basePart₁ Z V)
    (hV.preimage Z.isClosedEmbedding₁.continuous)
  incl₀_i _ := rfl
  incl₀_j _ := rfl
  incl₁_i _ := rfl
  incl₁_j _ := rfl

end FurtherProofs.HQFTComparison

end
