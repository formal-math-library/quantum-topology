/-
Balanced copies of sides.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy
import Canon.Bridge.Proofs.Sutured.PieceBridge.Parts

/-!
# Balanced copies of sides

In a copy of a side the parts `R±` are homeomorphic to the parts `±s ≥ 0` of the edge.  So the
copy is balanced when every component of the side meets the edge, every component of the edge has
a zero of the sign and the two parts have the same Euler characteristic.

## Main results

* `Sutured.SuturedManifold.IsSideCopy.eulerCharacteristic_parts`
* `Sutured.SuturedManifold.IsSideCopy.isBalanced`
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Sutured.SuturedManifold

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o₀ : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {e : M → N}

namespace IsSideCopy

/-- In the collars the sign has the sign of the coordinate. -/
theorem sign_collar_iff (hc : γ.IsSideCopy o₀ h s e) (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) :
    (0 ≤ s (e (γ.collar i (z, t))) ↔ 0 ≤ t) ∧ (s (e (γ.collar i (z, t))) ≤ 0 ↔ t ≤ 0) := by
  obtain ⟨δ, hδ, hA, hP, hm⟩ := hc.exists_width
  rcases le_or_gt 1 t with ht | ht
  · have := hP _ ((γ.mem_rPlus_iff i (z, t)).2 ht)
    exact ⟨iff_of_true (by linarith [hδ.1]) (by linarith),
      iff_of_false (by linarith [hδ.1]) (by linarith)⟩
  rcases le_or_gt t (-1) with ht' | ht'
  · have := hm _ ((γ.mem_rMinus_iff i (z, t)).2 ht')
    exact ⟨iff_of_false (by linarith [hδ.1]) (by linarith),
      iff_of_true (by linarith [hδ.1]) (by linarith)⟩
  rw [hA i z t ⟨ht'.le, ht.le⟩]
  exact ⟨mul_nonneg_iff_of_pos_left hδ.1,
    by rw [← neg_nonneg, ← mul_neg, mul_nonneg_iff_of_pos_left hδ.1, neg_nonneg]⟩

/-- A zero of the sign on the edge is on a suture. -/
theorem mem_annuli_of_sign_eq_zero (hc : γ.IsSideCopy o₀ h s e) {x : M}
    (hx : x ∈ (𝓡∂ 3).boundary M) (hs : s (e x) = 0) : x ∈ γ.annuli := by
  obtain ⟨δ, hδ, -, hP, hm⟩ := hc.exists_width
  have hb := γ.boundary_eq.subset hx
  rw [hc.tori_eq, union_empty] at hb
  rcases hb with (hb | hb) | hb
  · linarith [hP x hb, hδ.1]
  · linarith [hm x hb, hδ.1]
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hb
    exact mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, rfl⟩

variable [T2Space N]

/-- The part `R` of a copy on the side of the sign of `a = ±1` is homeomorphic to the part of the
edge where the sign is that of `a`. -/
theorem nonempty_partHomeomorph (hc : γ.IsSideCopy o₀ h s e) {R : Set M} {a : ℝ}
    (hR : a = 1 ∧ R = γ.rPlus ∨ a = -1 ∧ R = γ.rMinus) :
    Nonempty (R ≃ₜ ↥{y : N | h y = 0 ∧ 0 ≤ a * s y}) := by
  obtain ⟨δ, hδ, -, hP, hm⟩ := hc.exists_width
  have ha : |a| = 1 := by rcases hR with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hRc : IsClosed R := by
    rcases hR with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [γ.isClosed_rPlus, γ.isClosed_rMinus]
  have hRb : R ⊆ (𝓡∂ 3).boundary M := fun x hx => γ.boundary_eq.superset (by
    rcases hR with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [Or.inl (Or.inl (Or.inl hx)), Or.inl (Or.inl (Or.inr hx))])
  have hiff : ∀ y : (𝓡∂ 3).boundary M,
      (γ.collarLift (fromSuture a) y : M) ∈ R ↔ 0 ≤ a * s (e y) := by
    intro y
    by_cases hy : ∃ i, y ∈ range (γ.collarToBoundary i)
    · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy
      rw [collarLift_apply]
      show γ.collar i (z, fromSuture a t) ∈ R ↔ 0 ≤ a * s (e (γ.collar i (z, t)))
      have hmem : γ.collar i (z, fromSuture a t) ∈ R ↔ 1 ≤ a * fromSuture a t := by
        rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [γ.mem_rPlus_iff, one_mul]
        · rw [γ.mem_rMinus_iff, neg_one_mul, le_neg]
      rw [hmem, one_le_mul_fromSuture_iff ha]
      rcases hR with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [one_mul, one_mul, (hc.sign_collar_iff i z t).1]
      · rw [neg_one_mul, neg_one_mul, neg_nonneg, neg_nonneg, (hc.sign_collar_iff i z t).2]
    · push Not at hy
      rw [γ.collarLift_of_notMem _ hy]
      have hb := γ.boundary_eq.subset y.2
      rw [hc.tori_eq, union_empty] at hb
      have hcases : ((y : M) ∈ γ.rPlus ∧ (y : M) ∉ γ.rMinus ∧ δ ≤ s (e y)) ∨
          ((y : M) ∈ γ.rMinus ∧ (y : M) ∉ γ.rPlus ∧ s (e y) ≤ -δ) := by
        rcases hb with (hb | hb) | hb
        · exact Or.inl ⟨hb, disjoint_left.1 γ.disjoint_rPlus_rMinus hb, hP _ hb⟩
        · exact Or.inr ⟨hb, disjoint_right.1 γ.disjoint_rPlus_rMinus hb, hm _ hb⟩
        · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hb
          exact absurd ⟨p, Subtype.ext hp⟩ (hy i)
      rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      exacts [iff_of_true h1 (by linarith [hδ.1]), iff_of_false h2 (by linarith [hδ.1]),
        iff_of_false h2 (by linarith [hδ.1]), iff_of_true h1 (by linarith [hδ.1])]
  have hfix : ∀ y : (𝓡∂ 3).boundary M,
      γ.collarLift (fromSuture a) (γ.collarLift (toSuture a) y) = y := fun y => by
    rw [collarLift_collarLift]
    exact γ.collarLift_eq_self fun _ _ t _ => fromSuture_toSuture ha t
  let g : (𝓡∂ 3).boundary M → N := fun y => e (γ.collarLift (toSuture a) y)
  have hgc : Continuous g := (hc.contMDiff.continuous.comp continuous_subtype_val).comp
    ((γ.continuous_collarLift (Y := Unit) (G := fun _ => toSuture a)
      ((continuous_toSuture a).comp continuous_snd) (K := 8) fun _ _ ht =>
        toSuture_of_le ha ht).comp ((continuous_const (y := ())).prodMk continuous_id))
  have hgi : Injective g := fun y y' hyy' => by
    have h' := congrArg (γ.collarLift (fromSuture a))
      (Subtype.ext (hc.isEmbedding.injective hyy'))
    rwa [hfix, hfix] at h'
  let A : Set ((𝓡∂ 3).boundary M) := Subtype.val ⁻¹' R
  have hAc : IsCompact A :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hRc.isCompact
      (by rw [Subtype.range_coe]; exact hRb)
  have hgA : g '' A = {y : N | h y = 0 ∧ 0 ≤ a * s y} := by
    ext n
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hc.image_boundary.subset (mem_image_of_mem e (Subtype.prop _)), (hiff _).1 ?_⟩
      rw [hfix]
      exact hy
    · intro hn
      obtain ⟨x, hx, hxn⟩ := hc.image_boundary.symm.subset hn.1
      refine ⟨γ.collarLift (fromSuture a) ⟨x, hx⟩, (hiff _).2 (hxn ▸ hn.2), ?_⟩
      show e _ = n
      rw [collarLift_collarLift, γ.collarLift_eq_self fun _ _ t _ => toSuture_fromSuture ha t]
      exact hxn
  have : CompactSpace A := isCompact_iff_compactSpace.1 hAc
  have hemb : Topology.IsEmbedding fun y : A => g y :=
    ((hgc.comp continuous_subtype_val).isClosedEmbedding
      (hgi.comp Subtype.val_injective)).isEmbedding
  refine ⟨Homeomorph.trans ?_ (hemb.toHomeomorph.trans (Homeomorph.setCongr ?_))⟩
  · exact
      { toFun := fun x => ⟨⟨x, hRb x.2⟩, x.2⟩
        invFun := fun y => ⟨(y : (𝓡∂ 3).boundary M), y.2⟩
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  · rw [← hgA, image_eq_range]

/-- The parts `±s ≥ 0` of the edge have the Euler characteristics of `R±`. -/
theorem eulerCharacteristic_parts (hc : γ.IsSideCopy o₀ h s e) :
    Canon.eulerCharacteristic ↥{y : N | h y = 0 ∧ 0 ≤ s y} =
        AlgebraicTopology.eulerCharacteristic γ.rPlus ∧
      Canon.eulerCharacteristic ↥{y : N | h y = 0 ∧ s y ≤ 0} =
        AlgebraicTopology.eulerCharacteristic γ.rMinus := by
  obtain ⟨φ⟩ := hc.nonempty_partHomeomorph (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨ψ⟩ := hc.nonempty_partHomeomorph (Or.inr ⟨rfl, rfl⟩)
  rw [AlgebraicTopology.eulerCharacteristic_eq_other,
    AlgebraicTopology.eulerCharacteristic_eq_other]
  exact ⟨(Canon.eulerCharacteristic_eq_of_homotopyEquiv
      (φ.trans (Homeomorph.setCongr (by simp))).toHomotopyEquiv).symm,
    (Canon.eulerCharacteristic_eq_of_homotopyEquiv
      (ψ.trans (Homeomorph.setCongr (by simp))).toHomotopyEquiv).symm⟩

/-- **Balanced copies.**  A copy of a side is balanced when every component of the side meets
the edge, every component of the edge has a suture and the two parts of the edge have the same
Euler characteristic. -/
theorem isBalanced (hc : γ.IsSideCopy o₀ h s e)
    (hside : ∀ y, 0 ≤ h y →
      (connectedComponentIn {x | 0 ≤ h x} y ∩ {x | h x = 0}).Nonempty)
    (hedge : ∀ y, h y = 0 → (connectedComponentIn {x | h x = 0} y ∩ {x | s x = 0}).Nonempty)
    (hχ : Canon.eulerCharacteristic ↥{y : N | h y = 0 ∧ 0 ≤ s y} =
      Canon.eulerCharacteristic ↥{y : N | h y = 0 ∧ s y ≤ 0}) : γ.IsBalanced := by
  refine ⟨fun x => ?_, ?_, fun x hx => ?_⟩
  · have hx : 0 ≤ h (e x) := hc.range_eq.subset (mem_range_self x)
    obtain ⟨y, hy, hy0⟩ := hside (e x) hx
    obtain ⟨x', hx', rfl⟩ := hc.image_boundary.symm.subset hy0
    have hpre : IsPreconnected (e ⁻¹' connectedComponentIn {x | 0 ≤ h x} (e x)) := by
      rw [← hc.isEmbedding.isInducing.isPreconnected_image, image_preimage_eq_of_subset
        ((connectedComponentIn_subset _ _).trans hc.range_eq.superset)]
      exact isPreconnected_connectedComponentIn
    exact ⟨x', hpre.subset_connectedComponent (mem_connectedComponentIn (show e x ∈ {x | 0 ≤ h x}
      from hx)) hy, hx'⟩
  · obtain ⟨h1, h2⟩ := hc.eulerCharacteristic_parts
    rw [← h1, ← h2, hχ]
  · have hx0 : h (e x) = 0 := hc.image_boundary.subset (mem_image_of_mem e hx)
    obtain ⟨y, hy, hys⟩ := hedge (e x) hx0
    obtain ⟨x', hx', rfl⟩ := hc.image_boundary.symm.subset (connectedComponentIn_subset _ _ hy)
    refine ⟨x', ?_, hc.mem_annuli_of_sign_eq_zero hx' hys⟩
    have hC : connectedComponentIn {x | h x = 0} (e x) ⊆ e '' (𝓡∂ 3).boundary M :=
      (connectedComponentIn_subset _ _).trans hc.image_boundary.superset
    have hpre : IsPreconnected (e ⁻¹' connectedComponentIn {x | h x = 0} (e x)) := by
      rw [← hc.isEmbedding.isInducing.isPreconnected_image,
        image_preimage_eq_of_subset (hC.trans (image_subset_range _ _))]
      exact isPreconnected_connectedComponentIn
    refine hpre.subset_connectedComponentIn (mem_connectedComponentIn (show e x ∈ {x | h x = 0}
      from hx0)) (fun w hw => ?_) hy
    obtain ⟨w', hw', hww⟩ := hC hw
    exact hc.isEmbedding.injective hww ▸ hw'

end IsSideCopy

end Sutured.SuturedManifold

end
