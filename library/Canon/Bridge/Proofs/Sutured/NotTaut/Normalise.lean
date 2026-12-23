/-
Normal boundary values of a sided height.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.CoordinateBands
import Canon.Bridge.Proofs.Sutured.NotTaut.RaisedLevel

/-!
# Normal boundary values

A straight sided height can be changed into one with the boundary values of the rise of the
coordinate without losing its Euler bound.  While the regions between the boundary zeros and one
of the two cuts have a component off the cut whose Euler characteristic is not negative, this
component is passed over, and the boundary zeros lose a circle.  When there is none, both regions
have Euler characteristic zero in all their parts, as their sum is a union of annuli; so the
zeros can be moved to a level of the coordinate and from there to the sutures.

## Main results

* `Sutured.NotTaut.IsCollar.exists_move`: passing over one component.
* `Sutured.NotTaut.IsCollar.exists_normalised`: the normal boundary values.
-/

open Set Filter Function Manifold Topology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M} {G : M → ℝ}

/-- The number of components of the boundary zeros. -/
def zeroComponentCount (G : M → ℝ) : ℕ :=
  (connectedComponentIn {y : (𝓡∂ 3).boundary M | G y = 0} ''
    {y : (𝓡∂ 3).boundary M | G y = 0}).ncard

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
theorem zeroComponentCount_neg : zeroComponentCount (fun x => -G x) = zeroComponentCount G := by
  simp only [zeroComponentCount, neg_eq_zero]

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The negative of a straight height is straight. -/
theorem IsStraight.neg {u : (𝓡∂ 3).boundary M → ℝ} (h : IsStraight c G u) :
    IsStraight c (fun x => -G x) fun y => -u y :=
  h.imp fun _ hδ => ⟨hδ.1, fun q hq => congrArg Neg.neg (hδ.2 q hq)⟩

/-- The boundary zeros of a regular height have finitely many components. -/
theorem IsRegularHeight.finite_zeroComponents (hG : IsRegularHeight G) :
    (connectedComponentIn {y : (𝓡∂ 3).boundary M | G y = 0} ''
      {y : (𝓡∂ 3).boundary M | G y = 0}).Finite := by
  have := compactSpace_boundary (M := M)
  set Z := {y : (𝓡∂ 3).boundary M | G y = 0}
  have : LocallyConnectedSpace Z := hG.hasArcs_boundary.locallyConnectedSpace
  have : CompactSpace Z := (isClosed_eq (hG.contMDiff.continuous.comp continuous_subtype_val)
    continuous_const).isClosedEmbedding_subtypeVal.compactSpace
  have : Finite (ConnectedComponents Z) := finite_of_compact_of_discrete
  refine (finite_range fun q : ConnectedComponents Z =>
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {q})).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨ConnectedComponents.mk ⟨y, hy⟩, by
    simp only [connectedComponents_preimage_singleton, connectedComponentIn_eq_image hy]⟩

/-- **Passing over a component.**  A component of the part `G ≤ 0` of the boundary that has a zero
and an Euler characteristic that is not negative becomes positive; the bound stays and a
component of the zeros is lost. -/
theorem IsCollar.exists_move (hc : IsCollar c) (o : Manifold.Orientation (𝓡∂ 3) M)
    (hG : IsRegularHeight G) (hGu : IsStraight c G fun y => G y) {n : ℕ}
    (hn : Manifold3.DoubleSum.EulerBound (G ⁻¹' {0}) n) {K Q : Set ((𝓡∂ 3).boundary M)}
    (hK : IsClosed K) (hQ : Q ⊆ {y | G y ≤ 0})
    (hQc : IsClopen (Subtype.val ⁻¹' Q : Set {y : (𝓡∂ 3).boundary M | G y ≤ 0}))
    (hQconn : IsPreconnected Q) (hQK : Disjoint Q K) (hzero : ∃ z ∈ Q, G z = 0) {χ : ℤ}
    (hχ : Canon.HasEulerChar Q χ) (h0 : 0 ≤ χ) :
    ∃ H : M → ℝ, IsRegularHeight H ∧ IsStraight c H (fun y => H y) ∧
      (∀ y ∈ K, H y = G y) ∧ Manifold3.DoubleSum.EulerBound (H ⁻¹' {0}) n ∧
      zeroComponentCount H < zeroComponentCount G := by
  have := compactSpace_boundary (M := M)
  set u := fun y : (𝓡∂ 3).boundary M => G y with hudef
  have hus : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u := hG.contMDiff.comp contMDiff_boundary_subtypeVal
  obtain ⟨hQcl, O, hO, hQO⟩ := exists_isOpen_of_isClopen
    (isClosed_le hus.continuous continuous_const) hQ hQc
  have hQO' : Q ⊆ O ∩ Kᶜ := fun y hy =>
    ⟨(hQO.subset hy).2, fun h => disjoint_left.1 hQK hy h⟩
  obtain ⟨θ, hθ, hθ01, hθ1, hθ0⟩ :=
    exists_cutoff_boundary hQcl (hO.inter hK.isOpen_compl) hQO'
  -- the height of the bump
  obtain ⟨C, hC⟩ := hQcl.isCompact.exists_bound_of_continuousOn hus.continuous.continuousOn
  set w := fun y => u y + (|C| + 1) * θ y with hwdef
  have hws : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ w := hus.add (contMDiff_const.mul hθ)
  have hwQ : ∀ y ∈ Q, 0 < w y := fun y hy => by
    have h := (hC y hy).trans (le_abs_self C)
    rw [Real.norm_eq_abs] at h
    simp only [hwdef, (hθ1 y hy).self_of_nhds]
    linarith [neg_abs_le (u y)]
  have houtside : ∀ y, u y ≤ 0 → y ∉ Q → ∀ᶠ z in 𝓝 y, θ z = 0 := fun y hy hyQ =>
    hθ0 y fun h => hyQ (hQO.superset ⟨hy, h.1⟩)
  have hwpos : ∀ y, 0 < u y → 0 < w y := fun y hy => by
    have := mul_nonneg (show 0 ≤ |C| + 1 by positivity) (hθ01 y).1
    simp only [hwdef]
    linarith
  have hweq : ∀ y, u y ≤ 0 → y ∉ Q → w =ᶠ[𝓝 y] u := fun y hy hyQ =>
    (houtside y hy hyQ).mono fun z hz => by simp [hwdef, hz]
  have hwz : ∀ y, w y = 0 → u y = 0 ∧ y ∉ Q := fun y hy => by
    have hyQ : y ∉ Q := fun h => (hwQ y h).ne' hy
    have hle : u y ≤ 0 := not_lt.1 fun h => (hwpos y h).ne' hy
    exact ⟨(hweq y hle hyQ).eq_of_nhds ▸ hy, hyQ⟩
  have hreg : ∀ y, w y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) w y ≠ 0 := fun y hy => by
    obtain ⟨hu0, hyQ⟩ := hwz y hy
    rw [(hweq y hu0.le hyQ).mfderiv_eq]
    exact hG.mfderiv_boundary_ne_zero hu0
  obtain ⟨H, hH, hHw, hsplit⟩ := hc.exists_splice o hG hGu hws hreg fun y hu hw =>
    hweq y (le_of_eq hu) (hwz y hw).2
  have hHy : ∀ y : (𝓡∂ 3).boundary M, H y = w y := hHw.apply_boundary hc
  refine ⟨H, hH, by rw [funext hHy]; exact hHw, fun y hy => ?_, fun Z hZ hZW => ?_, ?_⟩
  · rw [hHy, hwdef]
    simp [(hθ0 y fun h => h.2 hy).self_of_nhds, hudef]
  · obtain ⟨W, hW, rfl⟩ := hZW
    have hZc : IsClopen (Subtype.val ⁻¹' (H ⁻¹' {0} ∩ W) : Set ↥(H ⁻¹' {0})) :=
      ⟨hZ.preimage continuous_subtype_val, by
        rw [show (Subtype.val ⁻¹' (H ⁻¹' {0} ∩ W) : Set ↥(H ⁻¹' {0})) = Subtype.val ⁻¹' W from
          Set.ext fun x => and_iff_right x.2]
        exact hW.preimage continuous_subtype_val⟩
    obtain ⟨U', V, χ₁, χ₂, hU', hU'c, hVR, hVc, -, -, hχ₁, hχ₂, hsum⟩ :=
      hsplit _ inter_subset_left hZc
    obtain ⟨hU'cl, hU'o⟩ :=
      exists_isOpen_of_isClopen (isClosed_singleton.preimage hG.contMDiff.continuous) hU' hU'c
    obtain ⟨χ', hχ', hle⟩ := hn U' hU'cl hU'o
    obtain rfl := hχ₁.unique hχ'
    refine ⟨_, hsum, ?_⟩
    suffices 0 ≤ χ₂ by linarith
    -- the part of the region
    set R := {y | u y * w y ≤ 0}
    have hRQ : R ⊆ Q ∪ {y | u y = 0} := fun y (hy : u y * w y ≤ 0) => by
      by_contra! hno
      obtain ⟨hyQ, hu0⟩ := not_or.1 hno
      rcases le_or_gt (u y) 0 with h | h
      · rw [(hweq y h hyQ).eq_of_nhds] at hy
        exact hu0 (mul_self_eq_zero.1 (le_antisymm hy (mul_self_nonneg _)))
      · exact absurd hy (not_le.2 (mul_pos h (hwpos y h)))
    have hQR : Q ⊆ R := fun y hy => mul_nonpos_of_nonpos_of_nonneg (hQ hy) (hwQ y hy).le
    have hRle : R ⊆ {y | u y ≤ 0} := fun y hy =>
      (hRQ hy).elim (fun h => hQ h) fun h => le_of_eq h
    have hQcR : IsClopen (Subtype.val ⁻¹' Q : Set R) := hQc.preimage (continuous_inclusion hRle)
    obtain ⟨hVcl, -⟩ := exists_isOpen_of_isClopen
      (isClosed_le (hus.continuous.mul hws.continuous) continuous_const) hVR hVc
    have hΓ : {y | u y = 0} ⊆ R := fun y hy =>
      show u y * w y ≤ 0 by rw [show u y = 0 from hy, zero_mul]
    have hcut : IsClopen (Subtype.val ⁻¹' (V \ Q) : Set {y | u y = 0}) :=
      (hVc.preimage (continuous_inclusion hΓ)).diff (hQcR.preimage (continuous_inclusion hΓ))
    have hdiff : Canon.HasEulerChar ↥(V \ Q) 0 := hG.hasEulerChar_boundary_part
      (fun y hy => (hRQ (hVR hy.1)).resolve_left hy.2) hcut
    rcases eq_empty_or_nonempty (Q ∩ V) with he | hne
    · have heq : V \ Q = V := (disjoint_iff_inter_eq_empty.2 he).sdiff_eq_right
      exact (hχ₂.unique (heq ▸ hdiff)).ge
    · have hsub : Q ⊆ V := subset_of_isClopen_preimage hQconn hQR hVc hne
      have hclosed : IsClosed (V \ Q) :=
        (exists_isOpen_of_isClopen (isClosed_eq hus.continuous continuous_const)
          (fun y hy => (hRQ (hVR hy.1)).resolve_left hy.2) hcut).1
      have h := Manifold3.DoubleSum.hasEulerChar_union_of_disjoint hQcl.isCompact hclosed.isCompact
        disjoint_sdiff_right hχ hdiff
      rw [union_sdiff_cancel hsub, add_zero] at h
      exact (hχ₂.unique h).symm ▸ h0
  · obtain ⟨z, hzQ, hz0⟩ := hzero
    unfold zeroComponentCount
    set Γ := {y : (𝓡∂ 3).boundary M | G y = 0}
    set Γ' := {y : (𝓡∂ 3).boundary M | H y = 0}
    have hsub : Γ' ⊆ Γ := fun y hy => (hwz y ((hHy y).symm.trans hy)).1
    have hnot : ∀ y ∈ Γ', y ∉ Q := fun y hy => (hwz y ((hHy y).symm.trans hy)).2
    have hcomp : ∀ y ∈ Γ', connectedComponentIn Γ' y = connectedComponentIn Γ y := fun y hy => by
      refine (connectedComponentIn_mono y hsub).antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (hsub hy)) fun x hx => ?_)
      have hx0 : u x = 0 := connectedComponentIn_subset Γ y hx
      have hxQ : x ∉ Q := fun h => hnot y hy (subset_of_isClopen_preimage
        isPreconnected_connectedComponentIn ((connectedComponentIn_subset Γ y).trans fun x hx =>
          le_of_eq (show G x = 0 from hx)) hQc ⟨x, hx, h⟩ (mem_connectedComponentIn (hsub hy)))
      exact (hHy x).trans ((hweq x hx0.le hxQ).eq_of_nhds.trans hx0)
    refine ncard_lt_ncard ⟨?_, fun h => ?_⟩ hG.finite_zeroComponents
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, hsub hy, (hcomp y hy).symm⟩
    · obtain ⟨y, hy, he⟩ := h ⟨z, hz0, rfl⟩
      have hzΓ : z ∈ connectedComponentIn Γ' y := he.symm ▸ mem_connectedComponentIn (F := Γ) hz0
      exact hnot z (connectedComponentIn_subset _ _ hzΓ) hzQ

variable {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {T : (𝓡∂ 3).boundary M → ℝ}

namespace IsCoordinate

variable (hT : IsCoordinate γ T)
include hT

/-- The coordinate is at most `-1` on `R₋`. -/
theorem le_neg_one (hγ : γ.IsBalanced) {y : (𝓡∂ 3).boundary M} (hy : (y : M) ∈ γ.rMinus) :
    T y ≤ -1 := by
  rcases hT.cases (tori_eq_empty hγ) y with h | h | ⟨i, z, t, -, h, ht⟩
  · exact absurd hy (disjoint_left.1 γ.disjoint_rPlus_rMinus h.2.1)
  · exact h.1.le
  · refine ht.trans_le ((γ.mem_rMinus_iff i (z, t)).1 ?_)
    rw [show γ.collar i (z, t) = (y : M) from congrArg Subtype.val h]
    exact hy

/-- When no part of the two regions has a positive Euler characteristic, all have zero. -/
theorem hasEulerChar_cut_part (hγ : γ.IsBalanced) (hc : IsCollar c) {u : (𝓡∂ 3).boundary M → ℝ}
    {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) (hcut : IsCut u T a)
    (hcut' : IsCut (fun y => -u y) (fun y => -T y) (-b))
    (hnon : ∀ V ⊆ {y | u y ≤ 0 ∧ a ≤ T y},
      IsClopen (Subtype.val ⁻¹' V : Set {y | u y ≤ 0 ∧ a ≤ T y}) →
      ∃ χ, Canon.HasEulerChar V χ ∧ χ ≤ 0)
    (hnon' : ∀ V ⊆ {y | -u y ≤ 0 ∧ -b ≤ -T y},
      IsClopen (Subtype.val ⁻¹' V : Set {y | -u y ≤ 0 ∧ -b ≤ -T y}) →
      ∃ χ, Canon.HasEulerChar V χ ∧ χ ≤ 0)
    {V : Set ((𝓡∂ 3).boundary M)} (hV : V ⊆ {y | u y ≤ 0 ∧ a ≤ T y})
    (hVc : IsClopen (Subtype.val ⁻¹' V : Set {y | u y ≤ 0 ∧ a ≤ T y})) :
    Canon.HasEulerChar V 0 := by
  have := compactSpace_boundary (M := M)
  set W := {y | u y ≤ 0 ∧ a ≤ T y}
  set W' := {y | -u y ≤ 0 ∧ -b ≤ -T y}
  set B := {y | T y ∈ Icc a b}
  have hpos : ∀ y, b ≤ T y → 0 < u y := fun y hy =>
    neg_neg_iff_pos.1 (hcut'.neg y (neg_le_neg hy))
  have hWB : B ∩ {y | u y ≤ 0} = W := ext fun y => ⟨fun h => ⟨h.2, h.1.1⟩, fun h =>
    ⟨⟨h.2, le_of_not_gt fun hb' => (hpos y hb'.le).not_ge h.1⟩, h.1⟩⟩
  have hW'B : B ∩ {y | 0 ≤ u y} = W' := ext fun y => ⟨fun h =>
    ⟨neg_nonpos.2 h.2, neg_le_neg h.1.2⟩, fun h => ⟨⟨le_of_not_gt fun ha' =>
      (hcut.neg y ha'.le).not_ge (neg_nonpos.1 h.1), neg_le_neg_iff.1 h.2⟩, neg_nonpos.1 h.1⟩⟩
  obtain ⟨χW, hW, hW0⟩ := hnon W subset_rfl
    (by simp only [Subtype.coe_preimage_self]; exact isClopen_univ)
  obtain ⟨χW', hW', hW'0⟩ := hnon' W' subset_rfl
    (by simp only [Subtype.coe_preimage_self]; exact isClopen_univ)
  have hTc := hT.contMDiff.continuous
  have hB := hT.hasEulerChar_band_part hγ ha hab hb (V := B) subset_rfl
    ((congrArg IsClopen (Subtype.coe_preimage_self _)).mpr isClopen_univ)
  have hadd := hc.hasEulerChar_add hcut.contMDiff (K := B)
    (isClosed_Icc.preimage hTc) (fun y _ hy0 => mem_interior.2 ⟨T ⁻¹' Ioo a b,
      fun z hz => Ioo_subset_Icc_self hz, isOpen_Ioo.preimage hTc,
      lt_of_not_ge fun h => (hcut.neg y h).ne hy0, lt_of_not_ge fun h => (hpos y h).ne' hy0⟩)
    (fun y _ hy0 => hcut.regular y hy0) (hWB.symm ▸ hW) (hW'B.symm ▸ hW')
  have hzero := hB.unique hadd
  -- the part and the rest
  obtain ⟨χV, hχV, hV0⟩ := hnon V hV hVc
  obtain ⟨χR, hχR, hR0⟩ := hnon (W \ V) sdiff_subset (by
    rw [preimage_sdiff, Subtype.coe_preimage_self, ← compl_eq_univ_sdiff]
    exact hVc.compl)
  have hWcl : IsClosed W := (isClosed_le hcut.contMDiff.continuous continuous_const).inter
    (isClosed_le continuous_const hTc)
  have hsum := Manifold3.DoubleSum.hasEulerChar_union_of_disjoint
    (exists_isOpen_of_isClopen hWcl hV hVc).1.isCompact
    (exists_isOpen_of_isClopen hWcl sdiff_subset (by
      rw [preimage_sdiff, Subtype.coe_preimage_self, ← compl_eq_univ_sdiff]
      exact hVc.compl)).1.isCompact
    disjoint_sdiff_right hχV hχR
  rw [union_sdiff_cancel hV] at hsum
  have := hW.unique hsum
  obtain rfl : χV = 0 := by omega
  exact hχV

end IsCoordinate

/-- A straight regular height keeps its bound when it is spliced to values such that each part of
the region between has Euler characteristic zero. -/
theorem IsCollar.exists_splice_bound (hc : IsCollar c) (o : Manifold.Orientation (𝓡∂ 3) M)
    (hG : IsRegularHeight G) {u w : (𝓡∂ 3).boundary M → ℝ} (hGu : IsStraight c G u)
    (hw : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ w) (hreg : ∀ y, w y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) w y ≠ 0)
    (hcommon : ∀ y, u y = 0 → w y ≠ 0) {n : ℕ}
    (hn : Manifold3.DoubleSum.EulerBound (G ⁻¹' {0}) n)
    (hflat : ∀ V ⊆ {y | u y * w y ≤ 0},
      IsClopen (Subtype.val ⁻¹' V : Set {y | u y * w y ≤ 0}) → Canon.HasEulerChar V 0) :
    ∃ H : M → ℝ, IsRegularHeight H ∧ IsStraight c H w ∧
      Manifold3.DoubleSum.EulerBound (H ⁻¹' {0}) n := by
  obtain ⟨H, hH, hHw, hsplit⟩ := hc.exists_splice o hG hGu hw hreg fun y hu hw =>
    absurd hw (hcommon y hu)
  refine ⟨H, hH, hHw, fun Z hZ hZW => ?_⟩
  obtain ⟨W, hW, rfl⟩ := hZW
  have hZc : IsClopen (Subtype.val ⁻¹' (H ⁻¹' {0} ∩ W) : Set ↥(H ⁻¹' {0})) :=
    ⟨hZ.preimage continuous_subtype_val, by
      rw [show (Subtype.val ⁻¹' (H ⁻¹' {0} ∩ W) : Set ↥(H ⁻¹' {0})) = Subtype.val ⁻¹' W from
        Set.ext fun x => and_iff_right x.2]
      exact hW.preimage continuous_subtype_val⟩
  obtain ⟨U', V, χ₁, χ₂, hU', hU'c, hVR, hVc, -, -, hχ₁, hχ₂, hsum⟩ :=
    hsplit _ inter_subset_left hZc
  obtain ⟨hU'cl, hU'o⟩ :=
    exists_isOpen_of_isClopen (isClosed_singleton.preimage hG.contMDiff.continuous) hU' hU'c
  obtain ⟨χ', hχ', hle⟩ := hn U' hU'cl hU'o
  obtain rfl := hχ₁.unique hχ'
  obtain rfl := hχ₂.unique (hflat V hVR hVc)
  exact ⟨_, hsum, by rwa [add_zero]⟩

/-- **Normal boundary values.**  A straight sided height gets the rise of the coordinate as its
boundary values with the same Euler bound. -/
theorem IsCollar.exists_normalised (hc : IsCollar c) (hγ : γ.IsBalanced) (hT : IsCoordinate γ T)
    {n : ℕ} : ∀ {G : M → ℝ}, IsSidedHeight γ G → IsStraight c G (fun y => G y) →
      Manifold3.DoubleSum.EulerBound (G ⁻¹' {0}) n →
      ∃ H : M → ℝ, IsSidedHeight γ H ∧ IsStraight c H (fun y => Profile.rise (T y)) ∧
        Manifold3.DoubleSum.EulerBound (H ⁻¹' {0}) n := by
  intro G
  induction hk : zeroComponentCount G using Nat.strong_induction_on generalizing G with
  | _ k IH =>
  intro hG hGu hn
  subst hk
  obtain ⟨a, b, ha, ha0, hb0, hb, hneg, hpos, hcut, hcut'⟩ := hT.exists_cuts hγ hG
  have hTc := hT.contMDiff.continuous
  set K := {y : (𝓡∂ 3).boundary M | T y ≤ a ∨ b ≤ T y}
  have hK : IsClosed K :=
    (isClosed_le hTc continuous_const).union (isClosed_le continuous_const hTc)
  have hstep : ∀ {H : M → ℝ}, IsRegularHeight H → IsStraight c H (fun y => H y) →
      (∀ y ∈ K, H y = G y) → Manifold3.DoubleSum.EulerBound (H ⁻¹' {0}) n →
      zeroComponentCount H < zeroComponentCount G →
      ∃ H : M → ℝ, IsSidedHeight γ H ∧ IsStraight c H (fun y => Profile.rise (T y)) ∧
        Manifold3.DoubleSum.EulerBound (H ⁻¹' {0}) n := by
    intro H hH hHs hHK hHn hlt
    refine IH _ hlt rfl ⟨hH, fun x hx => ?_, fun x hx => ?_⟩ hHs hHn
    · have hb' := (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hx))))
      rw [hHK ⟨x, hb'⟩ (Or.inl (by linarith [hT.le_neg_one hγ (y := ⟨x, hb'⟩) hx]))]
      exact hG.neg_of_mem x hx
    · have hb' := (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hx))))
      rw [hHK ⟨x, hb'⟩ (Or.inr (by linarith [hT.one_le (y := ⟨x, hb'⟩) hx]))]
      exact hG.pos_of_mem x hx
  rcases hcut.exists_middle_or_nonpos hc o with ⟨Q, hQ, hQc, hQconn, hQa, hzero, χ, hχ, h0⟩ | hnon
  · have hQlt : ∀ y ∈ Q, a < T y := fun y hy => (hQ hy).2.lt_of_ne fun h => hQa y hy h.symm
    have hQc' : IsClopen (Subtype.val ⁻¹' Q : Set {y : (𝓡∂ 3).boundary M | G y ≤ 0}) := by
      obtain ⟨hQcl, O, hO, hQO⟩ := exists_isOpen_of_isClopen
        ((isClosed_le hcut.contMDiff.continuous continuous_const).inter
          (isClosed_le continuous_const hTc)) hQ hQc
      refine ⟨hQcl.preimage continuous_subtype_val, ?_⟩
      convert (hO.inter (isOpen_lt continuous_const hTc)).preimage
        (continuous_subtype_val (p := (· ∈ {y : (𝓡∂ 3).boundary M | G y ≤ 0}))) using 1
      exact ext fun y => ⟨fun hy => ⟨(hQO.subset hy).2, hQlt _ hy⟩,
        fun hy => hQO.superset ⟨⟨y.2, show a ≤ T y from le_of_lt hy.2⟩, hy.1⟩⟩
    obtain ⟨H, hH, hHs, hHK, hHn, hlt⟩ := hc.exists_move o hG.toIsRegularHeight hGu hn hK
      (fun y hy => (hQ hy).1) hQc' hQconn (disjoint_left.2 fun y hy hyK => hyK.elim
        (fun h => (hQlt y hy).not_ge h) fun h => (hpos y h).not_ge (hQ hy).1) hzero hχ h0
    exact hstep hH hHs hHK hHn hlt
  rcases hcut'.exists_middle_or_nonpos hc o with
    ⟨Q, hQ, hQc, hQconn, hQb, hzero, χ, hχ, h0⟩ | hnon'
  · have hQlt : ∀ y ∈ Q, T y < b := fun y hy =>
      (neg_le_neg_iff.1 (hQ hy).2).lt_of_ne fun h => hQb y hy (congrArg Neg.neg h)
    have hQc' : IsClopen (Subtype.val ⁻¹' Q :
        Set {y : (𝓡∂ 3).boundary M | (fun x => -G x) y ≤ 0}) := by
      obtain ⟨hQcl, O, hO, hQO⟩ := exists_isOpen_of_isClopen
        ((isClosed_le hcut'.contMDiff.continuous continuous_const).inter
          (isClosed_le continuous_const hTc.neg)) hQ hQc
      refine ⟨hQcl.preimage continuous_subtype_val, ?_⟩
      convert (hO.inter (isOpen_lt hTc continuous_const)).preimage
        (continuous_subtype_val (p := (· ∈ {y : (𝓡∂ 3).boundary M | (fun x => -G x) y ≤ 0})))
        using 1
      exact ext fun y => ⟨fun hy => ⟨(hQO.subset hy).2, hQlt _ hy⟩,
        fun hy => hQO.superset ⟨⟨y.2, show -b ≤ -T y from neg_le_neg (le_of_lt hy.2)⟩, hy.1⟩⟩
    have hneg' : (fun x => -G x) ⁻¹' {0} = G ⁻¹' {0} := by ext x; simp
    obtain ⟨H, hH, hHs, hHK, hHn, hlt⟩ := hc.exists_move o hG.toIsRegularHeight.neg hGu.neg
      (hneg'.symm ▸ hn) hK (fun y hy => (hQ hy).1) hQc' hQconn
      (disjoint_left.2 fun y hy hyK => hyK.elim
        (fun h => (hQ hy).1.not_gt (neg_pos.2 (hneg y h))) fun h => (hQlt y hy).not_ge h)
      (hzero.imp fun z hz => ⟨hz.1, hz.2⟩) hχ h0
    refine hstep hH.neg hHs.neg (fun y hy => ?_) ?_ ?_
    · simp [hHK y hy]
    · rwa [show (fun x => -H x) ⁻¹' {0} = H ⁻¹' {0} by ext x; simp]
    · rwa [zeroComponentCount_neg, ← zeroComponentCount_neg (G := G)]
  -- both regions are flat: to the level of the first cut, then to the sutures
  have hT' : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun y => T y - a := hT.contMDiff.sub contMDiff_const
  obtain ⟨H₁, hH₁, hH₁s, hH₁n⟩ := hc.exists_splice_bound o hG.toIsRegularHeight hGu hT'
    (fun y hy h => by
      refine hT.mfderiv_ne_zero hγ (y := y) ?_ ?_
      · rw [sub_eq_zero.1 hy]; exact ⟨ha, by linarith⟩
      · exact ((((hT.contMDiff y).mdifferentiableAt (by simp)).hasMFDerivAt.sub
          (hasMFDerivAt_const a y)).mfderiv.trans (sub_zero _)).symm.trans h)
    (fun y hy h => (hneg y (by linarith)).ne hy) hn fun V hV hVc =>
      hT.hasEulerChar_cut_part hγ hc ha (by linarith) hb hcut hcut' hnon hnon'
        (hcut.region_eq ▸ hV) (hVc.preimage (Homeomorph.setCongr hcut.region_eq.symm).continuous)
  have hrise : ∀ t, Profile.rise t = 0 → t = 0 := fun t ht => by
    rcases lt_trichotomy t 0 with h | h | h
    · exact absurd (rise_nonneg_iff.1 ht.ge) (not_le.2 h)
    · exact h
    · exact absurd ht (rise_pos h).ne'
  have hband : {y | (T y - a) * Profile.rise (T y) ≤ 0} = {y | T y ∈ Icc a 0} := by
    ext y
    constructor
    · intro (hy : (T y - a) * Profile.rise (T y) ≤ 0)
      refine ⟨?_, ?_⟩ <;> by_contra! h
      · have := rise_nonneg_iff.not.2 (show ¬ 0 ≤ T y by linarith)
        exact hy.not_gt (mul_pos_of_neg_of_neg (by linarith) (not_le.1 this))
      · exact hy.not_gt (mul_pos (by linarith) (rise_pos h))
    · exact fun hy => mul_nonpos_of_nonneg_of_nonpos (by linarith [hy.1])
        ((Profile.monotone_rise hy.2).trans_eq Profile.rise_zero)
  obtain ⟨H, hH, hHs, hHn⟩ := hc.exists_splice_bound o hH₁ hH₁s
    (w := fun y => Profile.rise (T y)) (Profile.contDiff_rise.contMDiff.comp hT.contMDiff)
    (fun y hy h => by
      have hy0 : T y = 0 := hrise _ hy
      refine hT.mfderiv_ne_zero hγ (y := y) (hy0.symm ▸ ⟨by norm_num, one_pos⟩) ?_
      have hcomp := ((Profile.contDiff_rise.differentiable (by simp) (T y)).hasDerivAt.hasFDerivAt
        ).hasMFDerivAt.comp y ((hT.contMDiff y).mdifferentiableAt (by simp)).hasMFDerivAt
      refine ContinuousLinearMap.ext fun v => ?_
      have h2 : (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) T y v) * deriv Profile.rise (T y) = 0 :=
        (congrArg (fun L => L v) hcomp.mfderiv).symm.trans (congrArg (fun L => L v) h)
      exact (mul_eq_zero.1 h2).resolve_right
        (Profile.deriv_rise_pos (by linarith) (by linarith)).ne')
    (fun y hy h => by linarith [hrise _ h]) hH₁n fun V hV hVc =>
      hT.hasEulerChar_band_part hγ ha ha0.le one_pos (hband ▸ hV)
        (hVc.preimage (Homeomorph.setCongr hband.symm).continuous)
  have hHy := hHs.apply_boundary hc
  refine ⟨H, ⟨hH, fun x hx => ?_, fun x hx => ?_⟩, hHs, hHn⟩
  · refine (hHy ⟨x, (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hx))))⟩).trans_lt ?_
    rw [Profile.rise_of_le (hT.le_neg_one hγ hx)]
    norm_num
  · refine lt_of_lt_of_eq ?_ (hHy ⟨x, (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hx))))⟩).symm
    rw [Profile.rise_of_ge (hT.one_le hx)]
    norm_num

end Sutured.NotTaut
