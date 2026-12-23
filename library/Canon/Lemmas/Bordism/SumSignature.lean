/-
The signature of an interior connected sum of closed four-manifolds.
-/
import Canon.Bordism.StablyDiffeomorphic
import Canon.Manifold.Signature
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.GluckCriterion.SumExists
import Canon.Lemmas.Bordism.StableInvariance.Sum
import Canon.Lemmas.BordismPresentation.Signature.WeightShift.Cut
import Canon.Lemmas.Manifold.SignatureInUniv

/-!
# The signature of an interior sum of closed four-manifolds

Cut the sum along its neck: each side is a summand without a ball, and removing a ball from a
closed manifold does not change the signature.

## Main results

* `BordismB.IsInteriorSum.isSignature_eq_add`: signatures add in an interior sum.
-/

open Set Function Metric Module AlgebraicTopology Topology TopologicalSpace
open BordismPresentation.SignatureLayer
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- Four-dimensional Euclidean space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A closed four-manifold is oriented by its local fundamental cycles. -/
theorem isOrientation_closed
    (W : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)) :
    IsOrientation fun (z : singularChain W.carrier 4) x =>
      Manifold.IsLocalCycleAt W.orientation z x :=
  Manifold.isOrientation_isLocalCycleAt W.orientation (by simp) (by norm_num)
    fun _ => BoundarylessManifold.isInteriorPoint

/-- Removing a closed ball from a closed four-manifold keeps the signature. -/
theorem signatureIn_compl_ball
    (W : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3))
    {i : R4 → W.carrier} (hi : IsLocalDiffeomorph 𝓘(ℝ, R4) (𝓡∂ 4) ∞ i) (hinj : Injective i) :
    signatureIn (isOrientation_closed W) (k := 1 + 1) rfl univ =
      signatureIn (isOrientation_closed W) (k := 1 + 1) rfl (i '' closedBall 0 1)ᶜ := by
  let D : Opens R4 := ⊤
  let T : Set D := {v | ‖(v : R4)‖ < 2}
  let c : R4 := (3 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hc : ‖c‖ = 3 / 2 := by simp [c, norm_smul]
  have hι : IsOpenEmbedding (i ∘ (Subtype.val : D → R4)) :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hi.contMDiff.continuous hinj
      hi.isOpenMap).comp D.2.isOpenEmbedding_subtypeVal
  obtain ⟨G, hG0, hG1⟩ := exists_homotopy_image hι T (g := fun _ => c) continuousOn_const
    fun _ _ _ _ => trivial
  refine signatureIn_univ_eq _ (by norm_num) rfl even_two
    ((isCompact_closedBall _ 1).image hi.contMDiff.continuous).isClosed.isOpen_compl
    (hι.isOpenMap _ (isOpen_lt continuous_subtype_val.norm continuous_const)) ?_ G hG0 fun x => ?_
  · refine eq_univ_of_forall fun y => (em (y ∈ i '' closedBall 0 1)).symm.imp id ?_
    rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, trivial⟩, (mem_closedBall_zero_iff.1 hv).trans_lt one_lt_two, rfl⟩
  · obtain ⟨v, -, h, -, hv⟩ := hG1 x
    rw [hv]
    rintro ⟨w, hw, e⟩
    rw [hinj e, mem_closedBall_zero_iff, hc] at hw
    norm_num at hw

variable {S W W' : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}

/-- **The signature is additive in interior sums.** -/
theorem IsInteriorSum.isSignature_eq_add (h : IsInteriorSum S W W') {s t s' : ℤ}
    (hs : Manifold.IsSignature 1 W.orientation s) (ht : Manifold.IsSignature 1 S.orientation t)
    (hs' : Manifold.IsSignature 1 W'.orientation s') : s' = s + t := by
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := h.exists_sumData
  rw [← hs.eq_signatureIn_univ (isOrientation_closed W), ← ht.eq_signatureIn_univ
    (isOrientation_closed S), ← hs'.eq_signatureIn_univ (isOrientation_closed W'),
    signatureIn_compl_ball W hd.left hd.left_inj, signatureIn_compl_ball S hd.right hd.right_inj]
  let Y₁ : Set W.carrier := (i₁ '' closedBall 0 1)ᶜ
  let Y₂ : Set S.carrier := (i₂ '' closedBall 0 1)ᶜ
  have hY₁ : IsOpen Y₁ :=
    ((isCompact_closedBall _ 1).image hd.left.contMDiff.continuous).isClosed.isOpen_compl
  have hY₂ : IsOpen Y₂ :=
    ((isCompact_closedBall _ 1).image hd.right.contMDiff.continuous).isClosed.isOpen_compl
  have h₁0 : ∀ {x}, x ∈ Y₁ → x ≠ i₁ 0 := fun hx e =>
    hx ⟨0, mem_closedBall_self zero_le_one, e.symm⟩
  have h₂0 : ∀ {y}, y ∈ Y₂ → y ≠ i₂ 0 := fun hy e =>
    hy ⟨0, mem_closedBall_self zero_le_one, e.symm⟩
  -- each side is a summand without its ball
  have hside : ∀ {X : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
      {Y : Set X.carrier} (_ : IsOpen Y) {j : X.carrier → W'.carrier} (_ : InjOn j Y)
      (_ : ∀ x ∈ Y, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j x ∧
        X.orientation.PreservesAt W'.orientation j x),
      signatureIn (isOrientation_closed X) (k := 1 + 1) rfl Y =
        signatureIn (isOrientation_closed W') (k := 1 + 1) rfl (j '' Y) := by
    intro X Y hY j hj hjd
    have := signatureIn_image_eq (n := 4) (k := 1 + 1) (by simp) (by norm_num) rfl even_two
      (oX := X.orientation) (isOrientation_closed X) (isOrientation_closed W') hY
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (f := id) (injOn_id _)
      (fun x _ => ⟨(Diffeomorph.refl (𝓡∂ 4) X.carrier ∞).isLocalDiffeomorph x,
        Manifold.Orientation.preservesAt_id _ x⟩) hj hjd
    rwa [image_id] at this
  rw [hside hY₁ (hd.injOn₁.mono fun x hx => h₁0 hx) fun x hx =>
      ⟨hd.smooth₁ ⟨x, h₁0 hx⟩, hd.preserves₁ x (h₁0 hx)⟩,
    hside hY₂ (hd.injOn₂.mono fun y hy => h₂0 hy) fun y hy =>
      ⟨hd.smooth₂ ⟨y, h₂0 hy⟩, hd.preserves₂ y (h₂0 hy)⟩]
  -- the neck
  let R : Opens R4 := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hne : ∀ v : R, i₁ v.1 ≠ i₁ 0 := fun v e => v.2 (hd.left_inj e)
  have hl : IsLocalDiffeomorph 𝓘(ℝ, R4) (𝓡∂ 4) ∞ ((j₁ ∘ i₁) ∘ (Subtype.val : R → R4)) :=
    fun v => ((Manifold.isLocalDiffeomorph_subtype_val R v).comp _ _ (hd.left v.1)).comp _ _
      (hd.smooth₁ ⟨_, hne v⟩)
  have hι : IsOpenEmbedding ((j₁ ∘ i₁) ∘ (Subtype.val : R → R4)) :=
    .of_continuous_injective_isOpenMap hl.contMDiff.continuous
      (fun u v e => Subtype.ext (hd.left_inj (hd.injOn₁ (hne u) (hne v) e))) hl.isOpenMap
  let A : Set R := {v | 1 / 2 < ‖(v : R4)‖ ∧ ‖(v : R4)‖ < 2}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_subtype_val.norm).inter
    (isOpen_lt continuous_subtype_val.norm continuous_const)
  let g : R4 → R4 := fun v => (3 / 2 / ‖v‖) • v
  have hgn : ∀ v : R, ‖g v‖ = 3 / 2 := fun v => by
    have : ‖(v : R4)‖ ≠ 0 := norm_ne_zero_iff.2 v.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ this]
  have hg : ContinuousOn g (Subtype.val '' A) := by
    refine (continuousOn_const.div continuous_norm.continuousOn ?_).smul continuousOn_id
    rintro _ ⟨v, -, rfl⟩
    exact norm_ne_zero_iff.2 v.2
  obtain ⟨G, hG0, hG1⟩ := exists_homotopy_image hι A hg fun v _ t ht => by
    show (1 - t) • (v : R4) + t • g v ∈ ({0}ᶜ : Set R4)
    rw [smul_smul, ← add_smul, mem_compl_iff, mem_singleton_iff, smul_eq_zero, not_or]
    refine ⟨ne_of_gt ?_, v.2⟩
    have hn : 0 < ‖(v : R4)‖ := norm_pos_iff.2 v.2
    rcases ht.1.eq_or_lt with rfl | ht0
    · norm_num
    · have := mul_pos ht0 (div_pos (by norm_num : (0 : ℝ) < 3 / 2) hn)
      nlinarith [ht.2]
  have hinv : ∀ {v : R4}, v ≠ 0 → EuclideanGeometry.inversion 0 1 v ≠ 0 := fun hv e =>
    hv ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 e)
  refine signatureIn_univ_eq_add _ (by norm_num) rfl even_two
    (IsLocalDiffeomorphAt.isOpen_image_of_forall hY₁ fun x hx => hd.smooth₁ ⟨x, h₁0 hx⟩)
    (IsLocalDiffeomorphAt.isOpen_image_of_forall hY₂ fun y hy => hd.smooth₂ ⟨y, h₂0 hy⟩)
    (hι.isOpenMap A hA) ?_ ?_ G hG0 fun x => ?_
  · refine eq_univ_of_forall fun z => ?_
    rcases hd.cover.ge (mem_univ z) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · by_cases hxB : x ∈ i₁ '' closedBall 0 1
      · obtain ⟨v, hv, rfl⟩ := hxB
        rw [mem_closedBall_zero_iff] at hv
        have hv0 : v ≠ 0 := fun e => hx (congrArg i₁ e)
        by_cases hh : 1 / 2 < ‖v‖
        · exact Or.inr ⟨⟨v, hv0⟩, ⟨hh, hv.trans_lt one_lt_two⟩, rfl⟩
        · refine Or.inl (Or.inr ⟨_, ?_, (hd.glue v hv0).symm⟩)
          rintro ⟨w, hw, e⟩
          rw [hd.right_inj e, mem_closedBall_zero_iff, norm_inversion_zero,
            div_le_one (norm_pos_iff.2 hv0)] at hw
          linarith
      · exact Or.inl (Or.inl ⟨x, hxB, rfl⟩)
    · by_cases hyB : y ∈ i₂ '' closedBall 0 1
      · obtain ⟨w, hw, rfl⟩ := hyB
        rw [mem_closedBall_zero_iff] at hw
        have hw0 : w ≠ 0 := fun e => hy (congrArg i₂ e)
        have e : j₁ (i₁ (EuclideanGeometry.inversion 0 1 w)) = j₂ (i₂ w) := by
          rw [hd.glue _ (hinv hw0), EuclideanGeometry.inversion_inversion 0 one_ne_zero]
        have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
        rcases hw.eq_or_lt with h1 | h1
        · refine Or.inr ⟨⟨_, hinv hw0⟩, ?_, e⟩
          show 1 / 2 < ‖EuclideanGeometry.inversion 0 1 w‖ ∧
            ‖EuclideanGeometry.inversion 0 1 w‖ < 2
          rw [norm_inversion_zero, h1]
          norm_num
        · refine Or.inl (Or.inl ⟨_, ?_, e⟩)
          rintro ⟨v, hv, e'⟩
          rw [hd.left_inj e', mem_closedBall_zero_iff, norm_inversion_zero, div_le_one hn] at hv
          linarith
      · exact Or.inl (Or.inr ⟨y, hyB, rfl⟩)
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    obtain ⟨v, hv, rfl, rfl⟩ := hd.exists_of_eq (h₁0 hx) (h₂0 hy) e.symm
    refine hy ⟨_, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, norm_inversion_zero, div_le_one (norm_pos_iff.2 hv)]
    exact le_of_lt (not_le.1 fun hle => hx ⟨v, mem_closedBall_zero_iff.2 hle, rfl⟩)
  · obtain ⟨v, -, h', -, hv⟩ := hG1 x
    rw [hv]
    refine Or.inl ⟨i₁ (g v), ?_, rfl⟩
    rintro ⟨w, hw, e⟩
    rw [hd.left_inj e, mem_closedBall_zero_iff, hgn] at hw
    norm_num at hw

end BordismB
