/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Recognition.Double
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Recognition.Model

/-!
# A margin beyond an arc on the rim of a disc

Let a disc of a glued space of ideal triangles have an arc `p '' [-1, 1]` on its rim which meets
the boundary at its ends only, and let `p` go on along the boundary on both sides, out of the
disc.  In the double, the disc has a plane as a neighbourhood.  There the path `p`, up to the
first times at which it leaves a round disc, is a chord, and the cell on its far side, pressed
towards the chord, gives a margin of the space beyond the arc.

## Main statements

* `Surface.IdealRealization.exists_margin`: the margin.
-/

open scoped Manifold Topology
open Set Metric Function Canon Jordan Skein.MullerBasisProof

noncomputable section

namespace Surface.IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E} [hs : Fact (SideLeTwo side)]

/-- An interior point of the space is an interior point of it in the double. -/
theorem toDouble_mem_interior_range {z : IdealRealization side}
    (hz : z ∉ (𝓡∂ 2).boundary (IdealRealization side)) :
    toDouble side z ∈ interior (range (toDouble side)) := by
  have hd := sideLeTwo_doubleSide hs.out
  obtain ⟨f, x, rfl⟩ := exists_rep z
  rw [mk_mem_boundary_iff] at hz
  by_cases hpos : ∀ i, 0 < (x : Fin 3 → ℝ) i
  · refine mem_interior.2 ⟨faceNhd (doubleSide side) (Sum.inl f), ?_, isOpen_faceNhd hd _,
      (mk_mem_faceNhd_iff hd).2 ⟨rfl, hpos⟩⟩
    rintro _ ⟨y, rfl, -⟩
    exact ⟨mk side f y, rfl⟩
  obtain ⟨i, hi⟩ := not_forall.1 hpos
  have hx : (x : Fin 3 → ℝ) (i + 1 + 2) = 0 := by
    rw [show i + 1 + 2 = i from (by decide : ∀ l : Fin 3, l + 1 + 2 = l) i]
    exact le_antisymm (not_lt.1 hi) (idealTriangle_nonneg x.2 i)
  have hb : ¬ IsBoundarySide side f (i + 1) := fun hb => hz ⟨i + 1, hx, hb⟩
  refine mem_interior.2 ⟨edgeNhd (doubleSide side) (Sum.inl (side f (i + 1))), ?_,
    isOpen_edgeNhd hd _, ⟨Sum.inl f, x, i + 1, rfl, nearSide_of_side x.2 hx, rfl⟩⟩
  rintro _ ⟨g | g, y, j, rfl, -, hj⟩
  · exact ⟨mk side g y, rfl⟩
  · exfalso
    by_cases hb' : IsBoundarySide side g (-j)
    · rw [doubleSide_inr_of_boundary hb', Sum.inl.injEq] at hj
      have e := hb' (f, i + 1) hj.symm
      exact hb (by rw [Prod.mk.injEq] at e; rw [e.1, e.2]; exact hb')
    · rw [doubleSide_inr_of_not_boundary hb'] at hj
      exact Sum.inr_ne_inl hj

/-- The boundary is the part of the space outside of its interior in the double. -/
theorem mem_boundary_iff_toDouble {z : IdealRealization side} :
    z ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔
      toDouble side z ∉ interior (range (toDouble side)) :=
  ⟨toDouble_notMem_interior_range, fun h => by_contra fun h' => h (toDouble_mem_interior_range h')⟩

/-- The boundary of the space is closed. -/
theorem isClosed_boundary : IsClosed ((𝓡∂ 2).boundary (IdealRealization side)) := by
  have e : (𝓡∂ 2).boundary (IdealRealization side) =
      toDouble side ⁻¹' (interior (range (toDouble side)))ᶜ := by
    ext z
    exact mem_boundary_iff_toDouble
  rw [e]
  exact isOpen_interior.isClosed_compl.preimage (isClosedEmbedding_toDouble).continuous

/-- The least time at which a path leaves an open set. -/
private theorem exists_first_exit {X : Type*} [TopologicalSpace X] {p : ℝ → X} {U : Set X}
    (hU : IsOpen U) (hp : ContinuousOn p (Icc 1 3)) (h1 : p 1 ∈ U) (h3 : p 3 ∉ U) :
    ∃ t ∈ Ioc (1 : ℝ) 3, p t ∉ U ∧ p t ∈ closure U ∧ ∀ s ∈ Ico (1 : ℝ) t, p s ∈ U := by
  set B := Icc (1 : ℝ) 3 ∩ p ⁻¹' Uᶜ with hB
  have hBc : IsClosed B := hp.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl
  have hBne : B.Nonempty := ⟨3, ⟨by norm_num, le_rfl⟩, h3⟩
  have hbdd : BddBelow B := ⟨1, fun s hs => hs.1.1⟩
  obtain ⟨hmem, hnot⟩ := hBc.csInf_mem hBne hbdd
  set t := sInf B
  have hlt : 1 < t := lt_of_le_of_ne hmem.1 fun e => hnot (e ▸ h1)
  have hin : ∀ s ∈ Ico (1 : ℝ) t, p s ∈ U := fun s hs => by_contra fun h =>
    absurd (csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans hmem.2⟩, h⟩) (not_le.2 hs.2)
  refine ⟨t, ⟨hlt, hmem.2⟩, hnot, ?_, hin⟩
  refine closure_mono (image_subset_iff.2 hin) (ContinuousWithinAt.mem_closure_image
    ((hp t hmem).mono fun s hs => ⟨hs.1, hs.2.le.trans hmem.2⟩) ?_)
  rw [closure_Ico hlt.ne]
  exact ⟨hlt.le, le_rfl⟩

/-- A continuous increasing function fixing `[-1, 1]` and moving `±3` to `t₁`, `t₀`. -/
private def tailParam (t₀ t₁ y : ℝ) : ℝ :=
  max (-1) (min y 1) + (t₁ - 1) / 2 * max 0 (y - 1) + (t₀ + 1) / 2 * max 0 (-1 - y)

private theorem continuous_tailParam (t₀ t₁ : ℝ) : Continuous (tailParam t₀ t₁) := by
  unfold tailParam
  fun_prop

private theorem tailParam_spec {t₀ t₁ : ℝ} (h0 : t₀ < -1) (h1 : 1 < t₁) :
    StrictMono (tailParam t₀ t₁) ∧ tailParam t₀ t₁ (-3) = t₀ ∧ tailParam t₀ t₁ 3 = t₁ ∧
      ∀ y ∈ Icc (-1 : ℝ) 1, tailParam t₀ t₁ y = y := by
  refine ⟨?_, by norm_num [tailParam], by norm_num [tailParam], fun y hy => ?_⟩
  · intro y z hyz
    have c1 : 0 < (t₁ - 1) / 2 := by linarith
    have c0 : (t₀ + 1) / 2 < 0 := by linarith
    have m1 : max (-1) (min y 1) ≤ max (-1) (min z 1) :=
      max_le_max_left _ (min_le_min_right _ hyz.le)
    have m2 : max 0 (y - 1) ≤ max 0 (z - 1) := max_le_max_left _ (by linarith)
    have m3 : max 0 (-1 - z) ≤ max 0 (-1 - y) := max_le_max_left _ (by linarith)
    have e2 := mul_le_mul_of_nonneg_left m2 c1.le
    have e3 := mul_le_mul_of_nonpos_left m3 c0.le
    unfold tailParam
    rcases lt_or_ge y (-1) with hy | hy
    · have m : max 0 (-1 - z) < max 0 (-1 - y) := by
        rw [max_eq_right (show (0 : ℝ) ≤ -1 - y by linarith)]
        exact max_lt (by linarith) (by linarith)
      nlinarith [mul_lt_mul_of_neg_left m c0]
    rcases lt_or_ge y 1 with hy' | hy'
    · have m : max (-1) (min y 1) < max (-1) (min z 1) := by
        rw [min_eq_left hy'.le, max_eq_right hy]
        exact lt_max_of_lt_right (lt_min hyz hy')
      linarith
    · have m : max 0 (y - 1) < max 0 (z - 1) := by
        rw [max_eq_right (show (0 : ℝ) ≤ y - 1 by linarith)]
        exact lt_max_of_lt_right (by linarith)
      nlinarith [mul_lt_mul_of_pos_left m c1]
  · simp only [tailParam, min_eq_left hy.2, max_eq_right hy.1,
      max_eq_left (show y - 1 ≤ 0 by linarith [hy.2]),
      max_eq_left (show -1 - y ≤ 0 by linarith [hy.1])]
    ring

/-- **A margin beyond an arc on the rim of a disc.**  Let the path `p` on `[-3, 3]` be injective,
run on the rim of the disc `G` for `|t| ≤ 1` and outside of it on the boundary for `|t| > 1`,
meet the boundary exactly for `|t| ≥ 1`, and be, near each of its points with `1 ≤ |t| < 3`, all
of the boundary outside the disc.  Then the margin beyond the parabola maps into the space, the
parabola onto the middle part of `p`, exactly the axis into the boundary, outside the disc, and
the open margin into a connected part of the interior which is adjacent to the middle of `p`. -/
theorem exists_margin [Finite F] {G : ℂ → IdealRealization side} (hG : IsDiscMap G)
    {p : ℝ → IdealRealization side} (hp : ContinuousOn p (Icc (-3) 3))
    (hpi : InjOn p (Icc (-3) 3)) (hmid : p '' Icc (-1) 1 ⊆ G '' sphere 0 1)
    (hout : ∀ t ∈ Icc (-3 : ℝ) 3, 1 < |t| → p t ∉ G '' closedBall 0 1)
    (hbd : ∀ t ∈ Icc (-3 : ℝ) 3, (p t ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ 1 ≤ |t|))
    (hline : ∀ t ∈ Ioo (-3 : ℝ) 3, 1 ≤ |t| →
      p '' {s | s ∈ Icc (-3 : ℝ) 3 ∧ 1 ≤ |s|} ∪ G '' closedBall 0 1 ∈
        𝓝[(𝓡∂ 2).boundary (IdealRealization side)] (p t)) :
    ∃ f : ℂ → IdealRealization side, ContinuousOn f marginPiece ∧ InjOn f marginPiece ∧
      (∀ z ∈ marginPiece, (f z ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ z.re = 0)) ∧
      (∀ z ∈ rectParabola, f z = p z.im) ∧
      (∀ z ∈ marginPiece, z ∉ rectParabola → f z ∉ G '' closedBall 0 1) ∧
      (∀ z ∈ marginPiece, z ∉ rectParabola → z.re = 0 →
        f z ∈ p '' {t | t ∈ Icc (-3 : ℝ) 3 ∧ 1 < |t|}) ∧
      ∃ N : Set (IdealRealization side), IsPreconnected N ∧
        Disjoint N ((𝓡∂ 2).boundary (IdealRealization side) ∪ G '' closedBall 0 1) ∧
        p 0 ∈ closure N ∧ ∀ z ∈ marginPiece, z ∉ rectParabola → z.re ≠ 0 → f z ∈ N := by
  classical
  have hd := sideLeTwo_doubleSide hs.out
  set j := toDouble side with hjdef
  have hj : Topology.IsClosedEmbedding j := isClosedEmbedding_toDouble
  have : T2Space (IdealRealization (doubleSide side)) := t2Space_of_sideLeTwo hd
  have : Nonempty (IdealRealization side) := ⟨G 0⟩
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology (IdealRealization (doubleSide side)) :=
    secondCountableTopology_of_surjective (H := EuclideanHalfSpace 2)
      (continuous_sigma fun f => continuous_mk (doubleSide side) f) fun z => by
        obtain ⟨f, x, rfl⟩ := exists_rep z
        exact ⟨⟨f, x⟩, rfl⟩
  have hX : HasPlaneCharts (IdealRealization (doubleSide side)) :=
    hasPlaneCharts_of_not_isBoundarySide (not_isBoundarySide_doubleSide hs.out)
  set D := G '' closedBall 0 1 with hDdef
  have hjG : IsDiscMap (j ∘ G) :=
    ⟨hj.continuous.comp_continuousOn hG.continuousOn, fun a ha b hb e =>
      hG.injOn ha hb (hj.injective e)⟩
  have h3 : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have h3' : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have hrimD : ∀ t ∈ Icc (-1 : ℝ) 1, p t ∈ D := fun t ht =>
    image_mono sphere_subset_closedBall (hmid (mem_image_of_mem p ht))
  -- a plane around the disc without the two far ends
  obtain ⟨Ψ, hΨ, hDΨ, hΨW⟩ := hjG.exists_isOpenEmbedding_plane hX
    (W := ({j (p 3), j (p (-3))} : Set _)ᶜ) (Set.toFinite _).isClosed.isOpen_compl (by
      rintro _ ⟨z, hz, rfl⟩ (e | e)
      · exact hout 3 h3 (by norm_num) ⟨z, hz, hj.injective e⟩
      · exact hout (-3) h3' (by norm_num) ⟨z, hz, hj.injective e⟩)
  rw [image_comp] at hDΨ
  have hKc : IsCompact (Ψ ⁻¹' (j '' D)) :=
    hΨ.isInducing.isCompact_preimage_iff hDΨ |>.2
      (hG.isCompact_image.image hj.continuous)
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_ball 0
  -- the chord
  set q : ℝ → IdealRealization (doubleSide side) := j ∘ p with hqdef
  have hq : ContinuousOn q (Icc (-3) 3) := hj.continuous.comp_continuousOn hp
  have hUo : IsOpen (Ψ '' ball 0 R) := hΨ.isOpenMap _ isOpen_ball
  have hmidU : ∀ t ∈ Icc (-1 : ℝ) 1, q t ∈ Ψ '' ball 0 R := fun t ht => by
    obtain ⟨w, hw⟩ := hDΨ (mem_image_of_mem j (hrimD t ht))
    exact ⟨w, hR (show Ψ w ∈ j '' D by rw [hw]; exact mem_image_of_mem j (hrimD t ht)), hw⟩
  have hfar : ∀ t, t = 3 ∨ t = -3 → q t ∉ Ψ '' ball 0 R := by
    rintro t ht ⟨w, -, hw⟩
    refine hΨW ⟨w, hw⟩ ?_
    rcases ht with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  obtain ⟨t₁, ht₁, hn₁, hc₁, hi₁⟩ := exists_first_exit hUo
    (hq.mono (Icc_subset_Icc (by norm_num) le_rfl)) (hmidU 1 (by norm_num)) (hfar 3 (Or.inl rfl))
  obtain ⟨t₀', ht₀, hn₀, hc₀, hi₀⟩ := exists_first_exit (p := fun t => q (-t)) hUo
    (hq.comp continuous_neg.continuousOn fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (hmidU (-1) (by norm_num)) (hfar (-3) (Or.inr rfl))
  set t₀ := -t₀' with ht₀def
  have h01 : t₀ < -1 ∧ 1 < t₁ := ⟨by linarith [ht₀.1], ht₁.1⟩
  have hsub : Icc t₀ t₁ ⊆ Icc (-3) 3 := Icc_subset_Icc (by linarith [ht₀.2]) ht₁.2
  have hclosed : closure (Ψ '' ball 0 R) ⊆ Ψ '' closedBall 0 R :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image hΨ.continuous).isClosed
  have hball : ∀ t ∈ Ioo t₀ t₁, q t ∈ Ψ '' ball 0 R := by
    intro t ht
    rcases lt_or_ge t (-1) with h | h
    · have := hi₀ (-t) ⟨by linarith, by linarith [ht.1]⟩
      rwa [neg_neg] at this
    rcases le_or_gt t 1 with h' | h'
    · exact hmidU t ⟨h, h'⟩
    · exact hi₁ t ⟨h'.le, ht.2⟩
  have hends : ∀ t, t = t₀ ∨ t = t₁ → q t ∈ Ψ '' sphere 0 R := by
    intro t ht
    have hct : q t ∈ closure (Ψ '' ball 0 R) ∧ q t ∉ Ψ '' ball 0 R := by
      rcases ht with rfl | rfl
      exacts [⟨hc₀, hn₀⟩, ⟨hc₁, hn₁⟩]
    obtain ⟨w, hw, hwt⟩ := hclosed hct.1
    refine ⟨w, ?_, hwt⟩
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
    · exact absurd ⟨w, mem_ball_zero_iff.2 h, hwt⟩ hct.2
    · exact mem_sphere_zero_iff_norm.2 h
  have hrange : ∀ t ∈ Icc t₀ t₁, q t ∈ range Ψ := by
    intro t ht
    rcases ht.1.eq_or_lt with e | e
    · exact image_subset_range _ _ (hends t (Or.inl e.symm))
    rcases ht.2.eq_or_lt with e' | e'
    · exact image_subset_range _ _ (hends t (Or.inr e'))
    · exact image_subset_range _ _ (hball t ⟨e, e'⟩)
  set k : ℝ → ℂ := invFun Ψ ∘ q with hkdef
  have hkq : ∀ t ∈ Icc t₀ t₁, Ψ (k t) = q t := fun t ht => invFun_eq (hrange t ht)
  have hkc : ContinuousOn k (Icc t₀ t₁) := hΨ.isInducing.continuousOn_iff.2
      ((hq.mono hsub).congr hkq)
  have hki : InjOn k (Icc t₀ t₁) := fun a ha b hb e =>
    hpi (hsub ha) (hsub hb) (hj.injective (by
      show q a = q b
      rw [← hkq a ha, ← hkq b hb, e]))
  have hlt : t₀ < t₁ := by linarith
  have hkball : ∀ t ∈ Ioo t₀ t₁, k t ∈ ball 0 R := fun t ht => by
    obtain ⟨w, hw, e⟩ := hball t ht
    rw [show k t = w from hΨ.injective ((hkq t (Ioo_subset_Icc_self ht)).trans e.symm)]
    exact hw
  have hksph : ∀ t, t = t₀ ∨ t = t₁ → k t ∈ sphere 0 R := fun t ht => by
    have htm : t ∈ Icc t₀ t₁ := by rcases ht with rfl | rfl <;> simp [hlt.le]
    obtain ⟨w, hw, e⟩ := hends t ht
    rw [show k t = w from hΨ.injective ((hkq t htm).trans e.symm)]
    exact hw
  have hRpos : 0 < R := (norm_nonneg (k 0)).trans_lt
    (mem_ball_zero_iff.1 (hkball 0 ⟨by linarith, by linarith⟩))
  set K := k '' Icc t₀ t₁ with hKdef
  have hK : IsArc K (k t₀) (k t₁) := IsArc.of_Icc hlt hkc hki
  have hS : IsJordanCurve (sphere (0 : ℂ) R) := isJordanCurve_sphere hRpos
  have hin : inside (sphere (0 : ℂ) R) = ball 0 R := inside_sphere hRpos
  have hKsub : K ⊆ inside (sphere (0 : ℂ) R) ∪ {k t₀, k t₁} := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inr (Or.inl (by rw [h]))
    rcases ht.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inr (by rw [h']; exact rfl))
    · exact Or.inl (hin.symm ▸ hkball t ⟨h, h'⟩)
  obtain ⟨C₁, C₂, hC₁, hC₂, hun, hint⟩ :=
    hS.exists_arcs (hksph t₀ (Or.inl rfl)) (hksph t₁ (Or.inr rfl)) hK.ne
  have hcut₀ : IsCut (sphere (0 : ℂ) R) C₁ C₂ K (k t₀) (k t₁) :=
    ⟨hS, hC₁, hC₂, hun, hint, hK, hKsub⟩
  -- the open disc lies on one side of the chord
  set O := Ψ ⁻¹' ((j ∘ G) '' ball 0 1) with hO
  have hrimK : ∀ w ∈ K, w ∉ O := by
    rintro _ ⟨t, ht, rfl⟩ ⟨z, hz, e⟩
    rw [hkq t ht] at e
    have e' : G z = p t := hj.injective e
    rcases le_or_gt |t| 1 with h | h
    · obtain ⟨u, hu, hu'⟩ := hmid (mem_image_of_mem p (abs_le.1 h))
      have := hG.injOn (ball_subset_closedBall hz) (sphere_subset_closedBall hu) (e'.trans hu'.symm)
      rw [this, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hu] at hz
      exact lt_irrefl _ hz
    · exact hout t (hsub ht) h ⟨z, ball_subset_closedBall hz, e'⟩
  have hOball : O ⊆ ball 0 R := fun w hw =>
    hR (by
      obtain ⟨z, hz, e⟩ := hw
      exact ⟨G z, mem_image_of_mem G (ball_subset_closedBall hz), e⟩)
  have hOsplit : O ⊆ inside (C₁ ∪ K) ∪ inside (C₂ ∪ K) := fun w hw => by
    have hwin : w ∈ inside (sphere (0 : ℂ) R) := hin.symm ▸ hOball hw
    rw [hcut₀.inside_eq] at hwin
    rcases hwin with h | h
    · exact h
    · exact absurd hw (hrimK w h.1)
  have hOp : IsPreconnected O := by
    have hjd : (j ∘ G) '' ball 0 1 ⊆ range Ψ := by
      rw [image_comp]
      exact (image_mono (image_mono ball_subset_closedBall)).trans hDΨ
    refine IsPreconnected.preimage_of_isOpenMap ?_ hΨ.injective hΨ.isOpenMap hjd
    exact (convex_ball _ _).isPreconnected.image _
      (hjG.continuousOn.mono ball_subset_closedBall)
  obtain ⟨J₁, J₂, hcut, hO₂⟩ : ∃ J₁ J₂, IsCut (sphere (0 : ℂ) R) J₁ J₂ K (k t₀) (k t₁) ∧
      O ⊆ inside (J₂ ∪ K) := by
    rcases hOp.subset_or_subset hcut₀.isJordanCurve_left.isOpen_inside
      hcut₀.isJordanCurve_right.isOpen_inside hcut₀.disjoint_inside hOsplit with h | h
    · exact ⟨C₂, C₁, hcut₀.symm, h⟩
    · exact ⟨C₁, C₂, hcut₀, h⟩
  set J := J₁ ∪ K with hJdef
  have hJ : IsJordanCurve J := hcut.isJordanCurve_left
  have hW : ∀ w ∈ inside J, Ψ w ∉ j '' D ∧ w ∉ K := fun w hw => by
    have hwK : w ∉ K := fun h => inside_subset_compl hw (Or.inr h)
    refine ⟨fun h => ?_, hwK⟩
    have hwO : w ∈ closure O := by
      rw [hO, ← hΨ.isOpenMap.preimage_closure_eq_closure_preimage hΨ.continuous]
      obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h
      rw [mem_preimage, ← e]
      exact hjG.mem_closure_image_ball (mem_closedBall_zero_iff.1 hz)
    have h2 := closure_mono hO₂ hwO
    rw [hcut.isJordanCurve_right.closure_inside] at h2
    rcases h2 with h2 | h2 | h2
    · exact (disjoint_left.1 hcut.disjoint_inside hw) h2
    · have hwball : w ∈ ball 0 R := hin ▸ hcut.inside_left_subset hw
      have hwS : w ∈ sphere (0 : ℂ) R := hcut.right_subset h2
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hwS] at hwball
      exact lt_irrefl _ hwball
    · exact hwK h2
  -- the cell of the far side as a rectangle
  set M := marginRect with hMdef
  have hMc : Convex ℝ M := ((convex_Icc (-3 : ℝ) 3).linear_preimage Complex.reLm).inter
    ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)
  have hMk : IsCompact M := isCompact_Icc.reProdIm isCompact_Icc
  have hMi : interior M = Ioo (-3 : ℝ) 3 ×ℂ Ioo (0 : ℝ) 1 := by
    rw [hMdef, marginRect, Complex.interior_reProdIm, interior_Icc, interior_Icc]
  have hMne : (interior M).Nonempty :=
    ⟨⟨0, 1 / 2⟩, by rw [hMi]; exact ⟨by norm_num, by norm_num⟩⟩
  have hMJ := isJordanCurve_frontier_of_convex hMc hMk hMne
  set β : ℝ → ℂ := fun y => ⟨y, 0⟩ with hβ
  set base := β '' Icc (-3) 3 with hbase
  have hβc : Continuous β :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hbaseArc : IsArc base (β (-3)) (β 3) :=
    IsArc.of_Icc (by norm_num) hβc.continuousOn fun a _ b _ e => congrArg Complex.re e
  have hbasefr : base ⊆ frontier M := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨subset_closure ⟨hy, le_rfl, zero_le_one⟩, ?_⟩
    rw [hMi]
    exact fun h => lt_irrefl _ h.2.1
  obtain ⟨T, hT, hTun, hTint⟩ := hMJ.exists_arc_compl hbaseArc hbasefr
  obtain ⟨hu, hu0, hu1, humid⟩ := tailParam_spec h01.1 h01.2
  set u := tailParam t₀ t₁ with hudef
  have humem : ∀ y ∈ Icc (-3 : ℝ) 3, u y ∈ Icc t₀ t₁ := fun y hy =>
    ⟨hu0.symm.trans_le (hu.monotone hy.1), (hu.monotone hy.2).trans_eq hu1⟩
  have huimg : u '' Icc (-3) 3 = Icc t₀ t₁ := by
    refine Subset.antisymm (image_subset_iff.2 humem) ?_
    have h := intermediate_value_Icc (show (-3 : ℝ) ≤ 3 by norm_num)
      (continuous_tailParam t₀ t₁).continuousOn
    rwa [← hudef, hu0, hu1] at h
  set h₁ : ℂ → ℂ := fun w => k (u w.re)
  have hbmem : ∀ w ∈ base, w.re ∈ Icc (-3 : ℝ) 3 := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  have h₁c : ContinuousOn h₁ base := hkc.comp
    ((continuous_tailParam t₀ t₁).comp Complex.continuous_re).continuousOn
    fun w hw => humem _ (hbmem w hw)
  have h₁i : InjOn h₁ base := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    exact congrArg β (hu.injective (hki (humem a ha) (humem b hb) e))
  have h₁img : h₁ '' base = K := by
    rw [hbase, image_image, hKdef, ← huimg, image_image]
  obtain ⟨h₂, h₂c, h₂i, h₂img, h₂p, h₂q⟩ := hT.exists_map hcut.left
  have heq : EqOn h₁ h₂ (base ∩ T) := by
    rw [hTint]
    rintro w (rfl | rfl)
    · rw [h₂p]
      show k (u (-3)) = k t₀
      rw [hu0]
    · rw [h₂q]
      show k (u 3) = k t₁
      rw [hu1]
  have hsep : h₁ '' base ∩ h₂ '' T ⊆ h₁ '' (base ∩ T) := by
    rw [h₁img, h₂img, inter_comm K, hcut.left_inter_arc, hTint, image_pair]
    show ({k t₀, k t₁} : Set ℂ) ⊆ {k (u (-3)), k (u 3)}
    rw [hu0, hu1]
  obtain ⟨h₀, h₀c, h₀i, he₁, he₂⟩ := exists_glue_of_isClosed hbaseArc.isClosed hT.isClosed
    h₁c h₂c h₁i h₂i heq hsep
  rw [hTun] at h₀c h₀i
  have h₀img : h₀ '' frontier M = J := by
    rw [← hTun, image_union, he₁.image_eq, he₂.image_eq, h₁img, h₂img, hJdef, union_comm]
  obtain ⟨H, hHc, hHi, hHimg, hHeq⟩ := exists_homeomorph_cell hMJ hJ h₀c h₀i h₀img
  rw [cell_frontier_of_convex hMc hMk hMne] at hHc hHi hHimg
  have hfrM : frontier M ⊆ M := hMk.isClosed.frontier_subset
  have hHbase : ∀ y ∈ Icc (-3 : ℝ) 3, Ψ (H (β y)) = q (u y) := fun y hy => by
    rw [hHeq (hbasefr (mem_image_of_mem β hy)), he₁ (mem_image_of_mem β hy)]
    exact hkq _ (humem y hy)
  have hHint : ∀ w ∈ interior M, H w ∈ inside J := fun w hw => by
    rcases (hHimg ▸ mem_image_of_mem H (interior_subset hw) : H w ∈ cell J) with h | h
    · exact h
    · rw [← h₀img] at h
      obtain ⟨v, hv, e⟩ := h
      rw [← hHeq hv] at e
      rw [hHi (hfrM hv) (interior_subset hw) e] at hv
      exact absurd hw hv.2
  -- the bad points off the compressed base
  set B := j '' (𝓡∂ 2).boundary (IdealRealization side) with hBdef
  have hBcl : IsClosed B := hj.isClosedMap _ isClosed_boundary
  set tails : Set ℝ := Icc (-3) t₀ ∪ Icc t₁ 3 with htails
  have htc : IsClosed (q '' tails) := by
    refine ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hq.mono ?_)).isClosed
    rintro t (ht | ht)
    · exact ⟨ht.1, by linarith [ht.2]⟩
    · exact ⟨by linarith [ht.1], ht.2⟩
  set good : Set ℝ := {t | t ∈ Ioo t₀ t₁ ∧ 1 ≤ |t|}
  have hV : ∀ t ∈ good, ∃ V : Set (IdealRealization (doubleSide side)), IsOpen V ∧ q t ∈ V ∧
      V ∩ B ⊆ (q '' {s | s ∈ Icc t₀ t₁ ∧ 1 ≤ |s|} ∪ j '' D) := by
    rintro t ⟨ht, ht1⟩
    have ht3 : t ∈ Ioo (-3 : ℝ) 3 := ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, ht₁.2]⟩
    obtain ⟨U, hUop, hUt, hUsub⟩ := mem_nhdsWithin.1 (hline t ht3 ht1)
    obtain ⟨V, hV, hVU⟩ := hj.isInducing.isOpen_iff.1 hUop
    refine ⟨V \ q '' tails, hV.sdiff htc, ⟨?_, ?_⟩, ?_⟩
    · exact (Set.ext_iff.1 hVU (p t)).2 hUt
    · rintro ⟨s, hs', e⟩
      have hs3 : s ∈ Icc (-3 : ℝ) 3 := by
        rcases hs' with h | h
        · exact ⟨h.1, by linarith [h.2]⟩
        · exact ⟨by linarith [h.1], h.2⟩
      rw [hpi hs3 (Ioo_subset_Icc_self ht3) (hj.injective e)] at hs'
      rcases hs' with h | h
      · linarith [h.2, ht.1]
      · linarith [h.1, ht.2]
    · rintro _ ⟨⟨hzV, hzt⟩, z, hzb, rfl⟩
      rcases hUsub ⟨(Set.ext_iff.1 hVU z).1 hzV, hzb⟩ with ⟨s, ⟨hs3, hs1⟩, rfl⟩ | h
      · refine Or.inl ⟨s, ⟨⟨?_, ?_⟩, hs1⟩, rfl⟩
        · by_contra hc
          exact hzt ⟨s, Or.inl ⟨hs3.1, (not_le.1 hc).le⟩, rfl⟩
        · by_contra hc
          exact hzt ⟨s, Or.inr ⟨(not_le.1 hc).le, hs3.2⟩, rfl⟩
      · exact Or.inr (mem_image_of_mem j h)
  choose! V hVo hVt hVB using hV
  set Bad := M ∩ (Ψ ∘ H) ⁻¹' (B \ ⋃ t ∈ good, V t) with hBad
  have hBadc : IsCompact Bad := by
    refine hMk.of_isClosed_subset ?_ inter_subset_left
    exact (hΨ.continuous.comp_continuousOn hHc).preimage_isClosed_of_isClosed hMk.isClosed
      (hBcl.inter (isOpen_biUnion hVo).isClosed_compl)
  have hcore : IsCompact (β '' Icc (-2) 2) := isCompact_Icc.image hβc
  have hdisj : Disjoint Bad (β '' Icc (-2) 2) := by
    rw [disjoint_left]
    rintro _ ⟨-, hbad⟩ ⟨y, hy, rfl⟩
    have hy3 : y ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hyt : u y ∈ Ioo t₀ t₁ :=
      ⟨hu0.symm.trans_lt (hu (by linarith [hy.1])), (hu (by linarith [hy.2])).trans_eq hu1⟩
    change Ψ (H (β y)) ∈ B \ _ at hbad
    rw [hHbase y hy3] at hbad
    obtain ⟨z, hz, e⟩ := hbad.1
    rw [hj.injective e, hbd _ (hsub (humem y hy3))] at hz
    exact hbad.2 (mem_biUnion (show u y ∈ good from ⟨hyt, hz⟩) (hVt _ ⟨hyt, hz⟩))
  obtain ⟨δ, hδ, hδd⟩ := hdisj.exists_thickenings hBadc hcore.isClosed
  set η := min (δ / 2) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  -- the pressing
  obtain ⟨hφ, hφ0, hφ1, hφmid⟩ := tailParam_spec (show (-2 : ℝ) < -1 by norm_num)
    (show (1 : ℝ) < 2 by norm_num)
  set φ := tailParam (-2) 2 with hφdef
  have hφmem : ∀ y ∈ Icc (-3 : ℝ) 3, φ y ∈ Icc (-2 : ℝ) 2 := fun y hy =>
    ⟨hφ0.symm.trans_le (hφ.monotone hy.1), (hφ.monotone hy.2).trans_eq hφ1⟩
  set σ : ℂ → ℂ := fun w => ⟨φ w.re, η * w.im⟩ with hσ
  have hσc : Continuous σ := Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_tailParam (-2) 2).comp Complex.continuous_re).prodMk
      (continuous_const.mul Complex.continuous_im))
  have hσM : ∀ w ∈ M, σ w ∈ M := fun w hw => by
    obtain ⟨a, b⟩ := hφmem _ hw.1
    refine ⟨⟨by linarith, by linarith⟩, mul_nonneg hη0.le hw.2.1, ?_⟩
    have h2 : η * w.im ≤ 1 / 2 * 1 :=
      mul_le_mul (min_le_right _ _) hw.2.2 hw.2.1 (by norm_num)
    show η * w.im ≤ 1
    linarith
  have hσi : InjOn σ M := fun v _ w _ e =>
    Complex.ext (hφ.injective (congrArg Complex.re e))
      (mul_left_cancel₀ hη0.ne' (congrArg Complex.im e))
  set M' := M ∩ {w | 0 < w.im} with hM'
  have hσin : ∀ w ∈ M', σ w ∈ interior M := fun w hw => by
    obtain ⟨a, b⟩ := hφmem _ hw.1.1
    rw [hMi]
    refine ⟨⟨by linarith, by linarith⟩, mul_pos hη0 hw.2, ?_⟩
    have h2 : η * w.im ≤ 1 / 2 * 1 :=
      mul_le_mul (min_le_right _ _) hw.1.2.2 hw.2.le (by norm_num)
    show η * w.im < 1
    linarith
  set g : ℂ → IdealRealization (doubleSide side) := Ψ ∘ H ∘ σ with hgdef
  have hgc : ContinuousOn g M :=
    hΨ.continuous.comp_continuousOn (hHc.comp hσc.continuousOn hσM)
  have hgbase : ∀ y ∈ Icc (-3 : ℝ) 3, g (β y) = q (u (φ y)) := fun y hy => by
    show Ψ (H (σ (β y))) = _
    have e : σ (β y) = β (φ y) := Complex.ext rfl (mul_zero η)
    rw [e]
    obtain ⟨a, b⟩ := hφmem y hy
    exact hHbase _ ⟨by linarith, by linarith⟩
  have hgD : ∀ w ∈ M', g w ∉ j '' D := fun w hw => (hW _ (hHint _ (hσin w hw))).1
  have hgB : ∀ w ∈ M', g w ∉ B := by
    intro w hw hmem
    have hσw := hσin w hw
    have hnotbad : σ w ∉ Bad := fun hb => by
      refine disjoint_left.1 hδd (self_subset_thickening hδ _ hb)
        (mem_thickening_iff.2 ⟨β (φ w.re), mem_image_of_mem β (hφmem _ hw.1.1), ?_⟩)
      rw [Complex.dist_of_re_eq (show (σ w).re = (β (φ w.re)).re from rfl), Real.dist_eq]
      show |η * w.im - 0| < δ
      rw [sub_zero, abs_of_pos (mul_pos hη0 hw.2)]
      nlinarith [min_le_left (δ / 2) (1 / 2 : ℝ), hw.1.2.2]
    have hV' : g w ∈ ⋃ t ∈ good, V t := by_contra fun h =>
      hnotbad ⟨interior_subset hσw, hmem, h⟩
    obtain ⟨t, ht, hVw⟩ := mem_iUnion₂.1 hV'
    rcases hVB t ht ⟨hVw, hmem⟩ with ⟨s, ⟨hs', -⟩, e⟩ | h
    · refine (hW _ (hHint _ hσw)).2 ⟨s, hs', hΨ.injective ?_⟩
      rw [hkq s hs', e]
      rfl
    · exact hgD w hw h
  -- the open margin lies in the space
  have hM'p : IsPreconnected M' :=
    (hMc.inter (convex_halfSpace_gt Complex.imLm.isLinear 0)).isPreconnected
  have hM'M : M' ⊆ M := inter_subset_left
  have h0M : β 0 ∈ M := ⟨by norm_num [hβ], le_rfl, zero_le_one⟩
  have hclM' : β 0 ∈ closure M' := by
    refine mem_closure_iff.2 fun ε hε => ⟨⟨0, min (ε / 2) 1⟩, ⟨⟨by norm_num, le_min (by linarith)
      zero_le_one, min_le_right _ _⟩, lt_min (by linarith : (0 : ℝ) < ε / 2) zero_lt_one⟩, ?_⟩
    rw [Complex.dist_of_re_eq (show (β 0).re = (⟨0, min (ε / 2) 1⟩ : ℂ).re from rfl), Real.dist_eq]
    show |(0 : ℝ) - min (ε / 2) 1| < ε
    rw [zero_sub, abs_neg, abs_of_pos (lt_min (by linarith) zero_lt_one)]
    linarith [min_le_left (ε / 2) (1 : ℝ)]
  have hgmid : g (β 0) = q 0 := by
    rw [hgbase 0 (by norm_num), hφmid 0 (by norm_num), humid 0 (by norm_num)]
  have h0int : g (β 0) ∈ interior (range j) := by
    rw [hgmid]
    exact toDouble_mem_interior_range fun h => by
      have := (hbd 0 (by norm_num)).1 h
      norm_num at this
  have hgS : ∀ w ∈ M', g w ∈ interior (range j) := by
    have hsplit : g '' M' ⊆ interior (range j) ∪ (range j)ᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      by_cases h : g w ∈ range j
      · obtain ⟨z, hz⟩ := h
        refine Or.inl (hz ▸ toDouble_mem_interior_range fun hzb => hgB w hw ?_)
        rw [← hz]
        exact mem_image_of_mem j hzb
      · exact Or.inr h
    have hne : (g '' M' ∩ interior (range j)).Nonempty := by
      have := ((hgc (β 0) h0M).mono hM'M).mem_closure_image hclM'
      obtain ⟨v, hv, hv'⟩ := _root_.mem_closure_iff.1 this _ isOpen_interior h0int
      exact ⟨v, hv', hv⟩
    intro w hw
    exact (hM'p.image g (hgc.mono hM'M)).subset_left_of_subset_union isOpen_interior
      hj.isClosed_range.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hsplit hne
      (mem_image_of_mem g hw)
  have hgR : ∀ w ∈ M, g w ∈ range j := fun w hw => by
    rcases hw.2.1.eq_or_lt with e | e
    · rw [show w = β w.re from Complex.ext rfl e.symm, hgbase _ hw.1]
      exact mem_range_self _
    · exact interior_subset (hgS w ⟨hw, e⟩)
  -- the map of the margin
  set g' : ℂ → IdealRealization side := invFun j ∘ g with hg'def
  have hjg : ∀ w ∈ M, j (g' w) = g w := fun w hw => invFun_eq (hgR w hw)
  have hg'c : ContinuousOn g' M := hj.isInducing.continuousOn_iff.2 (hgc.congr hjg)
  set inv := invFunOn marginPoint M with hinvdef
  have hinvc : ContinuousOn inv marginPiece := by
    rw [← image_marginPoint]
    exact Jordan.continuousOn_invFunOn hMk continuous_marginPoint.continuousOn injOn_marginPoint
  have hinv : ∀ z ∈ marginPiece, inv z ∈ M ∧ marginPoint (inv z) = z := fun z hz => by
    rw [← image_marginPoint] at hz
    exact ⟨invFunOn_mem hz, invFunOn_eq hz⟩
  have hline' : ∀ y ∈ Icc (-3 : ℝ) 3, g' (β y) = p (u (φ y)) := fun y hy =>
    hj.injective ((hjg _ ⟨hy, le_rfl, zero_le_one⟩).trans (hgbase y hy))
  have huφ : ∀ y ∈ Icc (-3 : ℝ) 3, u (φ y) ∈ Icc (-3 : ℝ) 3 ∧ (1 ≤ |u (φ y)| ↔ 1 ≤ |y|) ∧
      (1 < |y| → 1 < |u (φ y)|) := by
    intro y hy
    obtain ⟨a, b⟩ := hφmem y hy
    have hid : ∀ x ∈ Icc (-1 : ℝ) 1, u (φ x) = x := fun x hx => by rw [hφmid x hx, humid x hx]
    have hgt : 1 < y → 1 < u (φ y) := fun h => by
      have := (hu.comp hφ) h
      simpa [hid 1 (by norm_num)] using this
    have hlt' : y < -1 → u (φ y) < -1 := fun h => by
      have := (hu.comp hφ) h
      simpa [hid (-1) (by norm_num)] using this
    refine ⟨hsub (humem _ ⟨by linarith, by linarith⟩), ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · by_contra hc
      rw [hid y (abs_le.1 (not_le.1 hc).le)] at h
      exact hc h
    · rcases le_abs.1 h with h' | h'
      · rcases h'.eq_or_lt with e | e
        · rw [← e, hid 1 (by norm_num)]
          norm_num
        · exact (le_abs.2 (Or.inl (hgt e).le))
      · rcases h'.eq_or_lt with e | e
        · rw [show y = -1 by linarith, hid (-1) (by norm_num)]
          norm_num
        · exact le_abs.2 (Or.inr (by linarith [hlt' (by linarith)]))
    · rcases lt_abs.1 h with h' | h'
      · exact lt_abs.2 (Or.inl (hgt h'))
      · exact lt_abs.2 (Or.inr (by linarith [hlt' (by linarith)]))
  -- what is over the parabola and what is off it
  have hpar : ∀ z ∈ marginPiece, z ∈ rectParabola ↔ (inv z).im = 0 ∧ |(inv z).re| ≤ 1 := by
    intro z hz
    obtain ⟨hw, hwz⟩ := hinv z hz
    set w := inv z
    obtain ⟨b0, b1⟩ := baseHeight_mem w.re
    have hre : z.re = baseHeight w.re + w.im * (3 - baseHeight w.re) := by rw [← hwz]; rfl
    have him : z.im = w.re := (congrArg Complex.im hwz).symm
    constructor
    · rintro ⟨h, h'⟩
      rw [him] at h h'
      have hb : baseHeight w.re = (1 - w.re ^ 2) / 4 :=
        max_eq_right (by nlinarith [sq_abs w.re, abs_nonneg w.re])
      exact ⟨by nlinarith [hw.2.1], h'⟩
    · rintro ⟨h0, h'⟩
      have hb : baseHeight w.re = (1 - w.re ^ 2) / 4 :=
        max_eq_right (by nlinarith [sq_abs w.re, abs_nonneg w.re])
      refine ⟨?_, by rw [him]; exact h'⟩
      rw [hre, h0, hb, him]
      ring
  refine ⟨g' ∘ inv, hg'c.comp hinvc fun z hz => (hinv z hz).1, fun z hz z' hz' e => ?_,
    fun z hz => ?_, fun z hz => ?_, fun z hz hzp => ?_, fun z hz hzp h0 => ?_,
    g' '' M', hM'p.image _ (hg'c.mono hM'M), ?_, ?_, fun z hz hzp hre => ?_⟩
  · obtain ⟨hw, hwz⟩ := hinv z hz
    obtain ⟨hw', hwz'⟩ := hinv z' hz'
    have e' := congrArg j e
    simp only [comp_apply, hjg _ hw, hjg _ hw'] at e'
    rw [← hwz, ← hwz', hσi hw hw' (hHi (hσM _ hw) (hσM _ hw') (hΨ.injective e'))]
  · obtain ⟨hw, hwz⟩ := hinv z hz
    show g' (inv z) ∈ _ ↔ _
    conv_rhs => rw [← hwz, marginPoint_re_eq_zero_iff hw]
    rcases hw.2.1.eq_or_lt with e | e
    · rw [show inv z = β (inv z).re from Complex.ext rfl e.symm, hline' _ hw.1,
        hbd _ (huφ _ hw.1).1, (huφ _ hw.1).2.1]
      simp [hβ]
    · refine iff_of_false (fun hb => hgB (inv z) ⟨hw, e⟩ ?_) fun h => e.ne' h.1
      rw [← hjg _ hw]
      exact mem_image_of_mem j hb
  · have hzM : z ∈ marginPiece := by
      obtain ⟨h, h1⟩ := hz
      have hsq : z.im ^ 2 ≤ 1 := by nlinarith [sq_abs z.im, abs_nonneg z.im]
      obtain ⟨a, b⟩ := abs_le.1 h1
      exact ⟨mem_halfRect.2 ⟨⟨by linarith, by linarith [sq_nonneg z.im]⟩, by linarith,
        by linarith⟩, show 1 - z.im ^ 2 ≤ 4 * z.re by linarith⟩
    obtain ⟨hw, hwz⟩ := hinv z hzM
    obtain ⟨h0, h1⟩ := (hpar z hzM).1 hz
    have hy : z.im = (inv z).re := (congrArg Complex.im hwz).symm
    show g' (inv z) = p z.im
    rw [show inv z = β (inv z).re from Complex.ext rfl h0, hline' _ hw.1,
      hφmid _ (abs_le.1 h1), humid _ (abs_le.1 h1), hy]
  · obtain ⟨hw, -⟩ := hinv z hz
    show g' (inv z) ∉ D
    rcases hw.2.1.eq_or_lt with e | e
    · have h1 : 1 < |(inv z).re| := not_le.1 fun h => hzp ((hpar z hz).2 ⟨e.symm, h⟩)
      rw [show inv z = β (inv z).re from Complex.ext rfl e.symm, hline' _ hw.1]
      exact hout _ (huφ _ hw.1).1 ((huφ _ hw.1).2.2 h1)
    · intro h
      exact hgD _ ⟨hw, e⟩ (hjg _ hw ▸ mem_image_of_mem j h)
  · obtain ⟨hw, hwz⟩ := hinv z hz
    have h := (marginPoint_re_eq_zero_iff hw).1 (hwz.symm ▸ h0)
    have h1 : 1 < |(inv z).re| := not_le.1 fun h' => hzp ((hpar z hz).2 ⟨h.1, h'⟩)
    show g' (inv z) ∈ _
    rw [show inv z = β (inv z).re from Complex.ext rfl h.1, hline' _ hw.1]
    exact mem_image_of_mem p ⟨(huφ _ hw.1).1, (huφ _ hw.1).2.2 h1⟩
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ (h | h)
    · exact hgB w hw (hjg w (hM'M hw) ▸ mem_image_of_mem j h)
    · exact hgD w hw (hjg w (hM'M hw) ▸ mem_image_of_mem j h)
  · have := ((hg'c (β 0) h0M).mono hM'M).mem_closure_image hclM'
    rwa [hline' 0 (by norm_num), hφmid 0 (by norm_num), humid 0 (by norm_num)] at this
  · obtain ⟨hw, hwz⟩ := hinv z hz
    refine mem_image_of_mem g' ⟨hw, lt_of_le_of_ne hw.2.1 fun e => hre ?_⟩
    rw [← hwz, marginPoint_re_eq_zero_iff hw]
    exact ⟨e.symm, le_of_lt (not_le.1 fun h => hzp ((hpar z hz).2 ⟨e.symm, h⟩))⟩

end Surface.IdealRealization
