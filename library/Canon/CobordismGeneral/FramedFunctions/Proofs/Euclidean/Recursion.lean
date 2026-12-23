import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.CellInduction
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.Reducible

/-!
# The Euclidean core from its stages

The stage along the first axis puts the first level in position over the parameters to be handled,
the stage at the lips then leaves no excluded jet, so every critical point of interest is in
position or has a regular block in position.  Small cells confine the critical points to boxes
around such points, and the cells with a block are processed by the step in one cell.

## Main definitions

* `CobordismGeneral.FramedFunctions.Euclidean.IsBox`, `IsBoxCover`: the boxes around critical
  points.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.exists_change_excluded`: the first axis and the lips.
* `CobordismGeneral.FramedFunctions.Euclidean.exists_change_of_reducible`: the reducible points.
* `CobordismGeneral.FramedFunctions.Euclidean.core_of_stages`: the core in one more variable.
-/

open Set Filter Metric Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {n l : ℕ}

/-- Exclusion is read on the jet. -/
theorem isExcludedAt_congr {f f' : Point (n + 1) l → ℝ} {ω ω' : Label (n + 1) l}
    {q : Point (n + 1) l} (h : jetAt f' ω' q = jetAt f ω q) (hf : IsExcludedAt f q) :
    IsExcludedAt f' q := by
  have h₁ : fibreDeriv (fibreDeriv f') q = fibreDeriv (fibreDeriv f) q := congrArg Prod.fst h
  intro j hj hj' hk u
  rw [h₁] at hk ⊢
  exact hf j hj hj' hk u

variable {f : Point (n + 1) l → ℝ} {ω : Label (n + 1) l} {U : Set (Point (n + 1) l)}
  {O : Set (stdSimplex ℝ (Fin (l + 1)))}

/-- A box around a point: it misses the closed set to be handled, or consists of points in
position, or has a block in position which is uniformly regular, stably, and misses the closed set
of points already in position. -/
def IsBox (f : Point (n + 1) l → ℝ) (ω : Label (n + 1) l) (U T₁ T₂ : Set (Point (n + 1) l))
    (q : Point (n + 1) l) (m : ℕ) (r δ : ℝ) : Prop :=
  0 < r ∧ 0 < δ ∧ closedBall q (2 * r) ⊆ U ∧
    ((m = 0 ∧ Disjoint (closedBall q (2 * r)) T₁) ∨
      (m = n + 1 ∧ ∀ p ∈ closedBall q (2 * r), IsPositionedAt f ω (n + 1) p) ∨
      (1 ≤ m ∧ m ≤ n ∧ Disjoint (closedBall q (2 * r)) T₂ ∧
        (∀ p ∈ closedBall q (2 * r), IsPositionedAt f ω m p) ∧
        ∀ h : Point (n + 1) l → ℝ, IsSmoothAlongFibres h U →
          (∀ p ∈ closedBall q r, ‖fibreDeriv (fibreDeriv h) p‖ ≤ δ) →
          IsUniformlyRegular (f + h) m (closedBall q r)))

/-- **Boxes around the reducible points.** A point of the domain has a box, when it is in position
as soon as it lies in the second closed set and reducible as soon as it lies in the first. -/
theorem exists_box (hs : IsSetting f ω U O) {T₁ T₂ : Set (Point (n + 1) l)} (hT₁ : IsClosed T₁)
    (hT₂ : IsClosed T₂) {q : Point (n + 1) l} (hqU : q ∈ U)
    (hpos : q ∈ T₂ → IsPositionedAt f ω (n + 1) q)
    (hred : q ∈ T₁ → IsPositionedAt f ω 1 q ∧ IsExcludedAt f q) :
    ∃ (m : ℕ) (r δ : ℝ), IsBox f ω U T₁ T₂ q m r δ := by
  have hball : ∀ {S : Set (Point (n + 1) l)}, S ∈ 𝓝 q → ∃ r > 0, closedBall q (2 * r) ⊆ S := by
    intro S hS
    obtain ⟨r, hr, hrS⟩ := nhds_basis_closedBall.mem_iff.1 hS
    exact ⟨r / 2, half_pos hr, by rwa [mul_div_cancel₀ r two_ne_zero]⟩
  by_cases hq₁ : q ∈ T₁
  swap
  · obtain ⟨r, hr, hrS⟩ := hball ((hs.isOpen.inter hT₁.isOpen_compl).mem_nhds ⟨hqU, hq₁⟩)
    exact ⟨0, r, 1, hr, one_pos, fun p hp ↦ (hrS hp).1,
      .inl ⟨rfl, disjoint_left.2 fun p hp ↦ (hrS hp).2⟩⟩
  by_cases hfull : IsPositionedAt f ω (n + 1) q
  · obtain ⟨r, hr, hrS⟩ :=
      hball ((isOpen_setOf_isPositionedAt hs (n + 1)).mem_nhds ⟨hqU, hfull⟩)
    exact ⟨n + 1, r, 1, hr, one_pos, fun p hp ↦ (hrS hp).1,
      .inr (.inl ⟨rfl, fun p hp ↦ (hrS hp).2⟩)⟩
  obtain ⟨m, hm₁, hmn, hpm, hreg⟩ :=
    ((hred hq₁).1.reducible (hred hq₁).2 hs.smooth hqU).resolve_left hfull
  obtain ⟨W, hW, hWreg⟩ := exists_isUniformlyRegular hs.isOpen hs.smooth hqU hreg
  obtain ⟨r, hr, hrS⟩ := hball (inter_mem (inter_mem
    ((isOpen_setOf_isPositionedAt hs m).mem_nhds ⟨hqU, hpm⟩)
    (hT₂.isOpen_compl.mem_nhds fun h ↦ hfull (hpos h))) hW)
  have hsub : closedBall q r ⊆ closedBall q (2 * r) := closedBall_subset_closedBall (by linarith)
  obtain ⟨δ, hδ, hstab⟩ := (hWreg.mono fun p hp ↦ (hrS (hsub hp)).2).exists_stable hs.isOpen
    hs.smooth (isCompact_closedBall q r) fun p hp ↦ (hrS (hsub hp)).1.1.1
  exact ⟨m, r, δ, hr, hδ, fun p hp ↦ (hrS hp).1.1.1, .inr (.inr ⟨hm₁, by omega,
    disjoint_left.2 fun p hp ↦ (hrS hp).1.2, fun p hp ↦ (hrS hp).1.1.2,
    fun h hh hsmall ↦ hstab h hh fun p hp y _ v _ ↦ ((Real.norm_eq_abs _).symm.trans_le
      ((fibreDeriv (fibreDeriv h) p).le_opNorm₂ y v)).trans (by
        have := hsmall p hp
        gcongr)⟩)⟩

/-- **The first axis and the lips.** A small change leaves all the critical points to be handled
in position at the first level and without excluded jet, and keeps in position those of the closed
set over the parameters away from them. -/
theorem exists_change_excluded (hA : AxisStage n) (hL : LipsStage n) (hs : IsSetting f ω U O)
    {T : Set (Point (n + 1) l)} (hT : IsClosed T)
    (hpos : ∀ q ∈ criticalOn f U, q ∈ T → IsPositionedAt f ω (n + 1) q)
    {K L₁ L₂ : Set (stdSimplex ℝ (Fin (l + 1)))} (hK : IsCompact K) (hKL₁ : K ⊆ interior L₁)
    (hL₁ : IsCompact L₁) (hL₁L₂ : L₁ ⊆ interior L₂) (hL₂O : L₂ ⊆ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : Point (n + 1) l → ℝ) (dω : Label (n + 1) l), IsSmallChange U O h dω (ε + ε) ∧
      (∀ q ∈ criticalOn (f + h) U, q ∈ T ∪ Prod.snd ⁻¹' K →
        IsPositionedAt (f + h) (ω + dω) 1 q ∧ IsExcludedAt (f + h) q) ∧
      ∀ q ∈ criticalOn (f + h) U, q ∈ T ∩ Prod.snd ⁻¹' (interior L₂)ᶜ →
        IsPositionedAt (f + h) (ω + dω) (n + 1) q := by
  have hO₁₂ : interior L₁ ⊆ interior L₂ := interior_subset.trans hL₁L₂
  have hO₂ : interior L₂ ⊆ O := interior_subset.trans hL₂O
  obtain ⟨h₁, dω₁, hc₁, hpos₁⟩ := hA l f ω U (interior L₁)
    (hs.restrict hs.isOpen isOpen_interior subset_rfl (hO₁₂.trans hO₂) fun q hq ↦ hq.1.1)
    T hT (fun q hq hqT j hj ↦ hpos q hq hqT j (by omega)) K hK hKL₁ _ hε
  have hc₁' : IsSmallChange U O h₁ dω₁ ε := hc₁.mono inter_subset_left (hO₁₂.trans hO₂) le_rfl
  have hs₁ := hs.change hc₁'
  obtain ⟨Z₁, -, hZ₁, hoff₁⟩ := hc₁.exists_support_nhds
  have hkeep₁ : ∀ q, q.2 ∉ interior L₁ → (q ∈ criticalOn (f + h₁) U ↔ q ∈ criticalOn f U) ∧
      jetAt (f + h₁) (ω + dω₁) q = jetAt f ω q := fun q hq ↦
    have h0 := hoff₁ q fun h ↦ hq (hZ₁ h).2
    ⟨IsSmallChange.mem_criticalOn_iff h0.1, jetAt_add_of_eventuallyEq h0.1 h0.2⟩
  obtain ⟨h₂, dω₂, hc₂, hpos₂⟩ := hL l (f + h₁) (ω + dω₁) U (interior L₂)
    (hs₁.restrict hs.isOpen isOpen_interior subset_rfl hO₂ fun q hq ↦ hq.1.1)
    (T ∪ Prod.snd ⁻¹' K) (hT.union (hK.isClosed.preimage continuous_snd)) L₁ hL₁ hL₁L₂ hpos₁
    (fun q hq hqT hqL ↦ by
      have hk := hkeep₁ q fun h ↦ hqL (interior_subset h)
      have hqT' : q ∈ T := hqT.resolve_right fun h ↦ hqL (interior_subset (hKL₁ h))
      exact isExcludedAt_congr hk.2
        ((hpos q (hk.1.1 hq) hqT').isExcludedAt hs.smooth hq.1))
    _ hε
  obtain ⟨Z₂, -, hZ₂, hoff₂⟩ := hc₂.exists_support_nhds
  refine ⟨h₁ + h₂, dω₁ + dω₂, hc₁'.trans (hc₂.mono inter_subset_left hO₂ le_rfl), ?_⟩
  simp only [← add_assoc]
  refine ⟨hpos₂, fun q hq hqT ↦ ?_⟩
  have h0 := hoff₂ q fun h ↦ hqT.2 (hZ₂ h).2
  have hk := hkeep₁ q fun h ↦ hqT.2 (hO₁₂ h)
  rw [IsSmallChange.mem_criticalOn_iff h0.1] at hq
  exact (isPositionedAt_congr ((jetAt_add_of_eventuallyEq h0.1 h0.2).trans hk.2)).2
    (hpos q (hk.1.1 hq) hqT.1)

/-- Finitely many boxes covering the critical points over some parameters. -/
structure IsBoxCover (f : Point (n + 1) l → ℝ) (ω : Label (n + 1) l)
    (U T₁ T₂ : Set (Point (n + 1) l)) (K : Set (stdSimplex ℝ (Fin (l + 1))))
    (t : Finset (Point (n + 1) l)) (m : Point (n + 1) l → ℕ) (r δ : Point (n + 1) l → ℝ) :
    Prop where
  /-- Each centre has its box. -/
  box : ∀ p ∈ t, IsBox f ω U T₁ T₂ p (m p) (r p) (δ p)
  /-- The halved boxes cover. -/
  cover : criticalOn f U ∩ Prod.snd ⁻¹' K ⊆ ⋃ p ∈ t, ball p (r p)

/-- The jets allowed over the boxes: the block in position and the Hessian near that of the
family. -/
def boxJets (f : Point (n + 1) l → ℝ) (U : Set (Point (n + 1) l))
    (t : Finset (Point (n + 1) l)) (m : Point (n + 1) l → ℕ) (r δ : Point (n + 1) l → ℝ) :
    Set (Point (n + 1) l × FlagJet (n + 1)) :=
  {z | ∀ p ∈ t, z.1 ∈ closedBall p (r p) →
    (1 ≤ m p → IsInPosition z.2.1 z.2.2.1 z.2.2.2 (m p)) ∧
      (z.1 ∈ U ∧ dist z.2.1 (fibreDeriv (fibreDeriv f) z.1) < δ p)}

set_option maxSynthPendingDepth 3 in
/-- The allowed jets form an open set. -/
theorem isOpen_boxJets (hs : IsSetting f ω U O) (t : Finset (Point (n + 1) l))
    (m : Point (n + 1) l → ℕ) (r δ : Point (n + 1) l → ℝ) : IsOpen (boxJets f U t m r δ) := by
  simp only [boxJets, ofPred_forall]
  refine isOpen_biInter_finset fun p hp ↦ ?_
  simp only [imp_iff_not_or (a := _ ∈ closedBall _ _), ofPred_or, ofPred_and]
  refine (isClosed_closedBall.isOpen_compl.preimage continuous_fst).union (.inter ?_ ?_)
  · by_cases h1 : 1 ≤ m p
    · simp only [h1, forall_const]
      exact (isOpen_setOf_isInPosition (m p)).preimage continuous_snd
    · simp [h1]
  · have hc : ContinuousOn (fun z : Point (n + 1) l × FlagJet (n + 1) ↦
        dist z.2.1 (fibreDeriv (fibreDeriv f) z.1)) (Prod.fst ⁻¹' U) :=
      continuous_dist.comp_continuousOn ((continuous_fst.comp continuous_snd).continuousOn.prodMk
        ((continuousOn_hessian hs.isOpen hs.smooth).comp continuous_fst.continuousOn
          fun _ hz ↦ hz))
    exact hc.isOpen_inter_preimage (hs.isOpen.preimage continuous_fst) isOpen_Iio

variable {T₁ T₂ : Set (Point (n + 1) l)} {t : Finset (Point (n + 1) l)}
  {m : Point (n + 1) l → ℕ} {r δ : Point (n + 1) l → ℝ}
  {L₂ L₃ : Set (stdSimplex ℝ (Fin (l + 1)))}

/-- The halved boxes lie inside the boxes. -/
theorem IsBoxCover.closedBall_subset_ball (hb : IsBoxCover f ω U T₁ T₂ L₃ t m r δ) :
    (⋃ p ∈ t, closedBall p (r p)) ⊆ ⋃ p ∈ t, ball p (2 * r p) :=
  iUnion₂_mono fun p hp ↦ Metric.closedBall_subset_ball (by linarith [(hb.box p hp).1])

/-- The boxes lie in the domain. -/
theorem IsBoxCover.iUnion_subset (hb : IsBoxCover f ω U T₁ T₂ L₃ t m r δ) :
    (⋃ p ∈ t, closedBall p (2 * r p)) ⊆ U :=
  iUnion₂_subset fun p hp ↦ (hb.box p hp).2.2.1

/-- The open boxes lie in the domain. -/
theorem IsBoxCover.iUnion_ball_subset (hb : IsBoxCover f ω U T₁ T₂ L₃ t m r δ) :
    (⋃ p ∈ t, ball p (2 * r p)) ⊆ U :=
  (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall).trans hb.iUnion_subset

/-- The family is a setting on the boxes over the inner parameters. -/
theorem IsBoxCover.isSetting (hb : IsBoxCover f ω U T₁ T₂ L₃ t m r δ) (hs : IsSetting f ω U O)
    (hL₃O : L₃ ⊆ O) :
    IsSetting f ω (⋃ p ∈ t, ball p (2 * r p)) (interior L₃) :=
  hs.restrict (isOpen_biUnion fun _ _ ↦ isOpen_ball) isOpen_interior hb.iUnion_ball_subset
    (interior_subset.trans hL₃O) fun _ hq ↦ hb.closedBall_subset_ball
      (iUnion₂_mono (fun _ _ ↦ ball_subset_closedBall)
        (hb.cover ⟨hq.1, (interior_subset hq.2 : Prod.snd _ ∈ L₃)⟩))

/-- The family itself has allowed jets on the halved boxes. -/
theorem IsBoxCover.mem_boxJets (hb : IsBoxCover f ω U T₁ T₂ L₃ t m r δ) (q : Point (n + 1) l) :
    (q, jetAt f ω q) ∈ boxJets f U t m r δ := fun p hp hqp ↦ by
  obtain ⟨hr, hδ, hU, hkind⟩ := hb.box p hp
  have hq' : q ∈ closedBall p (2 * r p) := closedBall_subset_closedBall (by linarith) hqp
  refine ⟨fun h1 ↦ ?_, hU hq', by simp [jetAt, hδ]⟩
  rcases hkind with ⟨h0, -⟩ | ⟨hm, hall⟩ | ⟨-, -, -, hall, -⟩
  · omega
  · rw [hm]
    exact hall q hq'
  · exact hall q hq'

set_option maxSynthPendingDepth 3 in
/-- A change which keeps the allowed jets keeps the blocks in position and has a small Hessian. -/
theorem of_mem_boxJets (hs : IsSetting f ω U O) {h : Point (n + 1) l → ℝ}
    (hh : IsSmoothAlongFibres h univ) {p q : Point (n + 1) l} (hp : p ∈ t)
    (hq : q ∈ closedBall p (r p)) (hjet : (q, jetAt (f + h) ω q) ∈ boxJets f U t m r δ) :
    (1 ≤ m p → IsPositionedAt (f + h) ω (m p) q) ∧ ‖fibreDeriv (fibreDeriv h) q‖ ≤ δ p := by
  obtain ⟨hpos, hqU, hd⟩ := hjet p hp hq
  refine ⟨hpos, ?_⟩
  have he : fibreDeriv (fibreDeriv (f + h)) q =
      fibreDeriv (fibreDeriv f) q + fibreDeriv (fibreDeriv h) q :=
    fibreDeriv_two_add_eqOn hs.isOpen hs.smooth (hh.mono (subset_univ _)) hqU
  simp only [jetAt, he, dist_eq_norm, add_sub_cancel_left] at hd
  exact hd.le

/-- **Small cells in the boxes.** A small change on the boxes keeps the blocks in position with a
small Hessian, leaves no critical point over the inner parameters off the halved boxes and has
cells in these covering those over a compact set of parameters. -/
theorem IsBoxCover.exists_change (hb : IsBoxCover f ω U T₁ T₂ L₃ t m r δ)
    (hC : CellStage (n + 1)) (hs : IsSetting f ω U O) (hL₃ : IsCompact L₃) (hL₃O : L₃ ⊆ O)
    (hL₂ : IsCompact L₂) (hL₂L₃ : L₂ ⊆ interior L₃) {ε : ℝ} (hε : 0 < ε) :
    ∃ h, IsSmallChange (⋃ p ∈ t, ball p (2 * r p)) (interior L₃) h 0 ε ∧
      (∀ p ∈ t, ∀ q ∈ closedBall p (r p),
        (1 ≤ m p → IsPositionedAt (f + h) ω (m p) q) ∧ ‖fibreDeriv (fibreDeriv h) q‖ ≤ δ p) ∧
      (∀ q ∈ criticalOn (f + h) U, q.2 ∈ L₃ → q ∈ ⋃ p ∈ t, ball p (r p)) ∧
      ∃ (k : ℕ) (A : Fin k → Set (Fin (n + 1) → ℝ))
        (B L : Fin k → Set (stdSimplex ℝ (Fin (l + 1)))) (c : Fin k → Point (n + 1) l),
        (∀ i, c i ∈ t ∧ closure (A i) ×ˢ closure (B i) ⊆ ball (c i) (r (c i)) ∧ IsOpen (A i) ∧
          IsCompact (closure (A i)) ∧ IsOpen (B i) ∧ IsCompact (L i) ∧ L i ⊆ B i ∧
          closure (B i) ⊆ interior L₃ ∧
          Disjoint (criticalOn (f + h) (⋃ p ∈ t, ball p (2 * r p)))
            (frontier (A i) ×ˢ closure (B i))) ∧
        criticalOn (f + h) (⋃ p ∈ t, ball p (2 * r p)) ∩ Prod.snd ⁻¹' L₂ ⊆
          ⋃ i, A i ×ˢ interior (L i) := by
  -- outside the boxes a small change makes no critical point
  obtain ⟨η, hη, hfree⟩ := hs.exists_disjoint_criticalOn
    (C := ((⋃ q ∈ t, closedBall q (2 * r q)) ∩ Prod.snd ⁻¹' L₃) \ ⋃ q ∈ t, ball q (r q))
    (((t.isCompact_biUnion fun q _ ↦ isCompact_closedBall q _).inter_right
      (hL₃.isClosed.preimage continuous_snd)).diff (isOpen_biUnion fun q _ ↦ isOpen_ball))
    (sdiff_subset.trans (inter_subset_left.trans hb.iUnion_subset))
    (disjoint_left.2 fun q hq hq' ↦ hq'.2 (hb.cover ⟨hq, hq'.1.2⟩))
  obtain ⟨h, hc, hjets, k, A, B, L, hcell, hcover⟩ := hC l f ω (⋃ p ∈ t, ball p (2 * r p))
    (interior L₃) (hb.isSetting hs hL₃O) _ (isOpen_boxJets hs t m r δ) _
    (t.isCompact_biUnion fun q _ ↦ isCompact_closedBall q _) hb.closedBall_subset_ball
    (fun q _ ↦ hb.mem_boxJets q) L₂ hL₂ hL₂L₃ ((fun q ↦ ball q (r q)) '' t)
    (by rintro _ ⟨q, -, rfl⟩; exact isOpen_ball)
    (by
      rw [sUnion_image]
      exact fun q hq ↦ hb.cover ⟨⟨hb.iUnion_ball_subset hq.1.1, hq.1.2⟩,
        (interior_subset (hL₂L₃ hq.2) : q.2 ∈ L₃)⟩)
    (min ε η) (lt_min hε hη)
  choose V hV hVsub using fun i ↦ (hcell i).2.2.2.2.2.2.1
  choose c hct hcV using hV
  choose L' hL' hLL' hL'B using fun i ↦
    exists_compact_between (hcell i).2.2.2.1 (hcell i).2.2.1 (hcell i).2.2.2.2.1
  obtain ⟨Z, -, hZ, hoff⟩ := hc.exists_support_nhds
  refine ⟨h, hc.mono inter_subset_left subset_rfl (min_le_left _ _), fun p hp q hq ↦
    of_mem_boxJets hs hc.smooth hp hq (hjets q (mem_iUnion₂.2 ⟨p, hp, hq⟩)), fun q hq hqL ↦ ?_,
    k, A, B, L', c, fun i ↦ ?_, fun q hq ↦ ?_⟩
  · by_contra hn
    by_cases hqb : q ∈ ⋃ p ∈ t, ball p (2 * r p)
    · exact disjoint_left.1 (hfree _ _ h 0 (hc.mono inter_subset_left subset_rfl
        (min_le_right _ _))) hq ⟨⟨iUnion₂_mono (fun _ _ ↦ ball_subset_closedBall) hqb, hqL⟩, hn⟩
    · exact hn (hb.cover
        ⟨(IsSmallChange.mem_criticalOn_iff (hoff q fun h ↦ hqb (hZ h).1).1).1 hq, hqL⟩)
  · obtain ⟨hAo, hAc, hBo, -, -, hBO, -, hdisj⟩ := hcell i
    refine ⟨hct i, fun q hq ↦ ?_, hAo, hAc, hBo, hL' i, hL'B i, hBO, hdisj⟩
    have h := (hVsub i hq).2
    rwa [← hcV i] at h
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover hq)
    exact mem_iUnion.2 ⟨i, hi.1, hLL' i hi.2⟩

/-- A small cell in a box with a block is a cell of the block. -/
theorem IsBoxCover.isCell (hb : IsBoxCover f ω U T₁ T₂ L₃ t m r δ) {h : Point (n + 1) l → ℝ}
    (hh : IsSmoothAlongFibres h univ) {p : Point (n + 1) l} (hp : p ∈ t)
    (hjets : ∀ q ∈ closedBall p (r p),
      (1 ≤ m p → IsPositionedAt (f + h) ω (m p) q) ∧ ‖fibreDeriv (fibreDeriv h) q‖ ≤ δ p)
    (hm₁ : 1 ≤ m p) (hm₂ : m p ≤ n) {A : Set (Fin (n + 1) → ℝ)}
    {B L : Set (stdSimplex ℝ (Fin (l + 1)))} (hball : closure A ×ˢ closure B ⊆ ball p (r p))
    (hAo : IsOpen A) (hAc : IsCompact (closure A)) (hBo : IsOpen B) (hL : IsCompact L)
    (hLB : L ⊆ B) (hBO : closure B ⊆ interior L₃)
    (hdisj : Disjoint (criticalOn (f + h) (⋃ p ∈ t, ball p (2 * r p)))
      (frontier A ×ˢ closure B)) (hne : (A ×ˢ L).Nonempty) :
    IsCell (f + h) ω (⋃ p ∈ t, ball p (2 * r p)) (interior L₃) (m p) A (ball p.1 (r p)) B L := by
  obtain ⟨a, ha⟩ := hne
  have hA : closure A ⊆ ball p.1 (r p) := fun x hx ↦ by
    have := hball (mk_mem_prod hx (subset_closure (hLB ha.2)))
    rw [← Prod.mk.eta (p := p), ← ball_prod_same] at this
    exact this.1
  have hB : closure B ⊆ closedBall p.2 (r p) := fun x hx ↦ by
    have := hball (mk_mem_prod (subset_closure ha.1) hx)
    rw [← Prod.mk.eta (p := p), ← ball_prod_same] at this
    exact ball_subset_closedBall this.2
  have hhull : closure (ball p.1 (r p)) ×ˢ closure B ⊆ closedBall p (r p) := by
    rw [← Prod.mk.eta (p := p), ← closedBall_prod_same]
    exact Set.prod_mono closure_ball_subset_closedBall hB
  refine
    { isOpen_vars := hAo
      isCompact_closure_vars := hAc
      isOpen_hull := isOpen_ball
      convex_hull := convex_ball _ _
      isCompact_closure_hull :=
        (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
          closure_ball_subset_closedBall
      closure_subset_hull := hA
      isOpen_params := hBo
      isCompact_core := hL
      core_subset := hLB
      closure_subset_params := hBO
      subset_domain := fun q hq ↦
        hb.closedBall_subset_ball (mem_iUnion₂.2 ⟨p, hp, hhull hq⟩)
      disjoint_frontier := hdisj
      regular := ?_
      positioned := fun q _ hq ↦ (hjets q (ball_subset_closedBall (hball hq))).1 hm₁ }
  rcases (hb.box p hp).2.2.2 with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, -, -, -, hreg⟩
  · omega
  · omega
  exact (hreg h (hh.mono (subset_univ _)) fun q hq ↦ (hjets q hq).2).mono hhull

/-- The points already in position stay so after the change in the boxes. -/
theorem IsBoxCover.isPositionedAt (hb : IsBoxCover f ω U T₁ T₂ L₃ t m r δ) (hT : T₂ ⊆ T₁)
    (hold : ∀ q ∈ criticalOn f U, q ∈ T₂ → IsPositionedAt f ω (n + 1) q)
    {h : Point (n + 1) l → ℝ} {ε : ℝ}
    (hc : IsSmallChange (⋃ p ∈ t, ball p (2 * r p)) (interior L₃) h 0 ε)
    (hjets : ∀ p ∈ t, ∀ q ∈ closedBall p (r p),
      (1 ≤ m p → IsPositionedAt (f + h) ω (m p) q) ∧ ‖fibreDeriv (fibreDeriv h) q‖ ≤ δ p)
    {q : Point (n + 1) l} (hq : q ∈ criticalOn (f + h) U)
    (hball : q.2 ∈ L₃ → q ∈ ⋃ p ∈ t, ball p (r p)) (hqT : q ∈ T₂) :
    IsPositionedAt (f + h) ω (n + 1) q := by
  by_cases hqL : q.2 ∈ interior L₃
  · obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hball (interior_subset hqL))
    obtain ⟨hr, -, -, hkind⟩ := hb.box p hp
    have hqp' : q ∈ closedBall p (2 * r p) :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hqp)
    rcases hkind with ⟨-, hd⟩ | ⟨hm, -⟩ | ⟨-, -, hd, -⟩
    · exact absurd (hT hqT) (disjoint_left.1 hd hqp')
    · have := (hjets p hp q (ball_subset_closedBall hqp)).1 (by omega)
      rwa [hm] at this
    · exact absurd hqT (disjoint_left.1 hd hqp')
  · obtain ⟨Z, -, hZ, hoff⟩ := hc.exists_support_nhds
    have h0 := hoff q fun h ↦ hqL (hZ h).2
    have he := jetAt_add_of_eventuallyEq (f := f) (ω := ω) h0.1 h0.2
    rw [add_zero] at he
    exact (isPositionedAt_congr he).2
      (hold q ((IsSmallChange.mem_criticalOn_iff h0.1).1 hq) hqT)

/-- **The reducible points.** When the critical points to be handled are reducible and the others
in position, small cells in boxes and the steps in them put all in position. -/
theorem exists_change_of_reducible (hC : CellStage (n + 1))
    (hbox : ∀ m, 1 ≤ m → m ≤ n → BoxStage (n + 1) m) (hs : IsSetting f ω U O)
    (hT₁ : IsClosed T₁) (hT₂ : IsClosed T₂) (hT : T₂ ⊆ T₁) (hL₂ : IsCompact L₂) (hL₂O : L₂ ⊆ O)
    (hTL : ∀ q ∈ T₁, q ∈ T₂ ∨ q.2 ∈ L₂)
    (hold : ∀ q ∈ criticalOn f U, q ∈ T₂ → IsPositionedAt f ω (n + 1) q)
    (hred : ∀ q ∈ criticalOn f U, q ∈ T₁ → IsPositionedAt f ω 1 q ∧ IsExcludedAt f q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : Point (n + 1) l → ℝ) (dω : Label (n + 1) l), IsSmallChange U O h dω (ε + ε) ∧
      ∀ q ∈ criticalOn (f + h) U, q ∈ T₁ → IsPositionedAt (f + h) (ω + dω) (n + 1) q := by
  obtain ⟨L₃, hL₃, hL₂L₃, hL₃O⟩ := exists_compact_between hL₂ hs.isOpen_params hL₂O
  choose! m r δ hbx using fun q (hq : q ∈ criticalOn f U ∩ Prod.snd ⁻¹' L₃) ↦
    exists_box hs hT₁ hT₂ hq.1.1 (hold q hq.1) (hred q hq.1)
  obtain ⟨t, htX, hcover⟩ := (hs.proper L₃ hL₃O hL₃).elim_nhds_subcover
    (fun q ↦ ball q (r q)) fun q hq ↦ ball_mem_nhds q (hbx q hq).1
  have hb : IsBoxCover f ω U T₁ T₂ L₃ t m r δ := ⟨fun p hp ↦ hbx p (htX p hp), hcover⟩
  obtain ⟨h₃, hc₃, hjets, hball₃, k, A, B, L, c, hcell, hcover₃⟩ :=
    hb.exists_change hC hs hL₃ hL₃O hL₂ hL₂L₃ hε
  set U₃ := ⋃ p ∈ t, ball p (2 * r p) with hU₃
  have hincell : ∀ i, ∀ q ∈ closure (A i) ×ˢ L i, q ∈ closedBall (c i) (r (c i)) := fun i q hq ↦ by
    obtain ⟨-, hsub, -, -, -, -, hLB, -⟩ := hcell i
    exact ball_subset_closedBall (hsub ⟨hq.1, subset_closure (hLB hq.2)⟩)
  classical
  let P := Finset.univ.filter fun i ↦ m (c i) = n + 1
  let s := Finset.univ.filter fun i ↦ 1 ≤ m (c i) ∧ m (c i) ≤ n ∧ (A i ×ˢ L i).Nonempty
  let T₃ := T₂ ∪ ⋃ i ∈ P, closure (A i) ×ˢ L i
  have hT₃ : IsClosed T₃ := hT₂.union (P.finite_toSet.isClosed_biUnion fun i _ ↦
    isClosed_closure.prod (hcell i).2.2.2.2.2.1.isClosed)
  have hpos₃ : ∀ q ∈ criticalOn (f + h₃) U, q ∈ T₃ → IsPositionedAt (f + h₃) ω (n + 1) q := by
    rintro q hq (hqT | hqP)
    · exact hb.isPositionedAt hT hold hc₃ hjets hq (hball₃ q hq) hqT
    · obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 hqP
      have h := (hjets (c i) (hcell i).1 q (hincell i q hqi)).1
      rw [(Finset.mem_filter.1 hi).2] at h
      exact h (by omega)
  have hsC : IsSetting (f + h₃) ω U₃ (interior L₃) := by
    simpa using (hb.isSetting hs hL₃O).change hc₃
  -- the critical points over the handled parameters stay in the cells
  let N := ⋃ i, A i ×ˢ interior (L i)
  have hN : IsOpen N := isOpen_iUnion fun i ↦ (hcell i).2.2.1.prod isOpen_interior
  have hc₃U : IsSmallChange U O h₃ 0 ε :=
    hc₃.mono (inter_subset_left.trans hb.iUnion_ball_subset) (interior_subset.trans hL₃O) le_rfl
  obtain ⟨η, hη, hfree⟩ := (show IsSetting (f + h₃) ω U O by
      simpa using hs.change hc₃U).exists_disjoint_criticalOn
    (C := ((⋃ q ∈ t, closedBall q (2 * r q)) ∩ Prod.snd ⁻¹' L₂) \ N)
    (((t.isCompact_biUnion fun q _ ↦ isCompact_closedBall q _).inter_right
      (hL₂.isClosed.preimage continuous_snd)).diff hN)
    (sdiff_subset.trans (inter_subset_left.trans hb.iUnion_subset))
    (disjoint_left.2 fun q hq hq' ↦ hq'.2 (hcover₃ ⟨⟨hb.closedBall_subset_ball
      (iUnion₂_mono (fun _ _ ↦ ball_subset_closedBall)
        (hball₃ q hq (interior_subset (hL₂L₃ hq'.1.2)))), hq.2⟩, hq'.1.2⟩))
  obtain ⟨h₄, dω₄, hc₄, hpos₄⟩ := exists_change_cells (fun i ↦ m (c i)) A
    (fun i ↦ ball (c i).1 (r (c i))) B L s
    (fun i hi ↦ hbox _ (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hi).2.2.1) hsC
    (fun i hi ↦ by
      obtain ⟨hct, hsub, hAo, hAc, hBo, hLc, hLB, hBO, hd⟩ := hcell i
      exact hb.isCell hc₃.smooth hct (hjets _ hct) (Finset.mem_filter.1 hi).2.1
        (Finset.mem_filter.1 hi).2.2.1 hsub hAo hAc hBo hLc hLB hBO hd
        (Finset.mem_filter.1 hi).2.2.2)
    hT₃ (fun q hq ↦ hpos₃ q ⟨hb.iUnion_ball_subset hq.1, hq.2⟩) (lt_min hε hη)
  obtain ⟨Z₄, -, hZ₄, hoff₄⟩ := hc₄.exists_support_nhds
  refine ⟨h₃ + h₄, 0 + dω₄, hc₃U.trans (hc₄.mono (inter_subset_left.trans hb.iUnion_ball_subset)
    (interior_subset.trans hL₃O) (min_le_left _ _)), fun q hq hqT ↦ ?_⟩
  rw [← add_assoc] at hq ⊢
  rw [zero_add]
  by_cases hqU₃ : q ∈ U₃
  · refine hpos₄ q ⟨hqU₃, hq.2⟩ ?_
    by_cases hq₂ : q ∈ T₂
    · exact .inl (.inl hq₂)
    have hqL₂ := (hTL q hqT).resolve_left hq₂
    have hqN : q ∈ N := by_contra fun hn ↦ disjoint_left.1 (hfree U₃ _ h₄ dω₄
      (hc₄.mono inter_subset_left subset_rfl (min_le_right _ _))) hq
        ⟨⟨iUnion₂_mono (fun _ _ ↦ ball_subset_closedBall) hqU₃, hqL₂⟩, hn⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hqN
    have hiL : q ∈ A i ×ˢ L i := ⟨hi.1, interior_subset hi.2⟩
    obtain ⟨hr, -, -, hkind⟩ := hb.box (c i) (hcell i).1
    rcases hkind with ⟨-, hd⟩ | ⟨hm, -⟩ | ⟨hm₁, hm₂, -⟩
    · exact absurd hqT (disjoint_left.1 hd (closedBall_subset_closedBall (by linarith)
        (hincell i q ⟨subset_closure hi.1, hiL.2⟩)))
    · exact .inl (.inr (mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩,
        subset_closure hi.1, hiL.2⟩))
    · exact .inr ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm₁, hm₂, ⟨q, hiL⟩⟩, hiL⟩
  · have h0 := hoff₄ q fun h ↦ hqU₃ (hZ₄ h).1
    rw [IsSmallChange.mem_criticalOn_iff h0.1] at hq
    refine (isPositionedAt_congr (jetAt_add_of_eventuallyEq h0.1 h0.2)).2
      (hpos₃ q hq (.inl ((hTL q hqT).resolve_right fun hqL₂ ↦ hqU₃ ?_)))
    exact hb.closedBall_subset_ball (iUnion₂_mono (fun _ _ ↦ ball_subset_closedBall)
      (hball₃ q hq (interior_subset (hL₂L₃ hqL₂))))

/-- **The core in one more variable** follows from the stages and the steps in one cell. -/
theorem core_of_stages (hA : AxisStage n) (hL : LipsStage n) (hC : CellStage (n + 1))
    (hbox : ∀ m, 1 ≤ m → m ≤ n → BoxStage (n + 1) m) : Core (n + 1) := by
  intro l f ω U O hs T hT hpos K hK hKO ε hε
  obtain ⟨L₁, hL₁, hKL₁, hL₁O⟩ := exists_compact_between hK hs.isOpen_params hKO
  obtain ⟨L₂, hL₂, hL₁L₂, hL₂O⟩ := exists_compact_between hL₁ hs.isOpen_params hL₁O
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨h₂, dω₂, hc₂, hred, hold⟩ :=
    exists_change_excluded hA hL hs hT hpos hK hKL₁ hL₁ hL₁L₂ hL₂O hε4
  obtain ⟨h₄, dω₄, hc₄, hpos₄⟩ := exists_change_of_reducible hC hbox (hs.change hc₂)
    (hT.union (hK.isClosed.preimage continuous_snd))
    (hT.inter (isOpen_interior.isClosed_compl.preimage continuous_snd))
    (inter_subset_left.trans subset_union_left) hL₂ hL₂O
    (fun q hq ↦ hq.elim
      (fun h ↦ (em (q.2 ∈ interior L₂)).elim (fun h' ↦ .inr (interior_subset h'))
        fun h' ↦ .inl ⟨h, h'⟩)
      fun h ↦ .inr (interior_subset (hL₁L₂ (interior_subset (hKL₁ h)))))
    hold hred hε4
  refine ⟨h₂ + h₄, dω₂ + dω₄,
    (hc₂.trans hc₄).mono inter_subset_left subset_rfl (by linarith), fun q hq hqT ↦ ?_⟩
  rw [← add_assoc] at hq ⊢
  rw [← add_assoc]
  exact hpos₄ q hq hqT

end CobordismGeneral.FramedFunctions.Euclidean
