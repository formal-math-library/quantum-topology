/-
The last stage of a block, with halved children.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.StoreyEmbedding
import Canon.Lemmas.DiscEmbedding.HandleModel.StagePattern

/-!
# Halving the children of a last stage

Along the positive ray of a framed circle, from the thickness to twice it, the readings make an
annulus of models between a child handle and its half. So stages with thin models have thin models
with halved children, read at twice the thickness, as soon as what stands on either side of their
sockets, near them on the rays, has thin models there: the levels keep the two sides apart.

## Main results

* `DiscEmbedding.IsTube.socketReading_eq`: a reading in any coordinate of the circle.
* `DiscEmbedding.HasStageMaps.hasThinModels_last`: stages are last stages.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open BingWhitehead (StageKind)
open StageEmbedding (stageFibre)
open StageHandle (unitPoint angleOf_unitPoint angleOf_eq_arg angleOf_eq_arg_neg norm_unitPoint
  halfTorus)

theorem eq_of_stageFibre {η ν : ℝ} (hη : η ≠ 0) (hν : |ν| = 1) {b b' : ℂ}
    (hre : η * (stageFibre ν b).re = η * (stageFibre ν b').re)
    (him : η * (stageFibre ν b).im = η * (stageFibre ν b').im) : b = b' := by
  have hν0 : ν ≠ 0 := by
    rintro rfl
    simp at hν
  exact Complex.ext (mul_left_cancel₀ hν0 (mul_left_cancel₀ hη him))
    (mul_left_cancel₀ hη hre)

/-- The model of halved handles. -/
theorem mem_handleModel_half {K : Type*} {F : K → ℂ × ℂ → ℂ × ℂ} (c : K)
    (h : ∀ d, F d = halfHandle) {z : ℂ × ℂ} :
    z ∈ handleModel F ↔ z ∈ closedBall 0 1 ∧ 1 / 2 ≤ ‖z.1‖ := by
  have hn : ∀ u : ℂ × ℂ, ‖(halfHandle u).1‖ = ‖u.1‖ / 2 := fun u => by
    rw [halfHandle, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  refine ⟨fun hz => ⟨hz.1, not_lt.1 fun hlt => hz.2 (mem_iUnion.2
    ⟨c, ((2 : ℝ) • z.1, z.2), ⟨mem_handle ?_ (handle_bound hz.1).2, ?_⟩, ?_⟩)⟩, fun hz =>
      ⟨hz.1, fun hm => ?_⟩⟩
  · rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    linarith
  · show ‖(2 : ℝ) • z.1‖ < 1
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    linarith
  · rw [h]
    exact Prod.ext (by rw [halfHandle, smul_smul]; norm_num) rfl
  · obtain ⟨d, u, ⟨-, hu⟩, he⟩ := mem_iUnion.1 hm
    rw [h] at he
    have h1 : ‖u.1‖ < 1 := hu
    have h2 := hn u
    rw [he] at h2
    linarith [hz.2]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace IsTube

variable {C : ℂ × ℂ → M} (hC : IsTube J circlePeriods C)
include hC

/-- A reading in any coordinate of the turn. -/
theorem socketReading_eq (η σ ν : ℝ) {z : ℂ × ℂ} (hz : z.1 ≠ 0) {t : ℝ}
    (ht : angleOf z.1 = (t : UnitAddCircle)) :
    socketReading C η σ ν z =
      C (⟨t, η * (stageFibre ν z.2).re⟩, ⟨σ, η * (stageFibre ν z.2).im⟩) := by
  rw [angleOf_eq_arg hz, QuotientAddGroup.eq] at ht
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 ht
  refine (hC.eq_iff _ _).2 ⟨rfl, mem_circlePeriods.2 ⟨m, Complex.ext ?_ ?_⟩⟩
  · simp only [zsmul_eq_mul, mul_one] at hm
    simp
    linarith
  · simp

/-- Readings at continuous levels of continuous points off the axis are continuous. -/
theorem continuousOn_socketReading {P : Type*} [TopologicalSpace P] (η ν : ℝ) {σ : P → ℝ}
    (hσ : Continuous σ) {u : P → ℂ × ℂ} (hu : Continuous u) :
    ContinuousOn (fun p => socketReading C η (σ p) ν (u p)) {p | (u p).1 ≠ 0} := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  have hG : Continuous fun q : ℝ × P =>
      C (⟨q.1, η * (stageFibre ν (u q.2).2).re⟩,
        ⟨σ q.2, η * (stageFibre ν (u q.2).2).im⟩) := by
    refine hC.contMDiff.continuous.comp ?_
    have hb : Continuous fun q : ℝ × P => (u q.2).2 := hu.snd.comp continuous_snd
    simp only [stageFibre]
    exact (Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk
      (continuous_const.mul (Complex.continuous_im.comp hb)))).prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp ((hσ.comp continuous_snd).prodMk
        (continuous_const.mul (continuous_const.mul (Complex.continuous_re.comp hb)))))
  rcases em ((u p).1 ∈ slitPlane) with h | h
  · refine hG.continuousAt.comp (f := fun p => ((u p).1.arg / (2 * Real.pi), p)) ?_
    exact ((ContinuousAt.comp (f := fun p => (u p).1) (continuousAt_arg h)
      hu.fst.continuousAt).div_const _).prodMk continuousAt_id
  · have hneg : -(u p).1 ∈ slitPlane := by
      rw [mem_slitPlane_iff] at h ⊢
      push Not at h
      refine Or.inl ?_
      rcases h.1.lt_or_eq with hlt | heq
      · simpa using hlt
      · exact absurd (Complex.ext heq h.2) hp
    refine (hG.continuousAt.comp (f := fun p =>
      (1 / 2 + (-(u p).1).arg / (2 * Real.pi), p)) ?_).congr ?_
    · exact (continuousAt_const.add ((ContinuousAt.comp (f := fun p => -(u p).1)
        (continuousAt_arg hneg) hu.fst.neg.continuousAt).div_const _)).prodMk continuousAt_id
    · filter_upwards [(isOpen_ne.preimage hu.fst).mem_nhds hp] with q hq
      exact (hC.socketReading_eq η (σ q) ν hq (angleOf_eq_arg_neg hq)).symm

/-- Readings are injective. -/
theorem socketReading_inj {η ν σ σ' : ℝ} (hη : η ≠ 0) (hν : |ν| = 1) {z w : ℂ × ℂ}
    (h : socketReading C η σ ν z = socketReading C η σ' ν w) :
    σ = σ' ∧ z.2 = w.2 ∧ z.1.arg = w.1.arg := by
  obtain ⟨h2, hp⟩ := (hC.eq_iff _ _).1 h
  obtain ⟨m, hm⟩ := mem_circlePeriods.1 hp
  have hre := congrArg Complex.re hm
  have him := congrArg Complex.im hm
  simp only [Complex.sub_re, Complex.sub_im, Complex.intCast_re, Complex.intCast_im] at hre him
  refine ⟨(Complex.ext_iff.1 h2).1, eq_of_stageFibre hη hν (by linarith)
    (Complex.ext_iff.1 h2).2, ?_⟩
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [div_sub_div_same, eq_div_iff hπ.ne'] at hre
  have hb1 := Complex.neg_pi_lt_arg w.1
  have hb2 := Complex.arg_le_pi w.1
  have hb3 := Complex.neg_pi_lt_arg z.1
  have hb4 := Complex.arg_le_pi z.1
  have h1 : (m : ℝ) < 1 := by
    by_contra hge
    push Not at hge
    nlinarith
  have h1' : (-1 : ℝ) < m := by
    by_contra hge
    push Not at hge
    nlinarith
  have hm0 : m = 0 := by
    have : m < 1 := by exact_mod_cast h1
    have : -1 < m := by exact_mod_cast h1'
    omega
  rw [hm0, Int.cast_zero, zero_mul] at hre
  linarith

end IsTube

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- **Stages are last stages**: with what stands on each side of the sockets having thin models
there, read at twice the thickness, they have thin models with halved children. -/
theorem HasStageMaps.hasThinModels_last {End : LeafCondition M} (hEnd : IsSigmaClosed End)
    {X : Set M} {ι : Type} [Finite ι] {T : TubedDiscs J M ι} {C : ι → ℂ × ℂ → M}
    (hT : HasStageMaps T C) (hC : ∀ k, IsTube J circlePeriods (C k)) (hX : T.StagesAttachedTo X)
    (hcol : ∀ k, T.HasCollar k (C k))
    (hoff : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X) {Z : Bool → Set M}
    (hZc : ∀ b, IsCompact (Z b)) (hZX : ∀ b, Disjoint (Z b) X)
    (hZT : ∀ b, Z b ∩ (⋃ k, T.stage k) ⊆ ⋃ pq : {pq // pq ∈ T.pairs},
      range fun t : ℝ => T.socket b pq ((t : ℂ), 0))
    (hZZ : Z true ∩ Z false ⊆ (⋃ pq : {pq // pq ∈ T.pairs},
      range fun t : ℝ => T.socket true pq ((t : ℂ), 0)) ∩ ⋃ pq : {pq // pq ∈ T.pairs},
      range fun t : ℝ => T.socket false pq ((t : ℂ), 0))
    (hZcol : ∀ b pq, ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ →
      T.socket b pq (z, w) ∈ Z b → z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re)
    (hZm : ∀ b, ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ W : Set M, IsOpen W → Z b ⊆ W →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioc 0 η₀, ∀ ν : {pq // pq ∈ T.pairs} → ℝ, (∀ k, |ν k| = 1) →
        End _ (fun pq => socketReading (T.socket b pq) η (2 * η) (ν pq))
          (W \ ⋃ pq, lowBox (T.socket b pq) κ (2 * η))
          (Z b \ ⋃ pq, lowBox (T.socket b pq) κ (2 * η))) :
    HasThinModels (HasLastModels End) [] C ((⋃ k, T.stage k) ∪ Z true ∪ Z false) := by
  set sock := fun c : {pq // pq ∈ T.pairs} × Bool => T.socket c.2 c.1
  have hsock : ∀ c, IsTube J circlePeriods (sock c) := fun c => T.isTube_socket _ _
  have hcoreC : ∀ k (t : ℝ), C k ((t : ℂ), 0) ∈ X := fun k t => by
    have := (hcol k).rim_eq.superset ⟨t, rfl⟩
    rw [← T.stage_inter_eq_rim hX hoff k] at this
    exact this.2
  have hsockT : ∀ c (t : ℝ), sock c ((t : ℂ), 0) ∈ T.punctured c.1.1 := fun c t =>
    (T.core_socket_subset c.2 c.1 ⟨t, rfl⟩).1
  obtain ⟨κT, hκT, hmodT⟩ := hT
  choose κZ hκZ hmodZ using hZm
  have hev : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ∈ Ioc 0 κT ∧ (∀ b, κ ∈ Ioc 0 (κZ b)) ∧
      (∀ k b, Disjoint (tubeBox (C k) κ) (Z b)) ∧
      (∀ k c, Disjoint (tubeBox (C k) κ) (tubeBox (sock c) κ)) ∧
      (∀ c d, c.1 ≠ d.1 → Disjoint (tubeBox (sock c) κ) (tubeBox (sock d) κ)) ∧
      ∀ c, ∀ p : ℂ × ℂ, |p.1.im| ≤ κ → ‖p.2‖ ≤ κ → sock c p ∈ Z c.2 →
        p.1.im = 0 ∧ p.2.im = 0 ∧ 0 ≤ p.2.re := by
    refine Filter.Eventually.and (Ioc_mem_nhdsGT hκT) (Filter.Eventually.and
      (Filter.eventually_all.2 fun b => Ioc_mem_nhdsGT (hκZ b))
      (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))))
    · refine Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun b => ?_
      obtain ⟨δ, hδ, hd⟩ := exists_disjoint_tubeBox_of_isClosed (hC k) (hZc b).isClosed
        fun t ht => disjoint_left.1 (hZX b) ht (hcoreC k t)
      filter_upwards [Ioc_mem_nhdsGT hδ] with κ hκ using hd.mono_left (tubeBox_mono _ hκ.2)
    · refine Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun c => ?_
      obtain ⟨δ, hδ, hd⟩ := exists_disjoint_tubeBox (hC k) (hsock c) fun t u he =>
        disjoint_left.1 (hoff _ c.1.2) (Or.inr (hsockT c u)) (he ▸ hcoreC k t)
      filter_upwards [Ioc_mem_nhdsGT hδ] with κ hκ
      exact hd.mono (tubeBox_mono _ hκ.2) (tubeBox_mono _ hκ.2)
    · refine Filter.eventually_all.2 fun c => Filter.eventually_all.2 fun d => ?_
      by_cases he : c.1 = d.1
      · exact .of_forall fun _ hne => (hne he).elim
      obtain ⟨δ, hδ, hd⟩ := exists_disjoint_tubeBox (hsock c) (hsock d) (T.socket_core_ne he)
      filter_upwards [Ioc_mem_nhdsGT hδ] with κ hκ
      exact fun _ => hd.mono (tubeBox_mono _ hκ.2) (tubeBox_mono _ hκ.2)
    · refine Filter.eventually_all.2 fun c => ?_
      obtain ⟨δ, hδ, hd⟩ := hZcol c.2 c.1
      filter_upwards [Ioo_mem_nhdsGT hδ] with κ hκ p h1 h2 hp
      exact hd p.1 p.2 (h1.trans_lt hκ.2) (h2.trans_lt hκ.2) hp
  obtain ⟨κ₀, hκ₀, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  refine ⟨κ₀, hκ₀, fun κ hκ W hW hKW => ?_⟩
  obtain ⟨hκT', hκZ', hCZ, hCsock, hapart, hcollar⟩ := hsmall hκ
  -- the neighbourhoods
  let O : Bool → Set M := fun b =>
    ⋃ pq : {pq // pq ∈ T.pairs}, sock (pq, b) '' {p | |p.1.im| < κ ∧ ‖p.2‖ < κ}
  have hO : ∀ b, IsOpen (O b) := fun b => isOpen_iUnion fun pq => (hsock (pq, b)).isOpen_image
    ((isOpen_lt (Complex.continuous_im.comp continuous_fst).abs continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const))
  have hcoreO : ∀ b, (⋃ pq : {pq // pq ∈ T.pairs}, range fun t : ℝ =>
      T.socket b pq ((t : ℂ), 0)) ⊆ O b := fun b => iUnion_mono fun pq => by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨by simpa using hκ.1, by simpa using hκ.1⟩, rfl⟩
  choose U₁ V₁ hU₁ hV₁ hTU₁ hZV₁ hI₁ using fun b => exists_nhds_inter_subset
    (isCompact_iUnion fun k => T.isCompact_stage k) (hZc b) (hO b)
    fun y hy => hcoreO b (hZT b ⟨hy.2, hy.1⟩)
  obtain ⟨U₃, V₃, hU₃, hV₃, hZU₃, hZV₃, hI₃⟩ := exists_nhds_inter_subset (hZc true) (hZc false)
    ((hO true).inter (hO false)) fun y hy =>
      inter_subset_inter (hcoreO true) (hcoreO false) (hZZ hy)
  set F := ⋃ k, tubeBox (C k) κ
  have hF : IsClosed F :=
    isClosed_iUnion_of_finite fun k => ((hC k).isCompact_image_box κ).isClosed
  let V : Bool → Set M := fun b => W ∩ V₁ b ∩ (bif b then U₃ else V₃) ∩ Fᶜ
  have hV : ∀ b, IsOpen (V b) ∧ Z b ⊆ V b := fun b => by
    refine ⟨((hW.inter (hV₁ b)).inter (by cases b <;> assumption)).inter hF.isOpen_compl,
      fun y hy => ⟨⟨⟨hKW ?_, hZV₁ b hy⟩, ?_⟩, fun h => ?_⟩⟩
    · cases b
      exacts [Or.inr hy, Or.inl (Or.inr hy)]
    · cases b
      exacts [hZV₃ hy, hZU₃ hy]
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hCZ k b) hk hy
  set U : Set M := W ∩ ⋂ b, U₁ b
  have hU : IsOpen U := hW.inter (isOpen_iInter_of_finite hU₁)
  have hTU : (⋃ k, T.stage k) ⊆ U := fun y hy =>
    ⟨hKW (Or.inl (Or.inl hy)), mem_iInter.2 fun b => hTU₁ b hy⟩
  obtain ⟨ηT, hηT, hT'⟩ := hmodT κ hκT' U hU hTU
  choose ηZb hηZb hZ' using fun b => hmodZ b κ (hκZ' b) (V b) (hV b).1 (hV b).2
  obtain ⟨ηZ, hηZ, hηZle⟩ : ∃ η > (0 : ℝ), ∀ b, η ≤ ηZb b :=
    ⟨min (ηZb true) (ηZb false), lt_min (hηZb true) (hηZb false), fun b => by
      cases b
      exacts [min_le_right _ _, min_le_left _ _]⟩
  have hwide : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, ∀ p : ℂ × ℂ, |p.1.im| ≤ 3 * η → ‖p.2‖ ≤ 3 * η →
      sock c p ∈ U := by
    refine Filter.eventually_all.2 fun c => ?_
    obtain ⟨δ, hδ, hin⟩ := (hsock c).exists_circle_mem hU fun t => hTU
      (T.mem_iUnion_stage_iff.2 (Or.inr ⟨c.1.1, c.1.2, Or.inr (hsockT c t)⟩))
    filter_upwards [Ioo_mem_nhdsGT (div_pos hδ three_pos)] with η hη p h1 h2
    exact hin p.1 p.2 (by linarith [hη.2]) (by linarith [hη.2])
  obtain ⟨ηW, hηW, hwide'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hwide
  refine ⟨min (min ηT ηZ) (min ηW (κ / 3)),
    lt_min (lt_min hηT hηZ) (lt_min hηW (by linarith [hκ.1])), fun η hη σ hσ ν hν => ?_⟩
  simp only [mem_Ioc, le_min_iff] at hη
  obtain ⟨hη0, ⟨hηT', hηZ'⟩, hηW', hηκ⟩ := hη
  obtain ⟨S, ν', hν', ⟨m, f, hf⟩, -, hatt, hlow, hcover, hray⟩ := hT' η ⟨hη0, hηT'⟩ σ hσ ν hν
  set S' := S.widen (U' := W \ ⋃ k, lowBox (C k) κ σ)
    (sdiff_subset_sdiff inter_subset_left subset_rfl)
  -- the room of a side misses the rays up to twice the thickness, and the other room
  let R : Bool → Set M := fun b =>
    V b \ ⋃ pq : {pq // pq ∈ T.pairs}, lowBox (sock (pq, b)) κ (2 * η)
  have hoffR : ∀ b c (p : ℂ × ℂ), |p.1.im| ≤ 3 * η → ‖p.2‖ ≤ 3 * η → 0 ≤ p.2.re →
      p.2.re ≤ 2 * η → sock c p ∉ R b := by
    rintro b ⟨pq, b'⟩ p h1 h2 h3 h4 ⟨hyV, hylow⟩
    rcases eq_or_ne b' b with rfl | hb
    · exact hylow (mem_iUnion.2 ⟨pq, p, ⟨by linarith, by linarith, h4⟩, rfl⟩)
    obtain ⟨pq', q, hq, hqe⟩ := mem_iUnion.1 (hI₁ b
      ⟨mem_iInter.1 (hwide' ⟨hη0, hηW'⟩ (pq, b') p h1 h2).2 b, hyV.1.1.2⟩)
    obtain rfl : pq = pq' := by_contra fun hne => disjoint_left.1 (hapart (pq, b') (pq', b) hne)
      ⟨p, ⟨by linarith, by linarith⟩, rfl⟩ ⟨q, ⟨hq.1.le, hq.2.le⟩, hqe⟩
    refine hylow (mem_iUnion.2 ⟨pq, q, ⟨hq.1.le, hq.2.le, ?_⟩, hqe⟩)
    have hneg : p.2 = -q.2 := by
      cases b <;> cases b'
      · exact absurd rfl hb
      · exact T.socket_fibre_eq pq hqe.symm
      · simp [T.socket_fibre_eq pq hqe]
      · exact absurd rfl hb
    rw [hneg, Complex.neg_re] at h3
    linarith
  have hRd : Disjoint (R true) (R false) := by
    refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨hyt, hyf⟩ : y ∈ O true ∧ y ∈ O false := hI₃ ⟨hy.1.1.2, hy'.1.1.2⟩
    obtain ⟨pq, p, hp, hpy⟩ := mem_iUnion.1 hyt
    obtain ⟨pq', q, hq, hqy⟩ := mem_iUnion.1 hyf
    obtain rfl : pq = pq' := by_contra fun hne => disjoint_left.1
      (hapart (pq, true) (pq', false) hne) ⟨p, ⟨hp.1.le, hp.2.le⟩, hpy⟩
        ⟨q, ⟨hq.1.le, hq.2.le⟩, hqy⟩
    have hpq := congrArg Complex.re (T.socket_fibre_eq pq (hpy.trans hqy.symm))
    simp only [Complex.neg_re] at hpq
    have hp' : 2 * η < p.2.re := not_le.1 fun h =>
      hy.2 (mem_iUnion.2 ⟨pq, p, ⟨hp.1.le, hp.2.le, h⟩, hpy⟩)
    have hq' : 2 * η < q.2.re := not_le.1 fun h =>
      hy'.2 (mem_iUnion.2 ⟨pq, q, ⟨hq.1.le, hq.2.le, h⟩, hqy⟩)
    linarith
  -- the annuli along the rays
  let lev : ℂ × ℂ → ℝ := fun z => η * (3 - 2 * ‖z.1‖)
  let ann : ({pq // pq ∈ T.pairs} × Bool) → ℂ × ℂ → M := fun c z =>
    socketReading (sock c) η (lev z) (ν' c) z
  have hann_box : ∀ c z, z ∈ closedBall (0 : ℂ × ℂ) 1 → 1 / 2 ≤ ‖z.1‖ →
      ∃ p : ℂ × ℂ, ann c z = sock c p ∧ |p.1.im| ≤ 3 * η ∧ ‖p.2‖ ≤ 3 * η ∧ p.2.re = lev z := by
    intro c z hz hz'
    obtain ⟨h1, h2⟩ := handle_bound hz
    refine ⟨_, rfl, ?_, ?_, rfl⟩
    · show |η * z.2.im| ≤ 3 * η
      rw [abs_mul, abs_of_pos hη0]
      nlinarith [(Complex.abs_im_le_norm z.2).trans h2]
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      show |lev z| + |η * (ν' c * z.2.re)| ≤ 3 * η
      have h3 : |ν' c * z.2.re| ≤ 1 := by
        rw [abs_mul, hν', one_mul]
        exact (Complex.abs_re_le_norm z.2).trans h2
      rw [abs_of_nonneg (mul_nonneg hη0.le (by linarith)), abs_mul, abs_of_pos hη0]
      show η * (3 - 2 * ‖z.1‖) + _ ≤ _
      nlinarith
  have hfam : ∀ (c : {pq // pq ∈ T.pairs} × Bool) (z : ℂ × ℂ),
      z ∈ handleModel (fun _ : {x // f x = c} => halfHandle) ↔
        z ∈ closedBall 0 1 ∧ 1 / 2 ≤ ‖z.1‖ :=
    fun c z => mem_handleModel_half ⟨f.symm c, f.apply_symm_apply c⟩ fun _ => rfl
  have hedge : ∀ c, EqOn (S'.attach c) (socketReading (sock c) η η (ν' c)) handleEdge := hatt
  -- where the annuli run
  have hnew : ∀ c z, z ∈ closedBall (0 : ℂ × ℂ) 1 → 1 / 2 ≤ ‖z.1‖ → ‖z.1‖ < 1 →
      ann c z ∈ S'.rest := by
    intro c z hz hz' hz1
    obtain ⟨p, hp, h1, h2, h3⟩ := hann_box c z hz hz'
    have hbox : ann c z ∈ tubeBox (sock c) κ :=
      hp ▸ ⟨p, ⟨by linarith, by linarith⟩, rfl⟩
    refine ⟨⟨hp ▸ (hwide' ⟨hη0, hηW'⟩ c p h1 h2).1, fun h => ?_⟩, fun h => ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hCsock k c) (lowBox_subset_tubeBox _ _ _ hk) hbox
    · obtain ⟨k, u, hu, hue⟩ := mem_iUnion.1 h
      rcases handleModel_cases hu with hue' | hun
      · refine disjoint_left.1 (hCsock k c) (lowBox_subset_tubeBox (C k) κ σ ?_) hbox
        rw [← hue, S'.eqOn_edge k hue']
        exact socketReading_mem_lowBox _ hσ (by linarith) (hν k) hue'
      · obtain ⟨q, ⟨-, -, hq⟩, hqe⟩ := hlow k c ⟨⟨u, hun, hue⟩, hbox⟩
        have hpq := ((hsock c).eq_iff _ _).1 (hqe.trans hp)
        rw [hpq.1, h3] at hq
        have : lev z ≤ η := hq
        simp only [lev] at this
        nlinarith
  let E : StageModels (Σ i, Fin (m i) × Bool) S'.attach S'.rest :=
    { parent := f
      child := fun _ => halfHandle
      back := fun _ => halfTorus
      map := ann
      isLevelled := fun _ => isLevelled_halfHandle
      disjoint := fun _ _ h hne => (hne (f.injective h)).elim
      continuousOn := fun c => ((hsock c).continuousOn_socketReading η (ν' c)
        ((continuous_const.mul (continuous_const.sub
          (continuous_const.mul continuous_fst.norm)))) continuous_id).mono fun z hz =>
            norm_pos_iff.1 (show (0 : ℝ) < ‖z.1‖ by linarith [((hfam c z).1 hz).2])
      injOn := fun c z hz w hw he => by
        obtain ⟨hl, h2, harg⟩ := (hsock c).socketReading_inj hη0.ne' (hν' c) he
        have hn : ‖z.1‖ = ‖w.1‖ := by
          simp only [lev] at hl
          have := mul_left_cancel₀ hη0.ne' hl
          linarith
        exact Prod.ext (Complex.ext_norm_arg hn harg) h2
      eqOn_edge := fun c z hz => by
        rw [hedge c hz]
        show socketReading _ η (η * (3 - 2 * ‖z.1‖)) _ z = _
        rw [show ‖z.1‖ = 1 from hz.2]
        norm_num
      mapsTo := fun c z hz => hnew c z ((hfam c z).1 hz.1).1 ((hfam c z).1 hz.1).2 hz.2
      disjoint_map := fun c d hcd => disjoint_left.2 fun y hy hy' => by
        obtain ⟨z, hz, rfl⟩ := hy
        obtain ⟨w, hw, hwe⟩ := hy'
        obtain ⟨hz0, hz'⟩ := (hfam c z).1 hz.1
        obtain ⟨hw0, hw'⟩ := (hfam d w).1 hw.1
        obtain ⟨p, hp, hp1, hp2, hp3⟩ := hann_box c z hz0 hz'
        obtain ⟨q, hq, hq1, hq2, hq3⟩ := hann_box d w hw0 hw'
        have he : sock c p = sock d q := hp.symm.trans (hwe.symm.trans hq)
        have h1 : c.1 = d.1 := by_contra fun hne => disjoint_left.1 (hapart c d hne)
          ⟨p, ⟨by linarith, by linarith⟩, rfl⟩ ⟨q, ⟨by linarith, by linarith⟩, he.symm⟩
        have hpos : 0 < lev z ∧ 0 < lev w := by
          constructor <;> refine mul_pos hη0 ?_
          · linarith [show ‖z.1‖ < 1 from hz.2]
          · linarith [show ‖w.1‖ < 1 from hw.2]
        obtain ⟨pq, b⟩ := c
        obtain ⟨pq', b'⟩ := d
        obtain rfl : pq = pq' := h1
        have hneg : p.2.re = -q.2.re := by
          cases b <;> cases b'
          · exact absurd rfl hcd
          · have := congrArg Complex.re (T.socket_fibre_eq pq he.symm)
            simp only [Complex.neg_re] at this
            linarith
          · simpa using congrArg Complex.re (T.socket_fibre_eq pq he)
          · exact absurd rfl hcd
        rw [hp3, hq3] at hneg
        linarith }
  show HasLastModels End ι _ _ _
  refine ⟨m, StageModels.comp E, fun x => (hf x).1,
    fun x => congrArg (· ∘ halfHandle) (hf x).2, ?_⟩
  -- the leaves
  have hhalf : ∀ x, EqOn (E.attach x) (socketReading (sock (f x)) η (2 * η) (ν' (f x)))
      handleEdge := fun x z hz => by
    show ann (f x) (halfHandle z) = _
    simp only [ann, lev, halfHandle]
    rw [norm_smul, show ‖z.1‖ = 1 from hz.2, Real.norm_of_nonneg (by norm_num),
      show η * (3 - 2 * ((1 : ℝ) / 2 * 1)) = 2 * η by ring]
    unfold socketReading
    rw [Complex.real_smul, Complex.arg_real_mul _ (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [StageModels.comp_rest]
  refine hEnd Bool (fun _ => {pq // pq ∈ T.pairs}) _
    (((Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)).trans f.symm)
    (fun b pq => socketReading (sock (pq, b)) η (2 * η) (ν' (pq, b))) _ _ _ R
    (fun b => Z b \ ⋃ pq : {pq // pq ∈ T.pairs}, lowBox (sock (pq, b)) κ (2 * η)) inferInstance
    (fun _ => inferInstance) (fun b pq z hz => ?_) ?_ (fun b => ?_) (fun b b' pq => ?_) ?_
    fun b => hZ' b η ⟨hη0, hηZ'.trans (hηZle b)⟩ _ fun pq => hν' _
  · show _ = (StageModels.comp E).attach (f.symm (pq, b)) z
    rw [StageModels.comp_attach E _ hz, hhalf _ hz, f.apply_symm_apply]
  · rintro (_ | _) (_ | _) hne
    exacts [absurd rfl hne, hRd.symm, hRd, absurd rfl hne]
  · rintro y hyR
    obtain ⟨⟨⟨⟨hyW, hyV⟩, -⟩, hyF⟩, hylow⟩ := id hyR
    refine ⟨⟨⟨hyW, fun h => ?_⟩, fun h => ?_⟩, fun h => ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact hyF (mem_iUnion.2 ⟨k, lowBox_subset_tubeBox _ _ _ hk⟩)
    · obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 h
      rcases handleModel_cases hu with hue | hun
      · exact hyF (mem_iUnion.2 ⟨k, lowBox_subset_tubeBox _ _ _
          (S'.eqOn_edge k hue ▸ socketReading_mem_lowBox _ hσ (by linarith) (hν k) hue)⟩)
      · obtain ⟨pq, p, hp, hpe⟩ :=
          mem_iUnion.1 (hI₁ b ⟨mem_iInter.1 (S.mapsTo k hun).1.2 b, hyV⟩)
        obtain ⟨q, hq, hqe⟩ := hlow k (pq, b) ⟨⟨u, hun, rfl⟩, p, ⟨hp.1.le, hp.2.le⟩, hpe⟩
        exact hylow (mem_iUnion.2 ⟨pq, q, ⟨hq.1, hq.2.1, by linarith [hq.2.2]⟩, hqe⟩)
    · obtain ⟨c, z, hz, rfl⟩ := mem_iUnion.1 h
      obtain ⟨hz0, hz'⟩ := (hfam c z).1 hz
      obtain ⟨p, hp, hp1, hp2, hp3⟩ := hann_box c z hz0 hz'
      have hb := (handle_bound hz0).1
      refine hoffR b c p hp1 hp2 ?_ ?_ (show sock c p ∈ R b from hp ▸ hyR) <;>
        rw [hp3]
      · exact mul_nonneg hη0.le (by linarith)
      · show η * (3 - 2 * ‖z.1‖) ≤ 2 * η
        nlinarith
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hy
    obtain ⟨h1, h2, hre⟩ : |η * z.2.im| ≤ 3 * η ∧
        ‖(⟨2 * η, η * (ν' (pq, b) * z.2.re)⟩ : ℂ)‖ ≤ 3 * η ∧ (0 : ℝ) ≤ 2 * η := by
      obtain ⟨-, h2⟩ := handle_bound hz.1
      refine ⟨?_, (Complex.norm_le_abs_re_add_abs_im _).trans ?_, by linarith⟩
      · rw [abs_mul, abs_of_pos hη0]
        nlinarith [(Complex.abs_im_le_norm z.2).trans h2]
      · show |2 * η| + |η * (ν' (pq, b) * z.2.re)| ≤ 3 * η
        rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * η), abs_mul, abs_of_pos hη0, abs_mul, hν',
          one_mul]
        nlinarith [(Complex.abs_re_le_norm z.2).trans h2]
    exact hoffR b' (pq, b) _ h1 h2 hre le_rfl hy
  · rintro y ⟨⟨hy, hyr⟩, hyl⟩
    have hl := fun h => hyl (StageModels.lowImage_subset_comp E h)
    obtain ⟨b, hy⟩ : ∃ b, y ∈ Z b := by
      rcases hy with (hy | hy) | hy
      exacts [absurd (Or.inl (hcover ⟨hy, hyr⟩)) hl, ⟨true, hy⟩, ⟨false, hy⟩]
    refine mem_iUnion.2 ⟨b, hy, fun h => ?_⟩
    obtain ⟨pq, ⟨z, w⟩, ⟨h1, h2, h3⟩, rfl⟩ := mem_iUnion.1 h
    obtain ⟨hz0, hw0, hwre⟩ := hcollar (pq, b) (z, w) h1 h2 hy
    set c : {pq // pq ∈ T.pairs} × Bool := (pq, b)
    have hz : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl hz0.symm
    have hw : ((w.re : ℝ) : ℂ) = w := Complex.ext rfl hw0.symm
    rcases le_or_gt w.re η with hle | hgt
    · refine hl (Or.inl ?_)
      have := hray c z.re w.re ⟨hwre, hle⟩
      rwa [hz, hw] at this
    · -- the ray beyond the thickness is the middle of an annulus
      set r := (3 - w.re / η) / 2 with hr
      have hr1 : r < 1 := by
        have : 1 < w.re / η := (one_lt_div hη0).2 hgt
        rw [hr]; linarith
      have hr2 : 1 / 2 ≤ r := by
        have : w.re / η ≤ 2 := (div_le_iff₀ hη0).2 h3
        rw [hr]; linarith
      set u : ℂ × ℂ := (r • unitPoint z.re, 0) with hu
      have hn : ‖u.1‖ = r := by
        rw [hu, norm_smul, norm_unitPoint, mul_one, Real.norm_of_nonneg (by linarith)]
      refine hl (Or.inr (mem_iUnion.2 ⟨c, u, ⟨?_, ?_, ?_⟩, ?_⟩))
      · exact (hfam c u).2 ⟨mem_handle (by linarith) (by simp [hu]), by linarith⟩
      · show ‖u.1‖ < 1
        linarith
      · simp [hu]
      · show socketReading (sock c) η (η * (3 - 2 * ‖u.1‖)) (ν' c) u = sock c (z, w)
        have hne : u.1 ≠ 0 := norm_pos_iff.1 (by linarith)
        have hang : angleOf u.1 = (z.re : UnitAddCircle) := by
          rw [← angleOf_unitPoint]
          refine AddCircle.injective_toCircle one_ne_zero (Subtype.ext ?_)
          rw [toCircle_angleOf hne, toCircle_angleOf
            (norm_ne_zero_iff.1 (by rw [norm_unitPoint]; norm_num)), hn, norm_unitPoint, inv_one,
            one_smul, hu, inv_smul_smul₀ (by linarith : r ≠ 0)]
        rw [(hsock c).socketReading_eq η _ (ν' c) hne hang, hn]
        have hlevel : η * (3 - 2 * r) = w.re := by
          rw [hr]; field_simp; ring
        rw [hlevel]
        refine congrArg (sock c) (Prod.ext (Complex.ext rfl ?_) (Complex.ext rfl ?_)) <;>
          simp [hu, stageFibre, show z.im = 0 from hz0, show w.im = 0 from hw0]

end DiscEmbedding
