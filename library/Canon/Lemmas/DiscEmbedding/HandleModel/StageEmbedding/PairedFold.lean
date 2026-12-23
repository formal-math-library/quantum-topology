import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.PairedPieces

/-!
# The picture of a stage of paired discs

Cut at their middles the tubes of a stage of paired discs are annuli about the ends of their
segments, in the disc with the holes: so the disc less round discs of radius `ε` folds onto the
stage.  It is one to one off the circles of radius `ε`, and the two sockets of a couple are
circles and the band of the way back in it.

## Main results

* `DiscEmbedding.PairedDiscs.exists_stageFold`: the folding map.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding.PairedDiscs

open StageEmbedding PairTube

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {P : PairedDiscs J M ι} {ε δ : ℝ} {i : ι} {n : ℕ} {q : Fin n → {k // k ∈ P.couples}}

/-- A point is within half a radius of one end only. -/
theorem eq_of_near_end {k k' : (ι × ℂ) × (ι × ℂ)} (h : k ∈ P.couples) (h' : k' ∈ P.couples)
    (hi : k.1.1 = k'.1.1) {b b' : Bool} {x : ℂ}
    (hx : ‖x - (k.1.2 + endShift P.halfLength b)‖ ≤ P.radius / 2)
    (hx' : ‖x - (k'.1.2 + endShift P.halfLength b')‖ ≤ P.radius / 2) : k = k' ∧ b = b' := by
  have hd := norm_sub_le_norm_sub_add_norm_sub (k.1.2 + endShift P.halfLength b) x
    (k'.1.2 + endShift P.halfLength b')
  rw [norm_sub_rev _ x] at hd
  have hk : k = k' := by
    by_contra hne
    have h1 := (P.rows k h k' h').1 hi hne
    have h2 := abs_im_le_norm
      (k.1.2 + endShift P.halfLength b - (k'.1.2 + endShift P.halfLength b'))
    simp only [sub_im, add_im, im_endShift, add_zero] at h1 h2
    linarith [P.radius_pos]
  subst hk
  refine ⟨rfl, ?_⟩
  by_contra hne
  have hl := P.radius_lt_halfLength h
  have h2 : 2 * P.halfLength ≤
      ‖k.1.2 + endShift P.halfLength b - (k.1.2 + endShift P.halfLength b')‖ := by
    refine le_trans ?_ (abs_re_le_norm _)
    cases b <;> cases b' <;> simp [endShift, le_abs] at hne ⊢
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  linarith [P.radius_pos]

/-- The places of the halves of the tubes, in the picture. -/
theorem footPlace_mem_picture (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) {k : (ι × ℂ) × (ι × ℂ)}
    (h : k ∈ P.couples) (b : Bool) {z : ℂ} (hz : |z.im| ≤ 1) :
    P.footPlace ε k b z ∈ P.kept (ε / 2) k.1.1 := by
  have hn := P.norm_footPlace_sub hε k b z
  have hsq : z.im ^ 2 ≤ 1 := by nlinarith [abs_nonneg z.im, sq_abs z.im]
  rw [show P.footPlace ε k b z = k.1.2 + endShift P.halfLength b +
    (P.footPlace ε k b z - (k.1.2 + endShift P.halfLength b)) by ring]
  refine P.add_endShift_mem_kept (by linarith [P.radius_pos]) h b ?_ (by rw [hn]; nlinarith)
  rw [hn]
  nlinarith [sq_nonneg z.im]

theorem footPlace_add_int (k : (ι × ℂ) × (ι × ℂ)) (b : Bool) (z : ℂ) (m : ℤ) :
    P.footPlace ε k b (z + m) = P.footPlace ε k b z := by
  simp only [footPlace, add_im, intCast_im, add_zero, add_re, intCast_re, polarPoint]
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    refine congrArg (fun c => k.1.2 + (_ + _ * c)) (circlePoint_eq_circlePoint_iff.2 ?_)
  · exact ⟨m, by ring⟩
  · exact ⟨-m, by push_cast; ring⟩

/-- **The folding map.** -/
theorem exists_stageFold [T2Space M] (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ)
    (hδr : δ ≤ P.radius) (hq : ∀ a, (q a).1.1.1 = i) (hqi : Injective q)
    (hall : ∀ k ∈ P.couples, k.1.1 = i → ∃ a, (q a).1 = k) (j : Fin n → Bool → ℤ) :
    ∃ F : ℂ → M, ContinuousOn F (P.kept (ε / 2) i) ∧ MapsTo F (P.kept (ε / 2) i) (P.stage ε i) ∧
      (∀ x ∈ P.kept ε i, x ∈ P.kept (ε / 2) i ∧ F x = P.toFun i (x, 0)) ∧
      (∀ a b (z : ℂ), |z.im| ≤ 1 → 0 ≤ (if b then z.im else -z.im) →
        F (P.footPlace ε (q a).1 b z) = P.tubeMap ε (q a).1 (z, 0)) ∧
      (∀ x ∈ P.kept (ε / 2) i, ∀ y ∈ P.kept (ε / 2) i,
        (∀ a b, ε < ‖x - ((q a).1.1.2 + endShift P.halfLength b)‖) → F x = F y → x = y) ∧
      (∀ a (z : ℂ), |z.im| ≤ 1 → ∀ b, 0 ≤ (if b then z.im else -z.im) →
        P.turnedSocket ε δ (j a false) true (q a) (z, 0) = F (P.footPlace ε (q a).1 b
          ((z.re : ℂ) + (OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im : ℝ) * I))) ∧
      ∀ a (z : ℂ), |z.im| ≤ 1 / 64 →
        (Int.fract z.re, -OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im) ∈ bandBox ∧
        P.turnedSocket ε δ (j a true) false (q a) (z, 0) = F ((q a).1.1.2 +
          sheetBand ε P.halfLength
            (Int.fract z.re, -OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im)) := by
  have h16 : 16 * ε ≤ P.radius := by linarith
  have : Nonempty M := ⟨P.toFun i 0⟩
  -- a kept point is on a half tube only at its foot
  have hside : ∀ (b : Bool) (z : ℂ), |z.im| = 1 → 0 ≤ (if b then z.im else -z.im) →
      3 / 4 < if b then z.im else -z.im := fun b z h1 h2 => by
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at h2 ⊢ <;>
      rcases (abs_eq zero_le_one).1 h1 with h | h <;> linarith
  have hkt : ∀ a b (z : ℂ), |z.im| ≤ 1 → 0 ≤ (if b then z.im else -z.im) →
      P.footPlace ε (q a).1 b z ∈ P.kept ε i →
      P.tubeMap ε (q a).1 (z, 0) = P.toFun i (P.footPlace ε (q a).1 b z, 0) :=
    fun a b z hz hb hk => by
    have h5 := hk.2 _ (q a).2 (hq a) b
    rw [P.norm_footPlace_sub hε] at h5
    have h1 : |z.im| = 1 := le_antisymm hz (by
      have h6 : 2 ≤ 1 + z.im ^ 2 := le_of_mul_le_mul_left (by linarith) hε
      nlinarith [abs_nonneg z.im, sq_abs z.im])
    rw [P.tubeMap_foot hε h16 (q a).2 b (hside b z h1 hb) hz (by simpa using P.radius_pos),
      mul_zero, hq a]
  -- the graph
  set half : Bool → Set ℂ := fun b => Icc 0 1 ×ℂ (if b then Icc 0 1 else Icc (-1) 0)
  set T : Set (ℂ × M) := (fun x => (x, P.toFun i (x, 0))) '' P.kept ε i ∪
    ⋃ a, ⋃ b, (fun z => (P.footPlace ε (q a).1 b z, P.tubeMap ε (q a).1 (z, 0))) '' half b
  have hhalf : ∀ b, ∀ z ∈ half b, |z.im| ≤ 1 ∧ 0 ≤ if b then z.im else -z.im := by
    intro b z hz
    cases b <;> simp only [half, Bool.false_eq_true, if_false, if_true, mem_reProdIm, mem_Icc]
      at hz ⊢ <;> exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  have hT : IsCompact T := by
    refine (((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (P.isClosed_kept i)
      fun x hx => mem_closedBall_zero_iff.2 hx.1).image_of_continuousOn ?_).union
      (isCompact_iUnion fun a => isCompact_iUnion fun b => ?_)
    · exact continuousOn_id.prodMk ((P.contMDiffOn i).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun x hx => P.mk_zero_mem_domain hx.1)
    · refine (isCompact_Icc.reProdIm (by cases b <;> exact isCompact_Icc)).image_of_continuousOn ?_
      exact (P.continuous_footPlace ε (q a).1 b).continuousOn.prodMk
        (P.contMDiffOn_tubeMap.continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn fun z hz =>
            P.mk_zero_mem_tubeDomain hε h16 (q a).2 ((hhalf b z hz).1.trans one_le_two))
  have hone : ∀ v ∈ T, ∀ w ∈ T, v.1 = w.1 → v.2 = w.2 := by
    rintro v (⟨x, hx, rfl⟩ | hv) w (⟨y, hy, rfl⟩ | hw) he
    · obtain rfl : x = y := he
      rfl
    · simp only [mem_iUnion] at hw
      obtain ⟨a, b, z, hz, rfl⟩ := hw
      obtain rfl : x = _ := he
      exact (hkt a b z (hhalf b z hz).1 (hhalf b z hz).2 hx).symm
    · simp only [mem_iUnion] at hv
      obtain ⟨a, b, z, hz, rfl⟩ := hv
      obtain rfl : _ = y := he
      exact hkt a b z (hhalf b z hz).1 (hhalf b z hz).2 hy
    · simp only [mem_iUnion] at hv hw
      obtain ⟨a, b, z, hz, rfl⟩ := hv
      obtain ⟨a', b', z', hz', rfl⟩ := hw
      dsimp only at he ⊢
      have hr : ∀ a (b : Bool) (z : ℂ), |z.im| ≤ 1 →
          ‖P.footPlace ε (q a).1 b z - ((q a).1.1.2 + endShift P.halfLength b)‖ ≤ P.radius / 2 :=
        fun a b z hz => by
        rw [P.norm_footPlace_sub hε]
        nlinarith [mul_le_mul_of_nonneg_left ((sq_le_one_iff_abs_le_one _).2 hz) hε.le]
      obtain ⟨hk, rfl⟩ := eq_of_near_end (q a).2 (q a').2 ((hq a).trans (hq a').symm)
        (hr a b z (hhalf b z hz).1) (he ▸ hr a' b' z' (hhalf b' z' hz').1)
      obtain rfl := hqi (Subtype.ext hk)
      simp only [footPlace, add_right_inj] at he
      obtain ⟨h1, m, hm⟩ := (polarPoint_eq_polarPoint_iff (q := (_, _)) (q' := (_, _))
        (by positivity) (by positivity)).1 he
      dsimp only at h1 hm
      have him : z.im = z'.im := by
        have h2 : z.im ^ 2 = z'.im ^ 2 := add_left_cancel (mul_left_cancel₀ hε.ne' h1)
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
        · exact h
        · have e1 := (hhalf b z hz).2
          have e2 := (hhalf b z' hz').2
          cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at e1 e2 <;> linarith
      obtain ⟨c, hc⟩ : ∃ c : ℤ, z'.re = z.re + c := by
        cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hm
        · exact ⟨-m, by push_cast; linarith⟩
        · exact ⟨m, by linarith⟩
      rw [show z' = z + c from Complex.ext (by simp [hc]) (by simp [him])]
      exact (P.tubeMap_add (z, 0) (mem_circlePeriods.2 ⟨c, rfl⟩)).symm
  obtain ⟨f, hfc, -, hfv⟩ := exists_bijOn_of_graph (hT.image (f := fun w => (w.1, w)) (by fun_prop))
    (by rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ he
        exact Prod.ext he (Prod.ext he (hone v hv w hw he)))
    (by rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ (he : v = w); rw [he])
  rw [image_image] at hfc
  set F : ℂ → M := fun x => (f x).2
  have hFT : ∀ w ∈ T, F w.1 = w.2 := fun w hw => by
    simp only [F, hfv (w.1, w) ⟨w, hw, rfl⟩]
  have hFk : ∀ x ∈ P.kept ε i, F x = P.toFun i (x, 0) := fun x hx =>
    hFT (x, _) (Or.inl ⟨x, hx, rfl⟩)
  have hFh : ∀ a b (z : ℂ), |z.im| ≤ 1 → 0 ≤ (if b then z.im else -z.im) →
      F (P.footPlace ε (q a).1 b z) = P.tubeMap ε (q a).1 (z, 0) := fun a b z hz hb => by
    set z₀ : ℂ := ⟨Int.fract z.re, z.im⟩
    have e : z = z₀ + (⌊z.re⌋ : ℂ) := Complex.ext (by simp [z₀]) (by simp [z₀])
    rw [e, footPlace_add_int]
    refine (hFT (_, _) (Or.inr (mem_iUnion₂.2 ⟨a, b, z₀, ⟨⟨Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩, ?_⟩, rfl⟩))).trans
        (P.tubeMap_add (z₀, 0) (mem_circlePeriods.2 ⟨_, rfl⟩)).symm
    obtain ⟨h1, h2⟩ := abs_le.1 hz
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hb ⊢ <;>
      constructor <;> simp [z₀] <;> linarith
  -- the picture is covered
  have hcover : ∀ x ∈ P.kept (ε / 2) i, x ∈ P.kept ε i ∨ ∃ a b, ∃ z : ℂ, |z.im| ≤ 1 ∧
      0 ≤ (if b then z.im else -z.im) ∧ x = P.footPlace ε (q a).1 b z := fun x hx => by
    by_cases hk : x ∈ P.kept ε i
    · exact Or.inl hk
    simp only [kept, mem_ofPred_eq, hx.1, true_and, not_forall, not_le] at hk
    obtain ⟨k, h, hi, b, hb⟩ := hk
    obtain ⟨a, rfl⟩ := hall k h hi
    set u := x - ((q a).1.1.2 + endShift P.halfLength b) with hu
    have hlow := hx.2 _ h hi b
    rw [← hu] at hlow
    obtain ⟨θ, hθ⟩ := exists_polarPoint_eq u
    set η := √(‖u‖ / ε - 1) with hη
    have hη0 : 0 ≤ ‖u‖ / ε - 1 := by rw [sub_nonneg, one_le_div hε]; linarith
    have hη1 : η ≤ 1 := Real.sqrt_le_one.2 (by
      rw [sub_le_iff_le_add, div_le_iff₀ hε]; linarith)
    refine Or.inr ⟨a, b, if b then (θ : ℂ) + η * I else ((-θ - 1 / 2 : ℝ) : ℂ) - η * I, ?_, ?_, ?_⟩
    · cases b <;> simp [abs_of_nonneg (show 0 ≤ η from Real.sqrt_nonneg _), hη1]
    · cases b <;> simp [η]
    · have e : ε * (1 + η ^ 2) = ‖u‖ := by
        rw [hη, Real.sq_sqrt hη0]; field_simp; ring
      rw [footPlace]
      cases b <;> simp [e] <;> rw [← add_assoc, hθ, hu] <;> simp
  refine ⟨F, ?_, fun x hx => ?_, fun x hx => ⟨⟨hx.1, fun k h hi b => by linarith [hx.2 k h hi b]⟩,
    hFk x hx⟩, hFh, fun x hx y hy hxo he => ?_, fun a z hz b hb => ?_, fun a z hz => ?_⟩
  · refine (continuous_snd.comp_continuousOn hfc).mono fun x hx => ?_
    rcases hcover x hx with h | ⟨a, b, z, hz, hb, rfl⟩
    · exact ⟨(x, _), Or.inl ⟨x, h, rfl⟩, rfl⟩
    · set z₀ : ℂ := ⟨Int.fract z.re, z.im⟩
      have e : z = z₀ + (⌊z.re⌋ : ℂ) := Complex.ext (by simp [z₀]) (by simp [z₀])
      obtain ⟨h1, h2⟩ := abs_le.1 hz
      refine ⟨(_, _), Or.inr (mem_iUnion₂.2 ⟨a, b, z₀, ⟨⟨Int.fract_nonneg _,
        (Int.fract_lt_one _).le⟩, ?_⟩, rfl⟩), by rw [e, footPlace_add_int]⟩
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hb ⊢ <;>
        constructor <;> simp [z₀] <;> linarith
  · refine P.mem_stage_iff.2 ?_
    rcases hcover x hx with h | ⟨a, b, z, hz, hb, rfl⟩
    · exact Or.inl ⟨x, h, (hFk x h).symm⟩
    · exact Or.inr ⟨_, (q a).2, hq a, z, hz, (hFh a b z hz hb).symm⟩
  · have hkh : ∀ x ∈ P.kept ε i, ∀ a b (z : ℂ), |z.im| ≤ 1 → 0 ≤ (if b then z.im else -z.im) →
        P.toFun i (x, 0) = P.tubeMap ε (q a).1 (z, 0) → 0 < |z.im| →
        x = P.footPlace ε (q a).1 b z := fun x hx a b z hz hb he _ => by
      obtain ⟨-, h1⟩ := P.eq_of_kept_tube hε h16 (q a).2 hx hz he.symm
      refine P.eq_of_kept hε hx (hq a ▸ (footPlace_mem_kept hε hεr (q a).2 b h1).1) ?_
      rw [he, P.tubeMap_foot hε h16 (q a).2 b (hside b z h1 hb) hz (by simpa using P.radius_pos),
        mul_zero, hq a]
    rcases hcover x hx with h | ⟨a, b, z, hz, hb, rfl⟩ <;>
      rcases hcover y hy with h' | ⟨a', b', z', hz', hb', rfl⟩
    · exact P.eq_of_kept hε h h' (by rw [← hFk x h, ← hFk y h', he])
    · rw [hFk x h, hFh a' b' z' hz' hb'] at he
      refine hkh x h a' b' z' hz' hb' he ?_
      obtain ⟨-, h1⟩ := P.eq_of_kept_tube hε h16 (q a').2 h hz' he.symm
      linarith
    · rw [hFk y h', hFh a b z hz hb] at he
      refine (hkh y h' a b z hz hb he.symm ?_).symm
      obtain ⟨-, h1⟩ := P.eq_of_kept_tube hε h16 (q a).2 h' hz he
      linarith
    · rw [hFh a b z hz hb, hFh a' b' z' hz' hb'] at he
      obtain ⟨hk, hp⟩ := P.eq_of_tube_tube hε h16 (q a).2 (q a').2 (hz.trans one_le_two)
        (hz'.trans one_le_two) he
      obtain rfl := hqi (Subtype.ext hk)
      obtain ⟨m, hm⟩ := mem_circlePeriods.1 hp
      obtain rfl : z' = z + m := by rw [hm]; ring
      have hne : z.im ≠ 0 := fun h0 => (hxo a b).ne' (by
        rw [P.norm_footPlace_sub hε, h0]; ring)
      have hbb : b = b' := by
        by_contra hne'
        cases b <;> cases b' <;> simp at hne' hb hb' <;> exact hne (by linarith)
      rw [← hbb, footPlace_add_int]
  · have hδ1 : δ ≤ 1 := by
      linarith [(P.norm_couples _ (q a).2).1, norm_nonneg (q a).1.1.2, P.halfLength_pos]
    have h1 := norm_univBall_zero_le hδ hδ1 z.im
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
    rw [hFh a b _ (by simpa using h1.trans hz)]
    · simp [turnedSocket, socket_true, meridian, bandCircle,
        OpenPartialHomeomorph.univBall_apply_zero]
    · have h0 : (0 : ℝ) ≤ δ * (√(1 + ‖z.im‖ ^ 2))⁻¹ := by positivity
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hb ⊢ <;>
        simp [univBall_zero_eq_smul hδ] <;> simp at h0 <;> nlinarith
  · have hδ1 : δ ≤ 1 := by
      linarith [(P.norm_couples _ (q a).2).1, norm_nonneg (q a).1.1.2, P.halfLength_pos]
    set t := -OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im with ht
    have ht' : |t| ≤ 1 / 64 := by
      rw [ht, abs_neg]
      exact ((show |OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im| ≤ |z.im| by
        simpa using norm_univBall_zero_le hδ hδ1 z.im)).trans hz
    set s := Int.fract z.re with hs
    have hs0 : 0 ≤ s := Int.fract_nonneg _
    have hs1 : s < 1 := Int.fract_lt_one _
    have hbox : (s, t) ∈ bandBox := ⟨⟨hs0, hs1.le⟩, abs_le.1 ht'⟩
    have hC : P.turnedSocket ε δ (j a true) false (q a) (z, 0) =
        P.loopMap ε (q a).1 ((z.re : ℂ) + (t : ℂ) * I, 0) := by
      simp [turnedSocket, socket_false, longitude, bandCircle, ht, univBall_zero_neg hδ,
        OpenPartialHomeomorph.univBall_apply_zero]
    refine ⟨hbox, ?_⟩
    have htube : ∀ (b : Bool) (m : ℤ), |z.re - m| ≤ 1 / 8 →
        0 ≤ (if b then z.re - m else -(z.re - m)) → P.footPlace ε (q a).1 b
          (((1 / 2 + t : ℝ) : ℂ) + ((8 * (z.re - m) : ℝ) : ℂ) * I) =
            (q a).1.1.2 + sheetBand ε P.halfLength (s, t) →
        P.turnedSocket ε δ (j a true) false (q a) (z, 0) =
          F ((q a).1.1.2 + sheetBand ε P.halfLength (s, t)) := fun b m hm hb he => by
      rw [hC, P.loopMap_eq_tube hε h16 (q a).2 (n := m) (by simpa using P.radius_pos)
        (by simp; linarith), ← he, hFh a b _ (by simp [abs_mul]; linarith)]
      · simp [crossing]
      · cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hb ⊢ <;> simp <;> linarith
    rcases le_or_gt s (1 / 8) with h | h
    · refine htube true ⌊z.re⌋ ?_ ?_ ?_
      · rw [Int.self_sub_floor, ← hs, abs_of_nonneg hs0]; exact h
      · simp only [if_true, Int.self_sub_floor, ← hs]; exact hs0
      · rw [sheetBand_of_le _ _ (show s ≤ 3 / 8 by linarith), footPlace, Int.self_sub_floor, ← hs]
        simp [endShift, rightRadius]
    rcases le_or_gt (7 / 8) s with h' | h'
    · have e : z.re - ((⌊z.re⌋ + 1 : ℤ) : ℝ) = s - 1 := by
        rw [hs, Int.fract]; push_cast; ring
      refine htube false (⌊z.re⌋ + 1) ?_ ?_ ?_
      · rw [e, abs_of_nonpos (by linarith)]; linarith
      · simp only [Bool.false_eq_true, if_false, e]; linarith
      · rw [sheetBand_of_ge _ _ (show 5 / 8 ≤ s by linarith), footPlace, e]
        simp only [endShift, Bool.false_eq_true, if_false, leftRadius, polarPoint, add_re, add_im,
          mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero,
          zero_add]
        exact congrArg (fun c => (q a).1.1.2 + (_ + _ * c))
          (circlePoint_eq_circlePoint_iff.2 ⟨1, by push_cast; ring⟩)
    · have hK : 2 * ε ≤ bandReach ε s := by
        have hR : 2 * ε ≤ rightRadius ε s := by
          rw [rightRadius]
          nlinarith [mul_self_le_mul_self zero_le_one (show 1 ≤ 8 * s by linarith)]
        have hL : 2 * ε ≤ leftRadius ε s := by
          rw [leftRadius]
          nlinarith [mul_self_le_mul_self zero_le_one (show 1 ≤ 8 * (1 - s) by linarith)]
        obtain ⟨b0, b1⟩ := blend_mem s
        rw [bandReach]
        nlinarith [mul_le_mul_of_nonneg_left hR (sub_nonneg.2 b1), mul_le_mul_of_nonneg_left hL b0]
      have hk := P.sheetBand_mem_kept hε hεr (q a).2 hbox hK
      rw [hq a] at hk
      rw [hFk _ hk, hC, P.loopMap_eq_sheet hε h16 (q a).2 (by simpa using P.radius_pos)
        (by simpa [← hs] using And.intro h h'), hq a]
      congr 1
      refine Prod.ext ?_ ?_ <;> simp [sheetBand, loopModel, ← hs]

end DiscEmbedding.PairedDiscs
