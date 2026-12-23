/-
The normal form of an exchange of largest functions.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.BallMove.Functions
import Canon.Lemmas.Manifold.Largest.Stability
import Canon.Lemmas.Manifold.OrientedBall
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# The normal form of an exchange

## Main definition

* `Manifold.IsRaised`: a family of functions is in normal form in a ball.

## Main result

* `Manifold.IsExchange.exists_isRaised`
-/

open Set Filter Topology Metric Module
open OrientedStratified (Euc)
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

open DefectTQFT (raisedFunctions ballBump)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n N : ℕ}

/-- An oriented ball around a point with local coordinates `g`, with a smooth function that is one
on the ball and with the bump function near the centre. -/
theorem exists_ball_bump (hE : finrank ℝ E = n + 1) (o : Manifold.Orientation I M) {g : M → E}
    {x : M} (hg : IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ g x) {O : Set M} (hO : O ∈ 𝓝 x) {R : ℝ}
    (hR : 2 / 3 < R) :
    ∃ (L : Euc (n + 1) ≃L[ℝ] E) (i : Euc (n + 1) → M) (f : SmoothBumpFunction I x) (β : M → ℝ),
      tsupport f ⊆ O ∧ InjOn i (ball 0 R) ∧
      (∀ z ∈ ball 0 R, f (i z) = 1 ∧ g (i z) = g x + L z ∧
        IsLocalDiffeomorphAt (𝓡 (n + 1)) I ∞ i z ∧
          (Manifold.Orientation.euclidean (n + 1)).PreservesAt o i z) ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ β ∧ (∀ᶠ y in 𝓝 x, β y = 1) ∧ (∀ y, β y ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ ball 0 R, β (i z) = ballBump (n + 1) z) ∧
      ∀ y ∉ i '' closedBall 0 (2 / 3), β y = 0 := by
  obtain ⟨Φ, hxΦ, hΦ⟩ := id hg
  obtain ⟨f, -, hfO⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (inter_mem hO (Φ.open_source.mem_nhds hxΦ))
  obtain ⟨L, i, -, hinj, hi⟩ := exists_ball_coordinates hE o hg (O := {y | f y = 1})
    f.eventuallyEq_one (R := R) (by linarith)
  have hfi : ∀ z ∈ ball 0 R, i z ∈ Φ.source := fun z hz =>
    (hfO (subset_tsupport _ (by simp [show f (i z) = 1 from (hi z hz).1]))).2
  have hgΦ : ∀ y ∈ Φ.source, ContMDiffAt I 𝓘(ℝ, E) ∞ g y := fun y hy =>
    ((Φ.contMDiffOn y hy).contMDiffAt (Φ.open_source.mem_nhds hy)).congr_of_eventuallyEq
      (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hy))
  let e : M → Euc (n + 1) := fun y => L.symm (g y - g x)
  have hei : ∀ z ∈ ball 0 R, e (i z) = z := fun z hz => by simp [e, (hi z hz).2.1]
  refine ⟨L, i, f, fun y => f y * ballBump (n + 1) (e y), hfO.trans inter_subset_left, hinj, hi,
    contMDiff_of_tsupport fun y hy => ?_, ?_, fun y => ⟨mul_nonneg f.nonneg
      (ballBump (n + 1)).nonneg, mul_le_one₀ f.le_one (ballBump (n + 1)).nonneg
        (ballBump (n + 1)).le_one⟩, fun z hz => ?_, fun y hy => ?_⟩
  · exact f.contMDiffAt.mul ((ballBump (n + 1)).contDiff.contMDiff.contMDiffAt.comp y
      (L.symm.contDiff.contMDiff.contMDiffAt.comp y
        ((hgΦ y (hfO (tsupport_mul_subset_left hy)).2).sub contMDiffAt_const)))
  · have h1 : ContinuousAt e x := L.symm.continuous.continuousAt.comp
      ((hgΦ x hxΦ).continuousAt.sub continuousAt_const)
    have h2 : e x = 0 := by simp [e]
    filter_upwards [f.eventuallyEq_one, h1.eventually (p := fun z => ballBump (n + 1) z = 1)
      (by rw [h2]; exact (ballBump (n + 1)).eventuallyEq_one)] with y hy1 hy2
    simp only [hy1, hy2, Pi.one_apply, mul_one]
  · simp only [hei z hz, show f (i z) = 1 from (hi z hz).1, one_mul]
  · by_contra h0
    have hy1 := (hfO (subset_tsupport _ (left_ne_zero_of_mul h0))).2
    have hey : e y ∈ ball 0 (2 / 3) := by
      have : e y ∈ Function.support (ballBump (n + 1)) := right_ne_zero_of_mul h0
      rwa [ContDiffBump.support_eq] at this
    have hey' : e y ∈ ball (0 : Euc (n + 1)) R := ball_subset_ball hR.le hey
    refine hy ⟨e y, ball_subset_closedBall hey, Φ.injOn (hfi _ hey') hy1 ?_⟩
    rw [← hΦ (hfi _ hey'), ← hΦ hy1, (hi _ hey').2.1]
    simp [e]

/-- In the ball `i` of radius `R` the functions `G` numbered by `q` are, up to a common constant,
the functions `⟪p v, z⟫`, raised by `h v` near the centre; the others are constant and smaller. -/
def IsRaised (R : ℝ) (G : M → Fin N → ℝ) (i : Euc n → M) (q : Fin (n + 2) ↪o Fin N)
    (p : Fin (n + 2) → Euc n) (h : Fin (n + 2) → ℝ) : Prop :=
  (∃ a, ∀ z ∈ ball 0 R, ∀ v, G (i z) (q v) = a + raisedFunctions p h z v) ∧
    ∀ w ∉ range q, ∃ b, ∀ z ∈ ball 0 R, G (i z) w = b ∧ ∀ v, b < G (i z) (q v)

/-- **Normal form of an exchange**: up to deformations two families that differ by an exchange agree
outside an oriented ball, in which the functions of the exchange are affine and are raised by
opposite multiples of their relation. -/
theorem IsExchange.exists_isRaised (hE : finrank ℝ E = n + 1) (o : Manifold.Orientation I M)
    {U : Set M} (hU : IsOpen U) (hUI : U ⊆ I.interior M) {F F' : M → Fin N → ℝ}
    (h : IsExchange I U F F') {R : ℝ} (hR : 2 / 3 < R) :
    ∃ (i : Euc (n + 1) → M) (q : Fin (n + 3) ↪o Fin N) (p : Fin (n + 3) → Euc (n + 1))
      (c : Fin (n + 3) → ℝ), InjOn i (ball 0 R) ∧
      (∀ z ∈ ball 0 R, i z ∈ U ∧ IsLocalDiffeomorphAt (𝓡 (n + 1)) I ∞ i z ∧
        (Manifold.Orientation.euclidean (n + 1)).PreservesAt o i z) ∧
      (∀ v, AffineIndependent ℝ fun w : {w : Fin (n + 3) // w ≠ v} => p w) ∧ c ≠ 0 ∧
      ∑ v, c v = 0 ∧ ∑ v, c v • p v = 0 ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ G G' : M → Fin N → ℝ,
        Relation.EqvGen (IsDeformation I U) F G ∧ Relation.EqvGen (IsDeformation I U) G' F' ∧
        IsRaised R G i q p (s • c) ∧ IsRaised R G' i q p (-s • c) ∧
        ∀ y ∉ i '' closedBall 0 (2 / 3), G' y = G y := by
  classical
  obtain ⟨x, g, Q, c, a, χ, s₀, h⟩ := h
  have hcard : Q.card = n + 3 := by rw [h.card_eq, hE]
  obtain ⟨i₀, hi₀⟩ : Q.Nonempty := Finset.card_pos.1 (by omega)
  -- the common value of the functions in `Q`
  obtain ⟨m, hm⟩ : ∃ m, ∀ j ∈ Q, F x j + s₀ * c j = m :=
    ⟨_, fun j hj => (h.largest i₀ hi₀ j).antisymm (h.largest j hj i₀)⟩
  have hcw : ∀ w ∉ Q, c w = 0 := fun w hw => not_not.1 fun h' => hw ((h.ne_zero_iff w).1 h')
  obtain ⟨b, hb, hbm⟩ : ∃ b, (∀ w ∉ Q, F x w < b) ∧ b < m := by
    have h1 : ∀ᶠ b in 𝓝[<] m, ∀ w, w ∉ Q → F x w < b := eventually_all.2 fun w => by
      by_cases hw : w ∈ Q
      · simp [hw]
      · simpa only [hw, not_false_iff, true_imp_iff] using (eventually_gt_nhds
          ((h.lt_of_notMem i₀ hi₀ w hw).trans_eq (hm i₀ hi₀))).filter_mono nhdsWithin_le_nhds
    exact (h1.and self_mem_nhdsWithin).exists
  have hO : ∀ᶠ y in 𝓝 x, y ∈ U ∧ χ y = 1 ∧ (∀ j ∈ Q, F y j = F x j + a j (g y - g x)) ∧
      (∀ w ∉ Q, F y w < b) ∧ ∀ j ∈ Q, (b + m) / 2 < F y j + s₀ * c j := by
    have hFx := continuousAt_pi.1 (h.isLipschitzAt x (subset_tsupport _ (by
      simp [h.eventually_one.self_of_nhds]))).continuousAt
    refine (hU.eventually_mem h.mem).and <| h.eventually_one.and <| h.eventually_eq.and <|
      .and (eventually_all.2 fun w => ?_) (eventually_all.2 fun j => ?_)
    · by_cases hw : w ∈ Q
      · simp [hw]
      · simpa [hw] using (hFx w).eventually_lt_const (hb w hw)
    · by_cases hj : j ∈ Q
      · simp only [hj, true_imp_iff]
        refine ((hFx j).add continuousAt_const).eventually_const_lt ?_
        change _ < F x j + s₀ * c j
        linarith [hm j hj]
      · simp [hj]
  obtain ⟨L, i, f, β, hfO, hinj, hi, hβ, hβ1, hβ01, hβi, hβ0⟩ :=
    exists_ball_bump hE o h.isLocalDiffeomorphAt hO hR
  have hfi : ∀ z ∈ ball 0 R, i z ∈ tsupport f := fun z hz =>
    subset_tsupport _ (by simp [(hi z hz).1])
  have hfχ : tsupport f ⊆ tsupport χ := fun y hy => subset_tsupport _ (by simp [(hfO hy).2.1])
  let A (r : ℝ) : M → Fin N → ℝ := fun y => F y + (s₀ * χ y + r * β y) • c
  let B (r : ℝ) : M → Fin N → ℝ := fun y w =>
    if w ∈ Q then A r y w else (1 - f y) * A r y w + f y * b
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ j, |r * c j| < (m - b) / 2 := eventually_all.2 fun j => by
    have : Tendsto (fun r : ℝ => |r * c j|) (𝓝 0) (𝓝 0) := by
      have := (continuous_id.mul (continuous_const (y := c j))).abs.tendsto (0 : ℝ)
      simpa using this
    exact this.eventually_lt_const (by linarith)
  -- the largest functions near the point of the event
  have hlarge {r : ℝ} (hr : ∀ j, |r * c j| < (m - b) / 2) {y : M} (hy : y ∈ tsupport f) :
      (∀ w ∉ Q, A r y w < b) ∧ ∀ j ∈ Q, b < A r y j := by
    refine ⟨fun w hw => by simpa [A, hcw w hw] using (hfO hy).2.2.2.1 w hw, fun j hj => ?_⟩
    have h1 := (hfO hy).2.2.2.2 j hj
    have h2 := mul_le_mul_of_nonneg_left (hr j).le (hβ01 y).1
    have h3 := mul_le_mul_of_nonneg_right (hβ01 y).2 (by linarith : 0 ≤ (m - b) / 2)
    have h4 := neg_abs_le (β y * (r * c j))
    rw [abs_mul, abs_of_nonneg (hβ01 y).1] at h4
    simp only [A, (hfO hy).2.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hdef : ∀ᶠ r in 𝓝[≠] (0 : ℝ), (∀ j, |r * c j| < (m - b) / 2) ∧
      IsDeformation I U (fun y => F y + ((s₀ + r) * χ y) • c) (A r) ∧
      IsDeformation I U (A r) (B r) := by
    filter_upwards [h.eventually_isIndependentAt hUI hβ hβ1,
      hsmall.filter_mono nhdsWithin_le_nhds] with r hr hr'
    have hL {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (y : M) (hy : y ∈ tsupport χ) :
        IsLipschitzAt I (fun y => F y + ψ y • c) y := (h.isLipschitzAt y hy).add
      (((hψ.smul contMDiff_const).of_le (by simp) y).isLipschitzAt (hUI (h.subset hy)))
    have hA := hL (ψ := fun y => s₀ * χ y + r * β y)
      ((contMDiff_const.mul h.contMDiff).add (contMDiff_const.mul hβ))
    refine ⟨hr', ⟨tsupport χ, h.subset, h.isCompact, fun y hy => ?_, fun y hy =>
      ⟨hL (contMDiff_const.mul h.contMDiff) y hy, hA y hy, hr y hy⟩⟩, ?_⟩
    · have h1 := hβ0 y fun ⟨z, hz, hzy⟩ => hy (hzy ▸ hfχ (hfi z
        (closedBall_subset_ball hR hz)))
      simp [A, h1, image_eq_zero_of_notMem_tsupport hy]
    · refine isDeformation_ite hUI ⟨i₀, hi₀⟩ (f.contMDiff.of_le (by simp)) f.hasCompactSupport
        (fun y hy => (hfO hy).1) (fun y => f.mem_Icc) (fun y hy => hlarge hr' hy)
        fun y hy => ⟨hA y (hfχ hy), ?_⟩
      simpa using hr y (hfχ hy) 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨q, hqQ⟩ : ∃ q : Fin (n + 3) ↪o Fin N, Finset.univ.map q.toEmbedding = Q :=
    ⟨_, Finset.map_orderEmbOfFin_univ Q hcard⟩
  have hq (v) : q v ∈ Q := hqQ ▸ Finset.mem_map_of_mem q.toEmbedding (Finset.mem_univ v)
  have hqw (w) (hw : w ∉ range q) : w ∉ Q := by
    rw [← hqQ]
    simpa using hw
  let p (v : Fin (n + 3)) : Euc (n + 1) :=
    (InnerProductSpace.toDual ℝ (Euc (n + 1))).symm ((a (q v)).comp (L : Euc (n + 1) →L[ℝ] E))
  have hp (v z) : inner ℝ (p v) z = a (q v) (L z) := by simp [p]
  have hraised {r : ℝ} (hr : ∀ j, |r * c j| < (m - b) / 2) :
      IsRaised R (B r) i q p fun v => r * c (q v) := by
    refine ⟨⟨m, fun z hz v => ?_⟩, fun w hw => ⟨b, fun z hz => ⟨?_, fun v => ?_⟩⟩⟩
    · have h1 := (hfO (hfi z hz)).2.2.1 (q v) (hq v)
      rw [(hi z hz).2.1, add_sub_cancel_left] at h1
      simp only [B, A, hq v, if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, hβi z hz,
        (hfO (hfi z hz)).2.1, raisedFunctions, hp, ← hm (q v) (hq v)]
      ring
    · simp [B, hqw w hw, (hi z hz).1]
    · simpa only [B, hq v, if_true] using (hlarge hr (hfi z hz)).2 _ (hq v)
  have hsum (φ : Fin N → ℝ) (hφ : ∀ w ∉ Q, φ w = 0) : ∑ v, φ (q v) = ∑ j, φ j := by
    have h1 := Finset.sum_map Finset.univ q.toEmbedding φ
    rw [hqQ] at h1
    exact h1.symm.trans (Finset.sum_subset Q.subset_univ fun w _ => hφ w)
  refine ⟨i, q, p, fun v => -c (q v), hinj, fun z hz => ⟨(hfO (hfi z hz)).1, (hi z hz).2.2⟩,
    fun v => ?_, fun h0 => ?_, ?_, ?_, ?_⟩
  · let ι : {w : Fin (n + 3) // w ≠ v} ↪ Q.erase (q v) :=
      ⟨fun w => ⟨q w, Finset.mem_erase.2 ⟨fun h' => w.2 (q.injective h'), hq w⟩⟩,
        fun w w' h' => Subtype.ext (q.injective (Subtype.ext_iff.1 h'))⟩
    refine AffineIndependent.of_comp (innerSL ℝ).toLinearMap.toAffineMap ?_
    convert ((h.affineIndependent (q v) (hq v)).comp_embedding ι).map'
      (L.symm.arrowCongr (.refl ℝ ℝ)).toLinearEquiv.toLinearMap.toAffineMap
      (L.symm.arrowCongr (.refl ℝ ℝ)).injective using 1
    funext w
    ext z
    exact hp w z
  · exact (h.ne_zero_iff _).2 (hq 0) (neg_eq_zero.1 (congrFun h0 0))
  · rw [Finset.sum_neg_distrib, hsum c hcw, h.sum_eq_zero, neg_zero]
  · refine ext_inner_right ℝ fun z => ?_
    have h1 := congrArg (fun T : E →L[ℝ] ℝ => T (L z)) h.sum_smul_eq_zero
    have h2 := hsum (fun j => c j * a j (L z)) fun w hw => by simp [hcw w hw]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, _root_.zero_apply] at h1
    simp [sum_inner, inner_smul_left, hp, h1, h2]
  · have h1 : Tendsto Neg.neg (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
      ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun s hs => neg_ne_zero.2 (ne_of_gt hs)⟩
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < s₀ ∧ s < 1 - s₀ := nhdsWithin_le_nhds
      ((eventually_lt_nhds h.mem_Ioo.1).and (eventually_lt_nhds (sub_pos.2 h.mem_Ioo.2)))
    filter_upwards [h1.eventually hdef, hdef.filter_mono (nhdsWithin_mono _ fun s => ne_of_gt),
      h2, self_mem_nhdsWithin] with s hs hs' ⟨h3, h4⟩ (h0 : 0 < s)
    have h5 := h.isDeformation hUI (s := 0) (t := s₀ + -s)
      (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ⟨by linarith, by linarith⟩) (by
        rw [uIcc_of_le (by linarith)]
        exact fun h' => by linarith [h'.2])
    have h6 := h.isDeformation hUI (s := s₀ + s) (t := 1)
      (uIcc_subset_Icc ⟨by linarith [h.mem_Ioo.1], by linarith⟩ ⟨zero_le_one, le_rfl⟩) (by
        rw [uIcc_of_le (by linarith)]
        exact fun h' => by linarith [h'.1])
    simp only [zero_mul, zero_smul, add_zero, one_mul, ← h.eq_add] at h5 h6
    refine ⟨B (-s), B s, .trans _ _ _ (.rel _ _ h5) (.trans _ _ _ (.rel _ _ hs.2.1)
      (.rel _ _ hs.2.2)), .trans _ _ _ (.trans _ _ _ (.symm _ _ (.rel _ _ hs'.2.2))
        (.symm _ _ (.rel _ _ hs'.2.1))) (.rel _ _ h6), ?_, ?_, fun y hy => ?_⟩
    · convert hraised hs.1 using 2 with v
      simp
    · convert hraised hs'.1 using 2 with v
      simp
    · funext w
      simp [B, A, hβ0 y hy]

end Manifold

end
