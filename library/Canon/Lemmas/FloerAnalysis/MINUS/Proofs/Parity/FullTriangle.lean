/-
The triangle law for every pairwise transverse triple through a tuple.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Waves
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange

/-!
# The triangle law without conditions

Waves of different multiples have parity zero, and between two of them there is a third for which
both triangles with a given system have one turn.  So the parity of a system and a wave does not
depend on the multiple.  Choosing the multiples so that three given systems turn one way removes
both conditions from the triangle law.

## Main results

* `FloerAnalysis.MinusParity.ParityLaws.eq_waves`: independence of the multiples.
* `FloerAnalysis.MinusParity.ParityLaws.triangle_all`: the triangle law for every triple.
* `FloerAnalysis.MinusParity.exists_forall_isTransversePair`: a system transverse to given ones.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff Real

namespace FloerAnalysis.MinusParity

/-- A point of an affine function between two given ones at which two products of its values have
given signs. -/
theorem exists_between_signs {u v a b k : ℝ} (hk : k ≠ 0) (hab : a ≠ b) (ha : u * a + v ≠ 0)
    (hb : u * b + v ≠ 0) :
    ∃ O : Set ℝ, IsOpen O ∧ O.Nonempty ∧ ∀ M ∈ O,
      0 < k * (u * a + v) * (u * M + v) * (M - a) ∧
        k * (u * M + v) * (u * b + v) * (b - M) < 0 := by
  refine ⟨{M | 0 < k * (u * a + v) * (u * M + v) * (M - a) ∧
    k * (u * M + v) * (u * b + v) * (b - M) < 0},
    (isOpen_lt continuous_const
      (by fun_prop : Continuous fun M => k * (u * a + v) * (u * M + v) * (M - a))).inter
      (isOpen_lt (by fun_prop : Continuous fun M => k * (u * M + v) * (u * b + v) * (b - M))
        continuous_const),
    ?_, fun M hM => hM⟩
  have hm : k * (u * a + v) * (u * b + v) * (b - a) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hk ha) hb) (sub_ne_zero.2 (Ne.symm hab))
  rcases hm.lt_or_gt with hneg | hpos
  · -- near `a`
    have h2 : ∀ᶠ M in 𝓝 a, k * (u * M + v) * (u * b + v) * (b - M) < 0 :=
      (by fun_prop : Continuous
        fun M => k * (u * M + v) * (u * b + v) * (b - M)).continuousAt.eventually
        (gt_mem_nhds hneg)
    have h1 : ∀ᶠ M in 𝓝 a, 0 < (u * a + v) * (u * M + v) :=
      (by fun_prop : Continuous fun M => (u * a + v) * (u * M + v)).continuousAt.eventually
        (lt_mem_nhds (mul_self_pos.2 ha))
    rcases hk.lt_or_gt with hk' | hk'
    · obtain ⟨M, ⟨hM2, hM1⟩, hM⟩ := (((h2.and h1).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Iio a ∈ 𝓝[<] a)).exists
      refine ⟨M, ?_, hM2⟩
      nlinarith [mul_pos hM1 (mul_pos_of_neg_of_neg hk' (sub_neg.2 (show M < a from hM)))]
    · obtain ⟨M, ⟨hM2, hM1⟩, hM⟩ := (((h2.and h1).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Ioi a ∈ 𝓝[>] a)).exists
      refine ⟨M, ?_, hM2⟩
      nlinarith [mul_pos hM1 (mul_pos hk' (sub_pos.2 (show a < M from hM)))]
  · -- near `b`
    have h2 : ∀ᶠ M in 𝓝 b, 0 < k * (u * a + v) * (u * M + v) * (M - a) :=
      (by fun_prop : Continuous
        fun M => k * (u * a + v) * (u * M + v) * (M - a)).continuousAt.eventually
        (lt_mem_nhds hpos)
    have h1 : ∀ᶠ M in 𝓝 b, 0 < (u * M + v) * (u * b + v) :=
      (by fun_prop : Continuous fun M => (u * M + v) * (u * b + v)).continuousAt.eventually
        (lt_mem_nhds (mul_self_pos.2 hb))
    rcases hk.lt_or_gt with hk' | hk'
    · obtain ⟨M, ⟨hM2, hM1⟩, hM⟩ := (((h2.and h1).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Iio b ∈ 𝓝[<] b)).exists
      refine ⟨M, hM2, ?_⟩
      nlinarith [mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hk' hM1)
        (sub_pos.2 (show M < b from hM))]
    · obtain ⟨M, ⟨hM2, hM1⟩, hM⟩ := (((h2.and h1).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Ioi b ∈ 𝓝[>] b)).exists
      refine ⟨M, hM2, ?_⟩
      nlinarith [mul_neg_of_pos_of_neg (mul_pos hk' hM1) (sub_neg.2 (show b < M from hM))]

/-- Of two different lines, some line of finite slope is between them in either cyclic order. -/
theorem exists_turn_pos {x1 x2 y1 y2 k d : ℝ} (hk : k ≠ 0) (hd : d ≠ 0)
    (hxy : x1 * y2 - x2 * y1 ≠ 0) :
    ∃ O : Set ℝ, IsOpen O ∧ O.Nonempty ∧
      ∀ r ∈ O, 0 < k * (y1 * (r * d) - y2) * (x2 - r * d * x1) := by
  refine ⟨{r | 0 < k * (y1 * (r * d) - y2) * (x2 - r * d * x1)},
    isOpen_lt continuous_const (by fun_prop), ?_, fun r hr => hr⟩
  suffices h : ∃ s, 0 < k * (y1 * s - y2) * (x2 - s * x1) by
    obtain ⟨s, hs⟩ := h
    exact ⟨s / d, by simpa [div_mul_cancel₀ _ hd] using hs⟩
  rcases eq_or_ne x1 0 with rfl | hx
  · have hy : y1 ≠ 0 := fun h => hxy (by simp [h])
    have hx2 : x2 ≠ 0 := fun h => hxy (by simp [h])
    refine ⟨(y2 + k * x2) / y1, ?_⟩
    rw [mul_div_cancel₀ _ hy, mul_zero, sub_zero, add_sub_cancel_left]
    nlinarith [mul_self_pos.2 (mul_ne_zero hk hx2)]
  rcases eq_or_ne y1 0 with rfl | hy
  · have hy2 : y2 ≠ 0 := fun h => hxy (by simp [h])
    refine ⟨(x2 + k * y2) / x1, ?_⟩
    rw [div_mul_cancel₀ _ hx, zero_mul, zero_sub, sub_add_cancel_left]
    nlinarith [mul_self_pos.2 (mul_ne_zero hk hy2)]
  set r₁ := y2 / y1 with hr₁
  set r₂ := x2 / x1 with hr₂
  have hne : r₁ ≠ r₂ := fun h => hxy (by
    rw [hr₁, hr₂, div_eq_div_iff hy hx] at h
    linarith)
  have key : ∀ s, k * (y1 * s - y2) * (x2 - s * x1) = -(k * (x1 * y1)) * ((s - r₁) * (s - r₂)) :=
    fun s => by
      rw [hr₁, hr₂]
      field_simp
      ring
  simp only [key]
  rcases (mul_ne_zero hk (mul_ne_zero hx hy)).lt_or_gt with h | h
  · refine ⟨max r₁ r₂ + 1, mul_pos (neg_pos.2 h) (mul_pos ?_ ?_)⟩ <;>
      linarith [le_max_left r₁ r₂, le_max_right r₁ r₂]
  · refine ⟨(r₁ + r₂) / 2, mul_pos_of_neg_of_neg (neg_neg_iff_pos.2 h) ?_⟩
    nlinarith [mul_self_pos.2 (sub_ne_zero.2 hne)]

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {e : ℝ × ℝ → F}

/-- Vectors of band coordinates whose images span are independent. -/
theorem det_ne_zero_of_span (he : IsAnnularBand (𝓡 2) e) {q x y : ℝ × ℝ}
    (h : Submodule.span ℝ {mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q x,
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q y} = ⊤) : x.1 * y.2 - x.2 * y.1 ≠ 0 := by
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q
  have hD : Injective D := (he.bijective_mfderiv q).1
  have hsol : ∀ w : ℝ × ℝ, ∃ a b : ℝ, a * x.1 + b * y.1 = w.1 ∧ a * x.2 + b * y.2 = w.2 :=
    fun w => by
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1
        (show D w ∈ Submodule.span ℝ {D x, D y} from h ▸ trivial)
      rw [← map_smul, ← map_smul, ← map_add] at hab
      exact ⟨a, b, congrArg Prod.fst (hD hab), congrArg Prod.snd (hD hab)⟩
  obtain ⟨a, b, ha, hb⟩ := hsol (1, 0)
  obtain ⟨c, d, hc, hd⟩ := hsol (0, 1)
  intro h0
  simp only at ha hb hc hd
  have h1 : (x.1 * y.2 - x.2 * y.1) * (a * d - b * c) = 1 := by
    have : (x.1 * y.2 - x.2 * y.1) * (a * d - b * c) =
        (a * x.1 + b * y.1) * (c * x.2 + d * y.2) - (a * x.2 + b * y.2) * (c * x.1 + d * y.1) := by
      ring
    rw [this, ha, hb, hc, hd]
    ring
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] {n : ℕ}
  {α β γ : Fin n → SimpleClosedCurve (𝓡 2) F} {Z : Fin n → F}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A transverse pair read backwards. -/
theorem IsTransversePair.symm (h : IsTransversePair α β Z) : IsTransversePair β α Z :=
  ⟨h.right, h.left, fun i j => (h.transverse j i).symm, fun i => ⟨(h.common i).2, (h.common i).1⟩⟩

/-- Only the points of the circles matter. -/
theorem IsTransversePair.congr_right {β' : Fin n → SimpleClosedCurve (𝓡 2) F}
    (h : IsTransversePair α β Z) (hb : IsCutSystem β') (he : ∀ i, (β' i).range = (β i).range) :
    IsTransversePair α β' Z :=
  ⟨h.left, hb, fun i j => (h.transverse i j).of_range_eq rfl (he j),
    fun i => ⟨(h.common i).1, (he i).symm ▸ (h.common i).2⟩⟩

namespace IsBandSystem

variable {e : Fin n → ℝ × ℝ → F} (hb : IsBandSystem γ Z e)
include hb

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The velocity of a wave at the tuple. -/
theorem velocity_waves_start (p R : Fin n → ℝ) (i : Fin n) {t : ℝ}
    (ht : waves hb p R i t = Z i) :
    (waves hb p R i).velocity t =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e i) (0, 0) (1, R i * deriv (wave (p i)) 0) := by
  have h0 : (waves hb p R i).velocity t = (waves hb p R i).velocity 0 :=
    velocity_eq_of_apply_eq _ (by rw [waves_apply, wave_zero, mul_zero, hb.start, ht])
  have hw : ((0 : ℝ), R i * wave (p i) 0) = ((0 : ℝ), (0 : ℝ)) := by rw [wave_zero, mul_zero]
  have hd : ((1 : ℝ), deriv (fun t => R i * wave (p i) t) 0) =
      ((1 : ℝ), R i * deriv (wave (p i)) 0) := by rw [deriv_const_mul_field]
  refine h0.trans ((velocity_graph _ _ _ 0).trans ?_)
  exact (congrArg (fun q : ℝ × ℝ => (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e i) q
    ((1 : ℝ), deriv (fun t => R i * wave (p i) t) 0) : EuclideanSpace ℝ (Fin 2))) hw).trans
    (congrArg (fun v : ℝ × ℝ => mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e i) (0, 0) v) hd)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Coordinates of the velocity of a curve at the start of a band, seen against a wave. -/
theorem exists_velocity_start {p : Fin n → ℝ} (i : Fin n) (g : SimpleClosedCurve (𝓡 2) F) {r : ℝ}
    (hr : g r = Z i) :
    ∃ x : ℝ × ℝ, g.velocity r = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e i) (0, 0) x ∧
      ∀ R : Fin n → ℝ, g.IsTransverse (waves hb p R i) →
        x.1 * (R i * deriv (wave (p i)) 0) - x.2 ≠ 0 := by
  obtain ⟨x, hx⟩ := ((hb.band i).bijective_mfderiv (0, 0)).2 (g.velocity r)
  refine ⟨x, hx.symm, fun R ht => ?_⟩
  have h0 : waves hb p R i 0 = Z i := by rw [waves_apply, wave_zero, mul_zero, hb.start]
  have h := ht r 0 (hr.trans h0.symm)
  rw [hx.symm, hb.velocity_waves_start p R i h0] at h
  simpa using det_ne_zero_of_span (hb.band i) h

omit [T2Space F] in
/-- The turn of three lines at the tuple. -/
theorem turn_start (o : ManifoldOrientation (𝓡 2) F) (i : Fin n) (x y z : ℝ × ℝ) :
    turn o (Z i) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e i) (0, 0) x)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e i) (0, 0) y) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e i) (0, 0) z) =
      (x.1 * y.2 - x.2 * y.1) * (y.1 * z.2 - y.2 * z.1) * (z.1 * x.2 - z.2 * x.1) *
        area o (Z i) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e i) (0, 0) (1, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e i) (0, 0) (0, 1)) ^ 3 := by
  rw [← hb.start i]
  exact turn_apply o _ x y z

end IsBandSystem

variable {o : ManifoldOrientation (𝓡 2) F}
  {c : (Fin n → SimpleClosedCurve (𝓡 2) F) → (Fin n → SimpleClosedCurve (𝓡 2) F) →
    (Fin n → F) → ZMod 2}

/-- The parity of a system and a wave does not depend on the multiples. -/
theorem ParityLaws.eq_waves (hc : ParityLaws o c) (hγ : IsCutSystem γ)
    {e : Fin n → ℝ × ℝ → F} (hb : IsBandSystem γ Z e) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hpα : ∀ i j, e i (p i, 0) ∉ (α j).range)
    {a b : Fin n → ℝ} (hab : ∀ i, a i ≠ b i) (ha : IsTransversePair α (hb.waves p a) Z)
    (hb' : IsTransversePair α (hb.waves p b) Z) :
    c α (hb.waves p a) Z = c α (hb.waves p b) Z := by
  choose r hr using fun i => (ha.common i).1
  choose x hx hxne using fun i => hb.exists_velocity_start (p := p) i (α i) (hr i)
  set d : Fin n → ℝ := fun i => deriv (wave (p i)) 0
  have hd : ∀ i, d i ≠ 0 := fun i => deriv_wave_ne_zero (hp i) (wave_zero _)
  set K : Fin n → ℝ := fun i => area o (Z i) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e i) (0, 0) (1, 0))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e i) (0, 0) (0, 1))
  have hK0 : ∀ i, K i ≠ 0 := fun i => area_ne_zero (hb.band i) o _ _
  have hturn : ∀ (R S : Fin n → ℝ) i s t u, α i s = Z i → hb.waves p R i t = Z i →
      hb.waves p S i u = Z i →
      turn o (Z i) ((α i).velocity s) ((hb.waves p R i).velocity t)
        ((hb.waves p S i).velocity u) =
      -(d i * K i ^ 3) * ((x i).1 * d i * R i + -(x i).2) * ((x i).1 * d i * S i + -(x i).2) *
        (S i - R i) := fun R S i s t u hs ht hu => by
    rw [velocity_eq_of_apply_eq (α i) (s := r i) ((hr i).trans hs.symm), hx i,
      hb.velocity_waves_start p R i ht, hb.velocity_waves_start p S i hu]
    rw [hb.turn_start]
    show _ * K i ^ 3 = _
    simp only [d]
    ring
  choose O hO hOne hOs using fun i => exists_between_signs (u := (x i).1 * d i) (v := -(x i).2)
    (k := -(d i * K i ^ 3)) (neg_ne_zero.2 (mul_ne_zero (hd i) (pow_ne_zero 3 (hK0 i)))) (hab i)
    (by have := hxne i a (ha.transverse i i); rw [← sub_eq_add_neg]; convert this using 1; ring)
    (by have := hxne i b (hb'.transverse i i); rw [← sub_eq_add_neg]; convert this using 1; ring)
  choose M hMO hMne hMt using fun i =>
    hb.exists_multiple hp α i (hO i) (hOne i) (toFinite ({a i, b i} : Set ℝ))
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hMne
  have hm : IsTransversePair α (hb.waves p M) Z :=
    ⟨ha.left, hb.isCutSystem_waves o hγ p M, fun i j => (hMt j M i rfl).symm,
      fun i => ⟨(ha.common i).1, hb.mem_waves p M i⟩⟩
  have htriple : ∀ {R S : Fin n → ℝ}, (∀ i, R i ≠ S i) → ∀ i j k,
      (α i).range ∩ (hb.waves p R j).range ∩ (hb.waves p S k).range ⊆ range Z := by
    rintro R S hRS i j k z ⟨⟨hzα, hzR⟩, hzS⟩
    rcases hb.inter_waves_subset hp hRS j k ⟨hzR, hzS⟩ with h | ⟨l, rfl⟩
    · exact h
    · exact absurd hzα (hpα l i)
  have haM : ∀ i, a i ≠ M i := fun i => Ne.symm (hMne i).1
  have hMb : ∀ i, M i ≠ b i := fun i => (hMne i).2
  have pam := hb.isTransversePair_waves hp o hγ haM
  have pmb := hb.isTransversePair_waves hp o hγ hMb
  have hMa : ∀ i, M i ≠ a i := fun i => (hMne i).1
  have h1 := hc.triangle _ _ _ Z hm pam.symm ha (htriple hMa) fun i s t u hs ht hu => by
    rw [hturn M a i s t u hs ht hu]
    linarith [(hOs i (M i) (hMO i)).1]
  have h2 := hc.triangle _ _ _ Z hm pmb hb' (htriple hMb) fun i s t u hs ht hu => by
    rw [hturn M b i s t u hs ht hu]
    exact (hOs i (M i) (hMO i)).2
  rw [hc.translate _ _ Z pam.symm (hb.isGraphOver_waves hp hMa), add_zero] at h1
  rw [hc.translate _ _ Z pmb (hb.isGraphOver_waves hp hMb), add_zero] at h2
  exact h1.symm.trans h2

/-- The triangle law for all pairwise transverse triples through a tuple. -/
theorem ParityLaws.triangle_all (hc : ParityLaws o c) (hαβ : IsTransversePair α β Z)
    (hβγ : IsTransversePair β γ Z) (hαγ : IsTransversePair α γ Z) :
    c α β Z + c β γ Z = c α γ Z := by
  obtain ⟨e, hb, -⟩ := exists_isBandSystem o hαγ.right.1 (fun i => (hαγ.common i).2)
    (fun _ => isOpen_univ) fun _ => subset_univ _
  -- second zeros off the two other systems
  have hfin : ∀ i, {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧
      ∃ j, e i (t, 0) ∈ (α j).range ∪ (β j).range}.Finite := fun i => by
    have hsub : {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ∃ j, e i (t, 0) ∈ (α j).range ∪ (β j).range} ⊆
        ⋃ j, (Icc 0 1 ∩ ((hb.band i).parallel 0).toFun ⁻¹' (α j).range) ∪
          (Icc 0 1 ∩ ((hb.band i).parallel 0).toFun ⁻¹' (β j).range) := by
      rintro t ⟨ht, j, h | h⟩
      · exact mem_iUnion.2 ⟨j, .inl ⟨ht, h⟩⟩
      · exact mem_iUnion.2 ⟨j, .inr ⟨ht, h⟩⟩
    exact (finite_iUnion fun j =>
      (finite_crossings o ((hαγ.transverse j i).of_range_eq
        (δ' := (hb.band i).parallel 0) rfl (hb.core i)) 0 1).union
        (finite_crossings o ((hβγ.transverse j i).of_range_eq
        (δ' := (hb.band i).parallel 0) rfl (hb.core i)) 0 1)).subset hsub
  choose p hp hpav using fun i =>
    (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite (hfin i)
  have hpα : ∀ i j, e i (p i, 0) ∉ (α j).range := fun i j h =>
    hpav i ⟨Ioo_subset_Icc_self (hp i), j, .inl h⟩
  have hpβ : ∀ i j, e i (p i, 0) ∉ (β j).range := fun i j h =>
    hpav i ⟨Ioo_subset_Icc_self (hp i), j, .inr h⟩
  choose r hr using fun i => (hαβ.common i).1
  choose s hs using fun i => (hαβ.common i).2
  choose x hx _hx using fun i => hb.exists_velocity_start (p := p) i (α i) (hr i)
  choose y hy _hy using fun i => hb.exists_velocity_start (p := p) i (β i) (hs i)
  set d : Fin n → ℝ := fun i => deriv (wave (p i)) 0
  set K : Fin n → ℝ := fun i => area o (Z i) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e i) (0, 0) (1, 0))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e i) (0, 0) (0, 1))
  have hdet : ∀ i, (x i).1 * (y i).2 - (x i).2 * (y i).1 ≠ 0 := fun i => by
    have h := hαβ.transverse i i (r i) (s i) ((hr i).trans (hs i).symm)
    rw [hx i, hy i] at h
    exact det_ne_zero_of_span (hb.band i) h
  choose O hO hOne hOs using fun i => exists_turn_pos (x1 := (x i).1) (x2 := (x i).2)
    (y1 := (y i).1) (y2 := (y i).2)
    (k := -(((x i).1 * (y i).2 - (x i).2 * (y i).1) * K i ^ 3))
    (neg_ne_zero.2 (mul_ne_zero (hdet i) (pow_ne_zero 3 (area_ne_zero (hb.band i) o _ _))))
    (deriv_wave_ne_zero (hp i) (wave_zero (p i))) (hdet i)
  -- multiples giving a wave through a crossing of the two other systems
  set S : Set F := ⋃ jk : Fin n × Fin n, (α jk.1).range ∩ (β jk.2).range
  have hSfin : S.Finite := finite_iUnion fun jk => finite_inter_range o (hαβ.transverse _ _)
  have hbad : ∀ i,
      (⋃ z ∈ S, {R : ℝ | ∃ t, wave (p i) t ≠ 0 ∧ e i (t, R * wave (p i) t) = z}).Finite :=
    fun i => hSfin.biUnion fun z _ => Set.Subsingleton.finite
      fun R ⟨t, ht, hR⟩ R' ⟨t', _, hR'⟩ => by
      obtain ⟨h2, m, h1⟩ := (hb.band i).injective_mod _ _ (hR.trans hR'.symm)
      have hw : wave (p i) t' = wave (p i) t := by
        rw [show t' = t + m from h1]
        simpa using (periodic_wave (p i)).int_mul m t
      exact mul_right_cancel₀ ht (by simpa [hw] using h2)
  choose R hRO hRne hRt using fun i => hb.exists_multiple hp (Sum.elim α β) i (hO i) (hOne i)
    ((hbad i).union (finite_singleton 0))
  simp only [mem_union, mem_singleton_iff, not_or] at hRne
  have hg := hb.isCutSystem_waves o hαγ.right p R
  have pαg : IsTransversePair α (hb.waves p R) Z := ⟨hαβ.left, hg,
    fun i j => (hRt j R (.inl i) rfl).symm, fun i => ⟨(hαβ.common i).1, hb.mem_waves p R i⟩⟩
  have pβg : IsTransversePair β (hb.waves p R) Z := ⟨hαβ.right, hg,
    fun i j => (hRt j R (.inr i) rfl).symm, fun i => ⟨(hαβ.common i).2, hb.mem_waves p R i⟩⟩
  have htriple : ∀ i j k,
      (α i).range ∩ (β j).range ∩ (hb.waves p R k).range ⊆ range Z := by
    rintro i j k z ⟨hzαβ, t, rfl⟩
    rw [hb.waves_apply] at hzαβ ⊢
    by_cases hw : wave (p k) t = 0
    · rw [hw, mul_zero, ← (hb.band k).apply_fract t 0] at hzαβ ⊢
      have hwf : wave (p k) (Int.fract t) = 0 := by
        rw [← hw, show Int.fract t = t - (⌊t⌋ : ℝ) * 1 by rw [Int.fract, mul_one]]
        exact (periodic_wave (p k)).sub_int_mul_eq _
      rcases (wave_eq_zero_iff (hp k) ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩).1 hwf with h | h
      · rw [h, hb.start]
        exact mem_range_self k
      · exact absurd (h ▸ hzαβ.1) (hpα k i)
    · refine absurd ?_ (hRne k).1
      refine mem_iUnion₂.2 ⟨e k (t, R k * wave (p k) t), ?_, t, hw, rfl⟩
      exact mem_iUnion.2 ⟨(i, j), hzαβ⟩
  have hsum := hc.triangle _ _ _ Z hαβ pβg pαg htriple fun i u v w hu hv hw => by
    rw [velocity_eq_of_apply_eq (α i) (s := r i) ((hr i).trans hu.symm), hx i,
      velocity_eq_of_apply_eq (β i) (s := s i) ((hs i).trans hv.symm), hy i,
      hb.velocity_waves_start p R i hw]
    rw [hb.turn_start]
    show _ * K i ^ 3 < 0
    refine neg_pos.1 (lt_of_lt_of_eq (hOs i (R i) (hRO i)) ?_)
    ring
  have h0 : ∀ j, (γ j).range = (hb.waves p 0 j).range := fun j => (hb.range_waves_zero p j).symm
  have hcut := hb.isCutSystem_waves o hαγ.right p 0
  have hne : ∀ i, (0 : Fin n → ℝ) i ≠ R i := fun i => Ne.symm (hRne i).2
  rw [← hc.eq_waves hαγ.right hb hp hpα hne (hαγ.congr_right hcut fun j => (h0 j).symm) pαg,
    ← hc.eq_waves hαγ.right hb hp hpβ hne (hβγ.congr_right hcut fun j => (h0 j).symm) pβg] at hsum
  rw [hc.congr β β γ (hb.waves p 0) Z (fun _ => rfl) h0,
    hc.congr α α γ (hb.waves p 0) Z (fun _ => rfl) h0]
  exact hsum

/-- A cut system through a tuple transverse to finitely many given ones. -/
theorem exists_forall_isTransversePair (o : ManifoldOrientation (𝓡 2) F) {ι : Type*} [Finite ι]
    [Nonempty ι] {δ : ι → Fin n → SimpleClosedCurve (𝓡 2) F} (hδ : ∀ k, IsCutSystem (δ k))
    (hZ : ∀ k i, Z i ∈ (δ k i).range) : ∃ η, ∀ k, IsTransversePair (δ k) η Z := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  obtain ⟨e, hb, -⟩ := exists_isBandSystem o (hδ k₀).1 (hZ k₀)
    (fun _ => isOpen_univ) fun _ => subset_univ _
  have hp : ∀ _i : Fin n, (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun _ => by norm_num
  choose R _hRO _hRS hRt using fun i => hb.exists_multiple hp
    (fun kj : ι × Fin n => δ kj.1 kj.2) i isOpen_univ univ_nonempty finite_empty
  exact ⟨hb.waves _ R, fun k => ⟨hδ k, hb.isCutSystem_waves o (hδ k₀) _ R,
    fun i j => (hRt j R (k, i) rfl).symm, fun i => ⟨hZ k i, hb.mem_waves _ R i⟩⟩⟩

/-- The parity is symmetric. -/
theorem ParityLaws.comm (hc : ParityLaws o c) (h : IsTransversePair α β Z) :
    c α β Z = c β α Z := by
  obtain ⟨η, hη⟩ := exists_forall_isTransversePair o (δ := ![α, β]) (Z := Z)
    (Fin.forall_fin_two.2 ⟨h.left, h.right⟩)
    (Fin.forall_fin_two.2 ⟨fun i => (h.common i).1, fun i => (h.common i).2⟩)
  have h1 := hc.triangle_all h (hη 1) (hη 0)
  have h2 := hc.triangle_all h.symm (hη 0) (hη 1)
  have key : ∀ a b u v : ZMod 2, a + v = u → b + u = v → a = b := by decide
  exact key _ _ _ _ h1 h2

end FloerAnalysis.MinusParity
