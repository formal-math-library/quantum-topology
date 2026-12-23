/-
The domains of a family and two waves in common bands.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandAdmissible
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.FloerAnalysis.ISO.BandSplit
import Canon.Lemmas.FloerAnalysis.ISO.BandTops
import Canon.Lemmas.FloerAnalysis.ISO.CircleWitness
import Canon.Lemmas.FloerAnalysis.ISO.Step
import Canon.Lemmas.FloerAnalysis.HS.PairData

/-!
# A family and two waves in common bands

Bands sheared along a small wave have that wave as their cores and a nearby wave as graphs of mean
zero.  So a function split along a family and two such waves, with no point on all three, is one
split along the family and one wave plus chains between the waves.  If it is non-negative off a
small set it vanishes as soon as points outside the bands witness the family and one wave and
both signs of the chains are seen off that set.  In particular the triple of a finger is
admissible, and a non-negative domain is determined by one of small support.

## Main results

* `FarFloer.Signs.isBandSystem_shear`: the sheared bands.
* `FarFloer.Signs.exists_split_waves`: the split into a pair and chains between the waves.
* `FarFloer.Signs.eq_zero_of_nonneg_waves_off`, `FarFloer.Signs.eq_zero_of_nonneg_waves`: the
  vanishing.
* `FarFloer.Signs.exists_between_waves_of_margin`: both signs away from the tops.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] {ι : Type*}

/-- **Sheared bands.**  Bands moved along a periodic function and scaled to stay in the strip are
bands. -/
theorem isBandSystem_shear {G : ι → ℝ × ℝ → S} (hG : IsBandSystem G) {g : ℝ → ℝ}
    (hg : Continuous g) (hper : Periodic g (2 * π)) {m : ℝ} (hm : 0 < m)
    (hb : ∀ t, |g t| + m ≤ 1) :
    IsBandSystem fun i p => G i (p.1, g p.1 + m * p.2) := by
  have hmap : ∀ p ∈ bandStrip, (p.1, g p.1 + m * p.2) ∈ bandStrip := fun p hp => by
    refine ⟨mem_univ _, abs_lt.1 ((abs_add_le _ _).trans_lt ?_)⟩
    have h1 : |m * p.2| < m := by
      rw [abs_mul, abs_of_pos hm]
      exact mul_lt_of_lt_one_right hm (abs_lt.2 hp.2)
    linarith [hb p.1]
  refine ⟨fun i => (hG.continuous i).comp (by fun_prop),
    fun i y t => ?_, fun i O hO hOs => ?_, fun i j p q hp hq h => ?_⟩
  · show G i (t + 2 * π, g (t + 2 * π) + m * y) = G i (t, g t + m * y)
    rw [hper t]
    exact hG.periodic i _ t
  · have himg : IsOpen ((fun p : ℝ × ℝ => (p.1, g p.1 + m * p.2)) '' O) := by
      have he : (fun p : ℝ × ℝ => (p.1, g p.1 + m * p.2)) '' O =
          (fun p : ℝ × ℝ => (p.1, (p.2 - g p.1) / m)) ⁻¹' O := by
        refine Set.ext fun x => ⟨?_, fun hx => ⟨_, hx, Prod.ext rfl ?_⟩⟩
        · rintro ⟨p, hp, rfl⟩
          rwa [mem_preimage, add_sub_cancel_left, mul_div_cancel_left₀ _ hm.ne']
        · show g x.1 + m * ((x.2 - g x.1) / m) = x.2
          field_simp
          ring
      exact he ▸ hO.preimage (by fun_prop)
    have := hG.isOpen_image i _ himg (by rintro _ ⟨p, hp, rfl⟩; exact hmap p (hOs hp))
    rwa [image_image] at this
  · obtain ⟨rfl, h₂, k, hk⟩ := hG.eq_of_apply_eq i j _ _ (hmap p hp) (hmap q hq) h
    refine ⟨rfl, ?_, k, hk⟩
    have hgq : g p.1 = g q.1 := by
      rw [show p.1 = q.1 + k * (2 * π) by linarith [hk]]
      exact hper.int_mul k q.1
    simp only [hgq, add_right_inj] at h₂
    exact mul_left_cancel₀ hm.ne' h₂

/-- The indices of three families, as those of a family, cores and graphs. -/
def waveIndex : Option (Option Unit) ≃ Fin 3 where
  toFun
    | none => 0
    | some none => 1
    | some (some _) => 2
  invFun := ![none, some none, some (some ())]
  left_inv i := by
    match i with
    | none => rfl
    | some none => rfl
    | some (some ()) => rfl
  right_inv i := by fin_cases i <;> rfl

variable [ChartedSpace ℂ S] [RiemannSurface S] [PreconnectedSpace S] {d : ℕ}
  {K b Q : Set S} {G : Fin d → ℝ × ℝ → S} {v v' : ℝ × ℝ} {a : Fin d → Circle → S}

omit [PreconnectedSpace S] in
/-- **The split of a function along a family and two waves.**  Let `v'` be near the small wave
`v` and let no point lie on `a` and both waves.  A function split along each of the three against
the others is one split along `a` and the first wave plus, in each band, a multiple of the chain
between the two waves. -/
theorem exists_split_waves (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1 - v.1| + |v'.2 - v.2| < 1 - (|v.1| + |v.2|)) (hne : v ≠ v')
    (ha : CurveFamily.IsCurveFamily a)
    (h3 : circleSet a ∩ circleSet (bandCurve G v) ∩ circleSet (bandCurve G v') = ∅)
    (hfin : (circleSet a ∩ circleSet (bandCurve G v')).Finite) {φ : S → ℤ}
    (hsplit : ∀ i, IsSplit (circleSet (![a, bandCurve G v, bandCurve G v'] i))
      (⋃ j ∈ {j | j ≠ i}, circleSet (![a, bandCurve G v, bandCurve G v'] j)) φ) :
    ∃ (c : Fin d → ℤ) (ψ : S → ℤ), IsSplit (circleSet a) (circleSet (bandCurve G v)) ψ ∧
      (∀ x, (∀ i, x ∉ circleSet (![a, bandCurve G v, bandCurve G v'] i)) →
        (∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ x) → φ x = ψ x) ∧
      ∀ i t z, |z| < 1 → (∀ j, G i (t, z) ∉ circleSet (![a, bandCurve G v, bandCurve G v'] j)) →
        φ (G i (t, z)) = ψ (G i (t, z)) +
          c i * graphWeight (wave v' t - wave v t) (z - wave v t) := by
  classical
  set m : ℝ := 1 - (|v.1| + |v.2|) with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have hG' := isBandSystem_shear hG.isBandSystem (contDiff_wave v).continuous (periodic_wave v) hm0
    fun t => by rw [hm]; linarith [abs_wave_le v t]
  set G' : Fin d → ℝ × ℝ → S := fun i p => G i (p.1, wave v p.1 + m * p.2)
  set u : ℝ × ℝ := ((v'.1 - v.1) / m, (v'.2 - v.2) / m) with hu
  have hu1 : |u.1| + |u.2| < 1 := by
    rw [hu, abs_div, abs_div, abs_of_pos hm0, ← add_div, div_lt_one hm0]
    exact hv'
  have hwu : ∀ t, wave v t + m * wave u t = wave v' t := fun t => by
    simp only [wave, hu]
    field_simp
    ring
  set f : Fin d → Unit → ℝ → ℝ := fun _ _ => wave u with hf
  have hbd : ∀ t, wave u t ∈ Ioo (-1 : ℝ) 1 := fun t =>
    abs_lt.1 ((abs_wave_le u t).trans_lt hu1)
  -- the three sets in the sheared bands
  have hcore : circleSet (bandCurve G v) = bandGraph G' fun _ _ => 0 :=
    iUnion_congr fun i => (hG.range_bandCurve v i).trans
      (congrArg range (funext fun t => by simp [G']))
  have hgraph : circleSet (bandCurve G v') = bandGraph G' fun i => f i () :=
    iUnion_congr fun i => (hG.range_bandCurve v' i).trans
      (congrArg range (funext fun t => by simp [G', hf, hwu]))
  have hwaves : ∀ w : ℝ × ℝ, IsClosed (circleSet (bandCurve G w)) := fun w =>
    isClosed_iUnion_of_finite fun i => by
      rw [hG.range_bandCurve]
      have hper : Periodic (fun t => G i (t, wave w t)) (2 * π) := fun t => by
        show G i (t + 2 * π, wave w (t + 2 * π)) = G i (t, wave w t)
        rw [periodic_wave w t, (hG.isBand i).periodic]
      exact (hper.compact_of_continuous Real.two_pi_pos.ne' ((hG.isBandSystem.continuous i).comp
        (continuous_id.prodMk (contDiff_wave w).continuous))).isClosed
  set C : Option (Option Unit) → Set S :=
    fun o => circleSet (![a, bandCurve G v, bandCurve G v'] (waveIndex o))
  have haC : IsClosed (circleSet a) :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (ha.continuous i)).isClosed
  have hclosed : ∀ o, IsClosed (C o) := fun o =>
    match o with
    | none => haC
    | some none => hwaves v
    | some (some ()) => hwaves v'
  have hC3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → C i ∩ C j ∩ C l = ∅ := fun i j l h₁ h₂ h₃ => by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have key : ∀ r, x ∈ circleSet (![a, bandCurve G v, bandCurve G v'] r) := fun r => by
      have e₁ := waveIndex.injective.ne h₁
      have e₂ := waveIndex.injective.ne h₂
      have e₃ := waveIndex.injective.ne h₃
      rcases (by omega : r = waveIndex i ∨ r = waveIndex j ∨ r = waveIndex l) with rfl | rfl | rfl
      exacts [hx.1.1, hx.1.2, hx.2]
    exact h3.le ⟨⟨key 0, key 1⟩, key 2⟩
  have hφ : IsGraphSplit G' (circleSet a) f φ := by
    refine isGraphSplit_of_forall_isSplit (C := C) rfl hcore (fun _ => hgraph) hclosed hC3
      fun i => ?_
    have he : (⋃ j ∈ {j | j ≠ i}, C j) =
        ⋃ l ∈ {l | l ≠ waveIndex i}, circleSet (![a, bandCurve G v, bandCurve G v'] l) := by
      ext x
      simp only [C, mem_iUnion, mem_ofPred_eq, exists_prop]
      refine ⟨fun ⟨j, hj, hx⟩ => ⟨_, waveIndex.injective.ne hj, hx⟩, fun ⟨l, hl, hx⟩ =>
        ⟨waveIndex.symm l, fun e => hl (by rw [← e, Equiv.apply_symm_apply]), ?_⟩⟩
      rwa [Equiv.apply_symm_apply]
    rw [he]
    exact hsplit _
  have hd : ∀ i j, Dense (clearAngles G' (circleSet a) f i j) := fun i _ => by
    refine FloerAnalysis.dense_clearAngles ?_ ?_ fun l hl => absurd (Subsingleton.elim l _) hl
    · refine Countable.mono (fun θ hθ => mem_iUnion₂.2 ⟨G' i (θ, wave u θ), ⟨hθ, ?_⟩, rfl⟩)
        (hfin.countable.biUnion (t := fun x _ => {θ | G' i (θ, wave u θ) = x}) fun x _ => ?_)
      · rcases eq_empty_or_nonempty {θ | G' i (θ, wave u θ) = x} with he | ⟨θ₀, hθ₀⟩
        · exact he ▸ countable_empty
        refine (countable_range fun k : ℤ => θ₀ + k * (2 * π)).mono fun θ hθ => ?_
        obtain ⟨-, -, k, hk⟩ := hG'.eq_of_apply_eq i i _ _ ⟨mem_univ _, hbd θ⟩
          ⟨mem_univ _, hbd θ₀⟩ ((hθ : G' i (θ, wave u θ) = x).trans hθ₀.symm)
        exact ⟨k, by simp only at hk ⊢; linarith⟩
      · rw [hgraph]
        exact mem_iUnion.2 ⟨i, θ, rfl⟩
    · obtain ⟨ψ, hψ⟩ := exists_phase (v := u) fun h => hne <| by
        simp only [hu, Prod.ext_iff, div_eq_zero_iff, hm0.ne', or_false, Prod.fst_zero,
          Prod.snd_zero, sub_eq_zero] at h
        exact Prod.ext h.1.symm h.2.symm
      refine (countable_range fun k : ℤ => ψ + k * π).mono fun θ hθ => ?_
      obtain ⟨k, hk⟩ := (hψ θ).1 (hθ : wave u θ = 0)
      exact ⟨k, hk.symm⟩
  obtain ⟨c, ψ, hψ, hφψ⟩ := exists_isSplit_sub_bandWeight hG'
    (fun _ _ => (contDiff_wave u).continuous) (fun _ _ => periodic_wave u) (fun _ _ => hbd) haC
    (dense_compl_iUnion_range ha) hφ hd
  rw [← hcore] at hψ hφψ
  have hval : ∀ x, (∀ i, x ∉ circleSet (![a, bandCurve G v, bandCurve G v'] i)) →
      φ x = ψ x + ∑ i, c i () * bandWeight G' i (wave u) x := fun x hx => by
    have h := hφψ x (hx 0) (hx 1) fun _ => hgraph ▸ hx 2
    simpa [hf] using h
  have hstrip : ∀ t z, |z - wave v t| < m → |z| < 1 := fun t z h => by
    linarith [abs_wave_le v t, abs_sub_abs_le_abs_sub z (wave v t), hm]
  refine ⟨fun i => c i (), ψ, hψ, fun x hx hout => ?_, fun i t z hz hx => ?_⟩
  · rw [hval x hx, Finset.sum_eq_zero fun i _ => ?_, add_zero]
    rw [bandWeight, dif_neg, mul_zero]
    rintro ⟨q, hq, rfl⟩
    refine hout i (q.1, wave v q.1 + m * q.2) (hstrip q.1 _ ?_) rfl
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hm0]
    exact mul_lt_of_lt_one_right hm0 (abs_lt.2 hq.2)
  rw [hval _ hx]
  congr 1
  rcases lt_or_ge |z - wave v t| m with hin | hin
  · have hp : ((t, (z - wave v t) / m) : ℝ × ℝ) ∈ bandStrip := ⟨mem_univ _, abs_lt.1 (by
      rw [abs_div, abs_of_pos hm0, div_lt_one hm0]; exact hin)⟩
    have e : G' i (t, (z - wave v t) / m) = G i (t, z) := by
      show G i (t, wave v t + m * ((z - wave v t) / m)) = _
      rw [mul_div_cancel₀ _ hm0.ne', add_sub_cancel]
    rw [← e, Finset.sum_eq_single i (fun l _ hl => by
        rw [hG'.bandWeight_apply_of_ne hl hp, mul_zero]) fun h => absurd (Finset.mem_univ i) h,
      hG'.bandWeight_apply (periodic_wave u) hp,
      show wave v' t - wave v t = m * wave u t from by linarith [hwu t]]
    simp only [graphWeight]
    congr 2 <;> refine if_congr ?_ rfl rfl
    · rw [div_lt_iff₀ hm0, mul_comm]
    · rw [div_lt_iff₀ hm0, zero_mul]
  · have hlt : |wave v' t - wave v t| < m := by
      rw [show wave v' t - wave v t = m * wave u t from by linarith [hwu t], abs_mul,
        abs_of_pos hm0]
      exact mul_lt_of_lt_one_right hm0 (abs_lt.2 (hbd t))
    rw [Finset.sum_eq_zero fun l _ => ?_, graphWeight, eq_comm, mul_eq_zero]
    · right
      obtain ⟨h1, h2⟩ := abs_lt.1 hlt
      rcases le_abs'.1 hin with h | h
      · rw [if_pos (by linarith), if_pos (by linarith), sub_self]
      · rw [if_neg (by linarith), if_neg (by linarith), sub_self]
    · rw [bandWeight, dif_neg, mul_zero]
      rintro ⟨q, hq, e⟩
      have hq1 : |q.2| < 1 := abs_lt.2 hq.2
      have hq' : |wave v q.1 + m * q.2 - wave v q.1| < m := by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hm0]
        exact mul_lt_of_lt_one_right hm0 hq1
      obtain ⟨-, h2, k, hk⟩ := hG.isBandSystem.eq_of_apply_eq l i (q.1, wave v q.1 + m * q.2) (t, z)
        ⟨mem_univ _, abs_lt.1 (hstrip q.1 _ hq')⟩ ⟨mem_univ _, abs_lt.1 hz⟩ e
      simp only at h2 hk
      have ht : wave v q.1 = wave v t := by
        rw [show q.1 = t + k * (2 * π) by linarith]
        exact (periodic_wave v).int_mul k t
      rw [← h2, ← ht] at hin
      linarith

/-- **A family and two waves, off a set.**  Let `v'` be near the small wave `v`, let no point lie
on `a` and both waves, and let each band have, off `a` and `E`, a point between the waves where
the first is the lower and one where it is the upper.  A function split along each of the three
against the others that is zero at the base points and non-negative off `E` vanishes off them
when points outside the bands and `E` witness `a` and the first wave. -/
theorem eq_zero_of_nonneg_waves_off (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1 - v.1| + |v'.2 - v.2| < 1 - (|v.1| + |v.2|)) (hne : v ≠ v')
    (ha : CurveFamily.IsCurveFamily a)
    (h3 : circleSet a ∩ circleSet (bandCurve G v) ∩ circleSet (bandCurve G v') = ∅)
    (hfin : (circleSet a ∩ circleSet (bandCurve G v')).Finite)
    (hX : ∀ p ∈ circleSet a ∩ circleSet (bandCurve G v),
      ∃ ch, IsCrossingChart univ (circleSet a) (circleSet (bandCurve G v)) p ch)
    (hbQ : b ∪ Q ⊆ K) (hb0 : b.Nonempty) (hW : IsCircleWitness b Q a (bandCurve G v))
    {φ : S → ℤ}
    (hsplit : ∀ i, IsSplit (circleSet (![a, bandCurve G v, bandCurve G v'] i))
      (⋃ j ∈ {j | j ≠ i}, circleSet (![a, bandCurve G v, bandCurve G v'] j)) φ)
    (hb : ∀ y ∈ b, φ y = 0) {E : Set S} (hEQ : Disjoint Q E)
    (hpos : ∀ p, (∀ i, p ∉ circleSet (![a, bandCurve G v, bandCurve G v'] i)) → p ∉ E → 0 ≤ φ p)
    (htest : ∀ i, (∃ t z, wave v t < z ∧ z < wave v' t ∧ G i (t, z) ∉ circleSet a ∪ E) ∧
      ∃ t z, wave v' t < z ∧ z < wave v t ∧ G i (t, z) ∉ circleSet a ∪ E)
    {p : S} (hp : ∀ i, p ∉ circleSet (![a, bandCurve G v, bandCurve G v'] i)) : φ p = 0 := by
  obtain ⟨c, ψ, hψ, hout, hin⟩ := exists_split_waves hG hv hv' hne ha h3 hfin hsplit
  have hv1 : |v'.1| + |v'.2| < 1 := by
    linarith [abs_sub_abs_le_abs_sub v'.1 v.1, abs_sub_abs_le_abs_sub v'.2 v.2]
  have hwbd : ∀ {w : ℝ × ℝ}, |w.1| + |w.2| < 1 → ∀ t, |wave w t| < 1 := fun h t =>
    (abs_wave_le _ t).trans_lt h
  have hoffK : ∀ y ∈ b ∪ Q, (∀ i, y ∉ circleSet (![a, bandCurve G v, bandCurve G v'] i)) ∧
      φ y = ψ y := fun y hy => by
    have hK : ∀ i (q : ℝ × ℝ), |q.2| < 1 → G i q ≠ y := fun i q hq e =>
      hG.notMem i q hq (e ▸ hbQ hy)
    have hoff : ∀ i, y ∉ circleSet (![a, bandCurve G v, bandCurve G v'] i) := by
      have hw : ∀ {w : ℝ × ℝ}, |w.1| + |w.2| < 1 → y ∉ circleSet (bandCurve G w) := fun h hm => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        rw [hG.range_bandCurve] at hj
        obtain ⟨t, rfl⟩ := hj
        exact hK j (t, _) (hwbd h t) rfl
      intro i
      fin_cases i
      exacts [fun h => disjoint_left.1 hW.1 hy (Or.inl h), hw hv, hw hv1]
    exact ⟨hoff, hout y hoff hK⟩
  have hψ0 : ∀ {x}, x ∉ circleSet a ∪ circleSet (bandCurve G v) → ψ x = 0 := fun hx =>
    hW.split_eq_zero hb0 hX hψ (fun y hy => (hoffK y (Or.inl hy)).2 ▸ hb y hy)
      (fun q hq => (hoffK q (Or.inr hq)).2 ▸ hpos q (hoffK q (Or.inr hq)).1
        (disjoint_left.1 hEQ hq)) hx
  -- the sign at a point between the waves
  have hside : ∀ i t z, |z| < 1 → z ≠ wave v t → z ≠ wave v' t → G i (t, z) ∉ circleSet a ∪ E →
      0 ≤ c i * graphWeight (wave v' t - wave v t) (z - wave v t) := fun i t z hz h1 h2 hm => by
    have hw : ∀ {w : ℝ × ℝ}, |w.1| + |w.2| < 1 → z ≠ wave w t →
        G i (t, z) ∉ circleSet (bandCurve G w) := fun {w} hw hne hm => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      rw [hG.range_bandCurve] at hj
      obtain ⟨s, hs⟩ := hj
      obtain ⟨-, e, k, hk⟩ := hG.isBandSystem.eq_of_apply_eq j i (s, wave w s) (t, z)
        ⟨mem_univ _, abs_lt.1 (hwbd hw s)⟩ ⟨mem_univ _, abs_lt.1 hz⟩ hs
      simp only at e hk
      rw [show s = t + k * (2 * π) by linarith, (periodic_wave w).int_mul k t] at e
      exact hne e.symm
    have hoff : ∀ j, G i (t, z) ∉ circleSet (![a, bandCurve G v, bandCurve G v'] j) := by
      intro j
      fin_cases j
      exacts [fun h => hm (Or.inl h), hw hv h1, hw hv1 h2]
    have := hpos _ hoff fun h => hm (Or.inr h)
    rwa [hin i t z hz hoff, hψ0 fun h => h.elim (hoff 0) (hoff 1), zero_add] at this
  have hc : ∀ i, c i = 0 := fun i => by
    obtain ⟨⟨t, z, h1, h2, hm⟩, s, y, h3, h4, hm'⟩ := htest i
    have hz : |z| < 1 := abs_lt.2 ⟨by linarith [(abs_lt.1 (hwbd hv t)).1],
      by linarith [(abs_lt.1 (hwbd hv1 t)).2]⟩
    have hy : |y| < 1 := abs_lt.2 ⟨by linarith [(abs_lt.1 (hwbd hv1 s)).1],
      by linarith [(abs_lt.1 (hwbd hv s)).2]⟩
    have e1 := hside i t z hz h1.ne' h2.ne hm
    have e2 := hside i s y hy h4.ne h3.ne' hm'
    rw [graphWeight, if_pos (by linarith), if_neg (by linarith)] at e1
    rw [graphWeight, if_neg (by linarith), if_pos (by linarith)] at e2
    linarith
  by_cases hb' : ∃ i, ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G i q = p
  · obtain ⟨i, ⟨t, z⟩, hz, rfl⟩ := hb'
    rw [hin i t z hz hp, hψ0 fun h => h.elim (hp 0) (hp 1), hc i, zero_mul, add_zero]
  · push Not at hb'
    rw [hout p hp hb', hψ0 fun h => h.elim (hp 0) (hp 1)]

/-- **A family and two waves.**  Let `v'` be near the small wave `v` and let no point lie on `a`
and both waves.  A function split along each of the three against the others that is zero at the
base points and nowhere negative vanishes off them when points outside the bands witness `a` and
the first wave. -/
theorem eq_zero_of_nonneg_waves (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1 - v.1| + |v'.2 - v.2| < 1 - (|v.1| + |v.2|)) (hne : v ≠ v')
    (ha : CurveFamily.IsCurveFamily a)
    (h3 : circleSet a ∩ circleSet (bandCurve G v) ∩ circleSet (bandCurve G v') = ∅)
    (hfin : (circleSet a ∩ circleSet (bandCurve G v')).Finite)
    (hX : ∀ p ∈ circleSet a ∩ circleSet (bandCurve G v),
      ∃ ch, IsCrossingChart univ (circleSet a) (circleSet (bandCurve G v)) p ch)
    (hbQ : b ∪ Q ⊆ K) (hb0 : b.Nonempty) (hW : IsCircleWitness b Q a (bandCurve G v))
    {φ : S → ℤ}
    (hsplit : ∀ i, IsSplit (circleSet (![a, bandCurve G v, bandCurve G v'] i))
      (⋃ j ∈ {j | j ≠ i}, circleSet (![a, bandCurve G v, bandCurve G v'] j)) φ)
    (hb : ∀ y ∈ b, φ y = 0)
    (hpos : ∀ p, (∀ i, p ∉ circleSet (![a, bandCurve G v, bandCurve G v'] i)) → 0 ≤ φ p)
    {p : S} (hp : ∀ i, p ∉ circleSet (![a, bandCurve G v, bandCurve G v'] i)) : φ p = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, wave (v' - v) t ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := hall 0
    have h2 := hall (π / 2)
    simp [wave] at h1 h2
    exact hne (Prod.ext (by linarith) (by linarith))
  have hanti : wave (v' - v) (t + π) = -wave (v' - v) t := by simp [wave]; ring
  refine eq_zero_of_nonneg_waves_off hG hv hv' hne ha h3 hfin hX hbQ hb0 hW hsplit hb
    (disjoint_empty _) (fun q hq _ => hpos q hq) (fun i => ?_) hp
  have hv1 : |v'.1| + |v'.2| < 1 := by
    linarith [abs_sub_abs_le_abs_sub v'.1 v.1, abs_sub_abs_le_abs_sub v'.2 v.2]
  simp only [union_empty]
  have key : ∀ {w w' : ℝ × ℝ}, |w.1| + |w.2| < 1 → |w'.1| + |w'.2| < 1 → ∀ t, wave w t < wave w' t →
      ∃ s y, wave w s < y ∧ y < wave w' s ∧ G i (s, y) ∉ circleSet a := fun {w w'} hw hw' t ht => by
    set μ := (wave w t + wave w' t) / 2
    set O : Set (ℝ × ℝ) := {q | wave w q.1 < q.2 ∧ q.2 < wave w' q.1}
    have hO : IsOpen O := ((isOpen_lt ((contDiff_wave w).continuous.comp continuous_fst)
      continuous_snd).inter (isOpen_lt continuous_snd
        ((contDiff_wave w').continuous.comp continuous_fst)))
    have hopen := hG.isBandSystem.isOpen_image i O hO fun q hq =>
      ⟨mem_univ _, by linarith [(abs_lt.1 ((abs_wave_le w q.1).trans_lt hw)).1, hq.1],
        by linarith [(abs_lt.1 ((abs_wave_le w' q.1).trans_lt hw')).2, hq.2]⟩
    obtain ⟨_, ⟨⟨s, y⟩, hs, rfl⟩, hsa⟩ := (dense_compl_iUnion_range ha).inter_open_nonempty _
      hopen ⟨_, (t, μ), ⟨by simp only [μ]; linarith, by simp only [μ]; linarith⟩, rfl⟩
    exact ⟨s, y, hs.1, hs.2, hsa⟩
  rw [wave_sub] at ht hanti
  rw [wave_sub] at hanti
  rcases lt_or_gt_of_ne ht with h | h
  · exact ⟨key hv hv1 (t + π) (by linarith), key hv1 hv t (by linarith)⟩
  · exact ⟨key hv hv1 t (by linarith), key hv1 hv (t + π) (by linarith)⟩

omit [PreconnectedSpace S] in
/-- **Both signs away from the tops.**  A set within the bands that keeps a margin from the angles
opposite to the tops of two waves leaves, in each band, points off `a` between the waves where
the first is the lower and where it is the upper. -/
theorem exists_between_waves_of_margin (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v') (ha : CurveFamily.IsCurveFamily a) {E : Set S}
    {ε : ℝ} (hε : 0 < ε)
    (hE : E ⊆ ⋃ j, G j '' {q | |q.2| < 1 ∧ ε - 1 < Real.cos (q.1 - topAngle G v v' j)})
      (i : Fin d) :
    (∃ t z, wave v t < z ∧ z < wave v' t ∧ G i (t, z) ∉ circleSet a ∪ E) ∧
      ∃ t z, wave v' t < z ∧ z < wave v t ∧ G i (t, z) ∉ circleSet a ∪ E := by
  classical
  set θ := topAngle G v v' i
  -- near the angle opposite to the top the difference of the waves takes both signs
  obtain ⟨η, hη, hηε⟩ := Metric.continuousAt_iff.1
    (Real.continuous_cos.continuousAt (x := π)) ε hε
  set σ := min (η / 2) (π / 2) with hσ
  have hσ0 : 0 < σ := lt_min (half_pos hη) Real.pi_div_two_pos
  have hcos : ∀ δ, |δ| ≤ σ → Real.cos (θ + π + δ - θ) < ε - 1 := fun δ hδ => by
    have h := hηε (x := π + δ) (by
      rw [Real.dist_eq, add_sub_cancel_left]
      linarith [min_le_left (η / 2) (π / 2)])
    rw [Real.dist_eq, Real.cos_pi, abs_lt] at h
    rw [show θ + π + δ - θ = π + δ by ring]
    linarith [h.2]
  have hN := waveNorm_pos hne
  have hsin : 0 < Real.sin σ :=
    Real.sin_pos_of_pos_of_lt_pi hσ0 (by linarith [min_le_right (η / 2) (π / 2), Real.pi_pos])
  obtain ⟨hup, hdown⟩ : (∃ δ, |δ| ≤ σ ∧ 0 < wave v' (θ + π + δ) - wave v (θ + π + δ)) ∧
      ∃ δ, |δ| ≤ σ ∧ wave v' (θ + π + δ) - wave v (θ + π + δ) < 0 := by
    have hval : ∀ δ, wave v' (θ + π + δ) - wave v (θ + π + δ) =
        (if IsPositiveAt (G i) 0 then -1 else 1) * (waveNorm v v' * Real.sin δ) := fun δ => by
      rw [wave_sub_eq_sin]
      simp only [θ, topAngle]
      split_ifs
      · rw [show waveArg v v' + 0 + π + δ - waveArg v v' = δ + π by ring, Real.sin_add_pi]
        ring
      · rw [show waveArg v v' + π + π + δ - waveArg v v' = δ + 2 * π by ring, Real.sin_add_two_pi]
        ring
    have h := mul_pos hN hsin
    have habs : |σ| ≤ σ ∧ |(-σ)| ≤ σ := ⟨(abs_of_pos hσ0).le, (by rw [abs_neg, abs_of_pos hσ0])⟩
    by_cases hp : IsPositiveAt (G i) 0
    · refine ⟨⟨-σ, habs.2, ?_⟩, σ, habs.1, ?_⟩ <;> simp [hval, hp, h]
    · refine ⟨⟨σ, habs.1, ?_⟩, -σ, habs.2, ?_⟩ <;> simp [hval, hp, h]
  have key : ∀ {w w' : ℝ × ℝ}, |w.1| + |w.2| < 1 → |w'.1| + |w'.2| < 1 →
      ∀ δ, |δ| ≤ σ → wave w (θ + π + δ) < wave w' (θ + π + δ) →
      ∃ t z, wave w t < z ∧ z < wave w' t ∧ G i (t, z) ∉ circleSet a ∪ E := by
    intro w w' hw hw' δ hδ hlt
    set O : Set (ℝ × ℝ) :=
      {q | wave w q.1 < q.2 ∧ q.2 < wave w' q.1 ∧ Real.cos (q.1 - θ) < ε - 1}
    have hO : IsOpen O := (isOpen_lt ((contDiff_wave w).continuous.comp continuous_fst)
      continuous_snd).inter ((isOpen_lt continuous_snd
        ((contDiff_wave w').continuous.comp continuous_fst)).inter
          (isOpen_lt (Real.continuous_cos.comp (continuous_fst.sub continuous_const))
            continuous_const))
    have hOs : ∀ q ∈ O, |q.2| < 1 := fun q hq => abs_lt.2
      ⟨by linarith [(abs_lt.1 ((abs_wave_le w q.1).trans_lt hw)).1, hq.1],
        by linarith [(abs_lt.1 ((abs_wave_le w' q.1).trans_lt hw')).2, hq.2.1]⟩
    obtain ⟨_, ⟨⟨t, z⟩, hq, rfl⟩, hta⟩ :=
      (dense_compl_iUnion_range ha).inter_open_nonempty _
        (hG.isBandSystem.isOpen_image i O hO fun q hq => ⟨mem_univ _, abs_lt.1 (hOs q hq)⟩)
        ⟨_, (θ + π + δ, (wave w (θ + π + δ) + wave w' (θ + π + δ)) / 2),
          ⟨by linarith, by linarith, hcos δ hδ⟩, rfl⟩
    refine ⟨t, z, hq.1, hq.2.1, fun h => h.elim hta fun hm => ?_⟩
    obtain ⟨j, q, hq', e⟩ := mem_iUnion.1 (hE hm)
    obtain ⟨rfl, -, k, hk⟩ := hG.isBandSystem.eq_of_apply_eq j i q (t, z)
      ⟨mem_univ _, abs_lt.1 hq'.1⟩ ⟨mem_univ _, abs_lt.1 (hOs _ hq)⟩ e
    have hc : Real.cos (q.1 - θ) = Real.cos (t - θ) := by
      rw [show q.1 - θ = t - θ + k * (2 * π) by linarith, Real.cos_add_int_mul_two_pi]
    linarith [hq'.2, hq.2.2]
  obtain ⟨δ, hδ, hp⟩ := hup
  obtain ⟨δ', hδ', hm⟩ := hdown
  exact ⟨key hv hv' δ hδ (by linarith), key hv' hv δ' hδ' (by linarith)⟩

end FarFloer.Signs

end
