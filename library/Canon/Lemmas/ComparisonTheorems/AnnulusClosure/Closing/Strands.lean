/-
Closed curves that run along strands one after the other.
-/
import Canon.Homfly.ClosedSkein
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Links made of strands that continue each other

Finitely many framed strands, each of which goes on in another one, run together into closed
curves, one for every cycle of the permutation that says which strand follows which.

## Main results

* `ComparisonTheorems.AnnulusClosure.IsStrandSystem.exists_link`: they form a link.
* `ComparisonTheorems.AnnulusClosure.IsStrandSystem.mk_eq`: moving strands make isotopic links.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly Function Filter Topology
open scoped ContDiff

variable {ι W : Type*}

/-- The curve that begins with the strand `e i` and goes on along `e (σ i)`, `e (σ (σ i))` and so
on, each of them run through in one unit of time. -/
def runOn (σ : Equiv.Perm ι) (e : ι → ℝ → W) (i : ι) (s : ℝ) : W :=
  e ((σ ^ ⌊s⌋) i) (Int.fract s)

variable {σ : Equiv.Perm ι}

/-- After `k` units of time the curve runs on like the curve that begins with the strand
`(σ ^ k) i`. -/
theorem runOn_add_int (e : ι → ℝ → W) (i : ι) (s : ℝ) (k : ℤ) :
    runOn σ e i (s + k) = runOn σ e ((σ ^ k) i) s := by
  rw [runOn, runOn, Int.floor_add_intCast, Int.fract_add_intCast, zpow_add, Equiv.Perm.mul_apply]

/-- In the first unit of time the curve runs through its first strand. -/
theorem runOn_of_mem (e : ι → ℝ → W) (i : ι) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    runOn σ e i s = e i s := by
  rw [runOn, Int.floor_eq_zero_iff.2 hs, zpow_zero, Equiv.Perm.one_apply, Int.fract_eq_self.2 hs]

/-- If the end of every strand overlaps with the beginning of the next one, then near each time
the curve is one strand. -/
theorem exists_runOn_eq {δ : ℝ} (hδ : 0 < δ) (s₀ : ℝ) : ∃ ε > 0, ∀ e : ι → ℝ → W,
    (∀ i s, |s| < δ → e i (s + 1) = e (σ i) s) → ∀ i s, |s - s₀| < ε →
      runOn σ e i s = e ((σ ^ ⌊s₀⌋) i) (s - ⌊s₀⌋) := by
  set k := ⌊s₀⌋ with hk
  have hlo : (k : ℝ) ≤ s₀ := Int.floor_le s₀
  have hhi : s₀ < k + 1 := Int.lt_floor_add_one s₀
  have hin : ∀ (e : ι → ℝ → W) i s, (k : ℝ) ≤ s → s < k + 1 →
      runOn σ e i s = e ((σ ^ k) i) (s - k) := fun e i s h1 h2 => by
    rw [runOn, ← Int.self_sub_floor, Int.floor_eq_iff.2 ⟨h1, h2⟩]
  rcases hlo.eq_or_lt with h0 | h0
  · refine ⟨min δ 1, lt_min hδ one_pos, fun e he i s hs => ?_⟩
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hs
    rw [← h0] at h1 h2
    obtain ⟨h3, h4⟩ := abs_lt.1 h2
    rcases le_or_gt (k : ℝ) s with h | h
    · exact hin e i s h (by linarith)
    · have hf : ⌊s⌋ = k - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [runOn, ← Int.self_sub_floor, hf,
        show s - ((k - 1 : ℤ) : ℝ) = s - k + 1 by push_cast; ring, he _ _ h1,
        ← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
  · refine ⟨min (s₀ - k) (k + 1 - s₀), lt_min (by linarith) (by linarith), fun e _ i s hs => ?_⟩
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hs
    exact hin e i s (by linarith [(abs_lt.1 h1).1]) (by linarith [(abs_lt.1 h2).2])

/-- The closed curve that begins with the strand `e i`, run through in one unit of time. -/
def loopOn (σ : Equiv.Perm ι) (e : ι → ℝ → W) (i : ι) (t : ℝ) : W :=
  runOn σ e i (minimalPeriod σ i * t)

section Loops

variable [Finite ι] (σ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every element has a positive period under a permutation of a finite set. -/
theorem minimalPeriod_perm_pos (i : ι) : 0 < minimalPeriod σ i :=
  minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts i)

omit [Finite ι] in
/-- A permutation to the power of the period of an element fixes this element. -/
theorem zpow_minimalPeriod_apply (i : ι) : (σ ^ (minimalPeriod σ i : ℤ)) i = i := by
  rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, iterate_minimalPeriod]

omit [Finite ι] in
/-- The closed curve `loopOn` has period one. -/
theorem periodic_loopOn (e : ι → ℝ → W) (i : ι) : Periodic (loopOn σ e i) 1 := fun t => by
  rw [loopOn, loopOn, mul_add, mul_one, ← Int.cast_natCast, runOn_add_int,
    zpow_minimalPeriod_apply]

variable {σ}

/-- Near each time a closed curve is a strand. -/
theorem exists_loopOn_eq {δ : ℝ} (hδ : 0 < δ) (i : ι) (t₀ : ℝ) : ∃ ε > 0, ∀ e : ι → ℝ → W,
    (∀ i s, |s| < δ → e i (s + 1) = e (σ i) s) → ∀ t, |t - t₀| < ε →
      loopOn σ e i t = e ((σ ^ ⌊minimalPeriod σ i * t₀⌋) i)
        (minimalPeriod σ i * t - ⌊minimalPeriod σ i * t₀⌋) := by
  have hp : (0 : ℝ) < minimalPeriod σ i := Nat.cast_pos.2 (minimalPeriod_perm_pos σ i)
  obtain ⟨ε, hε, h⟩ := exists_runOn_eq (ι := ι) (W := W) (σ := σ) hδ (minimalPeriod σ i * t₀)
  refine ⟨ε / minimalPeriod σ i, by positivity, fun e he t ht => h e he i _ ?_⟩
  rw [← mul_sub, abs_mul, abs_of_pos hp]
  rwa [lt_div_iff₀' hp] at ht

/-- The closed curves move smoothly if the strands do. -/
theorem contDiff_loopOn {δ : ℝ} (hδ : 0 < δ) {e : ℝ → ι → ℝ → V}
    (he : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => e q.1 i q.2)
    (h : ∀ u i s, |s| < δ → e u i (s + 1) = e u (σ i) s) (i : ι) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => loopOn σ (e q.1) i q.2 := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨u₀, t₀⟩
  obtain ⟨ε, hε, hloc⟩ := exists_loopOn_eq (ι := ι) (W := V) (σ := σ) hδ i t₀
  have hev : (fun q : ℝ × ℝ => loopOn σ (e q.1) i q.2) =ᶠ[𝓝 (u₀, t₀)] fun q =>
      e q.1 ((σ ^ ⌊minimalPeriod σ i * t₀⌋) i)
        (minimalPeriod σ i * q.2 - ⌊minimalPeriod σ i * t₀⌋) := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (Metric.ball_mem_nhds t₀ hε)] with q hq
    exact hloc _ (h q.1) _ (by simpa [Real.dist_eq] using hq)
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact ((he _).comp (contDiff_fst.prodMk
    ((contDiff_const.mul contDiff_snd).sub contDiff_const))).contDiffAt

/-- The velocity of a closed curve is that of a strand, run through faster. -/
theorem deriv_loopOn {δ : ℝ} (hδ : 0 < δ) {e : ι → ℝ → V}
    (h : ∀ i s, |s| < δ → e i (s + 1) = e (σ i) s) (i : ι) (t : ℝ) :
    deriv (loopOn σ e i) t = (minimalPeriod σ i : ℝ) •
      deriv (e ((σ ^ ⌊minimalPeriod σ i * t⌋) i)) (Int.fract (minimalPeriod σ i * t)) := by
  obtain ⟨ε, hε, hloc⟩ := exists_loopOn_eq (ι := ι) (W := V) (σ := σ) hδ i t
  have hev : loopOn σ e i =ᶠ[𝓝 t] fun t' => (fun x => e ((σ ^ ⌊minimalPeriod σ i * t⌋) i)
      (x - ⌊minimalPeriod σ i * t⌋)) (minimalPeriod σ i * t') := by
    filter_upwards [Metric.ball_mem_nhds t hε] with t' ht'
    exact hloc e h t' (by simpa [Real.dist_eq] using ht')
  rw [hev.deriv_eq]
  refine (deriv_comp_mul_left (minimalPeriod σ i : ℝ)
    (fun x => e ((σ ^ ⌊minimalPeriod σ i * t⌋) i) (x - ⌊minimalPeriod σ i * t⌋)) t).trans ?_
  rw [deriv_comp_sub_const, Int.self_sub_floor]

end Loops

/-- Framed strands in the thickened surface over `F` that move in time, each of them going on in
another one: the curves `c u i` with the fields `f u i` over the parameters in `[0, 1)`. -/
structure IsStrandSystem (F : Set ℂ) (σ : Equiv.Perm ι)
    (c f : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiff_curve : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2
  contDiff_field : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.1 i q.2
  overlap : ∃ δ > 0, ∀ u i s, |s| < δ → c u i (s + 1) = c u (σ i) s ∧ f u i (s + 1) = f u (σ i) s
  immersed : ∀ u i, ∀ s ∈ Ico (0 : ℝ) 1, deriv (c u i) s ≠ 0 ∧
    ∀ a : ℝ, f u i s ≠ a • deriv (c u i) s
  injective : ∀ u i j, ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1,
    c u i s = c u j s' → i = j ∧ s = s'
  mem_thickening : ∀ u i, ∀ s ∈ Ico (0 : ℝ) 1, c u i s ∈ thickening F

/-- **Strands run together into closed curves.** -/
theorem IsStrandSystem.exists_family [Finite ι] {F : Set ℂ}
    {c f : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsStrandSystem F σ c f) :
    ∃ (N : ℕ) (C D : ℝ → Fin N → ℝ → EuclideanSpace ℝ (Fin 3)),
      (∀ j, ContDiff ℝ ∞ (fun q : ℝ × ℝ => C q.1 j q.2) ∧
        ContDiff ℝ ∞ fun q : ℝ × ℝ => D q.1 j q.2) ∧
      (∀ u, IsSurfaceTangle F ∅ ∅ ⟨0, N, Fin.elim0, fun j => (C u j, D u j)⟩) ∧
      ∀ u, FramedCurves.points ⟨0, N, Fin.elim0, fun j => (C u j, D u j)⟩ =
        ⋃ i, framedPointsOn (c u i) (f u i) (Ico 0 1) := by
  obtain ⟨δ, hδ, hov⟩ := h.overlap
  have hc : ∀ u i s, |s| < δ → c u i (s + 1) = c u (σ i) s := fun u i s hs => (hov u i s hs).1
  have hf : ∀ u i s, |s| < δ → f u i (s + 1) = f u (σ i) s := fun u i s hs => (hov u i s hs).2
  let S := Equiv.Perm.SameCycle.setoid σ
  let r : Fin (Nat.card (Quotient S)) → ι := fun a => ((Finite.equivFin (Quotient S)).symm a).out
  have hr : ∀ i, ∃ a, σ.SameCycle (r a) i := fun i =>
    ⟨Finite.equivFin _ ⟦i⟧, by
      have h1 : σ.SameCycle (⟦i⟧ : Quotient S).out i := Quotient.mk_out (s := S) i
      simpa only [r, Equiv.symm_apply_apply] using h1⟩
  have hr' : ∀ a b, σ.SameCycle (r a) (r b) → a = b := fun a b hab => by
    have h1 : (⟦r a⟧ : Quotient S) = ⟦r b⟧ := Quotient.sound hab
    simpa [r] using h1
  have hp : ∀ i, (0 : ℝ) < minimalPeriod σ i := fun i =>
    Nat.cast_pos.2 (minimalPeriod_perm_pos σ i)
  have hfr : ∀ s : ℝ, Int.fract s ∈ Ico (0 : ℝ) 1 := fun s =>
    ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
  refine ⟨_, fun u a => loopOn σ (c u) (r a), fun u a => loopOn σ (f u) (r a), fun a =>
    ⟨contDiff_loopOn hδ h.contDiff_curve hc _, contDiff_loopOn hδ h.contDiff_field hf _⟩,
    fun u => ⟨fun i => i.elim0, fun a => ?_, fun i => i.elim0, ?_, fun i => i.elim0,
      fun i => i.elim0, fun a t => h.mem_thickening u _ _ (hfr _), by simp, by simp,
      fun i => i.elim0⟩, fun u => ?_⟩
  · have h1 := (contDiff_loopOn hδ h.contDiff_curve hc (r a)).comp
      (contDiff_const (c := u).prodMk contDiff_id)
    have h2 := (contDiff_loopOn hδ h.contDiff_field hf (r a)).comp
      (contDiff_const (c := u).prodMk contDiff_id)
    refine ⟨h1, h2, periodic_loopOn σ _ _, periodic_loopOn σ _ _, fun t => ?_⟩
    obtain ⟨h3, h4⟩ := h.immersed u ((σ ^ ⌊minimalPeriod σ (r a) * t⌋) (r a)) _
      (hfr (minimalPeriod σ (r a) * t))
    simp only [deriv_loopOn hδ (hc u)]
    refine ⟨smul_ne_zero (hp _).ne' h3, fun b hb => h4 (b * minimalPeriod σ (r a)) ?_⟩
    rw [mul_smul]
    exact hb
  · intro a b t ht t' ht' he
    obtain ⟨h1, h2⟩ := h.injective u _ _ _ (hfr _) _ (hfr _) he
    set m := ⌊minimalPeriod σ (r a) * t⌋ with hm
    obtain rfl : a = b := hr' a b ⟨-⌊minimalPeriod σ (r b) * t'⌋ + m, by
      rw [zpow_add, Equiv.Perm.mul_apply, h1, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel,
        zpow_zero, Equiv.Perm.one_apply]⟩
    refine ⟨rfl, ?_⟩
    have hfl : ∀ x ∈ Ico (0 : ℝ) 1, ∃ k : ℕ, k < minimalPeriod σ (r a) ∧
        ⌊minimalPeriod σ (r a) * x⌋ = k := fun x hx => by
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 (mul_nonneg (hp (r a)).le hx.1))
      refine ⟨k, ?_, hk⟩
      have h3 : ⌊minimalPeriod σ (r a) * x⌋ < (minimalPeriod σ (r a) : ℤ) := Int.floor_lt.2 (by
        push_cast
        exact mul_lt_of_lt_one_right (hp _) hx.2)
      rw [hk] at h3
      exact_mod_cast h3
    obtain ⟨k, hk, ek⟩ := hfl t ht
    obtain ⟨k', hk', ek'⟩ := hfl t' ht'
    rw [hm, ek, ek', zpow_natCast, zpow_natCast, ← Equiv.Perm.iterate_eq_pow,
      ← Equiv.Perm.iterate_eq_pow] at h1
    have hkk : k = k' := iterate_injOn_Iio_minimalPeriod hk hk' h1
    refine mul_left_cancel₀ (hp (r a)).ne' ?_
    rw [← Int.floor_add_fract (minimalPeriod σ (r a) * t),
      ← Int.floor_add_fract (minimalPeriod σ (r a) * t'), h2, ek, ek', hkk]
  · have hd : ∀ a t, deriv (loopOn σ (c u) (r a)) t = _ := fun a t => deriv_loopOn hδ (hc u) (r a) t
    ext q
    simp only [FramedCurves.points, iUnion_of_empty, empty_union, mem_iUnion]
    constructor
    · rintro ⟨a, t, -, x, e, b, hx, he, rfl⟩
      refine ⟨(σ ^ ⌊minimalPeriod σ (r a) * t⌋) (r a), _, hfr (minimalPeriod σ (r a) * t),
        x * minimalPeriod σ (r a), e,
        b * minimalPeriod σ (r a), mul_pos hx (hp _), he, ?_⟩
      rw [mul_smul, mul_smul]
      simp only [hd]
      rfl
    · rintro ⟨i, s, hs, x, e, b, hx, he, rfl⟩
      obtain ⟨a, k, hk⟩ := hr i
      have hpt : minimalPeriod σ (r a) * ((minimalPeriod σ (r a) : ℝ)⁻¹ * (s + k)) = s + k :=
        mul_inv_cancel_left₀ (hp _).ne' _
      have hl : ∀ e : ι → ℝ → EuclideanSpace ℝ (Fin 3),
          loopOn σ e (r a) ((minimalPeriod σ (r a) : ℝ)⁻¹ * (s + k)) = e i s := fun e => by
        rw [loopOn, hpt, runOn_add_int, hk, runOn_of_mem _ _ hs]
      refine ⟨a, (minimalPeriod σ (r a) : ℝ)⁻¹ * (s + k), mem_univ _,
        (minimalPeriod σ (r a) : ℝ)⁻¹ * x, e, (minimalPeriod σ (r a) : ℝ)⁻¹ * b,
        mul_pos (inv_pos.2 (hp _)) hx, he, ?_⟩
      have h1 : deriv (loopOn σ (c u) (r a)) ((minimalPeriod σ (r a) : ℝ)⁻¹ * (s + k)) =
          (minimalPeriod σ (r a) : ℝ) • deriv (c u i) s := by
        rw [hd, hpt, Int.floor_add_intCast, Int.fract_add_intCast, Int.floor_eq_zero_iff.2 hs,
          zero_add, hk, Int.fract_eq_self.2 hs]
      simp only [h1, hl, mul_comm _ x, mul_comm _ b, mul_smul, inv_smul_smul₀ (hp (r a)).ne']

variable {F : Set ℂ} {c f : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **Strands form a link.** -/
theorem IsStrandSystem.exists_link [Finite ι] (h : IsStrandSystem F σ c f) (u : ℝ) :
    ∃ L : ClosedLink F, L.1.points = ⋃ i, framedPointsOn (c u i) (f u i) (Ico 0 1) := by
  obtain ⟨N, C, D, -, hS, hP⟩ := h.exists_family
  exact ⟨⟨_, hS u⟩, hP u⟩

/-- **Moving strands form isotopic links.** -/
theorem IsStrandSystem.mk_eq [Finite ι] (h : IsStrandSystem F σ c f) (L L' : ClosedLink F)
    (hL : L.1.points = ⋃ i, framedPointsOn (c 0 i) (f 0 i) (Ico 0 1))
    (hL' : L'.1.points = ⋃ i, framedPointsOn (c 1 i) (f 1 i) (Ico 0 1)) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) L = Quot.mk _ L' := by
  obtain ⟨N, C, D, hs, hS, hP⟩ := h.exists_family
  refine Quot.sound ⟨0, N, fun _ l => l.elim0, fun _ l => l.elim0, C, D, fun l => l.elim0, hs,
    fun u _ => ?_, ?_, ?_⟩
  · convert hS u using 4
  · rw [hL, ← hP]
    congr 4
    exact funext fun l => l.elim0
  · rw [hL', ← hP]
    congr 4
    exact funext fun l => l.elim0

end ComparisonTheorems.AnnulusClosure
