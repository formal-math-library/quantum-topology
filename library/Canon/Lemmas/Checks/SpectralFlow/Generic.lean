/-
Almost every shift of a differentiable path of self-adjoint operators is transversal to zero.
-/
import Canon.Lemmas.Checks.SpectralFlow.Shift
import Canon.Lemmas.Checks.SpectralFlow.TrialSpace
import Canon.Lemmas.SpectralFlow.CompactResolvent.Range
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Transversality is generic

Let `T` be a differentiable path of self-adjoint operators with compact resolvent.  If an
eigenvector of `T t` for `c` is carried by the derivative into the orthogonal complement of the
eigenspace, a correction of first order shows that the distance from `c` to the spectrum of `T s` is
`o(|s - t|)`.  Such `c` are covered by few short intervals around the eigenvalues at the points of
a fine grid, so they form a null set.

## Main results

* `Checks.CrossingSum.exists_eigenvalue_near`: an approximate eigenvector gives an eigenvalue.
* `Checks.CrossingSum.ae_transversal`: almost every level is crossed transversally.
-/

open Module Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Checks.CrossingSum

open SpectralFlow SpectralFlow.CompactResolvent

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j S : X →L[ℝ] 𝓗}

/-- An approximate eigenvector for `c` gives an eigenvalue near `c`. -/
theorem exists_eigenvalue_near (h : CompactResolvent j S) {c d : ℝ} {u : X}
    (hu : ‖S u - c • j u‖ < d * ‖j u‖) :
    ∃ μ : ℝ, ¬ Function.Injective (S - μ • j) ∧ |μ - c| < d := by
  by_contra hcon
  push Not at hcon
  have hd : 0 < d := by
    by_contra h0
    exact absurd hu (not_lt.2 ((mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) (norm_nonneg _)).trans
      (norm_nonneg _)))
  have hne : ∀ (b : X) (μ : ℝ), b ≠ 0 → S b = μ • j b → ¬ Function.Injective (S - μ • j) :=
    fun b μ hb0 hb hinj => injective_sub_smul_iff.1 hinj ⟨b, hb0, hb⟩
  have hinj : Function.Injective (S - c • j) := by
    by_contra h0
    exact absurd (hcon c h0) (not_le.2 (by simpa using hd))
  refine absurd (le_norm_sub_of_orthogonal h (s := ∅) hd hinj
    (fun b μ hb0 hb _ => hcon μ (hne b μ hb0 hb)) (a := u) ?_) (not_le.2 hu)
  exact mem_orthogonal_spectralSubspace h fun _ _ hμ => absurd hμ (notMem_empty _)

/-- The number of distinct eigenvalues in a window is at most the number counted with
multiplicity. -/
theorem ncard_le_eigenCount (h : CompactResolvent j S) {x y : ℝ} {F : Finset ℝ}
    (hF : ∀ μ ∈ F, μ ∈ Icc x y ∧ ¬ Function.Injective (S - μ • j)) :
    F.card ≤ eigenCount (toPMap j S) (Icc x y) := by
  classical
  have := h.finiteDimensional_spectralSubspace x y
  have hv : ∀ μ : F, ∃ v, v ∈ eigenspace (toPMap j S) μ ∧ v ≠ 0 := fun μ =>
    (Submodule.ne_bot_iff _).1 fun h0 =>
      (hF μ μ.2).2 ((eigenspace_toPMap_eq_bot_iff h.injective).1 h0)
  choose v hv1 hv2 using hv
  have hli : LinearIndependent ℝ v :=
    ((iSupIndep_eigenspace (toPMap j S)).comp Subtype.val_injective).linearIndependent
      (fun μ : F => eigenspace (toPMap j S) μ) hv1 hv2
  have hli' : LinearIndependent ℝ (fun μ : F =>
      (⟨v μ, eigenspace_le_spectralSubspace _ (hF μ μ.2).1 (hv1 μ)⟩ :
        spectralSubspace (toPMap j S) (Icc x y))) :=
    LinearIndependent.of_comp (spectralSubspace (toPMap j S) (Icc x y)).subtype hli
  have := hli'.fintype_card_le_finrank
  rwa [Fintype.card_coe] at this

variable {T T' : ℝ → X →L[ℝ] 𝓗} {a b : ℝ}

/-- Over a compact interval the number of eigenvalues in a window is bounded. -/
theorem exists_card_le (hcont : ContinuousOn T (Icc a b))
    (hreg : ∀ t ∈ Icc a b, CompactResolvent j (T t)) (R : ℝ) :
    ∃ M : ℕ, ∀ t ∈ Icc a b, ∀ F : Finset ℝ,
      (∀ μ ∈ F, μ ∈ Icc (-R) R ∧ ¬ Function.Injective (T t - μ • j)) → F.card ≤ M := by
  refine isCompact_Icc.induction_on (p := fun s => ∃ M : ℕ, ∀ t ∈ s, ∀ F : Finset ℝ,
    (∀ μ ∈ F, μ ∈ Icc (-R) R ∧ ¬ Function.Injective (T t - μ • j)) → F.card ≤ M)
    ⟨0, fun t ht => absurd ht (notMem_empty t)⟩
    (fun s s' hs ⟨M, hM⟩ => ⟨M, fun t ht => hM t (hs ht)⟩)
    (fun s s' ⟨M, hM⟩ ⟨M', hM'⟩ => ⟨max M M', fun t ht F hF => ht.elim
      (fun h => (hM t h F hF).trans (le_max_left _ _))
      fun h => (hM' t h F hF).trans (le_max_right _ _)⟩) fun t ht => ?_
  obtain ⟨r, hr, hrn⟩ := (Icc_infinite (by linarith : |R| + 1 < |R| + 2)).exists_notMem_finite
    (((hreg t ht).finite_eigenvalues (|R| + 1) (|R| + 2)).union
      (((hreg t ht).finite_eigenvalues (-(|R| + 2)) (-(|R| + 1))).image fun μ => -μ))
  simp only [mem_union, mem_image, not_or, not_exists, not_and] at hrn
  have h1 : Function.Injective (T t - r • j) := not_not.1 fun hn => hrn.1 ⟨hr, hn⟩
  have h2 : Function.Injective (T t - (-r) • j) := not_not.1 fun hn =>
    hrn.2 (-r) ⟨⟨by linarith [hr.2], by linarith [hr.1]⟩, hn⟩ (neg_neg r)
  refine ⟨{s | s ∈ Icc a b ∧ eigenCount (toPMap j (T s)) (Icc (-r) r) =
    eigenCount (toPMap j (T t)) (Icc (-r) r)}, ?_, eigenCount (toPMap j (T t)) (Icc (-r) r), ?_⟩
  · filter_upwards [self_mem_nhdsWithin, (hreg t ht).eventually_eigenCount_eq (hcont t ht)
      (eventually_nhdsWithin_of_forall hreg) h2 h1] with s hs hs' using ⟨hs, hs'⟩
  · rintro s ⟨hs, hs'⟩ F hF
    rw [← hs']
    refine ncard_le_eigenCount (hreg s hs) fun μ hμ => ⟨⟨?_, ?_⟩, (hF μ hμ).2⟩
    · linarith [(hF μ hμ).1.1, hr.1, le_abs_self R]
    · linarith [(hF μ hμ).1.2, hr.1, le_abs_self R]

/-- If the derivative carries an eigenvector for `c` into the orthogonal complement of the
eigenspace, the nearby operators have eigenvalues within `o(|s - t|)` of `c`. -/
theorem eventually_exists_eigenvalue {t : ℝ} (ht : t ∈ Icc a b) {B : X →L[ℝ] 𝓗}
    (hT : HasDerivWithinAt T B (Icc a b) t) (hreg : ∀ t ∈ Icc a b, CompactResolvent j (T t))
    {c : ℝ} {v : X} (hv0 : v ≠ 0) (hv : T t v = c • j v)
    (hB : ∀ w, T t w = c • j w → ⟪B v, j w⟫ = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in 𝓝[Icc a b] t, ∃ μ : ℝ, ¬ Function.Injective (T s - μ • j) ∧ |μ - c| ≤ η * |s - t| := by
  have hjv : 0 < ‖j v‖ := norm_pos_iff.2 fun h0 =>
    hv0 ((hreg t ht).injective (h0.trans (map_zero j).symm))
  have hker : ∀ w, (T t + (-c) • j) w = 0 ↔ T t w = c • j w := fun w => by
    rw [_root_.add_apply, _root_.smul_apply, neg_smul, ← sub_eq_add_neg, sub_eq_zero]
  obtain ⟨w, hw, -⟩ := exists_apply_eq (add_smul (hreg t ht) (-c)) (y := -B v) fun z hz => by
    rw [inner_neg_right, real_inner_comm, hB z ((hker z).1 hz), neg_zero]
  have hw' : T t w - c • j w = -B v := by
    rw [← hw, _root_.add_apply, _root_.smul_apply, neg_smul, sub_eq_add_neg]
  have hcont : Tendsto T (𝓝[Icc a b] t) (𝓝 (T t)) := hT.continuousWithinAt
  have hs0 : Tendsto (fun s : ℝ => s - t) (𝓝[Icc a b] t) (𝓝 0) := by
    have : Tendsto (fun s => s - t) (𝓝 t) (𝓝 (t - t)) :=
      (continuous_id.sub continuous_const).tendsto t
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- three small quantities
  have h1 : ∀ᶠ s in 𝓝[Icc a b] t,
      ‖T s - T t - (s - t) • B‖ ≤ η * ‖j v‖ / (8 * (‖v‖ + 1)) * ‖s - t‖ :=
    hT.isLittleO.def (by positivity)
  have h2 : ∀ᶠ s in 𝓝[Icc a b] t, ‖T s - T t‖ < η * ‖j v‖ / (8 * (‖w‖ + 1)) := by
    have h3 := (hcont.sub_const (T t)).norm
    rw [sub_self, norm_zero] at h3
    exact h3.eventually (gt_mem_nhds (by positivity))
  have h3 : ∀ᶠ s in 𝓝[Icc a b] t, ‖j v‖ / 2 < ‖j (v + (s - t) • w)‖ := by
    have h4 : Tendsto (fun s : ℝ => ‖j (v + (s - t) • w)‖) (𝓝[Icc a b] t)
        (𝓝 ‖j (v + (0 : ℝ) • w)‖) :=
      ((j.continuous.tendsto _).comp ((hs0.smul_const w).const_add v)).norm
    rw [zero_smul, add_zero] at h4
    exact h4.eventually (lt_mem_nhds (by linarith))
  filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with s h4 h5 h6 hs
  rcases eq_or_ne s t with rfl | hst
  · exact ⟨c, fun hinj => injective_sub_smul_iff.1 hinj ⟨v, hv0, hv⟩, by simp⟩
  have hst' : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hst)
  obtain ⟨μ, hμ, hμc⟩ := exists_eigenvalue_near (hreg s hs) (c := c) (d := η * |s - t|)
    (u := v + (s - t) • w) <| by
      have h7 : T s (v + (s - t) • w) - c • j (v + (s - t) • w) =
          (T s - T t - (s - t) • B) v + (s - t) • (T s - T t) w := by
        have h8 : (s - t) • (T t w - c • j w) = (s - t) • (-B v) := by rw [hw']
        simp only [map_add, map_smul, _root_.sub_apply, _root_.smul_apply, smul_add, smul_sub, hv,
          smul_neg] at h8 ⊢
        rw [sub_eq_iff_eq_add] at h8
        rw [h8, smul_comm c (s - t) (j w)]
        abel
      rw [h7]
      have h8 : ‖(T s - T t - (s - t) • B) v‖ ≤ η * ‖j v‖ / 8 * |s - t| := by
        refine ((T s - T t - (s - t) • B).le_opNorm v).trans ?_
        calc ‖T s - T t - (s - t) • B‖ * ‖v‖
            ≤ η * ‖j v‖ / (8 * (‖v‖ + 1)) * ‖s - t‖ * (‖v‖ + 1) := by
              refine mul_le_mul h4 (by linarith) (norm_nonneg _) (by positivity)
          _ = _ := by rw [Real.norm_eq_abs]; field_simp
      have h9 : ‖(s - t) • (T s - T t) w‖ ≤ η * ‖j v‖ / 8 * |s - t| := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        refine mul_le_mul_of_nonneg_right (((T s - T t).le_opNorm w).trans ?_) hst'.le
        calc ‖T s - T t‖ * ‖w‖ ≤ η * ‖j v‖ / (8 * (‖w‖ + 1)) * (‖w‖ + 1) :=
              mul_le_mul h5.le (by linarith) (norm_nonneg _) (by positivity)
          _ = _ := by field_simp
      calc _ ≤ η * ‖j v‖ / 8 * |s - t| + η * ‖j v‖ / 8 * |s - t| :=
            (norm_add_le _ _).trans (add_le_add h8 h9)
        _ < η * |s - t| * (‖j v‖ / 2) := by
            have : 0 < η * ‖j v‖ * |s - t| := by positivity
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h6.le (by positivity)
  exact ⟨μ, hμ, hμc.le⟩

/-- The levels `c` in `[-R, R]` which near some `t` stay within `η |s - t|` of an eigenvalue of
`T s`, as long as `|s - t| ≤ 1 / (n + 1)`. -/
def nearlyCritical (j : X →L[ℝ] 𝓗) (T : ℝ → X →L[ℝ] 𝓗) (a b R η : ℝ) (n : ℕ) : Set ℝ :=
  {c | c ∈ Icc (-R) R ∧ ∃ t ∈ Icc a b, ∀ s ∈ Icc a b, |s - t| ≤ 1 / ((n : ℝ) + 1) →
    ∃ μ : ℝ, ¬ Function.Injective (T s - μ • j) ∧ |μ - c| ≤ η * |s - t|}

/-- These levels are covered by short intervals around the eigenvalues at the points of a grid. -/
theorem volume_nearlyCritical_le (hreg : ∀ t ∈ Icc a b, CompactResolvent j (T t)) {R η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) {M : ℕ} (hM : ∀ t ∈ Icc a b, ∀ F : Finset ℝ,
      (∀ μ ∈ F, μ ∈ Icc (-(R + 1)) (R + 1) ∧ ¬ Function.Injective (T t - μ • j)) → F.card ≤ M)
    (n : ℕ) : volume (nearlyCritical j T a b R η n) ≤
      ENNReal.ofReal ((b - a + 1) * M * (2 * η)) := by
  rcases lt_or_ge b a with hba | hab
  · rw [show nearlyCritical j T a b R η n = ∅ from eq_empty_of_forall_notMem fun c hc => by
      obtain ⟨-, t, ht, -⟩ := hc
      exact absurd (ht.1.trans ht.2) (not_le.2 hba), measure_empty]
    exact zero_le
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set K := ⌊(b - a) * (n + 1)⌋₊ + 1 with hK
  set g : ℕ → ℝ := fun k => min b (a + k / (n + 1))
  have hg : ∀ k, g k ∈ Icc a b := fun k =>
    ⟨le_min hab (by have : (0 : ℝ) ≤ k / (n + 1) := by positivity
                    linarith), min_le_left _ _⟩
  set E : ℕ → Finset ℝ := fun k => ((hreg _ (hg k)).finite_eigenvalues (-(R + 1)) (R + 1)).toFinset
  have hE : ∀ k, (E k).card ≤ M := fun k => hM _ (hg k) _ fun μ hμ => by simpa [E] using hμ
  have hcover : nearlyCritical j T a b R η n ⊆
      ⋃ k ∈ Finset.range K, ⋃ μ ∈ E k, Icc (μ - η / (n + 1)) (μ + η / (n + 1)) := by
    rintro c ⟨hcR, t, ht, hc⟩
    set k := ⌊(t - a) * (n + 1)⌋₊
    have h0 : 0 ≤ (t - a) * (n + 1) := mul_nonneg (by linarith [ht.1]) hn.le
    have h1 : (k : ℝ) ≤ (t - a) * (n + 1) := Nat.floor_le h0
    have h2 : (t - a) * (n + 1) < k + 1 := Nat.lt_floor_add_one _
    have hkt : a + k / (n + 1) ≤ t := by
      rw [← div_le_iff₀ hn] at h1
      linarith
    have hgk : g k = a + k / (n + 1) := min_eq_right (hkt.trans ht.2)
    have hdist : |g k - t| ≤ 1 / ((n : ℝ) + 1) := by
      rw [hgk, abs_sub_comm, abs_of_nonneg (by linarith), le_div_iff₀ hn, sub_mul, add_mul,
        div_mul_cancel₀ _ hn.ne']
      linarith
    obtain ⟨μ, hμ, hμc⟩ := hc (g k) (hg k) hdist
    have h3 : |μ - c| ≤ η / (n + 1) := hμc.trans <| by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hdist hη.le
    have h4 : |μ - c| ≤ 1 :=
      h3.trans ((div_le_one hn).2 (hη1.trans (by linarith [n.cast_nonneg (α := ℝ)])))
    refine mem_iUnion₂.2 ⟨k, Finset.mem_range.2 ?_, mem_iUnion₂.2 ⟨μ, ?_, ?_⟩⟩
    · exact Nat.lt_succ_of_le (Nat.floor_le_floor (by
        exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) hn.le))
    · simp only [E, Finite.mem_toFinset, mem_ofPred_eq]
      exact ⟨⟨by linarith [(abs_le.1 h4).1, hcR.1], by linarith [(abs_le.1 h4).2, hcR.2]⟩, hμ⟩
    · exact ⟨by linarith [(abs_le.1 h3).2], by linarith [(abs_le.1 h3).1]⟩
  calc volume (nearlyCritical j T a b R η n)
      ≤ ∑ k ∈ Finset.range K, ∑ μ ∈ E k, volume (Icc (μ - η / (n + 1)) (μ + η / (n + 1))) :=
        (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun k _ => measure_biUnion_finset_le _ _))
    _ = ∑ k ∈ Finset.range K, (E k).card * ENNReal.ofReal (2 * η / (n + 1)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Real.volume_Icc]
        congr 1
        ring
    _ ≤ ∑ k ∈ Finset.range K, M * ENNReal.ofReal (2 * η / (n + 1)) := by
        gcongr with k _
        exact hE k
    _ = ENNReal.ofReal (K * (M * (2 * η / (n + 1)))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (K : ℝ) ≤ (b - a + 1) * (n + 1) := by
          have h2 := Nat.floor_le (mul_nonneg (sub_nonneg.2 hab) hn.le)
          rw [hK]
          push_cast
          nlinarith [n.cast_nonneg (α := ℝ)]
        calc (K : ℝ) * (M * (2 * η / (n + 1)))
            ≤ (b - a + 1) * (n + 1) * (M * (2 * η / (n + 1))) := by gcongr
          _ = _ := by field_simp

/-- **Almost every level is crossed transversally**: for almost every `c` the derivative of the
path induces at every `t` a non-degenerate form on the eigenspace of `T t` for `c`. -/
theorem ae_transversal (hT : ∀ t ∈ Icc a b, HasDerivWithinAt T (T' t) (Icc a b) t)
    (hreg : ∀ t ∈ Icc a b, CompactResolvent j (T t)) :
    ∀ᵐ c : ℝ, ∀ t ∈ Icc a b, ∀ v, T t v = c • j v →
      (∀ w, T t w = c • j w → ⟪T' t v, j w⟫ = 0) → v = 0 := by
  have hnull : ∀ R : ℕ, volume {c : ℝ | c ∈ Icc (-(R : ℝ)) R ∧ ∃ t ∈ Icc a b, ∃ v, v ≠ 0 ∧
      T t v = c • j v ∧ ∀ w, T t w = c • j w → ⟪T' t v, j w⟫ = 0} = 0 := fun R => by
    obtain ⟨M, hM⟩ := exists_card_le (fun t ht => (hT t ht).continuousWithinAt) hreg ((R : ℝ) + 1)
    have hle : ∀ η : ℝ, 0 < η → η ≤ 1 → volume {c : ℝ | c ∈ Icc (-(R : ℝ)) R ∧
        ∃ t ∈ Icc a b, ∃ v, v ≠ 0 ∧ T t v = c • j v ∧ ∀ w, T t w = c • j w → ⟪T' t v, j w⟫ = 0} ≤
          ENNReal.ofReal ((b - a + 1) * M * (2 * η)) := fun η hη hη1 => by
      have hmono : Monotone (nearlyCritical j T a b R η) := fun n m hnm c hc =>
        ⟨hc.1, hc.2.imp fun t ht => ⟨ht.1, fun s hs hst => ht.2 s hs (hst.trans
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)))⟩⟩
      have hsub : {c : ℝ | c ∈ Icc (-(R : ℝ)) R ∧ ∃ t ∈ Icc a b, ∃ v, v ≠ 0 ∧
          T t v = c • j v ∧ ∀ w, T t w = c • j w → ⟪T' t v, j w⟫ = 0} ⊆
          ⋃ n, nearlyCritical j T a b R η n := by
        rintro c ⟨hcR, t, ht, v, hv0, hv, hB⟩
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1
          (eventually_exists_eigenvalue ht (hT t ht) hreg hv0 hv hB hη)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
        exact mem_iUnion.2 ⟨n, hcR, t, ht, fun s hs hst =>
          hball ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact hst.trans_lt hn, hs⟩⟩
      refine (measure_mono hsub).trans ?_
      rw [hmono.measure_iUnion]
      exact iSup_le fun n => volume_nearlyCritical_le hreg hη hη1 hM n
    refine le_antisymm ?_ (zero_le)
    have hlim : Tendsto (fun η : ℝ => ENNReal.ofReal ((b - a + 1) * M * (2 * η))) (𝓝[>] 0)
        (𝓝 0) := by
      have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal ((b - a + 1) * M * (2 * η))) (𝓝 0)
          (𝓝 (ENNReal.ofReal ((b - a + 1) * M * (2 * 0)))) :=
        (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0
      rw [mul_zero, mul_zero, ENNReal.ofReal_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (zero_lt_one' ℝ))]
      with η hη hη1 using hle η hη hη1
  refine measure_mono_null (fun c hc => ?_) (measure_iUnion_null hnull)
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hc
  obtain ⟨t, ht, v, hv, hB, hv0⟩ := hc
  obtain ⟨R, hR⟩ := exists_nat_ge |c|
  exact mem_iUnion.2 ⟨R, abs_le.1 hR, t, ht, v, hv0, hv, hB⟩

end Checks.CrossingSum
