/-
The turn at a rim with its differential along the two half curves.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Bends.KinkBend
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.RimTurn

/-!
# The differential of the turn at a rim

A turn made for a wider cone changes only the first coordinate near the two half curves.  After it
the kink is sheared away, and the shear keeps the vectors along the plane on the straight half
line.  So the turn keeps them on both half curves.

## Main results

* `FurtherProofs.Orbifold.exists_shearRimSmoothing`: the turn with its differential.
-/

open Set Filter Function Topology
open Port (IsRegularAt)
open FieldTheoryResults.Orbifold (turnFactor exists_squareTurn exists_hasDerivAt_turn strictMono_turn
  turn_of_le turnFactor_of_le abs_lt_of_abs_turn_lt)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **The rim turn with its differential.**  The turn of `exists_rimSmoothing`; moreover along
the two half curves off the plane its differential keeps the vectors along the plane, and where the
two sides lean at most `M` and are equally fast along, the speed across is at most `6 * M` times
that along. -/
theorem exists_shearRimSmoothing {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : F ≃L[ℝ] ℝ × G) (m : F →L[ℝ] ℝ) {w : F} (hw : m w = 1)
    (hA : ∀ x, 0 < m x → 0 < (A x).1) (hB : ∀ x, m x < 0 → (B x).1 < 0)
    (hAB : ∀ x, m x = 0 → A x = B x) :
    ∃ C ≥ (0 : ℝ), (∀ M, ‖(A w).2‖ ≤ M * (A w).1 → ‖(B w).2‖ ≤ M * (B w).1 →
      (A w).1 = (B w).1 → C ≤ 6 * M) ∧ ∀ U ∈ 𝓝 (0 : ℝ × G),
    ∃ (e : (ℝ × G) ≃ₜ (ℝ × G)) (K : Set (ℝ × G)), IsCompact K ∧ K ⊆ U ∧
      (∀ z, z ∉ K → e z = z) ∧ (∀ z, z.1 = 0 → e z = z) ∧
      (∀ z, z.1 ≠ 0 → IsRegularAt e z) ∧
      (∀ γ : ℝ → G, (∀ t, 0 ≤ t → γ t = (t * |t| / (A w).1) • (A w).2) →
        (∀ t, t ≤ 0 → γ t = (t * |t| / (B w).1) • (B w).2) →
          ∀ t, t ≠ 0 → ∃ d v, 0 < d ∧ HasDerivAt (fun t => e (t, γ t)) (d, v) t ∧
            ‖v‖ ≤ C * max 1 |t| * d) ∧
      (∀ γ : ℝ → G, (∀ t, 0 ≤ t → γ t = (t * |t| / (A w).1) • (A w).2) →
        (∀ t, t ≤ 0 → γ t = (t * |t| / (B w).1) • (B w).2) →
          ∀ t, t ≠ 0 → ∃ L : (ℝ × G) →L[ℝ] ℝ × G,
            HasFDerivAt e L (t, γ t) ∧ ∀ v, L (0, v) = (0, v)) ∧
      ∀ φ : F → ℝ × G, Tendsto φ (𝓝 0) (𝓝 0) →
        (∀ᶠ x in 𝓝 0, 0 ≤ m x → ((φ x).1 * |(φ x).1|, (φ x).2) = A x) →
        (∀ᶠ x in 𝓝 0, m x ≤ 0 → ((φ x).1 * |(φ x).1|, (φ x).2) = B x) →
          ∃ L : F ≃L[ℝ] ℝ × G, e ∘ φ =ᶠ[𝓝 0] L := by
  have ha : 0 < (A w).1 := hA w (hw ▸ one_pos)
  have hb : 0 < (B w).1 := by simpa using hB (-w) (by simp [hw])
  set C := max (‖(A w).2‖ / (A w).1) (‖(B w).2‖ / (B w).1)
  set C' := max (2 * C)
    ((‖(B w).2‖ + ‖(A w - B w).2‖) / (B w).1 / min (1 / 2) ((A w).1 / (B w).1))
  have hC : 0 ≤ C := le_max_of_le_left (div_nonneg (norm_nonneg _) ha.le)
  refine ⟨C', le_max_of_le_left (by linarith), fun M hMA hMB heq => ?_, fun U hU => ?_⟩
  · have hAB' : ‖(A w - B w).2‖ ≤ 2 * M * (B w).1 := by
      rw [Prod.snd_sub]
      exact (norm_sub_le _ _).trans (by linarith [heq ▸ hMA])
    have hCM : C ≤ M := max_le ((div_le_iff₀ ha).2 hMA) ((div_le_iff₀ hb).2 hMB)
    refine max_le (by linarith [hC.trans hCM]) ?_
    rw [heq, div_self hb.ne', show min (1 / 2 : ℝ) 1 = 1 / 2 by norm_num, div_le_iff₀ (by norm_num),
      div_le_iff₀ hb]
    linarith
  obtain ⟨r, e₁, K₁, hr, hr1, hK₁, hK₁U, hoff₁, hfix₁, hreg₁, hcone, hev₁⟩ :=
    exists_squareTurn (C + 1) hU
  let D : (ℝ × G) ≃L[ℝ] ℝ × G :=
    (LinearEquiv.smulOfNeZero ℝ ℝ r⁻¹ (inv_ne_zero hr.ne')).toContinuousLinearEquiv.prodCongr
      (.refl ℝ G)
  have hD : ∀ z, D z = (z.1 / r, z.2) := fun z => by simp [D, div_eq_inv_mul]
  -- on the hyperplane both maps go to the plane, so each is that plane and one direction
  have hplane : ∀ y, m y = 0 → (B y).1 = 0 := fun y hy => by
    by_contra hne
    have := hB ((((B w).1 + 1) / (B y).1) • y - w) (by simp [hy, hw])
    simp only [map_sub, map_smul, Prod.fst_sub, Prod.smul_fst, smul_eq_mul,
      div_mul_cancel₀ _ hne] at this
    linarith
  have hsplit : ∀ x, m (x - m x • w) = 0 := fun x => by simp [hw]
  have hlB : ∀ x, (B x).1 = m x * (B w).1 := fun x => by
    simpa [sub_eq_zero] using hplane _ (hsplit x)
  have hlA : ∀ x, (A x).1 = m x * (A w).1 := fun x => by
    simpa [← hAB _ (hsplit x), sub_eq_zero] using hplane _ (hsplit x)
  have hdiff : ∀ x, A x - B x = m x • (A w - B w) := fun x => by
    have := hAB _ (hsplit x)
    rw [map_sub, map_smul, map_sub, map_smul, sub_eq_sub_iff_sub_eq_sub] at this
    rw [this, smul_sub]
  -- the bend of the side of `B` onto that of `A`
  set n : ℝ × G := (1, (r / (B w).1) • (B w).2) with hn₀
  set V : ℝ × G := (r / (B w).1) • D (A w - B w) with hV
  have hV1 : V.1 = (A w).1 / (B w).1 - 1 := by
    rw [hV, hD]; simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul]; field_simp
  have hV0 : 0 < 1 + ContinuousLinearMap.fst ℝ ℝ G V := by simpa [hV1] using div_pos ha hb
  have hU₂ : U ∩ {z | |z.1| < r / 4} ∈ 𝓝 (0 : ℝ × G) :=
    inter_mem hU ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (by simpa using div_pos hr four_pos))
  obtain ⟨e₂, K₂, hK₂, hK₂U, he₂, hgerm, hvel, hdiff₂⟩ :=
    exists_shearBend (ContinuousLinearMap.fst ℝ ℝ G)
    (n := n) (V := V) rfl hV0 hU₂ (show 0 < (2 * (|V.1| + 1))⁻¹ by positivity)
  have hcurve : ∀ γ : ℝ → G, (∀ t, 0 ≤ t → γ t = (t * |t| / (A w).1) • (A w).2) →
      (∀ t, t ≤ 0 → γ t = (t * |t| / (B w).1) • (B w).2) → ∀ t, ‖γ t‖ ≤ C * t ^ 2 := by
    intro γ hγA hγB t
    rcases le_total 0 t with h | h
    · rw [hγA t h, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_abs, abs_mul_abs_self,
        abs_of_pos ha, div_mul_eq_mul_div, ← sq, mul_div_assoc, mul_comm C]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg t)
    · rw [hγB t h, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_abs, abs_mul_abs_self,
        abs_of_pos hb, div_mul_eq_mul_div, ← sq, mul_div_assoc, mul_comm C]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg t)
  refine ⟨e₁.trans e₂, K₁ ∪ K₂, hK₁.union hK₂,
    union_subset hK₁U (hK₂U.trans inter_subset_left), fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, fun γ hγA hγB t ht => ?_, fun γ hγA hγB t ht => ?_, fun φ hφ hp hn' => ?_⟩
  · rw [Homeomorph.trans_apply, hoff₁ z (fun h => hz (.inl h)), he₂.eq_self z fun h => hz (.inr h)]
  · rw [Homeomorph.trans_apply, hfix₁ z hz, he₂.eq_self_of_nonneg z (by simp [hz])]
  · obtain ⟨hne, hreg⟩ := hreg₁ z hz
    refine IsRegularAt.comp (g := e₂) ?_ hreg
    rcases hne.lt_or_gt with h | h
    · exact he₂.regular _ (by simpa using h)
    · refine IsRegularAt.id.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (eventually_gt_nhds h)] with y hy
      exact he₂.eq_self_of_nonneg y (by simpa using hy.le)
  · -- the line
    set T : ℝ → ℝ := fun t => t * turnFactor r 1 t with hT
    have hT0 : T 0 = 0 := by simp [hT]
    have he₁ : ∀ t, e₁ (t, γ t) = (T t, γ t) := fun t =>
      hcone t _ ((hcurve γ hγA hγB t).trans (by nlinarith [sq_nonneg t]))
    have hTm : StrictMono T := strictMono_turn hr zero_le_one le_rfl
    obtain ⟨d, hd, hTf, hTd⟩ := exists_hasDerivAt_turn hr zero_le_one le_rfl ht
    simp only [Homeomorph.trans_apply, he₁]
    by_cases hin : t < 0 ∧ |t| < r / 2
    · obtain ⟨ht0, htr⟩ := hin
      have hline : ∀ᶠ s in 𝓝 t, T s = -(s ^ 2 / r) ∧ (T s, γ s) = T s • n := by
        filter_upwards [eventually_lt_nhds ht0,
          (continuous_abs.tendsto t).eventually (eventually_lt_nhds htr)] with s hs hsr
        have e : T s = -(s ^ 2 / r) := by
          rw [hT]; simp only
          rw [turn_of_le hr hsr.le, abs_of_neg hs]
          ring
        refine ⟨e, Prod.ext (by simp [hn₀]) ?_⟩
        simp only [hn₀, Prod.smul_snd, smul_smul]
        rw [e, hγB s hs.le, abs_of_neg hs]
        congr 1
        field_simp
      have hu : T t < 0 := hT0 ▸ hTm ht0
      obtain ⟨c, ⟨hc₁, hc₂⟩, hc⟩ := hvel (T t) hu
      have hab := div_pos ha hb
      have hlow : min (1 / 2) ((A w).1 / (B w).1) ≤ 1 + c * V.1 := by
        have h2 : (2 * (|V.1| + 1))⁻¹ * |V.1| ≤ 1 / 2 := by
          rw [inv_mul_le_iff₀ (by positivity)]; linarith [abs_nonneg V.1]
        rcases le_total 0 c with h | h
        · rcases le_total 0 V.1 with h' | h'
          · exact (min_le_left _ _).trans (by nlinarith [mul_nonneg h h'])
          · exact (min_le_right _ _).trans
              (by nlinarith [mul_nonneg (sub_nonneg.2 hc₂) (neg_nonneg.2 h')])
        · refine (min_le_left _ _).trans ?_
          nlinarith [mul_nonneg (show 0 ≤ c + (2 * (|V.1| + 1))⁻¹ by linarith) (abs_nonneg V.1),
            neg_abs_le V.1, le_abs_self V.1]
      have hmin : 0 < min (1 / 2) ((A w).1 / (B w).1) := lt_min one_half_pos hab
      have hpos := hmin.trans_le hlow
      have hn2 : ‖n.2 + c • V.2‖ ≤ (‖(B w).2‖ + ‖(A w - B w).2‖) / (B w).1 := by
        have hc' : |c| ≤ 1 := abs_le.2 ⟨le_trans (neg_le_neg (inv_le_one_of_one_le₀
          (by linarith [abs_nonneg V.1]))) hc₁, hc₂⟩
        have hrb : ‖r / (B w).1‖ ≤ 1 / (B w).1 := by
          rw [Real.norm_eq_abs, abs_of_pos (div_pos hr hb)]; gcongr
        have e : V.2 = (r / (B w).1) • (A w - B w).2 := by rw [hV, hD]; rfl
        refine (norm_add_le _ _).trans ?_
        simp only [hn₀, e, norm_smul]
        rw [Real.norm_eq_abs c, add_div]
        refine add_le_add ?_ ((mul_le_of_le_one_left (by positivity) hc').trans ?_) <;>
          exact (mul_le_mul_of_nonneg_right hrb (norm_nonneg _)).trans_eq (one_div_mul_eq_div _ _)
      refine ⟨(1 + c * V.1) * d, d • (n.2 + c • V.2), mul_pos hpos hd, ?_, ?_⟩
      · refine ((hc.scomp t hTd).congr_deriv ?_).congr_of_eventuallyEq ?_
        · refine Prod.ext ?_ rfl
          simp [hn₀]; ring
        · filter_upwards [hline] with s hs
          simp [hs.2]
      · have hratio : ‖n.2 + c • V.2‖ ≤ C' * (1 + c * V.1) := by
          refine hn2.trans ?_
          refine le_trans (le_of_eq (div_mul_cancel₀ _ hmin.ne').symm) ?_
          exact mul_le_mul (le_max_right _ _) hlow hmin.le (le_max_of_le_left (by linarith))
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd]
        calc d * ‖n.2 + c • V.2‖ ≤ d * (C' * (1 + c * V.1) * max 1 |t|) :=
              mul_le_mul_of_nonneg_left (hratio.trans (le_mul_of_one_le_right
                (mul_nonneg (le_max_of_le_left (by linarith)) hpos.le) (le_max_left _ _))) hd.le
          _ = _ := by ring
    · obtain ⟨v, hγd, hv⟩ : ∃ v, HasDerivAt γ v t ∧ ‖v‖ ≤ 2 * C * |t| := by
        have hq : HasDerivAt (fun s : ℝ => s * |s|) (2 * |t|) t :=
          ((hasDerivAt_id t).mul (hasDerivAt_abs ht)).congr_deriv (by
            simp only [id, one_mul]; rw [mul_comm t, sign_mul_self]; ring)
        have key : ∀ p : ℝ × G, 0 < p.1 → ‖p.2‖ / p.1 ≤ C →
            HasDerivAt (fun s : ℝ => (s * |s| / p.1) • p.2) ((2 * |t| / p.1) • p.2) t ∧
              ‖(2 * |t| / p.1) • p.2‖ ≤ 2 * C * |t| := fun p hp hpC => by
          refine ⟨(hq.div_const p.1).smul_const p.2, ?_⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
            show 2 * |t| / p.1 * ‖p.2‖ = 2 * (‖p.2‖ / p.1) * |t| by ring]
          gcongr
        rcases lt_or_gt_of_ne ht with h | h
        · obtain ⟨h₁, h₂⟩ := key (B w) hb (le_max_right _ _)
          exact ⟨_, h₁.congr_of_eventuallyEq
            ((eventually_lt_nhds h).mono fun s hs => hγB s hs.le), h₂⟩
        · obtain ⟨h₁, h₂⟩ := key (A w) ha (le_max_left _ _)
          exact ⟨_, h₁.congr_of_eventuallyEq
            ((eventually_gt_nhds h).mono fun s hs => hγA s hs.le), h₂⟩
      refine ⟨d, v, hd, HasDerivAt.congr_of_eventuallyEq (hTd.prodMk hγd) ?_, hv.trans ?_⟩
      swap
      · have : |t| ≤ max 1 |t| * d := by
          rcases le_or_gt r |t| with h | h
          · rw [turnFactor_of_le hr h] at hTf
            exact (le_max_right 1 _).trans (le_mul_of_one_le_right (by positivity) hTf)
          · have h' : |t| / r ≤ turnFactor r 1 t := by
              rw [turnFactor]
              nlinarith [Real.smoothTransition.le_one (2 - 4 * t ^ 2 / r ^ 2),
                (div_lt_one hr).2 h]
            have hle := (le_div_iff₀ hr).2 (mul_le_of_le_one_right (abs_nonneg t) hr1)
            exact (hle.trans (h'.trans hTf)).trans
              (le_mul_of_one_le_left hd.le (le_max_left _ _))
        calc 2 * C * |t| ≤ 2 * C * (max 1 |t| * d) :=
              mul_le_mul_of_nonneg_left this (by linarith)
          _ ≤ C' * (max 1 |t| * d) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ = _ := by ring
      have hnot : (T t, γ t) ∉ K₂ ∨ 0 < T t := by
        rcases lt_or_gt_of_ne ht with h | h
        · exact .inl fun hk => hin ⟨h, abs_lt_of_abs_turn_lt hr (hK₂U hk).2⟩
        · exact .inr (hT0 ▸ hTm h)
      rcases hnot with h | h
      · filter_upwards [(hTd.continuousAt.prodMk hγd.continuousAt).eventually
          (hK₂.isClosed.isOpen_compl.mem_nhds h)] with s hs
        exact he₂.eq_self _ hs
      · filter_upwards [hTd.continuousAt.eventually (eventually_gt_nhds h)] with s hs
        exact he₂.eq_self_of_nonneg _ (by simpa using hs.le)
  · -- the differential along the half curves
    set T : ℝ → ℝ := fun t => t * turnFactor r 1 t with hT
    have hT0 : T 0 = 0 := by simp [hT]
    have hTm : StrictMono T := strictMono_turn hr zero_le_one le_rfl
    obtain ⟨d, -, -, hTd⟩ := exists_hasDerivAt_turn hr zero_le_one le_rfl ht
    have hopen : IsOpen {p : ℝ × G | ‖p.2‖ < (C + 1) * p.1 ^ 2} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have hmem : (t, γ t) ∈ {p : ℝ × G | ‖p.2‖ < (C + 1) * p.1 ^ 2} :=
      (hcurve γ hγA hγB t).trans_lt
        (mul_lt_mul_of_pos_right (lt_add_one C) (by positivity))
    have hev : ⇑e₁ =ᶠ[𝓝 (t, γ t)] fun p => (T p.1, p.2) := by
      filter_upwards [hopen.mem_nhds hmem] with p hp
      exact hcone p.1 p.2 hp.le
    have h₁ : HasFDerivAt e₁ ((d • ContinuousLinearMap.fst ℝ ℝ G).prod
        (ContinuousLinearMap.snd ℝ ℝ G)) (t, γ t) :=
      ((HasDerivAt.comp_hasFDerivAt (f := Prod.fst) (h₂ := T) (t, γ t) hTd hasFDerivAt_fst).prodMk
        hasFDerivAt_snd).congr_of_eventuallyEq hev
    obtain ⟨L₂, h₂, hL₂⟩ : ∃ L₂ : (ℝ × G) →L[ℝ] ℝ × G,
        HasFDerivAt e₂ L₂ (e₁ (t, γ t)) ∧ ∀ v, L₂ (0, v) = (0, v) := by
      rw [show e₁ (t, γ t) = (T t, γ t) from hev.self_of_nhds]
      by_cases hin : t < 0 ∧ |t| < r / 2
      · obtain ⟨ht0, htr⟩ := hin
        have e : T t = -(t ^ 2 / r) := by
          rw [hT]; simp only
          rw [turn_of_le hr htr.le, abs_of_neg ht0]
          ring
        have hline : (T t, γ t) = T t • n := by
          refine Prod.ext (by simp [hn₀]) ?_
          simp only [hn₀, Prod.smul_snd, smul_smul]
          rw [e, hγB t ht0.le, abs_of_neg ht0]
          congr 1
          field_simp
        obtain ⟨D₂, hD₂, hD₂0⟩ := hdiff₂ (T t, γ t) (by
          simpa using hT0 ▸ hTm ht0)
        refine ⟨_, hD₂, fun v => ?_⟩
        simp [hD₂0 (T t) hline (0, v) (by simp)]
      · refine ⟨ContinuousLinearMap.id ℝ _,
          (hasFDerivAt_id (T t, γ t)).congr_of_eventuallyEq ?_, fun v => rfl⟩
        rcases lt_or_gt_of_ne ht with h | h
        · filter_upwards [hK₂.isClosed.isOpen_compl.mem_nhds fun hk =>
            hin ⟨h, abs_lt_of_abs_turn_lt hr (hK₂U hk).2⟩] with q hq
          exact he₂.eq_self _ hq
        · filter_upwards [continuous_fst.continuousAt.eventually (eventually_gt_nhds
            (show 0 < (T t, γ t).1 from hT0 ▸ hTm h))] with q hq
          exact he₂.eq_self_of_nonneg _ (by simpa using hq.le)
    refine ⟨L₂.comp _, h₂.comp _ h₁, fun v => ?_⟩
    simpa using hL₂ v
  · refine ⟨A.trans D, ?_⟩
    have ht : Tendsto (fun x => D (B x)) (𝓝 0) (𝓝 0) :=
      (B.trans D).continuous.tendsto' 0 0 (by simp)
    filter_upwards [hφ.eventually hev₁, hp, hn', ht.eventually hgerm] with x hx hp hn' hg
    have hx' : e₁ (φ x) = D ((φ x).1 * |(φ x).1|, (φ x).2) := by rw [hx, hD]
    rw [comp_apply, Homeomorph.trans_apply, hx']
    rcases le_total 0 (m x) with h | h
    · rw [hp h, he₂.eq_self_of_nonneg]
      · rfl
      · show 0 ≤ (D (A x)).1
        rw [hD]
        exact div_nonneg ((hlA x).symm ▸ mul_nonneg h ha.le) hr.le
    · have e : ContinuousLinearMap.fst ℝ ℝ G (D (B x)) = m x * ((B w).1 / r) := by
        rw [ContinuousLinearMap.coe_fst', hD, hlB x, mul_div_assoc]
      rw [hn' h, hg (e ▸ mul_nonpos_of_nonpos_of_nonneg h (by positivity)), e, hV, smul_smul,
        show m x * ((B w).1 / r) * (r / (B w).1) = m x by field_simp, ← map_smul, ← hdiff,
        ← map_add, add_sub_cancel]
      rfl


end FurtherProofs.Orbifold

end
