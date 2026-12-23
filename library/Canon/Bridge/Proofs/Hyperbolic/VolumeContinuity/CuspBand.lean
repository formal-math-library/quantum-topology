import Canon.Bridge.Proofs.Hyperbolic.ThinRegion
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The band of a pair of near translations

Let elements of a sequence of uniformizing groups tend to the translations of a lattice in a
frame and commute with a distinguished one, the approximation of the first basis vector. The
region where the distinguished element moves little contains the deep part of the horoball in the
limit. The levels of its excess are connected, so each lies in the translates of one compact box,
and the scaling of the excess bounds the measure of the region up to the group by that of the box,
which is small when the box is high.

## Main results

* `Canon.UpperHalfSpace3.exists_band`: the regions, the boxes and the compact set.
-/

noncomputable section

open MeasureTheory Set Topology Filter Metric
open scoped MatrixGroups ENNReal

namespace Canon

namespace UpperHalfSpace3

/-- A connected set lies in a part that contains all nearby points of it. -/
theorem subset_of_isPreconnected_of_forall_dist_lt {E : Type*} [PseudoMetricSpace E] {L Y : Set E}
    (hL : IsPreconnected L) {η : ℝ} (hη : 0 < η)
    (h : ∀ x ∈ L, x ∈ Y → ∀ x' ∈ L, dist x' x < η → x' ∈ Y) (hne : (L ∩ Y).Nonempty) : L ⊆ Y := by
  by_contra hsub
  obtain ⟨z, hzL, hzY⟩ := not_subset.1 hsub
  obtain ⟨y, hyL, hyY⟩ := hne
  obtain ⟨x, hxL, hx₁, hx₂⟩ := hL (thickening η (L ∩ Y)) (thickening η (L \ Y)) isOpen_thickening
    isOpen_thickening (fun x hx => (em (x ∈ Y)).imp
      (fun hY => self_subset_thickening hη _ ⟨hx, hY⟩)
      fun hY => self_subset_thickening hη _ ⟨hx, hY⟩)
    ⟨y, hyL, self_subset_thickening hη _ ⟨hyL, hyY⟩⟩
    ⟨z, hzL, self_subset_thickening hη _ ⟨hzL, hzY⟩⟩
  obtain ⟨a, ⟨haL, haY⟩, ha⟩ := mem_thickening_iff.1 hx₁
  obtain ⟨b, ⟨hbL, hbY⟩, hb⟩ := mem_thickening_iff.1 hx₂
  exact hbY (h x hxL (h a haL haY x hxL ha) b hbL (by rwa [dist_comm]))

/-- The excess of a translation in a frame. -/
theorem displacementExcess_frameTranslation (g : SL(2, ℂ)) (u : ℂ) (p : UpperHalfSpace3) :
    displacementExcess (frameTranslation g u) p = ‖u‖ ^ 2 / (2 * (g⁻¹ • p).height ^ 2) := by
  rw [frameTranslation, displacementExcess_conj, cosh_dist_translationMatrix_smul]
  ring

/-- The excess is unchanged by an isometry that commutes with the element. -/
theorem displacementExcess_apply_of_commute {e b : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    (h : Commute b e) (p : UpperHalfSpace3) :
    displacementExcess e (b p) = displacementExcess e p := by
  rw [displacementExcess, displacementExcess, ← IsometryEquiv.mul_apply, ← h.eq,
    IsometryEquiv.mul_apply, b.dist_eq]

/-- Poincaré extensions preserve the measure of images. -/
theorem hyperbolicMeasure_image_smul (g : SL(2, ℂ)) (s : Set UpperHalfSpace3) :
    hyperbolicMeasure ((fun p => g • p) '' s) = hyperbolicMeasure s := by
  rw [← (measurePreserving_isometryEquiv (toIsometryEquiv g)).measure_preimage_emb
    (toIsometryEquiv g).toHomeomorph.measurableEmbedding ((fun p => g • p) '' s)]
  exact congrArg _ ((MulAction.injective g).preimage_image s)

/-- Iterated doubling of the height. -/
theorem heightDoubling_iterate (k : ℕ) (p : UpperHalfSpace3) :
    ((heightDoubling : UpperHalfSpace3 → UpperHalfSpace3)^[k] p).base = p.base ∧
      ((heightDoubling : UpperHalfSpace3 → UpperHalfSpace3)^[k] p).height = 2 ^ k * p.height := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1, (congrArg (2 * ·) ih.2).trans (by ring)⟩

/-- A map that divides the measure by four, iterated. -/
theorem hyperbolicMeasure_image_iterate {Ψ : UpperHalfSpace3 ≃ₜ UpperHalfSpace3}
    (hΨ : ∀ s, MeasurableSet s →
      hyperbolicMeasure (Ψ '' s) = ENNReal.ofReal (1 / 4) * hyperbolicMeasure s)
    {s : Set UpperHalfSpace3} (hs : IsCompact s) (k : ℕ) :
    IsCompact ((Ψ : UpperHalfSpace3 → UpperHalfSpace3)^[k] '' s) ∧
      hyperbolicMeasure ((Ψ : UpperHalfSpace3 → UpperHalfSpace3)^[k] '' s) =
        ENNReal.ofReal (1 / 4) ^ k * hyperbolicMeasure s := by
  induction k with
  | zero => simp [hs]
  | succ k ih =>
    rw [Function.iterate_succ', image_comp]
    exact ⟨ih.1.image Ψ.continuous, by rw [hΨ _ ih.1.measurableSet, ih.2, pow_succ']; ring⟩

/-- In a frame, a high box over three lattice cells each way whose measure, summed over the
iterates of a quartering map, is small. -/
theorem exists_box (g : SL(2, ℂ)) {v w : ℂ} (L : Module.Basis (Fin 2) ℝ ℂ) (hv : L 0 = v)
    (hw : L 1 = w) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T, 0 < T ∧ ∃ C : Set UpperHalfSpace3, IsCompact C ∧
      (1 - ENNReal.ofReal (1 / 4))⁻¹ * hyperbolicMeasure C ≤ ε ∧
      ∀ p : UpperHalfSpace3, (∀ i, L.repr (g⁻¹ • p).base i ∈ Icc (-1 : ℝ) 2) →
        (g⁻¹ • p).height ∈ Icc (T / 2) (4 * T) → p ∈ C := by
  set C₀ := range fun s : Icc (-1 : ℝ) 2 × Icc (-1 : ℝ) 2 × Icc (1 / 2 : ℝ) 4 =>
    (⟨s.1.1 • v + s.2.1.1 • w, s.2.2.1, lt_of_lt_of_le (by norm_num) s.2.2.2.1⟩ : UpperHalfSpace3)
  have hC₀ : IsCompact C₀ := isCompact_range (continuous_mk (by fun_prop) (by fun_prop) _)
  have hq : ENNReal.ofReal (1 / 4) < 1 := ENNReal.ofReal_lt_one.2 (by norm_num)
  have h1 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    (b := hyperbolicMeasure C₀) (.inr (hyperbolicMeasure_ne_top_of_isCompact hC₀))
  have h2 := ENNReal.Tendsto.const_mul h1 (a := (1 - ENNReal.ofReal (1 / 4))⁻¹)
    (.inr (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq).ne'))
  rw [zero_mul, mul_zero] at h2
  obtain ⟨k, hk⟩ := (h2.eventually (eventually_le_nhds hε)).exists
  have hCk := hyperbolicMeasure_image_iterate (Ψ := heightDoubling)
    (fun s hs => hyperbolicMeasure_image_heightDoubling hs) hC₀ k
  refine ⟨2 ^ k, by positivity, (fun p => g • p) ''
    ((heightDoubling : UpperHalfSpace3 → UpperHalfSpace3)^[k] '' C₀),
    hCk.1.image (continuous_const_smul g), by rwa [hyperbolicMeasure_image_smul, hCk.2],
    fun p hb hh => ⟨g⁻¹ • p, ⟨_, ⟨(⟨_, hb 0⟩, ⟨_, hb 1⟩, ⟨(g⁻¹ • p).height / 2 ^ k, ?_, ?_⟩), rfl⟩,
      ?_⟩, smul_inv_smul g p⟩⟩
  · rw [le_div_iff₀ (by positivity)]; linarith [hh.1]
  · rw [div_le_iff₀ (by positivity)]; linarith [hh.2]
  · refine UpperHalfSpace3.ext ((heightDoubling_iterate k _).1.trans ?_) ?_
    · conv_rhs => rw [← L.sum_repr (g⁻¹ • p).base]
      simp [Fin.sum_univ_two, hv, hw]
    · rw [(heightDoubling_iterate k _).2]
      exact mul_div_cancel₀ _ (by positivity)

variable {α : Type*} {l : Filter α}
  {G : α → Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : SL(2, ℂ)} {v w : ℂ}
  {E : ℤ → ℤ → α → UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
  (hlim : ∀ i j : ℤ, ∀ p, Tendsto (fun x : α × UpperHalfSpace3 => E i j x.1 x.2) (l ×ˢ 𝓝 p)
    (𝓝 (frameTranslation g (i * v + j * w) p)))

include hlim in
/-- The excess of near translations tends to that of the translation. -/
theorem tendsto_displacementExcess (p : UpperHalfSpace3) :
    Tendsto (fun x : α × UpperHalfSpace3 => displacementExcess (E 1 0 x.1) x.2)
      (l ×ˢ 𝓝 p) (𝓝 (‖v‖ ^ 2 / (2 * (g⁻¹ • p).height ^ 2))) := by
  have h := ((Real.continuous_cosh.tendsto _).comp ((hlim 1 0 p).dist tendsto_snd)).sub_const 1
  simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero] at h
  rw [← displacementExcess_frameTranslation]
  exact h

include hlim in
/-- One element of the group, commuting with the first near translation, carries a nearby point
of a shell of excess into the box. -/
theorem eventually_exists_step (L : Module.Basis (Fin 2) ℝ ℂ) (hv : L 0 = v) (hw : L 1 = w)
    (hE : ∀ i j, ∀ᶠ n in l, E i j n ∈ G n ∧ Commute (E i j n) (E 1 0 n)) {T S : ℝ} (hT : 0 < T)
    (hS : S = ‖v‖ ^ 2 / (4 * T ^ 2)) {C : Set UpperHalfSpace3} (hC : IsCompact C)
    (hmem : ∀ p : UpperHalfSpace3, (∀ i, L.repr (g⁻¹ • p).base i ∈ Icc (-1 : ℝ) 2) →
      (g⁻¹ • p).height ∈ Icc (T / 2) (4 * T) → p ∈ C) :
    ∀ᶠ n in l, ∀ y ∈ cthickening 1 C, S / 2 ≤ displacementExcess (E 1 0 n) y →
      displacementExcess (E 1 0 n) y ≤ 2 * S →
        ∃ δ ∈ G n, Commute δ (E 1 0 n) ∧ δ y ∈ C := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (hv ▸ L.ne_zero 0)
  have hLc : ∀ i, Continuous fun z => L.repr z i := fun i =>
    ((Finsupp.lapply i).comp L.repr.toLinearMap).continuous_of_finiteDimensional
  refine ((hC.cthickening (r := 1)).mem_prod_nhdsSet_of_forall
    (s := {x : α × UpperHalfSpace3 | S / 2 ≤ displacementExcess (E 1 0 x.1) x.2 →
      displacementExcess (E 1 0 x.1) x.2 ≤ 2 * S →
        ∃ δ ∈ G x.1, Commute δ (E 1 0 x.1) ∧ δ x.2 ∈ C}) fun y _ => ?_) |> fun h =>
    (Filter.Eventually.curry h).mono fun n hn y hy => hn.self_of_nhdsSet y hy
  have hexc := tendsto_displacementExcess hlim y
  set h := (g⁻¹ • y).height
  have hh : 0 < h := (g⁻¹ • y).height_pos
  rcases le_or_gt h (T / 2) with hlo | hlo
  · have hb : 2 * S < ‖v‖ ^ 2 / (2 * h ^ 2) := by
      rw [hS, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_self_le_mul_self hh.le hlo, pow_pos hv0 2, pow_pos hT 2]
    filter_upwards [hexc (lt_mem_nhds hb)] with x hx h1 h2 using absurd h2 (not_le.2 hx)
  rcases le_or_gt (4 * T) h with hhi | hhi
  · have hb : ‖v‖ ^ 2 / (2 * h ^ 2) < S / 2 := by
      rw [hS, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_self_le_mul_self (by positivity) hhi, pow_pos hv0 2, pow_pos hT 2]
    filter_upwards [hexc (gt_mem_nhds hb)] with x hx h1 h2 using absurd h1 (not_le.2 hx)
  set c := fun m => L.repr (g⁻¹ • y).base m
  set i : ℤ := -⌊c 0⌋
  set j : ℤ := -⌊c 1⌋
  have hij : ∀ m, (![(i : ℝ), j] : Fin 2 → ℝ) m = -⌊c m⌋ := Fin.forall_fin_two.2
    ⟨by simp [i], by simp [j]⟩
  have hU : IsOpen {p : UpperHalfSpace3 |
      (∀ m, L.repr (g⁻¹ • p).base m ∈ Ioo (-1 : ℝ) 2) ∧
        (g⁻¹ • p).height ∈ Ioo (T / 2) (4 * T)} := by
    have hU1 : IsOpen {p : UpperHalfSpace3 | ∀ m, L.repr (g⁻¹ • p).base m ∈ Ioo (-1 : ℝ) 2} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun m => isOpen_Ioo.preimage ((hLc m).comp
        (continuous_base.comp (continuous_const_smul g⁻¹)))
    exact hU1.inter (isOpen_Ioo.preimage (continuous_height.comp (continuous_const_smul g⁻¹)))
  have hyU : (∀ m, L.repr (g⁻¹ • frameTranslation g (i * v + j * w) y).base m ∈
      Ioo (-1 : ℝ) 2) ∧
        (g⁻¹ • frameTranslation g (i * v + j * w) y).height ∈ Ioo (T / 2) (4 * T) := by
    rw [inv_smul_frameTranslation, translationMatrix_smul_base, translationMatrix_smul_height]
    refine ⟨fun m => ?_, hlo, hhi⟩
    have hrep : L.repr ((g⁻¹ • y).base + (i * v + j * w)) m = c m + -⌊c m⌋ := by
      have he : (i * v + j * w : ℂ) = (i : ℝ) • L 0 + (j : ℝ) • L 1 := by
        simp [hv, hw, Complex.real_smul]
      rw [← hij, he, map_add, map_add, map_smul, map_smul, L.repr_self, L.repr_self]
      fin_cases m <;> simp [c]
    rw [hrep]
    constructor <;> linarith [Int.floor_le (c m), Int.lt_floor_add_one (c m)]
  filter_upwards [(hE i j).prod_inl (𝓝 y), hlim i j y (hU.mem_nhds hyU)] with x hx hxU h1 h2
  exact ⟨_, hx.1, hx.2, hmem _ (fun m => Ioo_subset_Icc_self (hxU.1 m))
    (Ioo_subset_Icc_self hxU.2)⟩

include hlim in
/-- Every level of excess in the shell meets the box. -/
theorem eventually_exists_mem (L : Module.Basis (Fin 2) ℝ ℂ) (hv : L 0 = v) {T S : ℝ} (hT : 0 < T)
    (hS : S = ‖v‖ ^ 2 / (4 * T ^ 2)) {C : Set UpperHalfSpace3}
    (hmem : ∀ p : UpperHalfSpace3, (∀ i, L.repr (g⁻¹ • p).base i ∈ Icc (-1 : ℝ) 2) →
      (g⁻¹ • p).height ∈ Icc (T / 2) (4 * T) → p ∈ C) :
    ∀ᶠ n in l, ∀ c ∈ Icc (S / 2) (2 * S), ∃ p ∈ C, displacementExcess (E 1 0 n) p = c := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (hv ▸ L.ne_zero 0)
  obtain ⟨ρ, hρc, hρ⟩ : ∃ ρ : Icc (T / 2) (4 * T) → UpperHalfSpace3, Continuous ρ ∧
      ∀ s, (g⁻¹ • ρ s).base = 0 ∧ (g⁻¹ • ρ s).height = s.1 :=
    ⟨fun s => g • (⟨0, s.1, lt_of_lt_of_le (by linarith) s.2.1⟩ : UpperHalfSpace3),
      (continuous_const_smul g).comp (continuous_mk continuous_const continuous_subtype_val _),
      fun s => by simp⟩
  have hle : T / 2 ≤ 4 * T := by linarith
  have hend : ∀ s, Tendsto (fun n => displacementExcess (E 1 0 n) (ρ s)) l
      (𝓝 (‖v‖ ^ 2 / (2 * s.1 ^ 2))) := fun s => by
    have h := (tendsto_displacementExcess hlim (ρ s)).comp
      ((tendsto_id (x := l)).prodMk (tendsto_const_nhds (x := ρ s) (f := l)))
    rw [(hρ s).2] at h
    exact h
  have hpos := mul_pos (pow_pos hv0 2) (pow_pos hT 2)
  have hbl : 2 * S < ‖v‖ ^ 2 / (2 * (T / 2) ^ 2) := by
    rw [hS, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hbh : ‖v‖ ^ 2 / (2 * (4 * T) ^ 2) < S / 2 := by
    rw [hS, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set s₀ : Icc (T / 2) (4 * T) := ⟨T / 2, left_mem_Icc.2 hle⟩
  set s₁ : Icc (T / 2) (4 * T) := ⟨4 * T, right_mem_Icc.2 hle⟩
  have hlo : ∀ᶠ n in l, 2 * S < displacementExcess (E 1 0 n) (ρ s₀) :=
    (hend s₀).eventually (lt_mem_nhds hbl)
  have hhi : ∀ᶠ n in l, displacementExcess (E 1 0 n) (ρ s₁) < S / 2 :=
    (hend s₁).eventually (gt_mem_nhds hbh)
  filter_upwards [hlo, hhi] with n h1 h2 c hc
  have : PreconnectedSpace (Icc (T / 2) (4 * T)) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨s, hs⟩ := intermediate_value_univ (f := fun s => displacementExcess (E 1 0 n) (ρ s))
    s₁ s₀
    ((continuous_displacementExcess (E 1 0 n)).comp hρc) ⟨h2.le.trans hc.1, hc.2.trans h1.le⟩
  refine ⟨ρ s, hmem _ (fun i => ?_) ?_, hs⟩
  · rw [(hρ s).1, map_zero]
    exact ⟨(neg_nonpos.2 zero_le_one), zero_le_two⟩
  · rw [(hρ s).2]
    exact s.2

include hlim in
/-- Near translations of a lattice, in a sequence of uniformizing groups of Poincaré extensions,
have regions and boxes of small measure: up to the group the regions lie in the boxes, they
eventually contain the points high in the frame, and the points near a region lie in it or, up to
the group, in one compact set. -/
theorem exists_band
    (hG : ∀ n, IsUniformizingGroup (G n) (MulAction.orbitRel.Quotient (G n) UpperHalfSpace3))
    (hlift : ∀ n, G n ≤ toIsometryEquiv.range) (hvw : LinearIndependent ℝ ![v, w])
    (hE : ∀ i j, ∀ᶠ n in l, E i j n ∈ G n ∧ Commute (E i j n) (E 1 0 n))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (H : ℝ) (W Box : α → Set UpperHalfSpace3) (C : Set UpperHalfSpace3) (η : ℝ),
      IsCompact C ∧ 0 < η ∧
      (∀ᶠ n in l, hyperbolicMeasure (Box n) ≤ ε) ∧
      (∀ᶠ n in l, ∀ q ∈ W n, ∃ δ ∈ G n, δ q ∈ Box n) ∧
      (∀ p : UpperHalfSpace3, H < (g⁻¹ • p).height → ∀ᶠ x in l ×ˢ 𝓝 p, x.2 ∈ W x.1) ∧
      ∀ᶠ n in l, ∀ q, (∃ q' ∈ W n, dist q q' < η) → q ∈ W n ∨ ∃ δ ∈ G n, δ q ∈ C := by
  set L := basisOfLinearIndependentOfCardEqFinrank hvw (by simp [Complex.finrank_real_complex])
  have hv : L 0 = v := by simp [L]
  have hw : L 1 = w := by simp [L]
  obtain ⟨T, hT, C, hC, hμC, hmem⟩ := exists_box g L hv hw hε
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (hvw.ne_zero (0 : Fin 2))
  set A : α → UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 := E 1 0
  set S : ℝ := ‖v‖ ^ 2 / (4 * T ^ 2) with hSdef
  have hS : 0 < S := by positivity
  have hA1 : ∀ᶠ n in l, A n ≠ 1 := by
    have h := (tendsto_displacementExcess hlim (g • ⟨0, 1, one_pos⟩)).comp
      (tendsto_id.prodMk tendsto_const_nhds)
    rw [inv_smul_smul] at h
    filter_upwards [h.eventually (lt_mem_nhds (show (0 : ℝ) < _ by positivity))] with n hn h1
    simp [displacementExcess, A] at hn h1
    simp [h1] at hn
  have key : ∀ᶠ n in l, A n ≠ 1 ∧ A n ∈ G n ∧ ∀ y, S / 2 ≤ displacementExcess (A n) y →
      displacementExcess (A n) y ≤ 2 * S → ∃ δ ∈ G n, Commute δ (A n) ∧ δ y ∈ C := by
    filter_upwards [eventually_exists_step hlim L hv hw hE hT hSdef hC hmem,
      eventually_exists_mem hlim L hv hT hSdef hmem, hA1, hE 1 0] with n hn hm h1 hAn
    refine ⟨h1, hAn.1, fun y hy1 hy2 => ?_⟩
    obtain ⟨Ψ, N, -, -, -, hpre, -⟩ := (hG n).exists_scaling (a := ⟨A n, hAn.1⟩)
      (fun γ => hlift n γ.2) fun h => h1 (congrArg Subtype.val h)
    obtain ⟨p, hpC, hp⟩ := hm _ ⟨hy1, hy2⟩
    refine subset_of_isPreconnected_of_forall_dist_lt (hpre (displacementExcess (A n) y))
      (Y := {x | ∃ δ ∈ G n, Commute δ (A n) ∧ δ x ∈ C}) one_pos ?_
      ⟨p, hp, 1, one_mem _, Commute.one_left _, hpC⟩ rfl
    rintro x - ⟨δ, hδ, hδA, hδC⟩ x' hx' hdist
    obtain ⟨δ', hδ', hδA', hδC'⟩ := hn (δ x')
      (mem_cthickening_of_dist_le _ (δ x) _ _ hδC (by rw [δ.dist_eq]; exact hdist.le))
      (by rwa [displacementExcess_apply_of_commute hδA, hx'])
      (by rwa [displacementExcess_apply_of_commute hδA, hx'])
    exact ⟨δ' * δ, mul_mem hδ' hδ, hδA'.mul_left hδA, hδC'⟩
  have hbox : ∀ n, ∃ B : Set UpperHalfSpace3, hyperbolicMeasure B ≤ ε ∧
      ((A n ≠ 1 ∧ A n ∈ G n ∧ ∀ y, S / 2 ≤ displacementExcess (A n) y →
        displacementExcess (A n) y ≤ 2 * S → ∃ δ ∈ G n, Commute δ (A n) ∧ δ y ∈ C) →
        ∀ q, displacementExcess (A n) q ≤ S → ∃ δ ∈ G n, δ q ∈ B) := fun n => by
    by_cases h : A n ≠ 1 ∧ A n ∈ G n
    · obtain ⟨Ψ, N, hN, hΨ, hcomm, -, hit⟩ := (hG n).exists_scaling (a := ⟨A n, h.2⟩)
        (fun γ => hlift n γ.2) fun e => h.1 (congrArg Subtype.val e)
      refine ⟨N ∪ ⋃ j : ℕ, (Ψ : UpperHalfSpace3 → UpperHalfSpace3)^[j] '' C,
        (measure_union_le _ _).trans ?_, fun ⟨_, _, hcov⟩ q hq => ?_⟩
      · rw [hN, zero_add]
        refine (measure_iUnion_le _).trans ?_
        simp only [(hyperbolicMeasure_image_iterate hΨ hC _).2]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
        exact hμC
      · rcases hit (2 * S) q (le_trans hq (by linarith)) with hqN | ⟨j, y, rfl, hy1, hy2⟩
        · exact ⟨1, one_mem _, .inl hqN⟩
        · obtain ⟨δ, hδ, hδA, hδC⟩ := hcov y (by linarith) hy2
          exact ⟨δ, hδ, .inr (mem_iUnion.2 ⟨j, δ y, hδC, (Function.Semiconj.iterate_right
            (hcomm ⟨δ, hδ⟩ (Subtype.ext hδA)) j y).symm⟩)⟩
    · exact ⟨∅, by simp, fun h' => absurd ⟨h'.1, h'.2.1⟩ h⟩
  choose B hBμ hB using hbox
  refine ⟨2 * T, fun n => {p | displacementExcess (A n) p ≤ S}, B, C,
    (Real.arcosh (1 + 2 * S) - Real.arcosh (1 + S)) / 2, hC, ?_, .of_forall hBμ,
    key.mono hB, fun p hp => ?_, ?_⟩
  · have : Real.arcosh (1 + S) < Real.arcosh (1 + 2 * S) :=
      (Real.arcosh_lt_arcosh (by linarith) (by linarith)).2 (by linarith)
    linarith
  · have hh := (g⁻¹ • p).height_pos
    have hlt : ‖v‖ ^ 2 / (2 * (g⁻¹ • p).height ^ 2) < S := by
      rw [hSdef, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_self_lt_mul_self (by positivity) hp, pow_pos hv0 2, pow_pos hT 2]
    exact ((tendsto_displacementExcess hlim p).eventually (gt_mem_nhds hlt)).mono
      fun x hx => hx.le
  · filter_upwards [key] with n ⟨_, _, hcov⟩ q ⟨q', hq', hd⟩
    by_cases hq : displacementExcess (A n) q ≤ S
    · exact .inl hq
    refine .inr ((hcov q (by linarith) ?_).imp fun δ hδ => ⟨hδ.1, hδ.2.2⟩)
    have h2 : dist (A n q') q' ≤ Real.arcosh (1 + S) := by
      rw [← abs_of_nonneg (dist_nonneg (x := A n q') (y := q')),
        ← abs_of_nonneg (Real.arcosh_nonneg (show 1 ≤ 1 + S by linarith)), ← Real.cosh_le_cosh,
        Real.cosh_arcosh (by linarith)]
      change Real.cosh (dist (A n q') q') - 1 ≤ S at hq'
      linarith
    have h3 : dist (A n q) q ≤ Real.arcosh (1 + 2 * S) := by
      have := dist_triangle4 (A n q) (A n q') q' q
      rw [(A n).dist_eq, dist_comm q' q] at this
      linarith
    rw [← abs_of_nonneg (dist_nonneg (x := A n q) (y := q)),
      ← abs_of_nonneg (Real.arcosh_nonneg (show 1 ≤ 1 + 2 * S by linarith)), ← Real.cosh_le_cosh,
      Real.cosh_arcosh (by linarith)] at h3
    rw [displacementExcess]
    linarith

end UpperHalfSpace3

end Canon

end
