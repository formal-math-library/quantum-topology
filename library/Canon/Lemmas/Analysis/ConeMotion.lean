/-
Isotopies that move a cone near its apex.
-/
import Mathlib.Topology.Connected.Clopen
import Canon.Lemmas.Analysis.LipschitzPerturbation

/-!
# Moving a cone

The cone on a complex is the image of non-negative coordinates under a linear map.  If this map
stays injective on the cone while it moves, then an isotopy of the space moves the image, and it may
be supported as close to the apex as one likes.  For a small motion the displacement is Lipschitz on
the cone, with a small constant, and extends to the space; after a cut-off the identity plus the
displacement is a homeomorphism.

## Main definitions

* `ConeMotion.IsMovable`: two sets are the same near the origin up to such isotopies.
* `ConeMotion.cone`, `ConeMotion.cone`: the non-negative coordinates on the faces of a complex, and
  the cone in space with given corners.

## Main results

* `ConeMotion.isMovable_of_path`: a cone may be moved as long as its faces meet only in common
  faces.
-/

open scoped NNReal Topology
open Set Filter Function

noncomputable section

namespace ConeMotion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- A Lipschitz map that vanishes at the origin, cut off near the origin, is Lipschitz with three
times the constant. -/
theorem lipschitzWith_cutoff {g : E → E} {c : ℝ≥0} (hg : LipschitzWith c g) (h0 : g 0 = 0) {r : ℝ}
    (hr : 0 < r) : LipschitzWith (3 * c) fun x => max 0 (min 1 (2 - ‖x‖ / r)) • g x := by
  set χ : E → ℝ := fun x => max 0 (min 1 (2 - ‖x‖ / r)) with hχ
  have h1 (x) : |χ x| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have h2 (x y) : |χ x - χ y| ≤ ‖x - y‖ / r := by
    have e : 2 - ‖x‖ / r - (2 - ‖y‖ / r) = -((‖x‖ - ‖y‖) / r) := by ring
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
    rw [e, abs_neg, abs_div, abs_of_pos hr]
    gcongr
    exact abs_norm_sub_norm_le x y
  have h3 {x y : E} (h : ‖y‖ ≤ ‖x‖) : ‖χ x • g x - χ y • g y‖ ≤ 3 * c * ‖x - y‖ := by
    have e : χ x • g x - χ y • g y = χ x • (g x - g y) + (χ x - χ y) • g y := by module
    have h4 := hg.norm_sub_le x y
    rcases le_or_gt (2 * r) ‖y‖ with h5 | h5
    · have h6 {z : E} (hz : 2 * r ≤ ‖z‖) : χ z = 0 := by
        have : 2 ≤ ‖z‖ / r := (le_div_iff₀ hr).2 hz
        exact max_eq_left ((min_le_right _ _).trans (by linarith))
      rw [h6 h5, h6 (h5.trans h), zero_smul, zero_smul, sub_zero, norm_zero]
      positivity
    · have h6 : ‖g y‖ ≤ c * (2 * r) := by
        have := hg.norm_sub_le y 0
        rw [h0, sub_zero, sub_zero] at this
        exact this.trans (by gcongr)
      calc ‖χ x • g x - χ y • g y‖ ≤ 1 * (c * ‖x - y‖) + ‖x - y‖ / r * (c * (2 * r)) := by
            rw [e]
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            gcongr
            exacts [h1 x, h2 x y]
        _ = 3 * c * ‖x - y‖ := by
            field_simp
            ring
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat]
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact h3 h
  · rw [norm_sub_rev, norm_sub_rev x]
    exact h3 h


/-! ### Small motions -/

/-- Near the origin the set `S` is carried to `S'` by isotopies of the space that keep the origin
and are supported as close to it as one likes. -/
def IsMovable (S S' : Set E) : Prop :=
  ∀ U ∈ 𝓝 (0 : E), ∃ Φ : unitInterval → (E ≃ₜ E),
    (Continuous fun p : unitInterval × E => Φ p.1 p.2) ∧ Φ 0 = Homeomorph.refl E ∧
      (∀ t, ∀ x ∉ U, Φ t x = x) ∧ (∀ t, Φ t 0 = 0) ∧ ∀ᶠ x in 𝓝 0, Φ 1 x ∈ S' ↔ x ∈ S

omit [NormedSpace ℝ E] in
/-- Two motions one after the other. -/
theorem IsMovable.trans {S S' S'' : Set E} (h : IsMovable S S') (h' : IsMovable S' S'') :
    IsMovable S S'' := by
  intro U hU
  obtain ⟨Φ, hc, h0, hs, hf, hS⟩ := h U hU
  obtain ⟨Ψ, hc', h0', hs', hf', hS'⟩ := h' U hU
  refine ⟨fun t => (Φ t).trans (Ψ t), hc'.comp (continuous_fst.prodMk hc), ?_, fun t x hx => ?_,
    fun t => ?_, ?_⟩
  · simp only [h0, h0']
    rfl
  · rw [Homeomorph.trans_apply, hs t x hx, hs' t x hx]
  · rw [Homeomorph.trans_apply, hf, hf']
  · have h1 : Tendsto (Φ 1) (𝓝 0) (𝓝 0) := by
      have := (Φ 1).continuous.tendsto 0
      rwa [hf] at this
    filter_upwards [hS, h1.eventually hS'] with x h2 h3
    exact h3.trans h2

/-- If the second of two maps on a set of parameters differs from the first by a map which is
Lipschitz, with a small constant, in the values of the first, then the image of the first may be
moved to that of the second. -/
theorem isMovable_of_norm_sub_le [FiniteDimensional ℝ E] {V : Type*} {K : Set V} {W W' : V → E}
    {o : V} (ho : o ∈ K) (h0 : W o = 0) (h0' : W' o = 0) {c : ℝ≥0}
    (hc : 3 * (lipschitzExtensionConstant E * c) < 1)
    (h : ∀ a ∈ K, ∀ b ∈ K, ‖W' a - W a - (W' b - W b)‖ ≤ c * ‖W a - W b‖) :
    IsMovable (W '' K) (W' '' K) := by
  classical
  intro U hU
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  -- the displacement
  let f : E → E := fun x => if hx : ∃ a ∈ K, W a = x then W' hx.choose - x else 0
  have hf {a : V} (ha : a ∈ K) : f (W a) = W' a - W a := by
    have hx : ∃ b ∈ K, W b = W a := ⟨a, ha, rfl⟩
    have h1 := h _ hx.choose_spec.1 a ha
    rw [hx.choose_spec.2, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h1
    exact (dif_pos hx).trans h1
  have hL : LipschitzOnWith c f (W '' K) := LipschitzOnWith.of_dist_le_mul (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [dist_eq_norm, dist_eq_norm, hf ha, hf hb]
    exact h a ha b hb)
  obtain ⟨g, hg, hfg⟩ := hL.extend_finite_dimension
  have hg0 : g 0 = 0 := by
    rw [← hfg ⟨o, ho, h0⟩, ← h0, hf ho, h0', h0, sub_zero]
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  have hr2 := half_pos hr
  set ξ : E → E := fun x => max 0 (min 1 (2 - ‖x‖ / (r / 2))) • g x with hξ
  have hξL := lipschitzWith_cutoff hg hg0 hr2
  have hξt (t : unitInterval) : LipschitzWith (3 * (lipschitzExtensionConstant E * c))
      fun x => (t : ℝ) • ξ x := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans
      (by simpa [dist_eq_norm] using hξL.dist_le_mul x y)
  have hξ0 : ξ 0 = 0 := by simp [hξ, hg0]
  refine ⟨fun t => LipschitzPerturbation.homeomorph _ (hξt t) hc, ?_, ?_, fun t x hx => ?_,
    fun t => ?_, ?_⟩
  · have := hξL.continuous
    simp only [LipschitzPerturbation.homeomorph_apply]
    fun_prop
  · ext x
    simp
  · have h1 : r ≤ ‖x‖ := by
      by_contra! h1
      exact hx (hrU (by simpa using h1))
    have h2 : max 0 (min 1 (2 - ‖x‖ / (r / 2))) = 0 := by
      have : 2 ≤ ‖x‖ / (r / 2) := (le_div_iff₀ hr2).2 (by linarith)
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    simp [hξ, h2]
  · simp [hξ0]
  -- near the origin nothing is cut off
  set F := LipschitzPerturbation.homeomorph _ (hξt 1) hc with hF
  have h1 {a : V} (ha : a ∈ K) (h2 : ‖W a‖ ≤ r / 2) : F (W a) = W' a := by
    have h3 : max 0 (min 1 (2 - ‖W a‖ / (r / 2))) = 1 := by
      have : ‖W a‖ / (r / 2) ≤ 1 := (div_le_one hr2).2 h2
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    rw [hF, LipschitzPerturbation.homeomorph_apply, hξ]
    simp only [Set.Icc.coe_one, one_smul, h3]
    rw [← hfg ⟨a, ha, rfl⟩, hf ha, add_sub_cancel]
  have h2 : F 0 = 0 := by simp [hF, hξ0]
  have hc1 : (c : ℝ) < 1 / 2 := by
    have h3 : (1 : ℝ≥0) ≤ lipschitzExtensionConstant E := by
      rw [lipschitzExtensionConstant]
      exact le_max_right _ _
    have h4 : 3 * c < 1 := lt_of_le_of_lt (by gcongr; exact le_mul_of_one_le_left c.2 h3) hc
    have : 3 * (c : ℝ) < 1 := by exact_mod_cast h4
    linarith
  have h3 : ∀ᶠ x in 𝓝 (0 : E), ‖F x‖ < r / 4 := by
    have := (F.continuous.norm.tendsto 0)
    rw [h2, norm_zero] at this
    exact this.eventually_lt_const (by positivity)
  have h4 : ∀ᶠ x in 𝓝 (0 : E), ‖x‖ < r / 2 := by
    have := (continuous_norm.tendsto (0 : E))
    rw [norm_zero] at this
    exact this.eventually_lt_const hr2
  filter_upwards [h3, h4] with x hx hx'
  constructor
  · rintro ⟨b, hb, e⟩
    have h5 := h b hb o ho
    rw [h0, h0', sub_zero, sub_zero, sub_zero] at h5
    have h6 := norm_sub_norm_le (W b) (W' b)
    rw [norm_sub_rev] at h6
    have h7 : ‖W b‖ ≤ r / 2 := by
      rw [← e] at hx
      nlinarith [norm_nonneg (W b)]
    exact ⟨b, hb, F.injective ((h1 hb h7).trans e)⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, (h1 ha hx'.le).symm⟩

/-! ### Cones -/

variable {ι : Type*}

/-- The non-negative coordinates on the simplices of a complex. -/
def coords (F : Set (Set ι)) : Set (ι → ℝ) := {a | 0 ≤ a ∧ ∃ s ∈ F, support a ⊆ s}

variable [Fintype ι] {F : Set (Set ι)}

/-- The non-negative coordinates on the simplices of a complex are a closed set. -/
theorem isClosed_coords : IsClosed (coords F) := by
  have h : coords F = ⋃ s ∈ F, Ici 0 ∩ ⋂ i ∈ sᶜ, {a : ι → ℝ | a i = 0} := by
    ext a
    simp only [mem_iUnion, mem_inter_iff, mem_iInter, exists_prop]
    constructor
    · rintro ⟨h0, s, hs, h⟩
      exact ⟨s, hs, h0, fun i hi => not_not.1 (mt (@h i) hi)⟩
    · rintro ⟨s, hs, h0, h⟩
      exact ⟨h0, s, hs, fun i => not_imp_comm.1 (h i)⟩
  rw [h]
  exact (toFinite F).isClosed_biUnion fun s _ => isClosed_Ici.inter <| isClosed_biInter fun i _ =>
    isClosed_eq (continuous_apply i) continuous_const

/-- The cone with the corners `w`. -/
def cone (F : Set (Set ι)) (w : ι → E) : Set E := (fun a => ∑ i, a i • w i) '' coords F

/-- The faces of the cone with the corners `w` meet only in common faces. -/
def IsEmbedded (F : Set (Set ι)) (w : ι → E) : Prop :=
  InjOn (fun a : ι → ℝ => ∑ i, a i • w i) (coords F)

/-- A sum of multiples of vectors. -/
theorem norm_sum_smul_le (d : ι → ℝ) (w : ι → E) :
    ‖∑ i, d i • w i‖ ≤ Fintype.card ι * ‖w‖ * ‖d‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖w‖ * ‖d‖) fun i _ => ?_).trans ?_)
  · rw [norm_smul, mul_comm]
    gcongr
    exacts [norm_le_pi_norm w i, norm_le_pi_norm d i]
  · rw [Finset.card_univ, nsmul_eq_mul, mul_assoc]

namespace IsEmbedded

variable {w : ι → E} (hw : IsEmbedded F w)
include hw

/-- If the faces of a cone meet only in common faces, then the distance of two of its points is at
least a multiple of that of their coordinates. -/
theorem exists_pos_mul_norm_le :
    ∃ ε > 0, ∀ a ∈ coords F, ∀ b ∈ coords F, ε * ‖a - b‖ ≤ ‖∑ i, (a - b) i • w i‖ := by
  set D : Set (ι → ℝ) := {d | d⁺ ∈ coords F ∧ d⁻ ∈ coords F} with hD
  have h1 : IsClosed (D ∩ Metric.sphere 0 1) := by
    refine IsClosed.inter ((isClosed_coords.preimage ?_).inter (isClosed_coords.preimage ?_))
      Metric.isClosed_sphere
    · exact continuous_pi fun i => (continuous_apply i).sup (continuous_const (y := (0 : ℝ)))
    · exact continuous_pi fun i => (continuous_apply i).neg.sup (continuous_const (y := (0 : ℝ)))
  have h2 : IsCompact (D ∩ Metric.sphere 0 1) :=
    (isCompact_sphere 0 1).of_isClosed_subset h1 inter_subset_right
  have h3 {d : ι → ℝ} (hd : d ∈ D) (h : ∑ i, d i • w i = 0) : d = 0 := by
    have h4 : ∑ i, d⁺ i • w i = ∑ i, d⁻ i • w i := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← sub_smul]
        exact congrArg (fun e : ι → ℝ => e i • w i) (posPart_sub_negPart d)
    rw [← posPart_sub_negPart d, hw hd.1 hd.2 h4, sub_self]
  have hle {a b : ι → ℝ} (ha : a ∈ coords F) (hb : 0 ≤ b) (h : b ≤ a) : b ∈ coords F := by
    obtain ⟨-, s, hs, has⟩ := ha
    refine ⟨hb, s, hs, fun i hi => has fun h0 => hi (le_antisymm ?_ (hb i))⟩
    exact h0 ▸ h i
  have h4 {a b : ι → ℝ} (ha : a ∈ coords F) (hb : b ∈ coords F) : a - b ∈ D := by
    refine ⟨hle ha (posPart_nonneg _) ?_, hle hb (negPart_nonneg _) ?_⟩
    · rw [posPart_def]
      exact sup_le (sub_le_self _ hb.1) ha.1
    · rw [negPart_def]
      exact sup_le (by simpa using ha.1) hb.1
  have hr {a : ι → ℝ} (ha : a ∈ coords F) {r : ℝ} (hr : 0 < r) : r • a ∈ coords F := by
    obtain ⟨h0, s, hs, has⟩ := ha
    exact ⟨smul_nonneg hr.le h0, s, hs, (support_const_smul_subset r a).trans has⟩
  obtain ⟨ε, hε, h5⟩ : ∃ ε > 0, ∀ d ∈ D ∩ Metric.sphere 0 1, ε ≤ ‖∑ i, d i • w i‖ := by
    rcases (D ∩ Metric.sphere (0 : ι → ℝ) 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun d hd => by simp [h] at hd⟩
    obtain ⟨d, hd, h6⟩ := h2.exists_isMinOn h
      (f := fun d => ‖∑ i, d i • w i‖) (Continuous.continuousOn (by fun_prop))
    refine ⟨‖∑ i, d i • w i‖, norm_pos_iff.2 fun h7 => ?_, fun e he => h6 he⟩
    simpa [h3 hd.1 h7] using hd.2
  refine ⟨ε, hε, fun a ha b hb => ?_⟩
  rcases eq_or_ne (a - b) 0 with h6 | h6
  · simp [h6]
  have h7 : 0 < ‖a - b‖⁻¹ := inv_pos.2 (norm_pos_iff.2 h6)
  have h8 : ‖a - b‖⁻¹ • (a - b) ∈ D ∩ Metric.sphere 0 1 := by
    refine ⟨?_, by simp [norm_smul, h6]⟩
    rw [smul_sub]
    exact h4 (hr ha h7) (hr hb h7)
  have h9 := h5 _ h8
  simp_rw [Pi.smul_apply, smul_assoc, ← Finset.smul_sum] at h9
  rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div] at h9
  exact (le_div_iff₀ (norm_pos_iff.2 h6)).1 h9

/-- The same bound holds for all cones with corners near the given ones. -/
theorem exists_eventually_mul_norm_le : ∃ ε > 0, ∀ᶠ w' in 𝓝 w, ∀ a ∈ coords F, ∀ b ∈ coords F,
    ε * ‖a - b‖ ≤ ‖∑ i, a i • w' i - ∑ i, b i • w' i‖ := by
  obtain ⟨ε, hε, h1⟩ := hw.exists_pos_mul_norm_le
  have h2 : ∀ᶠ w' in 𝓝 w, Fintype.card ι * ‖w - w'‖ < ε / 2 := by
    have : Tendsto (fun w' => Fintype.card ι * ‖w - w'‖) (𝓝 w) (𝓝 (Fintype.card ι * ‖w - w‖)) :=
      Continuous.tendsto (by fun_prop) w
    rw [sub_self, norm_zero, mul_zero] at this
    exact this.eventually_lt_const (by positivity)
  refine ⟨ε / 2, half_pos hε, h2.mono fun w' h2 a ha b hb => ?_⟩
  have h3 : ∑ i, (a - b) i • w i =
      (∑ i, a i • w' i - ∑ i, b i • w' i) + ∑ i, (a - b) i • (w - w') i := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.sub_apply]
      module
  have h4 := (h1 a ha b hb).trans (h3 ▸ norm_add_le _ _)
  have h5 := norm_sum_smul_le (a - b) (w - w')
  have h6 := mul_le_mul_of_nonneg_right h2.le (norm_nonneg (a - b))
  linarith

/-- If the faces of a cone meet only in common faces, then so do those of each cone with corners
near its own. -/
theorem eventually : ∀ᶠ w' in 𝓝 w, IsEmbedded F w' := by
  obtain ⟨ε, hε, h⟩ := hw.exists_eventually_mul_norm_le
  refine h.mono fun w' h a ha b hb hab => ?_
  have h1 := h a ha b hb
  rw [sub_eq_zero.2 hab, norm_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (a - b)]))

/-- A cone whose faces meet only in common faces may be moved to all cones with corners near its
own, and these to each other. -/
theorem eventually_isMovable [FiniteDimensional ℝ E] (hF : F.Nonempty) :
    ∀ᶠ p : (ι → E) × (ι → E) in 𝓝 (w, w), IsMovable (cone F p.1) (cone F p.2) := by
  obtain ⟨ε, hε, h1⟩ := hw.exists_eventually_mul_norm_le
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ≥0, 0 < c ∧ 3 * (lipschitzExtensionConstant E * c) < 1 := by
    have h := lipschitzExtensionConstant_pos E
    refine ⟨(6 * lipschitzExtensionConstant E)⁻¹, by positivity, ?_⟩
    rw [mul_inv, mul_left_comm (lipschitzExtensionConstant E), mul_inv_cancel₀ h.ne', mul_one,
      ← div_eq_mul_inv, div_lt_one (by norm_num)]
    norm_num
  have h2 : ∀ᶠ p : (ι → E) × (ι → E) in 𝓝 (w, w), Fintype.card ι * ‖p.2 - p.1‖ < c * ε := by
    have : Tendsto (fun p : (ι → E) × (ι → E) => Fintype.card ι * ‖p.2 - p.1‖) (𝓝 (w, w))
        (𝓝 (Fintype.card ι * ‖w - w‖)) := Continuous.tendsto (by fun_prop) (w, w)
    rw [sub_self, norm_zero, mul_zero] at this
    exact this.eventually_lt_const (by positivity)
  filter_upwards [continuous_fst.continuousAt.eventually h1, h2] with p h1 h2
  obtain ⟨s, hs⟩ := hF
  refine isMovable_of_norm_sub_le (o := 0) ⟨le_rfl, s, hs, by simp⟩ (by simp) (by simp) hc
    fun a ha b hb => ?_
  have h3 : ∑ i, a i • p.2 i - ∑ i, a i • p.1 i - (∑ i, b i • p.2 i - ∑ i, b i • p.1 i) =
      ∑ i, (a - b) i • (p.2 - p.1) i := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.sub_apply]
      module
  rw [h3]
  calc ‖∑ i, (a - b) i • (p.2 - p.1) i‖ ≤ c * ε * ‖a - b‖ :=
        (norm_sum_smul_le _ _).trans (mul_le_mul_of_nonneg_right h2.le (norm_nonneg _))
    _ ≤ c * ‖∑ i, a i • p.1 i - ∑ i, b i • p.1 i‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1 a ha b hb) c.2

end IsEmbedded

/-- **Moving a cone:** if the faces of a cone meet only in common faces all the time, then it may be
moved from each of its positions to each other one. -/
theorem isMovable_of_path [FiniteDimensional ℝ E] (hF : F.Nonempty) {w : ℝ → ι → E}
    (hc : Continuous w) (hw : ∀ s, IsEmbedded F (w s)) (s t : ℝ) :
    IsMovable (cone F (w s)) (cone F (w t)) := by
  refine PreconnectedSpace.induction₂' (fun s t => IsMovable (cone F (w s)) (cone F (w t)))
    (fun s => ?_) ⟨fun _ _ _ => IsMovable.trans⟩ s t
  have h := (hw s).eventually_isMovable hF
  have h1 : Tendsto (fun t => (w s, w t)) (𝓝 s) (𝓝 (w s, w s)) :=
    tendsto_const_nhds.prodMk_nhds (hc.tendsto s)
  have h2 : Tendsto (fun t => (w t, w s)) (𝓝 s) (𝓝 (w s, w s)) :=
    (hc.tendsto s).prodMk_nhds tendsto_const_nhds
  exact (h1.eventually h).and (h2.eventually h)

/-! ### Subdivisions -/

variable {κ : Type*} [Fintype κ] {F' : Set (Set κ)} {r : ι → κ → ℝ}

/-- The corners of a subdivision of a cone. -/
theorem sum_subdivision (r : ι → κ → ℝ) (w : κ → E) (a : ι → ℝ) :
    ∑ p, a p • ∑ i, r p i • w i = ∑ i, (∑ p, a p • r p) i • w i := by
  simp only [Finset.smul_sum, Finset.sum_apply, Finset.sum_smul, Pi.smul_apply, smul_assoc]
  exact Finset.sum_comm

/-- A subdivision of a cone is the same cone. -/
theorem cone_subdivision (h : cone F r = coords F') (w : κ → E) :
    cone F (fun p => ∑ i, r p i • w i) = cone F' w := by
  simp only [cone, sum_subdivision, ← h, image_image]

/-- If the faces of a subdivision meet only in common faces, then so do those of the cone. -/
theorem IsEmbedded.of_subdivision (h : cone F r = coords F') {w : κ → E}
    (hw : IsEmbedded F fun p => ∑ i, r p i • w i) : IsEmbedded F' w := by
  simp only [IsEmbedded, sum_subdivision] at hw
  rw [IsEmbedded, ← h]
  exact InjOn.image_of_comp hw

end ConeMotion
