/-
The standard zigzag, towards Habiro's Theorem 5.12 on pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Plug
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Translate
import Canon.Bridge.Proofs.Clasper.SlabCommutator.ZigzagProfile
import Canon.Other.Proofs.Lemmas.Manifold.Slab.GermPlacement

/-!
# The standard zigzag

Each of `n` strands runs up and down `2 * R + 1` times through the middle heights of the slab, in
passes beside its foot along the first axis at the distance `ε` from one another.  The turns are
tilted in depth by the parameter `a`.  The zigzag is isotopic to the straight tangle, for `a ≠ 0`
it is translatable, and it crosses the box of its passes in straight slots, so that a tangle on
the passes is plugged into it.

The isotopy to the straight tangle first makes the first coordinate increase strictly along the
wiggles, then straightens the heights, then shrinks the two other coordinates.

## Main definitions

* `Canon.SlabTangle.zigzag`: the zigzag;
* `Canon.SlabTangle.zigzagBox`: the chart of the box of the passes.

## Main results

* `Canon.SlabTangle.zigzag_isIsotopic`, `Canon.SlabTangle.isTranslatable_zigzag`;
* `Canon.SlabTangle.crosses_zigzag`, `Canon.SlabTangle.plug_zigzag_isIsotopic`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Real

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n R : ℕ} {ε a l σ : ℝ}

/-- The strand and the number of a pass. -/
def passIndex (n R : ℕ) : Fin (n * (2 * R + 1)) ≃ Fin n × Fin (2 * R + 1) := finProdFinEquiv.symm

/-- The place of a pass on the first axis. -/
def passPos (n R : ℕ) (ε : ℝ) (m : Fin (n * (2 * R + 1))) : ℝ :=
  ((passIndex n R m).1 : ℝ) + 1 + ε * ((passIndex n R m).2 : ℝ)

/-- A strand of the zigzag. -/
def zigzagArc (R : ℕ) (ε a : ℝ) (i : Fin n) (t : ℝ) : V :=
  !₂[(i : ℝ) + 1 + ε * (zigStep R (zigPhase R t) * (1 - smoothTransition (100 * t - 98))),
    a * zigTilt R (zigPhase R t), zigHeight R t]

/-! ### The deformations -/

/-- A parameter that increases strictly between the heights `1 / 100` and `99 / 100`. -/
def zigRamp (t : ℝ) : ℝ := smoothTransition ((t - 1 / 100) * (50 / 49))

theorem zigRamp_mem (t : ℝ) : zigRamp t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem monotone_zigRamp : Monotone zigRamp := fun _ _ h =>
  smoothTransition.monotone (by nlinarith)

theorem contDiff_zigRamp : ContDiff ℝ ∞ zigRamp :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)

theorem hasDerivAt_zigRamp (t : ℝ) : HasDerivAt zigRamp
    (deriv smoothTransition ((t - 1 / 100) * (50 / 49)) * (50 / 49)) t :=
  (hasDerivAt_smoothTransition _).comp t (h := fun y => (y - 1 / 100) * (50 / 49))
    ((((hasDerivAt_id' t).sub_const (1 / 100 : ℝ)).mul_const (50 / 49 : ℝ)).congr_deriv
      (one_mul _))

theorem zigRamp_lt {s t : ℝ} (hst : s < t) (ht0 : 1 / 100 < t) (ht : t ≤ 98 / 100) :
    zigRamp s < zigRamp t := by
  refine lt_of_le_of_lt (monotone_zigRamp (le_max_left s (1 / 100))) ?_
  have hm : max s (1 / 100) < t := max_lt hst ht0
  have h1 := le_max_right s (1 / 100 : ℝ)
  exact smoothTransition_strictMonoOn ⟨mul_nonneg (by linarith) (by norm_num), by linarith⟩
    ⟨mul_nonneg (by linarith) (by norm_num), by linarith⟩ (by linarith)

/-- A strand of a deformed zigzag: `l` adds the ramp to the turns passed, `σ` moves the height
towards the parameter. -/
def zigDeformArc (R : ℕ) (ε a l σ : ℝ) (i : Fin n) (t : ℝ) : V :=
  !₂[(i : ℝ) + 1 +
      ε * ((zigStep R (zigPhase R t) + l * zigRamp t) * (1 - smoothTransition (100 * t - 98))),
    a * zigTilt R (zigPhase R t), zigHeight R t + σ * (t - zigHeight R t)]

theorem zigDeformArc_zero (R : ℕ) (ε a : ℝ) :
    zigDeformArc (n := n) R ε a 0 0 = zigzagArc R ε a := by
  funext i t
  simp [zigDeformArc, zigzagArc]

/-- The parameters for which the deformed zigzag is a tangle. -/
structure IsZigParam (R : ℕ) (ε l σ : ℝ) : Prop where
  width_nonneg : 0 ≤ ε
  width_le : ε * (2 * R + 1) ≤ 1
  ramp_mem : l ∈ Icc (0 : ℝ) (1 / 2)
  height_mem : σ ∈ Icc (0 : ℝ) 1
  apart : σ = 1 ∨ 0 < ε ∧ (σ = 0 ∨ 0 < l)

theorem contDiff_zigDeformArc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε a l σ t : E → ℝ} (hε : ContDiff ℝ ∞ ε) (ha : ContDiff ℝ ∞ a) (hl : ContDiff ℝ ∞ l)
    (hσ : ContDiff ℝ ∞ σ) (ht : ContDiff ℝ ∞ t) (i : Fin n) :
    ContDiff ℝ ∞ fun x => zigDeformArc R (ε x) (a x) (l x) (σ x) i (t x) := by
  have hφ := contDiff_zigPhase (R := R).comp ht
  have hh := contDiff_zigHeight (R := R).comp ht
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [zigDeformArc]
  · exact contDiff_const.add (hε.mul
      (((contDiff_zigStep.comp hφ).add (hl.mul (contDiff_zigRamp.comp ht))).mul
        (contDiff_const.sub (smoothTransition.contDiff.comp
          ((contDiff_const.mul ht).sub contDiff_const)))))
  · exact ha.mul (contDiff_zigTilt.comp hφ)
  · exact hh.add (hσ.mul (ht.sub hh))

/-- Near the ends the deformed zigzag is vertical. -/
theorem zigDeformArc_of_end (R : ℕ) (ε a l σ : ℝ) (i : Fin n) {t : ℝ}
    (ht : t ≤ 1 / 100 ∨ 99 / 100 ≤ t) :
    zigDeformArc R ε a l σ i t = !₂[(i : ℝ) + 1, 0, t] := by
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  rcases ht with ht | ht
  · have hφ : zigPhase R t ≤ 0 :=
      zigPhase_one_div_fifty R ▸ (zigPhase_strictMono R).monotone (by linarith)
    have hr : zigRamp t = 0 := smoothTransition.zero_of_nonpos (by linarith)
    have hs : zigStep R (zigPhase R t) = (0 : ℕ) :=
      zigStep_eq (Nat.zero_le _) (fun h => absurd rfl h) fun _ => by push_cast; linarith
    have hz : zigTilt R (zigPhase R t) = 0 :=
      zigTilt_eq_zero (k := 0) (fun h => absurd rfl h) fun _ => by push_cast; linarith
    simp [zigDeformArc, hr, hs, hz, zigHeight_of_le (R := R) (show t ≤ 1 / 50 by linarith)]
  · have hφ : 2 * (R : ℝ) + 1 ≤ zigPhase R t :=
      zigPhase_top R ▸ (zigPhase_strictMono R).monotone (by linarith)
    have hz : zigTilt R (zigPhase R t) = 0 :=
      zigTilt_eq_zero (k := 2 * R) (fun _ => by push_cast; linarith) fun h => absurd rfl h
    simp [zigDeformArc, hz, smoothTransition.one_of_one_le (show 1 ≤ 100 * t - 98 by linarith),
      zigHeight_of_ge (R := R) (show 49 / 50 ≤ t by linarith)]

/-- The strands stay in their units of the first axis. -/
theorem zigDeformArc_zero_mem (hp : IsZigParam R ε l σ) (i : Fin n) (t : ℝ) :
    zigDeformArc R ε a l σ i t 0 ∈ Ico ((i : ℝ) + 1) ((i : ℝ) + 2) := by
  obtain ⟨hε, hεL, ⟨hl, hl'⟩, -, -⟩ := hp
  have hS := zigStep_nonneg R (zigPhase R t)
  have hS' := zigStep_le R (zigPhase R t)
  obtain ⟨hq, hq'⟩ := zigRamp_mem t
  have hr := smoothTransition.nonneg (100 * t - 98)
  have hr' := smoothTransition.le_one (100 * t - 98)
  set c := zigStep R (zigPhase R t) + l * zigRamp t
  set r := 1 - smoothTransition (100 * t - 98)
  have hc0 : 0 ≤ c * r := mul_nonneg (add_nonneg hS (mul_nonneg hl hq)) (by linarith)
  have hc1 : c * r ≤ 2 * (R : ℝ) + 1 / 2 := by
    have h1 : c ≤ 2 * (R : ℝ) + 1 / 2 := by
      linarith [(mul_le_of_le_one_right hl hq').trans hl']
    exact (mul_le_of_le_one_right (add_nonneg hS (mul_nonneg hl hq)) (by linarith)).trans h1
  have hlt : ε * (c * r) < 1 := by
    rcases hε.lt_or_eq with h | h
    · have := mul_le_mul_of_nonneg_left hc1 hε
      linarith
    · rw [← h, zero_mul]
      exact one_pos
  refine ⟨?_, ?_⟩ <;> simp [zigDeformArc, c, r] at hlt hc0 ⊢
  · exact mul_nonneg hε hc0
  · linarith

/-- The height of a deformed zigzag. -/
theorem zigDeformArc_height_mem (hσ : σ ∈ Icc (0 : ℝ) 1) (i : Fin n) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : zigDeformArc R ε a l σ i t 2 ∈ Ioo (0 : ℝ) 1 := by
  have h := (convex_Ioo (0 : ℝ) 1) (zigHeight_mem_Ioo (R := R) ht) ht
    (sub_nonneg.2 hσ.2) hσ.1 (sub_add_cancel 1 σ)
  simp only [smul_eq_mul] at h
  convert h using 1
  simp [zigDeformArc]
  ring

theorem zigDeformArc_deriv_ne_zero (hp : IsZigParam R ε l σ) (i : Fin n) (t : ℝ) :
    deriv (zigDeformArc R ε a l σ i) t ≠ 0 := by
  intro h0
  obtain ⟨hε, -, ⟨hl, -⟩, ⟨hσ, hσ'⟩, hap⟩ := hp
  have hD := ((contDiff_zigDeformArc (R := R) (n := n) (ε := fun _ => ε) (a := fun _ => a)
    (l := fun _ => l) (σ := fun _ => σ) contDiff_const contDiff_const contDiff_const
    contDiff_const contDiff_id i).differentiable (by simp) t).hasDerivAt
  rw [show deriv (fun x => zigDeformArc R ε a l σ i (id x)) t = 0 from h0] at hD
  have hh : HasDerivAt (zigHeight R) (deriv (zigHeight R) t) t :=
    (contDiff_zigHeight.differentiable (by simp) t).hasDerivAt
  have hz : (1 - σ) * deriv (zigHeight R) t + σ = 0 := by
    have e : HasDerivAt (fun y => zigHeight R y + σ * (y - zigHeight R y)) 0 t := by
      simpa [zigDeformArc] using hasDerivAt_coord hD 2
    have := (hh.add (((hasDerivAt_id' t).sub hh).const_mul σ)).unique e
    linarith
  rcases eq_or_ne σ 1 with rfl | hσ1
  · simp at hz
  obtain ⟨hεp, hap⟩ := hap.resolve_left hσ1
  -- beyond the wiggle the height increases
  have houter : ∀ k, k ≤ 2 * R → Even k → (k ≠ 0 → (k : ℝ) < zigPhase R t) →
      (k ≠ 2 * R → zigPhase R t < k + 1) → False := fun k hk he h1 h2 => by
    have := neg_one_pow_mul_deriv_zigHeight_pos hk h1 h2
    rw [he.neg_one_pow, one_mul] at this
    nlinarith [mul_pos (sub_pos.2 (lt_of_le_of_ne hσ' hσ1)) this]
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  rcases le_or_gt t (1 / 50) with ht | ht
  · refine houter 0 (Nat.zero_le _) (Even.zero) (fun h => absurd rfl h) fun _ => ?_
    have := (zigPhase_strictMono R).monotone ht
    rw [zigPhase_one_div_fifty] at this
    push_cast
    linarith
  rcases le_or_gt (98 / 100) t with ht' | ht'
  · refine houter (2 * R) le_rfl (even_two_mul R) (fun _ => ?_) fun h => absurd rfl h
    have := (zigPhase_strictMono R).monotone (show (49 / 50 : ℝ) ≤ t by linarith)
    rw [zigPhase_top] at this
    push_cast
    linarith
  -- in the wiggle the first coordinate increases or the height is not stationary
  set S' := ∑ k ∈ Finset.range (2 * R),
    deriv smoothTransition (2 * (zigPhase R t - (k + 1)) + 1 / 2) * 2
  set q' := deriv smoothTransition ((t - 1 / 100) * (50 / 49)) * (50 / 49)
  have hx : S' * (25 / 24 * (2 * (R : ℝ) + 1)) + l * q' = 0 := by
    have hr : HasDerivAt (fun y => 1 - smoothTransition (100 * y - 98)) 0 t := by
      refine (((hasDerivAt_smoothTransition _).comp t
        (((hasDerivAt_id' t).const_mul 100).sub_const 98)).const_sub 1).congr_deriv ?_
      rw [deriv_smoothTransition_eq_zero (Or.inl (by linarith))]
      ring
    have e : HasDerivAt (fun y => (i : ℝ) + 1 + ε *
        ((zigStep R (zigPhase R y) + l * zigRamp y) * (1 - smoothTransition (100 * y - 98)))) 0
            t := by
      simpa [zigDeformArc] using hasDerivAt_coord hD 0
    have := ((((((hasDerivAt_zigStep R _).comp t (hasDerivAt_zigPhase R t)).add
      ((hasDerivAt_zigRamp t).const_mul l)).mul hr).const_mul ε).const_add
        ((i : ℝ) + 1)).unique e
    rw [smoothTransition.zero_of_nonpos (show 100 * t - 98 ≤ 0 by linarith)] at this
    simp only [sub_zero, mul_one, mul_zero, add_zero, mul_eq_zero, hεp.ne', false_or] at this
    exact this
  have hD' : 0 < 25 / 24 * (2 * (R : ℝ) + 1) := by positivity
  have hS' : 0 ≤ S' := deriv_zigStep_nonneg R _
  have hq' : 0 < q' := mul_pos (deriv_smoothTransition_pos
    (mul_pos (by linarith) (by norm_num)) (by linarith)) (by norm_num)
  rcases hl.lt_or_eq with hlp | rfl
  · nlinarith [mul_pos hlp hq', mul_nonneg hS' hD'.le]
  obtain rfl : σ = 0 := hap.resolve_right (lt_irrefl 0)
  obtain ⟨j, hj, hjφ⟩ := exists_turn_of_deriv_zigHeight_eq_zero (R := R) (t := t) (by linarith)
  nlinarith [mul_pos (deriv_zigStep_pos hj hjφ) hD']

theorem zigDeformArc_injective (hp : IsZigParam R ε l σ) {i j : Fin n} {s t : ℝ}
    (e : zigDeformArc R ε a l σ i s = zigDeformArc R ε a l σ j t) : i = j ∧ s = t := by
  have hi := zigDeformArc_zero_mem (a := a) hp i s
  have hj := zigDeformArc_zero_mem (a := a) hp j t
  rw [e] at hi
  obtain rfl : i = j := by
    have h1 : ((i : ℕ) : ℝ) < (j : ℕ) + 1 := by linarith [hi.1, hj.2]
    have h2 : ((j : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith [hj.1, hi.2]
    exact Fin.ext (le_antisymm (Nat.lt_add_one_iff.1 (by exact_mod_cast h1))
      (Nat.lt_add_one_iff.1 (by exact_mod_cast h2)))
  refine ⟨rfl, ?_⟩
  have e0 := congrArg (fun x : V => x 0) e
  have e2 := congrArg (fun x : V => x 2) e
  simp [zigDeformArc] at e0 e2
  obtain ⟨hε, -, ⟨hl, -⟩, ⟨hσ, hσ'⟩, hap⟩ := hp
  rcases eq_or_ne σ 1 with rfl | hσ1
  · linarith
  obtain ⟨hεp, hap⟩ := hap.resolve_left hσ1
  -- the top part is alone at its heights
  have hsep : ∀ u v : ℝ, u ≤ 98 / 100 → 98 / 100 < v →
      zigHeight R u + σ * (u - zigHeight R u) ≠ zigHeight R v + σ * (v - zigHeight R v) := by
    intro u v hu hv
    rw [zigHeight_of_ge (R := R) (show 49 / 50 ≤ v by linarith)]
    nlinarith [zigHeight_le_of_le (R := R) hu]
  rcases le_or_gt s (98 / 100) with hs | hs <;> rcases le_or_gt t (98 / 100) with ht | ht
  rotate_left
  · exact absurd e2 (hsep s t hs ht)
  · exact absurd e2.symm (hsep t s ht hs)
  · rw [zigHeight_of_ge (R := R) (show 49 / 50 ≤ s by linarith),
      zigHeight_of_ge (R := R) (show 49 / 50 ≤ t by linarith)] at e2
    linarith
  rw [smoothTransition.zero_of_nonpos (show 100 * s - 98 ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (show 100 * t - 98 ≤ 0 by linarith)] at e0
  simp [hεp.ne'] at e0
  suffices key : ∀ u v, u ≤ v → v ≤ 98 / 100 →
      zigStep R (zigPhase R u) + l * zigRamp u = zigStep R (zigPhase R v) + l * zigRamp v →
      zigHeight R u + σ * (u - zigHeight R u) = zigHeight R v + σ * (v - zigHeight R v) → u = v by
    rcases le_total s t with h | h
    exacts [key s t h ht e0 e2, (key t s h hs e0.symm e2.symm).symm]
  clear e hi hj hsep e0 e2 hs ht
  intro s t hst ht e0 e2
  have hS := zigStep_monotone R ((zigPhase_strictMono R).monotone hst)
  have hq := mul_le_mul_of_nonneg_left (monotone_zigRamp hst) hl
  rcases hl.lt_or_eq with hlp | rfl
  · have hqq : zigRamp s = zigRamp t := mul_left_cancel₀ hlp.ne' (by linarith)
    rcases le_or_gt t (1 / 100) with h | h
    · rw [zigHeight_of_le (R := R) (show s ≤ 1 / 50 by linarith),
        zigHeight_of_le (R := R) (show t ≤ 1 / 50 by linarith)] at e2
      linarith
    · by_contra hne
      exact (zigRamp_lt (lt_of_le_of_ne hst hne) h ht).ne hqq
  · obtain rfl : σ = 0 := hap.resolve_right (lt_irrefl 0)
    exact eq_of_zigStep_eq_of_zigHeight_eq (R := R) (by linarith) (by linarith)

/-- A deformed zigzag. -/
def zigDeform (n : ℕ) (a : ℝ) (hp : IsZigParam R ε l σ) : SlabTangle n 0 where
  toFun := zigDeformArc R ε a l σ
  smooth i :=
    contDiff_zigDeformArc contDiff_const contDiff_const contDiff_const contDiff_const contDiff_id i
  deriv_ne_zero i t _ := zigDeformArc_deriv_ne_zero hp i t
  vertical := ⟨1 / 100, by norm_num, fun i t ht =>
    zigDeformArc_of_end R ε a l σ i (ht.imp le_of_lt fun h => by linarith)⟩
  mem_slab i _ ht := zigDeformArc_height_mem hp.height_mem i ht
  injective _ _ _ _ _ _ e := zigDeformArc_injective hp e
  avoids _ _ _ hf := by
    obtain ⟨j, -⟩ := hf
    exact j.elim0

/-- Deformed zigzags along smooth parameters are joined. -/
theorem zigDeform_joined {ε a l σ : ℝ → ℝ} (hε : ContDiff ℝ ∞ ε) (ha : ContDiff ℝ ∞ a)
    (hl : ContDiff ℝ ∞ l) (hσ : ContDiff ℝ ∞ σ) (hp : ∀ u, IsZigParam R (ε u) (l u) (σ u)) :
    Joined (zigDeform n (a 0) (hp 0)) (zigDeform n (a 1) (hp 1)) :=
  ⟨fun u => zigDeform n (a u) (hp u),
    fun i => contDiff_zigDeformArc (hε.comp contDiff_fst) (ha.comp contDiff_fst)
      (hl.comp contDiff_fst) (hσ.comp contDiff_fst) contDiff_snd i,
    ⟨1 / 100, by norm_num, fun u i t ht =>
      zigDeformArc_of_end R (ε u) (a u) (l u) (σ u) i (ht.imp le_of_lt fun h => by linarith)⟩,
    fun _ _ _ => ⟨rfl, rfl⟩⟩

/-! ### The zigzag -/

/-- The shifts of the passes of one strand stay within one unit. -/
def IsPassWidth (R : ℕ) (ε : ℝ) : Prop := 0 < ε ∧ ε * (2 * R + 1) ≤ 1

theorem IsPassWidth.isZigParam (hε : IsPassWidth R ε) : IsZigParam R ε 0 0 :=
  ⟨hε.1.le, hε.2, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, zero_le_one⟩, Or.inr ⟨hε.1, Or.inl rfl⟩⟩

/-- Widths between two widths are widths. -/
theorem IsPassWidth.interpolate {ε' c : ℝ} (hε : IsPassWidth R ε) (hε' : IsPassWidth R ε')
    (hc : c ∈ Icc (0 : ℝ) 1) : IsPassWidth R ((1 - c) * ε + c * ε') := by
  refine ⟨?_, ?_⟩
  · have := (convex_Ioi (0 : ℝ)) (mem_Ioi.2 hε.1) (mem_Ioi.2 hε'.1) (sub_nonneg.2 hc.2) hc.1
      (sub_add_cancel 1 c)
    simpa using this
  · have h1 := mul_le_mul_of_nonneg_left hε.2 (sub_nonneg.2 hc.2)
    have h2 := mul_le_mul_of_nonneg_left hε'.2 hc.1
    linarith

/-- The zigzag. -/
def zigzag (n R : ℕ) {ε : ℝ} (hε : IsPassWidth R ε) (a : ℝ) : SlabTangle n 0 where
  toFun := zigzagArc R ε a
  smooth := zigDeformArc_zero (n := n) R ε a ▸ (zigDeform n a hε.isZigParam).smooth
  deriv_ne_zero := zigDeformArc_zero (n := n) R ε a ▸ (zigDeform n a hε.isZigParam).deriv_ne_zero
  vertical := zigDeformArc_zero (n := n) R ε a ▸ (zigDeform n a hε.isZigParam).vertical
  mem_slab := zigDeformArc_zero (n := n) R ε a ▸ (zigDeform n a hε.isZigParam).mem_slab
  injective := zigDeformArc_zero (n := n) R ε a ▸ (zigDeform n a hε.isZigParam).injective
  avoids := zigDeformArc_zero (n := n) R ε a ▸ (zigDeform n a hε.isZigParam).avoids

theorem zigzag_eq_zigDeform (hε : IsPassWidth R ε) :
    zigzag n R hε a = zigDeform n a hε.isZigParam :=
  eq_of_toFun fun i t => (congrFun (congrFun (zigDeformArc_zero (n := n) R ε a) i) t).symm

/-- The zigzag is isotopic to the straight tangle. -/
theorem zigzag_isIsotopic {ε a : ℝ} (hε : IsPassWidth R ε) :
    (zigzag n R hε a).IsIsotopic (straight n 0) := by
  set S := smoothTransition
  have hS : ContDiff ℝ ∞ S := smoothTransition.contDiff
  have h0 := fun u => smoothTransition.nonneg u
  have h1 := fun u => smoothTransition.le_one u
  have hA : ∀ u, IsZigParam R ε (S u / 2) 0 := fun u =>
    ⟨hε.1.le, hε.2, ⟨by linarith [h0 u], by linarith [h1 u]⟩, ⟨le_rfl, zero_le_one⟩,
      Or.inr ⟨hε.1, Or.inl rfl⟩⟩
  have hB : ∀ u, IsZigParam R ε (1 / 2) (S u) := fun u =>
    ⟨hε.1.le, hε.2, ⟨by norm_num, le_rfl⟩, ⟨h0 u, h1 u⟩, Or.inr ⟨hε.1, Or.inr (by norm_num)⟩⟩
  have hC : ∀ u, IsZigParam R (ε * (1 - S u)) (1 / 2) 1 := fun u =>
    ⟨mul_nonneg hε.1.le (by linarith [h1 u]),
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hε.1.le (by linarith [h0 u]))
        (by positivity)).trans hε.2,
      ⟨by norm_num, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, Or.inl rfl⟩
  have jA := zigDeform_joined (n := n) (a := fun _ => a) contDiff_const contDiff_const
    (hS.div_const 2) contDiff_const hA
  have jB := zigDeform_joined (n := n) (a := fun _ => a) contDiff_const contDiff_const
    contDiff_const hS hB
  have jC := zigDeform_joined (n := n) (a := fun u => a * (1 - S u))
    (contDiff_const.mul (contDiff_const.sub hS)) (contDiff_const.mul (contDiff_const.sub hS))
    contDiff_const contDiff_const hC
  have eA : zigDeform n a (hA 1) = zigDeform n a (hB 0) := eq_of_toFun fun i t => by
    simp [zigDeform, S]
  have eB : zigDeform n a (hB 1) = zigDeform n (a * (1 - S 0)) (hC 0) := eq_of_toFun fun i t => by
    simp [zigDeform, S]
  have e0 : zigzag n R hε a = zigDeform n a (hA 0) :=
    (zigzag_eq_zigDeform hε).trans (eq_of_toFun fun i t => by simp [zigDeform, S])
  have e1 : zigDeform n (a * (1 - S 1)) (hC 1) = straight n 0 := eq_of_toFun fun i t => by
    simp [zigDeform, zigDeformArc, S]
  rw [e0]
  refine .trans _ _ _ (.rel _ _ jA) ?_
  rw [eA]
  refine .trans _ _ _ (.rel _ _ jB) ?_
  rw [eB, ← e1]
  exact .rel _ _ jC

/-- For tilted turns the zigzag is translatable. -/
theorem isTranslatable_zigzag {ε a : ℝ} (hε : IsPassWidth R ε) (ha : a ≠ 0) :
    (zigzag n R hε a).IsTranslatable := fun i t _ => by
  have e2 : (fun u => (zigzag n R hε a).toFun i u 2) = zigHeight R :=
    funext fun u => by simp [zigzag, zigzagArc]
  have e1 : (fun u => (zigzag n R hε a).toFun i u 1) = fun u => a * zigTilt R (zigPhase R u) :=
    funext fun u => by simp [zigzag, zigzagArc]
  rw [e1, e2]
  by_cases h : deriv (zigHeight R) t = 0
  · obtain ⟨j, hj, hjφ⟩ := exists_turn_of_deriv_zigHeight_eq_zero h
    have hd := (((hjφ ▸ hasDerivAt_zigTilt_turn hj :
      HasDerivAt (zigTilt R) 1 (zigPhase R t))).comp t (hasDerivAt_zigPhase R t)).const_mul a
    refine Or.inl ?_
    rw [show (fun u => a * zigTilt R (zigPhase R u)) =
      fun u => a * (zigTilt R ∘ zigPhase R) u from rfl, hd.deriv, one_mul]
    positivity
  · exact Or.inr h

/-! ### The box of the passes -/

/-- A coordinate that takes the feet `1, …, n * (2 * R + 1)` to the passes. -/
structure IsPassCoord (n R : ℕ) (ε : ℝ) (g : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  deriv_pos : ∀ x, 0 < deriv g x
  apply : ∀ m : Fin (n * (2 * R + 1)), g ((m : ℝ) + 1) = passPos n R ε m

theorem passPos_symm (i : Fin n) (j : Fin (2 * R + 1)) :
    passPos n R ε ((passIndex n R).symm (i, j)) = (i : ℝ) + 1 + ε * (j : ℝ) := by
  simp [passPos]

theorem strictMono_passPos {ε : ℝ} (hε : IsPassWidth R ε) : StrictMono (passPos n R ε) := by
  intro m m' h
  obtain ⟨⟨i, j⟩, rfl⟩ := (passIndex n R).symm.surjective m
  obtain ⟨⟨i', j'⟩, rfl⟩ := (passIndex n R).symm.surjective m'
  have h' : (j : ℕ) + (2 * R + 1) * i < (j' : ℕ) + (2 * R + 1) * i' := by
    simpa [passIndex, Fin.lt_def, finProdFinEquiv] using h
  rw [passPos_symm, passPos_symm]
  rcases lt_or_ge (i : ℕ) (i' : ℕ) with hi | hi
  · have h1 : ((i : ℕ) : ℝ) + 1 ≤ (i' : ℕ) := by exact_mod_cast hi
    have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((2 * R + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
    push_cast at h2
    have h3 : ε * ((j : ℕ) : ℝ) + ε ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h2 hε.1.le
      linarith [hε.2]
    linarith [mul_nonneg hε.1.le (Nat.cast_nonneg (α := ℝ) (j' : ℕ)), hε.1]
  · obtain rfl : i = i' := by
      refine Fin.ext (le_antisymm ?_ hi)
      by_contra hc
      have h1 := Nat.mul_le_mul_left (2 * R + 1) (not_le.1 hc)
      have := j'.isLt
      rw [Nat.mul_succ] at h1
      omega
    have h1 : ((j : ℕ) : ℝ) < (j' : ℕ) := by exact_mod_cast show (j : ℕ) < j' by omega
    linarith [mul_lt_mul_of_pos_left h1 hε.1]

theorem exists_isPassCoord {ε : ℝ} (hε : IsPassWidth R ε) : ∃ g, IsPassCoord n R ε g := by
  obtain ⟨g, hg, hd, ha⟩ := exists_increasing_apply_eq
    (a := fun m : Fin (n * (2 * R + 1)) => (m : ℝ) + 1) (fun m m' h => by
      have : ((m : ℕ) : ℝ) < (m' : ℕ) := by exact_mod_cast h
      linarith) (strictMono_passPos (n := n) hε)
  exact ⟨g, hg, hd, ha⟩

/-- The chart of the box of the passes: the middle fifth of the heights. -/
def zigzagBox (g : ℝ → ℝ) (x : V) : V := !₂[g (x 0), x 1, 1 / 2 + (x 2 - 1 / 2) / 15]

theorem fderiv_zigzagBox_apply {g : ℝ → ℝ} (hg : Differentiable ℝ g) (x v : V) (i : Fin 3)
    (hd : DifferentiableAt ℝ (zigzagBox g) x) :
    fderiv ℝ (zigzagBox g) x v i = ![deriv g (x 0), 1, 1 / 15] i * v i := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hd.hasFDerivAt
    (f := zigzagBox g)
  have hp : ∀ k : Fin 3, HasFDerivAt (fun v : V => v k) (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have h2 : HasFDerivAt (fun y => zigzagBox g y i)
      (![deriv g (x 0), 1, 1 / 15] i • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    fin_cases i
    · simpa [zigzagBox, Function.comp_def] using (hg _).hasDerivAt.comp_hasFDerivAt x (hp 0)
    · simpa [zigzagBox] using hp 1
    · have h3 := (((hp 2).sub_const (1 / 2 : ℝ)).const_mul (15⁻¹ : ℝ)).const_add (1 / 2 : ℝ)
      norm_num [zigzagBox, div_eq_inv_mul] at h3 ⊢
      exact h3
  simpa using congrArg (fun L : V →L[ℝ] ℝ => L v) (h1.unique h2)

theorem isPositiveEmbedding_zigzagBox {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hd : ∀ x, 0 < deriv g x) :
    Skein.IsPositiveEmbedding (standardOrientation 3) (zigzagBox g) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : V => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hs : ContDiff ℝ ∞ (zigzagBox g) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [zigzagBox]
    exacts [hg.comp (hc 0), hc 1,
      contDiff_const.add (((hc 2).sub contDiff_const).div_const 15)]
  refine isPositiveEmbedding_of_det_fderiv_pos hs (fun x y e => ?_) fun x => ?_
  · have h0 := congrArg (fun v : V => v 0) e
    have h1 := congrArg (fun v : V => v 1) e
    have h2 := congrArg (fun v : V => v 2) e
    simp [zigzagBox] at h0 h1 h2
    ext i
    fin_cases i
    exacts [(strictMono_of_deriv_pos hd).injective h0, h1, h2]
  · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply,
      fderiv_zigzagBox_apply (hg.differentiable (by simp)) x _ _ (hs.differentiable (by simp) x)]
    exact hd _

/-- The box lies in the middle heights. -/
theorem zigzagBox_height_mem {g : ℝ → ℝ} {N : ℕ} {x : V} (hx : x ∈ slotBox N) :
    zigzagBox g x 2 ∈ Icc (2 / 5 : ℝ) (3 / 5) := by
  obtain ⟨-, -, h1, h2⟩ := hx
  constructor <;> simp [zigzagBox] <;> linarith

/-- In the middle half of a pass the zigzag runs along the pass. -/
theorem zigzagArc_pass (i : Fin n) (j : Fin (2 * R + 1)) {t : ℝ}
    (h : |zigPhase R t - ((j : ℝ) + 1 / 2)| < 1 / 4) :
    zigzagArc R ε a i t = !₂[(i : ℝ) + 1 + ε * (j : ℝ), 0, zigHeight R t] := by
  obtain ⟨⟨h1, h2⟩, -, -, ht⟩ := zigPhase_pass_bounds j h
  rw [zigzagArc, zigStep_eq (k := j) (Nat.lt_add_one_iff.1 j.isLt) (fun _ => h1.le) fun _ => h2.le,
    zigTilt_eq_zero (k := j) (fun _ => h1.le) (fun _ => h2.le),
    smoothTransition.zero_of_nonpos (show 100 * t - 98 ≤ 0 by linarith)]
  simp

/-- In the middle fifth of the heights the zigzag runs along its passes. -/
theorem zigzagArc_mem_middle {ε a : ℝ} (_hε : IsPassWidth R ε) (i : Fin n) {t : ℝ}
    (ht : zigHeight R t ∈ Icc (2 / 5 : ℝ) (3 / 5)) :
    ∃ j : Fin (2 * R + 1), |zigPhase R t - ((j : ℝ) + 1 / 2)| < 1 / 4 ∧
      zigzagArc R ε a i t = !₂[(i : ℝ) + 1 + ε * (j : ℝ), 0, zigHeight R t] := by
  obtain ⟨j, hj⟩ := exists_pass_of_zigHeight_mem ht
  exact ⟨j, hj, zigzagArc_pass i j hj⟩

theorem zigHeight_strictMonoOn_pass (R : ℕ) (j : Fin (2 * R + 1)) :
    if Even (j : ℕ) then StrictMonoOn (zigHeight R) {t | |zigPhase R t - ((j : ℝ) + 1 / 2)| < 1 / 4}
    else StrictAntiOn (zigHeight R) {t | |zigPhase R t - ((j : ℝ) + 1 / 2)| < 1 / 4} := by
  have hsub : {t | |zigPhase R t - ((j : ℝ) + 1 / 2)| < 1 / 4} ⊆ passSet R j := fun t ht => by
    obtain ⟨⟨h1, h2⟩, -, -⟩ := zigPhase_pass_bounds j ht
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  have hm := (zigHeight_strictMonoOn (R := R) (Nat.lt_add_one_iff.1 j.isLt)).mono hsub
  split_ifs with h
  · simpa [h.neg_one_pow] using hm
  · intro x hx y hy hxy
    have := hm hx hy hxy
    simpa [(Nat.not_even_iff_odd.1 h).neg_one_pow] using this

/-- The pass `j` takes every middle height once, upwards for even `j`. -/
theorem existsUnique_zigHeight_eq (R : ℕ) (j : Fin (2 * R + 1)) {z : ℝ}
    (hz : z ∈ Icc (2 / 5 : ℝ) (3 / 5)) :
    ∃! t, |zigPhase R t - ((j : ℝ) + 1 / 2)| < 1 / 4 ∧ zigHeight R t = z := by
  have hinv : ∀ u, zigPhase R (1 / 50 + u * 24 / 25 / (2 * R + 1)) = u := fun u => by
    have : (2 * (R : ℝ) + 1) ≠ 0 := by positivity
    rw [zigPhase]
    field_simp
    ring
  have hjR : ((j : ℕ) : ℝ) + 1 ≤ ((2 * R + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
  push_cast at hjR
  have hval : ∀ θ ∈ Icc (1 / 4 : ℝ) (3 / 4),
      zigHeight R (1 / 50 + ((j : ℝ) + θ) * 24 / 25 / (2 * R + 1)) =
        1 / 2 - (-1) ^ (j : ℕ) * cos (π * θ) / 4 := fun θ hθ => by
    rw [zigHeight, hinv, zigBlend_eq_one ⟨by linarith [hθ.1, Nat.cast_nonneg (α := ℝ) (j : ℕ)],
      by linarith [hθ.2]⟩, mul_add, mul_comm π ((j : ℕ) : ℝ), add_comm ((j : ℕ) * π),
      cos_add_nat_mul_pi]
    ring
  have h4 : 7 / 10 ≤ cos (π * (1 / 4)) := le_cos_pi_mul (by norm_num) le_rfl
  have h34 : cos (π * (3 / 4)) = -cos (π * (1 / 4)) := by
    rw [← cos_pi_sub]
    ring_nf
  have hc : ContinuousOn (fun θ => 1 / 2 - (-1 : ℝ) ^ (j : ℕ) * cos (π * θ) / 4)
      (Icc (1 / 4) (3 / 4)) := by fun_prop
  obtain ⟨θ, hθ, hθz⟩ : z ∈ (fun θ => 1 / 2 - (-1 : ℝ) ^ (j : ℕ) * cos (π * θ) / 4) ''
      Ioo (1 / 4) (3 / 4) := by
    rcases Nat.even_or_odd (j : ℕ) with h | h
    · exact intermediate_value_Ioo (by norm_num) hc
        ⟨by rw [h.neg_one_pow]; linarith [hz.1], by rw [h.neg_one_pow, h34]; linarith [hz.2]⟩
    · exact intermediate_value_Ioo' (by norm_num) hc
        ⟨by rw [h.neg_one_pow, h34]; linarith [hz.1], by rw [h.neg_one_pow]; linarith [hz.2]⟩
  have hmem : |zigPhase R (1 / 50 + ((j : ℝ) + θ) * 24 / 25 / (2 * R + 1)) -
      ((j : ℝ) + 1 / 2)| < 1 / 4 := by
    rw [hinv, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2]
  refine ⟨_, ⟨hmem, (hval θ (Ioo_subset_Icc_self hθ)).trans hθz⟩, fun t ⟨ht, htz⟩ => ?_⟩
  have heq := htz.trans ((hval θ (Ioo_subset_Icc_self hθ)).trans hθz).symm
  have hm := zigHeight_strictMonoOn_pass R j
  split_ifs at hm
  exacts [hm.injOn ht hmem heq, hm.injOn ht hmem heq]

/-- The zigzag crosses the box of its passes in straight slots. -/
theorem crosses_zigzag {ε a : ℝ} (hε : IsPassWidth R ε) {g : ℝ → ℝ}
    (hg : IsPassCoord n R ε g) :
    Crosses (zigzagBox g) (∅ : Finset (Fin (n * (2 * R + 1)))) (zigzag n R hε a) where
  isPositiveEmbedding := isPositiveEmbedding_zigzagBox hg.contDiff hg.deriv_pos
  height x hx := by
    obtain ⟨h1, h2⟩ := zigzagBox_height_mem (g := g) hx
    exact ⟨by linarith, by linarith⟩
  fixed := by
    have h0 : fixedLines n 0 = ∅ := by simp [fixedLines]
    simp [h0]
  straight := by
    have hslot : ∀ m z, zigzagBox g (slotLine m z) =
        !₂[passPos n R ε m, 0, 1 / 2 + (z - 1 / 2) / 15] := fun m z => by
      ext k
      fin_cases k <;> simp [zigzagBox, slotLine_eq, hg.apply m]
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hy, x, hx, rfl⟩
      obtain ⟨i, t, -, ht⟩ := by simpa [SlabTangle.image] using hy
      have hh : zigHeight R t = zigzagBox g x 2 := by
        rw [← ht]
        simp [zigzag, zigzagArc]
      obtain ⟨h1, h2⟩ := zigzagBox_height_mem (g := g) hx
      obtain ⟨j, -, hj⟩ := zigzagArc_mem_middle (a := a) hε i
        (show zigHeight R t ∈ Icc (2 / 5 : ℝ) (3 / 5) from ⟨hh ▸ h1, hh ▸ h2⟩)
      refine ⟨slotLine ((passIndex n R).symm (i, j)) (1 / 2 + 15 * (zigHeight R t - 1 / 2)),
        mem_iUnion₂.2 ⟨_, Finset.notMem_empty _, mem_image_of_mem _
          ⟨by linarith, by linarith⟩⟩, ?_⟩
      rw [← ht, hslot, passPos_symm]
      refine Eq.trans ?_ hj.symm
      ext k
      fin_cases k <;> simp
    · rintro _ ⟨_, hm, rfl⟩
      obtain ⟨m, -, z, hz, rfl⟩ := mem_iUnion₂.1 hm
      obtain ⟨⟨i, j⟩, rfl⟩ := (passIndex n R).symm.surjective m
      obtain ⟨t, ⟨htj, htz⟩, -⟩ := existsUnique_zigHeight_eq R j
        (z := 1 / 2 + (z - 1 / 2) / 15) ⟨by linarith [hz.1], by linarith [hz.2]⟩
      obtain ⟨-, -, ht⟩ := zigPhase_pass_bounds j htj
      refine ⟨mem_iUnion.2 ⟨i, t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩,
        mem_image_of_mem _ (slotLine_mem_slotBox _ hz)⟩
      show zigzagArc R ε a i t = _
      rw [hslot, passPos_symm, zigzagArc_pass i j htj, htz]

/-- Neither the width, the tilt nor the coordinate of the box is seen after plugging. -/
theorem plug_zigzag_isIsotopic {ε ε' a a' : ℝ} (hε : IsPassWidth R ε) (hε' : IsPassWidth R ε')
    {g g' : ℝ → ℝ} (hg : IsPassCoord n R ε g) (hg' : IsPassCoord n R ε' g')
    (X : SlabTangle (n * (2 * R + 1)) 0) :
    ((crosses_zigzag (a := a) hε hg).plug X).IsIsotopic
      ((crosses_zigzag (a := a') hε' hg').plug X) := by
  set S := smoothTransition
  have hS : ContDiff ℝ ∞ S := smoothTransition.contDiff
  have hI : ∀ u, S u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  set G : ℝ → ℝ → ℝ := fun u x => (1 - S u) * g x + S u * g' x with hG
  set εu : ℝ → ℝ := fun u => (1 - S u) * ε + S u * ε'
  set au : ℝ → ℝ := fun u => (1 - S u) * a + S u * a'
  have hw : ∀ u, IsPassWidth R (εu u) := fun u => hε.interpolate hε' (hI u)
  have hgu : ∀ u, IsPassCoord n R (εu u) (G u) := fun u => by
    refine ⟨(contDiff_const.mul hg.contDiff).add (contDiff_const.mul hg'.contDiff), fun x => ?_,
      fun m => ?_⟩
    · have hd : HasDerivAt (G u) ((1 - S u) * deriv g x + S u * deriv g' x) x :=
        ((hg.contDiff.differentiable (by simp) x).hasDerivAt.const_mul _).add
          ((hg'.contDiff.differentiable (by simp) x).hasDerivAt.const_mul _)
      rw [hd.deriv]
      have := (convex_Ioi (0 : ℝ)) (mem_Ioi.2 (hg.deriv_pos x)) (mem_Ioi.2 (hg'.deriv_pos x))
        (sub_nonneg.2 (hI u).2) (hI u).1 (sub_add_cancel 1 (S u))
      simpa using this
    · simp only [hG, hg.apply, hg'.apply, passPos, εu]
      ring
  have he : ContDiff ℝ ∞ fun q : ℝ × V => zigzagBox (G q.1) q.2 := by
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × V => q.2 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [zigzagBox, hG]
    exacts [(((contDiff_const.sub (hS.comp contDiff_fst)).mul (hg.contDiff.comp (hc 0))).add
      ((hS.comp contDiff_fst).mul (hg'.contDiff.comp (hc 0)))), hc 1,
      contDiff_const.add (((hc 2).sub contDiff_const).div_const 15)]
  have hsm : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (zigzag n R (hw q.1) (au q.1)).toFun i q.2 := fun i => by
    have := contDiff_zigDeformArc (R := R) (n := n) (ε := fun q : ℝ × ℝ => εu q.1)
      (a := fun q => au q.1) (l := fun _ => 0) (σ := fun _ => 0)
      (((contDiff_const.sub (hS.comp contDiff_fst)).mul contDiff_const).add
        ((hS.comp contDiff_fst).mul contDiff_const))
      (((contDiff_const.sub (hS.comp contDiff_fst)).mul contDiff_const).add
        ((hS.comp contDiff_fst).mul contDiff_const))
      contDiff_const contDiff_const (t := fun q => q.2) contDiff_snd i
    simpa [zigDeformArc_zero, zigzag] using this
  have key := Crosses.plug_joined_family (X := X) he hsm
    (fun u => crosses_zigzag (hw u) (hgu u)) (δ := 1 / 100) (by norm_num) fun u i t ht => by
      have e : (zigzag n R (hw u) (au u)).toFun i t = !₂[(i : ℝ) + 1, 0, t] :=
        (congrFun (congrFun (zigDeformArc_zero (n := n) R (εu u) (au u)) i) t).symm.trans
          (zigDeformArc_of_end R _ _ _ _ i (ht.imp le_of_lt fun h => by linarith))
      refine ⟨e, fun ⟨x, hx, hxe⟩ => ?_⟩
      obtain ⟨h1, h2⟩ := zigzagBox_height_mem (g := G u) hx
      rw [hxe, e] at h1 h2
      simp at h1 h2
      rcases ht with ht | ht <;> linarith
  refine .rel _ _ ?_
  convert key using 1
  · refine eq_of_toFun fun i t => ?_
    simp [Crosses.plug_toFun, zigzag, hG, εu, au, S]
  · refine eq_of_toFun fun i t => ?_
    simp [Crosses.plug_toFun, zigzag, hG, εu, au, S]

/-- The passes may lie at the distance `1 / (2 * R + 1)`. -/
theorem isPassWidth_inv (R : ℕ) : IsPassWidth R (1 / (2 * R + 1) : ℝ) :=
  ⟨by positivity, by field_simp; rfl⟩

end Canon.SlabTangle

end
