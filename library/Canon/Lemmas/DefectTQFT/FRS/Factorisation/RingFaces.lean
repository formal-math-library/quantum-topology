/-
The faces of a decomposition with the figure round a circle to cut along.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleFrames

/-!
# Faces round the circle

The loop of the figure round the circle is seen from the centre `(0, 3)` of its window under each
angle once, so in the band it is the graph of a height over the angle.  The band less this graph
and less the two lines to it consists of two planes, one on either side; outside the band the
faces of the decomposition are as before.

## Main results

* `DefectTQFT.FRS.exists_loopHeight`: the loop as a graph over the angle.
* `DefectTQFT.FRS.IsCircleCollar.nonempty_homeomorph_graphFace`: the region between two graphs
  over one period of the angle is a face.
* `DefectTQFT.FRS.IsCircleCollar.faces_ringNet`: the faces are plane.

This file is a lemma library.
-/

open CategoryTheory Set Filter Metric Real
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

/-! ### The loop as a graph -/

/-- The equation of the loop in polar coordinates about the centre of the window. -/
def loopEquation (φ ρ : ℝ) : ℝ :=
  (ρ * sin φ) ^ 2 + (ρ * cos φ - (ρ * sin φ) ^ 2 / 2) ^ 2

theorem continuous_loopEquation : Continuous fun p : ℝ × ℝ => loopEquation p.1 p.2 := by
  unfold loopEquation
  fun_prop

/-- Seen from the centre the inside of the loop is a star. -/
theorem loopEquation_lt {φ ρ τ : ℝ} (h : loopEquation φ ρ ≤ 4) (hτ : 0 ≤ τ) (hτρ : τ < ρ) :
    loopEquation φ τ < loopEquation φ ρ := by
  set s := sin φ
  set c := cos φ
  have hcs : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq φ
  have hs : (ρ * s) ^ 2 ≤ 4 :=
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) h
  have hd : ∀ t, HasDerivAt (loopEquation φ)
      (2 * t * (s ^ 2 + (c - t * s ^ 2 / 2) * (c - t * s ^ 2))) t := fun t => by
    have h1 := ((hasDerivAt_id t).mul_const s).fun_pow 2
    exact (h1.fun_add ((((hasDerivAt_id t).mul_const c).fun_sub (h1.div_const 2)).fun_pow 2)
      ).congr_deriv (by simp; ring)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 ρ)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) ?_
    ⟨hτ, hτρ.le⟩ ⟨hτ.trans hτρ.le, le_rfl⟩ hτρ
  intro t ht
  rw [interior_Icc] at ht
  rw [(hd t).deriv]
  refine mul_pos (mul_pos two_pos ht.1) ?_
  set q := t * s ^ 2 with hq
  have hq2 : q ^ 2 ≤ 4 * (1 - c ^ 2) := by
    have h1 : t ^ 2 * s ^ 2 ≤ 4 :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2.le 2) (sq_nonneg s))
        (by rw [← mul_pow]; exact hs)
    rw [← eq_sub_of_add_eq hcs, hq, mul_pow]
    calc t ^ 2 * (s ^ 2) ^ 2 = (t ^ 2 * s ^ 2) * s ^ 2 := by ring
      _ ≤ 4 * s ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
  rw [show s ^ 2 = 1 - c ^ 2 from eq_sub_of_add_eq hcs]
  nlinarith [mul_le_mul_of_nonneg_left hq2 (sq_nonneg q), sq_nonneg (q ^ 2 - 10 / 13),
    sq_nonneg (3 / 2 * c * q - (1 + q ^ 2 / 2))]

/-- The loop lies in the distance `8` from the centre. -/
theorem four_le_loopEquation (φ : ℝ) : 4 ≤ loopEquation φ 8 := by
  have hcs := sin_sq_add_cos_sq φ
  rw [loopEquation]
  rcases le_or_gt (4 : ℝ) ((8 * sin φ) ^ 2) with h | h
  · exact h.trans (le_add_of_nonneg_right (sq_nonneg _))
  refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
  rcases le_total 0 (cos φ) with hc | hc
  · have h4 : 1 / 2 ≤ cos φ := by nlinarith
    nlinarith
  · have h4 : cos φ ≤ -(1 / 2) := by nlinarith
    nlinarith

theorem mem_range_loop_iff {φ ρ : ℝ} :
    ringPolar (φ, ρ) ∈ range CapPiece.loop ↔ loopEquation φ ρ = 4 := by
  have e : (ringPolar (φ, ρ)) 0 ^ 2 +
      ((ringPolar (φ, ρ)) 1 - (ringPolar (φ, ρ)) 0 ^ 2 / 2 - 3) ^ 2 = loopEquation φ ρ := by
    simp [ringPolar, loopEquation]
    ring
  rw [← e]
  constructor
  · rintro ⟨t, ht⟩
    rw [← ht]
    simp [CapPiece.loop]
    linear_combination 4 * sin_sq_add_cos_sq t
  · intro h
    obtain ⟨t, ht⟩ | ⟨h0, h5⟩ := CapPiece.mem_net_iff.1 (Or.inl h)
    · exact ⟨t, ht⟩
    · rw [h0] at h
      refine ⟨π / 2, ?_⟩
      have h1 : (ringPolar (φ, ρ)) 1 = 5 := by nlinarith
      ext i
      fin_cases i
      · simp [CapPiece.loop, h0]
      · simp [CapPiece.loop, h1]
        norm_num

/-- **The loop as a graph over the angle.** -/
theorem exists_loopHeight {α : Type*} (g : ℝ × ℝ × ℝ → α) (r : ℝ) {l : ℝ} (hl : 0 < l) :
    ∃ h : ℝ → ℝ, Continuous h ∧ (∀ φ, h φ ∈ Ioo (0 : ℝ) (1 / 2)) ∧
      (∀ φ ψ, cos φ = cos ψ → sin φ = sin ψ → h φ = h ψ) ∧
      h 0 = ringHeight (2 * l) ∧ h π = ringHeight (2 * l) ∧
      ringFrame g r l '' range CapPiece.loop = range fun φ => bandMap g r (φ, h φ) := by
  have h00 : ∀ φ, loopEquation φ 0 = 0 := fun φ => by simp [loopEquation]
  choose ρ hρI hρ using fun φ => intermediate_value_Icc (f := loopEquation φ)
    (show (0 : ℝ) ≤ 8 by norm_num)
    (continuous_loopEquation.comp (by fun_prop : Continuous fun t : ℝ => (φ, t))).continuousOn
    (show (4 : ℝ) ∈ Icc (loopEquation φ 0) (loopEquation φ 8) from
      ⟨by rw [h00]; norm_num, four_le_loopEquation φ⟩)
  have hρ0 : ∀ φ, 0 < ρ φ := fun φ => (hρI φ).1.lt_of_ne fun e => by
    have h := hρ φ
    rw [← e, h00] at h
    norm_num at h
  have huniq : ∀ φ t, 0 ≤ t → loopEquation φ t = 4 → t = ρ φ := fun φ t ht h => by
    rcases lt_trichotomy t (ρ φ) with hlt | heq | hgt
    · exact absurd h ((loopEquation_lt (hρ φ).le ht hlt).trans_eq (hρ φ)).ne
    · exact heq
    · exact absurd (hρ φ) ((loopEquation_lt h.le (hρ0 φ).le hgt).trans_eq h).ne
  have hlt : ∀ φ t, 0 ≤ t → (loopEquation φ t < 4 ↔ t < ρ φ) := fun φ t ht => by
    refine ⟨fun h => lt_of_not_ge fun h' => ?_,
      fun h => (loopEquation_lt (hρ φ).le ht h).trans_eq (hρ φ)⟩
    rcases h'.lt_or_eq with h' | h'
    · exact absurd (hρ φ) (((loopEquation_lt h.le (hρ0 φ).le h').trans h).ne)
    · exact h.ne (h' ▸ hρ φ)
  have hcont : Continuous ρ := by
    refine continuous_iff_continuousAt.2 fun φ => tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · rcases lt_or_ge c 0 with hc0 | hc0
      · exact Eventually.of_forall fun ψ => hc0.trans (hρ0 ψ)
      · filter_upwards [(isOpen_lt
          (continuous_loopEquation.comp (by fun_prop : Continuous fun ψ : ℝ => (ψ, c)))
          continuous_const).mem_nhds ((hlt φ c hc0).2 hc)] with ψ hψ
        exact (hlt ψ c hc0).1 hψ
    · have hc0 : 0 ≤ c := ((hρ0 φ).trans hc).le
      have h4 : 4 < loopEquation φ c := by
        refine lt_of_not_ge fun h => ?_
        rcases h.lt_or_eq with h | h
        · exact hc.not_gt ((hlt φ c hc0).1 h)
        · exact hc.ne' (huniq φ c hc0 h)
      filter_upwards [(isOpen_lt continuous_const
        (continuous_loopEquation.comp (by fun_prop : Continuous fun ψ : ℝ => (ψ, c)))).mem_nhds h4]
        with ψ hψ
      refine lt_of_not_ge fun h => ?_
      rcases h.lt_or_eq with h | h
      · exact hψ.not_gt ((hlt ψ c hc0).2 h)
      · exact hψ.ne' (h ▸ hρ ψ)
  have h2 : ∀ φ, sin φ = 0 → ρ φ = 2 := fun φ hs => by
    refine (huniq φ 2 zero_le_two ?_).symm
    have hc := sin_sq_add_cos_sq φ
    rw [hs] at hc
    simp [loopEquation, hs, mul_pow]
    linarith
  refine ⟨fun φ => ringHeight (l * ρ φ), contDiff_ringHeight.continuous.comp
    (continuous_const.mul hcont), fun φ => ⟨ringHeight_pos (mul_pos hl (hρ0 φ)),
      (abs_lt.1 (abs_ringHeight_lt _)).2⟩, fun φ ψ hc hs => ?_, ?_, ?_, ?_⟩
  · have h : loopEquation ψ (ρ φ) = 4 := by
      rw [loopEquation, ← hc, ← hs]
      exact hρ φ
    exact congrArg (fun t => ringHeight (l * t)) (huniq ψ _ (hρ0 φ).le h)
  · show ringHeight (l * ρ 0) = _
    rw [h2 0 sin_zero, mul_comm]
  · show ringHeight (l * ρ π) = _
    rw [h2 π sin_pi, mul_comm]
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨φ, hφ⟩ := exists_ringPolar_eq z
      rw [← hφ, mem_range_loop_iff] at hz
      have e := huniq φ _ (norm_nonneg _) hz
      rw [e] at hφ
      exact ⟨φ, ((congrArg (ringFrame g r l) hφ).symm.trans
        (IsCircleCollar.ringFrame_polar g r l (hρ0 φ))).symm⟩
    · rintro ⟨φ, rfl⟩
      exact ⟨ringPolar (φ, ρ φ), mem_range_loop_iff.2 (hρ φ),
        IsCircleCollar.ringFrame_polar g r l (hρ0 φ)⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {ε r l : ℝ}

namespace IsCircleCollar

/-! ### The region between two graphs -/

/-- **The region of the band between two graphs over one period of the angle is a face**, if it
is off the set and its border is on it. -/
theorem nonempty_homeomorph_graphFace (hf : IsCircleCollar X f ε) (hr : 0 < r)
    (hr3 : r * 3 < 2 * ε) {lo hi : ℝ → ℝ} (hloc : Continuous lo) (hhic : Continuous hi)
    (hlt : ∀ φ, lo φ < hi φ) (hlo : ∀ φ, -1 ≤ lo φ) (hhi : ∀ φ, hi φ ≤ 1) (φ₀ : ℝ)
    {N : Set X.carrier}
    (hoff : ∀ φ ∈ Ioo φ₀ (φ₀ + 2 * π), ∀ a ∈ Ioo (lo φ) (hi φ), bandMap f r (φ, a) ∉ N)
    (hbdy : ∀ φ ∈ Icc φ₀ (φ₀ + 2 * π), ∀ a ∈ Icc (lo φ) (hi φ),
      φ = φ₀ ∨ φ = φ₀ + 2 * π ∨ a = lo φ ∨ a = hi φ → bandMap f r (φ, a) ∈ N)
    {φ a : ℝ} (hφ : φ ∈ Ioo φ₀ (φ₀ + 2 * π)) (ha : a ∈ Ioo (lo φ) (hi φ)) :
    Nonempty (connectedComponentIn Nᶜ (bandMap f r (φ, a)) ≃ₜ ℝ × ℝ) := by
  have hπ := pi_pos
  have h3 : ∀ {b : ℝ}, |b| ≤ 2 → r * |b| < 2 * ε := fun hb => mul_abs_lt hr hr3 (by linarith)
  set S : Set (ℝ × ℝ) := Ioo φ₀ (φ₀ + 2 * π) ×ˢ Ioo (-2) 2 with hS
  have hSb : ∀ {p : ℝ × ℝ}, p ∈ S → |p.2| ≤ 2 := fun hp => abs_le.2 ⟨hp.2.1.le, hp.2.2.le⟩
  have hinj : InjOn (bandMap f r) S := fun p hp p' hp' e => by
    obtain ⟨h1, h2, h3⟩ := (hf.bandMap_eq_iff hr (h3 (hSb hp)) (h3 (hSb hp'))).1 e
    have h : cos (p.1 - p'.1) = 1 := by
      rw [cos_sub, h2, h3]
      linarith [cos_sq_add_sin_sq p'.1]
    obtain ⟨h4, h5⟩ := hp.1
    obtain ⟨h6, h7⟩ := hp'.1
    exact Prod.ext (sub_eq_zero.1
      ((cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h)) h1
  obtain ⟨χ, hsrc, -, hχ, -, -⟩ := DefectTQFT.exists_openPartialHomeomorph_of_injOn
    (isOpen_Ioo.prod isOpen_Ioo)
    (fun p hp => hf.isLocalDiffeomorphAt_bandMap hr (h3 (hSb hp))) hinj
  let R : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo φ₀ (φ₀ + 2 * π) ∧ p.2 ∈ Ioo (lo p.1) (hi p.1)}
  let K : Set (ℝ × ℝ) := {p | p.1 ∈ Icc φ₀ (φ₀ + 2 * π) ∧ p.2 ∈ Icc (lo p.1) (hi p.1)}
  have hRo : IsOpen R := (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt (hloc.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (hhic.comp continuous_fst)))
  have hRS : R ⊆ S := fun p hp =>
    ⟨hp.1, by linarith [hlo p.1, hp.2.1], by linarith [hhi p.1, hp.2.2]⟩
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
      ((isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_le (hloc.comp continuous_fst) continuous_snd).inter
          (isClosed_le continuous_snd (hhic.comp continuous_fst))))
      fun p hp => ⟨hp.1, (hlo p.1).trans hp.2.1, hp.2.2.trans (hhi p.1)⟩
  have hKc : IsClosed (bandMap f r '' K) := (hK.image_of_continuousOn fun p hp =>
    (hf.contMDiffAt_bandMap hr (h3 (abs_le.2 ⟨by linarith [hlo p.1, hp.2.1],
      by linarith [hhi p.1, hp.2.2]⟩))).continuousAt.continuousWithinAt).isClosed
  let e : ball (0 : ℝ × ℝ) 1 ≃ₜ R :=
    { toFun := fun p => ⟨(φ₀ + π * (1 + p.1.1),
        lo (φ₀ + π * (1 + p.1.1)) + (1 + p.1.2) / 2 *
          (hi (φ₀ + π * (1 + p.1.1)) - lo (φ₀ + π * (1 + p.1.1)))), by
        obtain ⟨⟨s, v⟩, hp⟩ := p
        simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_lt] at hp
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
        have hd := sub_pos.2 (hlt (φ₀ + π * (1 + s)))
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> nlinarith⟩
      invFun := fun q => ⟨((q.1.1 - φ₀) / π - 1,
        2 * ((q.1.2 - lo q.1.1) / (hi q.1.1 - lo q.1.1)) - 1), by
        obtain ⟨⟨t, b⟩, ⟨h1, h2⟩, h3, h4⟩ := q
        have hd := sub_pos.2 (hlt t)
        simp only [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_lt] at *
        have e1 : 0 < (t - φ₀) / π := div_pos (by linarith) hπ
        have e2 : (t - φ₀) / π < 2 := (div_lt_iff₀ hπ).2 (by linarith)
        have e3 : 0 < (b - lo t) / (hi t - lo t) := div_pos (by linarith) hd
        have e4 : (b - lo t) / (hi t - lo t) < 1 := (div_lt_iff₀ hd).2 (by linarith)
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
      left_inv := fun p => by
        have hd : hi (φ₀ + π * (1 + p.1.1)) - lo (φ₀ + π * (1 + p.1.1)) ≠ 0 :=
          (sub_pos.2 (hlt _)).ne'
        refine Subtype.ext (Prod.ext ?_ ?_)
        · simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hπ.ne']
        · simp only [add_sub_cancel_left, mul_div_cancel_right₀ _ hd]
          ring
      right_inv := fun q => by
        have hd := (sub_pos.2 (hlt q.1.1)).ne'
        have e : φ₀ + π * (1 + ((q.1.1 - φ₀) / π - 1)) = q.1.1 := by
          field_simp
          ring
        refine Subtype.ext (Prod.ext e ?_)
        simp only [e]
        field_simp
        ring
      continuous_toFun := by fun_prop
      continuous_invFun := by
        have hd : ∀ q : R, hi q.1.1 - lo q.1.1 ≠ 0 := fun q => (sub_pos.2 (hlt _)).ne'
        fun_prop (disch := assumption) }
  have hmem : ((φ, a) : ℝ × ℝ) ∈ R := ⟨hφ, ha⟩
  have hconn : _root_.IsPreconnected R := by
    have : PreconnectedSpace (ball (0 : ℝ × ℝ) 1) :=
      Subtype.preconnectedSpace (convex_ball (0 : ℝ × ℝ) 1).isPreconnected
    have h := isPreconnected_range (continuous_subtype_val.comp e.continuous)
    rwa [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe] at h
  have hTo : IsOpen (bandMap f r '' R) :=
    hχ ▸ χ.isOpen_image_of_subset_source hRo (hsrc ▸ hRS)
  have hxN : bandMap f r (φ, a) ∉ N := hoff φ hφ a ha
  have heq : connectedComponentIn Nᶜ (bandMap f r (φ, a)) = bandMap f r '' R := by
    refine Subset.antisymm ?_ ((hconn.image _ fun p hp => (hf.contMDiffAt_bandMap hr
      (h3 (hSb (hRS hp)))).continuousAt.continuousWithinAt).subset_connectedComponentIn
        (mem_image_of_mem _ hmem) (by rintro _ ⟨p, hp, rfl⟩; exact hoff _ hp.1 _ hp.2))
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hTo hKc.isOpen_compl
      (disjoint_left.2 ?_) (fun y hy => ?_)
      ⟨_, mem_connectedComponentIn hxN, mem_image_of_mem _ hmem⟩
    · rintro _ ⟨p, hp, rfl⟩ h
      exact h ⟨p, ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩, rfl⟩
    · by_cases hyK : y ∈ bandMap f r '' K
      · obtain ⟨⟨t, b⟩, ⟨ht, hb⟩, rfl⟩ := hyK
        by_cases hR : ((t, b) : ℝ × ℝ) ∈ R
        · exact Or.inl ⟨_, hR, rfl⟩
        refine absurd (hbdy t ht b hb ?_) (connectedComponentIn_subset _ _ hy)
        by_contra hne
        simp only [not_or] at hne
        obtain ⟨n1, n2, n3, n4⟩ := hne
        exact hR ⟨⟨lt_of_le_of_ne ht.1 (Ne.symm n1), lt_of_le_of_ne ht.2 n2⟩,
          lt_of_le_of_ne hb.1 (Ne.symm n3), lt_of_le_of_ne hb.2 n4⟩
      · exact Or.inr hyK
  rw [heq]
  exact ⟨((χ.homeomorphOfImageSubsetSource (s := R) (t := bandMap f r '' R) (hsrc ▸ hRS)
    (by rw [hχ])).symm.trans e.symm).trans Homeomorph.unitBall.symm⟩

/-! ### The faces with the figure -/

/-- **The faces with the figure round the circle are plane.** -/
theorem faces_ringNet (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε) (hl : 0 < l)
    {G : Set X.carrier} (hGc : IsClosed G)
    (hband : ∀ q : ℝ × ℝ, |q.2| ≤ 1 →
      (bandMap f r q ∈ G ↔ |q.2| = 1 ∨ bandMap f r q ∈ bandArc f r))
    (hfaces : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ)) :
    IsClosed (ringNet f r l G) ∧
      ∀ x ∉ ringNet f r l G, Nonempty (connectedComponentIn (ringNet f r l G)ᶜ x ≃ₜ ℝ × ℝ) := by
  obtain ⟨h, hhc, hh, hper, hh0, hhπ, hloop⟩ := exists_loopHeight f r hl
  set N := ringNet f r l G with hNdef
  set B := bandMap f r '' {q | |q.2| < 1} with hB
  have h3 : ∀ {b : ℝ}, |b| ≤ 3 → r * |b| < 2 * ε := fun hb => mul_abs_lt hr hr3 hb
  have hBo : IsOpen B := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    have hloc : IsLocalDiffeomorphOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (bandMap f r) {q : ℝ × ℝ | |q.2| < 1} :=
      fun p => hf.isLocalDiffeomorphAt_bandMap hr (h3 (le_trans p.2.le (by norm_num)))
    rw [← hloc.isLocalHomeomorphOn.map_nhds_eq hq]
    exact image_mem_map ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hq)
  have hBset : IsClosed (bandSet f r 1) := (hf.isCompact_bandSet hr (by linarith)).isClosed
  have hh' : ∀ φ, |h φ| ≤ 3 := fun φ => by
    rw [abs_of_pos (hh φ).1]
    linarith [(hh φ).2]
  -- the figure in the band
  have hmem : ∀ φ a : ℝ, |a| ≤ 1 → (bandMap f r (φ, a) ∈ N ↔ |a| = 1 ∨ a = h φ ∨
      (cos φ = -1 ∧ a ≤ h φ) ∨ (cos φ = 1 ∧ h φ ≤ a)) := by
    intro φ a ha
    have hra : r * |a| < 2 * ε := h3 (ha.trans (by norm_num))
    have hsin : ∀ {c : ℝ}, cos φ = c → c ^ 2 = 1 → sin φ = 0 := fun hc hc1 => by
      have e := sin_sq_add_cos_sq φ
      rw [hc, hc1] at e
      simpa using e
    constructor
    · rintro (((⟨hG, hnB⟩ | ⟨b, ⟨hb1, hb2⟩, e⟩) | ⟨b, ⟨hb1, hb2⟩, e⟩) | hx)
      · exact Or.inl (ha.lt_or_eq.resolve_left fun h' => hnB ⟨(φ, a), h', rfl⟩)
      · have hb : |b| ≤ 1 := abs_le.2 ⟨hb1, hb2.trans (by linarith [hh0 ▸ (hh 0).2])⟩
        obtain ⟨e1, e2, e3⟩ :=
          (hf.bandMap_eq_iff hr (q := (π, b)) (h3 (hb.trans (by norm_num))) hra).1 e
        refine Or.inr (Or.inr (Or.inl ⟨by rw [← cos_pi]; exact e2.symm, ?_⟩))
        rw [← hper π φ e2 e3, hhπ]
        exact (show b = a from e1) ▸ hb2
      · have hb : |b| ≤ 1 :=
          abs_le.2 ⟨le_trans (by linarith [hh0 ▸ (hh 0).1]) hb1, hb2⟩
        obtain ⟨e1, e2, e3⟩ :=
          (hf.bandMap_eq_iff hr (q := (0, b)) (h3 (hb.trans (by norm_num))) hra).1 e
        refine Or.inr (Or.inr (Or.inr ⟨by rw [← cos_zero]; exact e2.symm, ?_⟩))
        rw [← hper 0 φ e2 e3, hh0]
        exact (show b = a from e1) ▸ hb1
      · rw [hloop] at hx
        obtain ⟨ψ, e⟩ := hx
        obtain ⟨e1, e2, e3⟩ := (hf.bandMap_eq_iff hr (q := (ψ, h ψ)) (h3 (hh' ψ)) hra).1 e
        exact Or.inr (Or.inl (e1.symm.trans (hper ψ φ e2 e3)))
    · rintro (h1 | rfl | ⟨hc, hah⟩ | ⟨hc, hah⟩)
      · refine Or.inl (Or.inl (Or.inl ⟨(hband (φ, a) ha).2 (Or.inl h1), ?_⟩))
        rintro ⟨q, hq, e⟩
        have := ((hf.bandMap_eq_iff hr (h3 (le_trans (le_of_lt hq) (by norm_num))) hra).1 e).1
        rw [mem_ofPred_eq, this, h1] at hq
        exact lt_irrefl _ hq
      · exact Or.inr (hloop ▸ mem_range_self φ)
      · have hs := hsin hc (by norm_num)
        refine Or.inl (Or.inl (Or.inr ⟨a, ⟨(abs_le.1 ha).1, ?_⟩, ?_⟩))
        · rwa [← hhπ, hper π φ (by rw [cos_pi, hc]) (by rw [sin_pi, hs])]
        · exact (hf.bandMap_eq_iff hr (q := (π, a)) (q' := (φ, a)) hra hra).2
            ⟨rfl, by simp [hc], by simp [hs]⟩
      · have hs := hsin hc (by norm_num)
        refine Or.inl (Or.inr ⟨a, ⟨?_, (abs_le.1 ha).2⟩, ?_⟩)
        · rwa [← hh0, hper 0 φ (by rw [cos_zero, hc]) (by rw [sin_zero, hs])]
        · exact (hf.bandMap_eq_iff hr (q := (0, a)) (q' := (φ, a)) hra hra).2
            ⟨rfl, by simp [hc], by simp [hs]⟩
  -- the figure outside the band
  have hout : ∀ y ∉ bandSet f r 1, (y ∈ N ↔ y ∈ G) := by
    intro y hy
    refine ⟨?_, fun hG => Or.inl (Or.inl (Or.inl ⟨hG, ?_⟩))⟩
    · rintro (((⟨hG, -⟩ | ⟨b, ⟨hb1, hb2⟩, rfl⟩) | ⟨b, ⟨hb1, hb2⟩, rfl⟩) | hx)
      · exact hG
      · exact absurd (bandMap_mem_bandSet f r (q := (π, b))
          (abs_le.2 ⟨hb1, hb2.trans (by linarith [hh0 ▸ (hh 0).2])⟩)) hy
      · exact absurd (bandMap_mem_bandSet f r (q := (0, b))
          (abs_le.2 ⟨le_trans (by linarith [hh0 ▸ (hh 0).1]) hb1, hb2⟩)) hy
      · rw [hloop] at hx
        obtain ⟨ψ, rfl⟩ := hx
        exact absurd (bandMap_mem_bandSet f r (q := (ψ, h ψ))
          (abs_le.2 ⟨by linarith [(hh ψ).1], by linarith [(hh ψ).2]⟩)) hy
    · rintro ⟨q, hq, rfl⟩
      exact hy (bandMap_mem_bandSet f r (le_of_lt hq))
  have hline : ∀ φ : ℝ, ∀ I : Set ℝ, I ⊆ Icc (-3) 3 → IsCompact I →
      IsClosed ((fun a => bandMap f r (φ, a)) '' I) := fun φ I hI hIc =>
    (hIc.image_of_continuousOn fun a ha => (ContinuousAt.comp (f := fun a : ℝ => (φ, a))
      (hf.contMDiffAt_bandMap (q := (φ, a)) hr (h3 (abs_le.2 (hI ha)))).continuousAt
      (by fun_prop)).continuousWithinAt).isClosed
  have hclosed : IsClosed N := by
    refine IsClosed.union (IsClosed.union (IsClosed.union (hGc.sdiff hBo)
      (hline π _ (Icc_subset_Icc (by norm_num) (by linarith [hh0 ▸ (hh 0).2])) isCompact_Icc))
      (hline 0 _ (Icc_subset_Icc (by linarith [hh0 ▸ (hh 0).1]) (by norm_num)) isCompact_Icc)) ?_
    rw [hloop, show range (fun φ => bandMap f r (φ, h φ)) =
      (fun φ => bandMap f r (φ, h φ)) '' Icc 0 (2 * π) from
      Subset.antisymm (fun y ⟨φ, hy⟩ => ?_) (image_subset_range _ _)]
    · exact (isCompact_Icc.image_of_continuousOn fun φ _ =>
        (ContinuousAt.comp (f := fun φ : ℝ => (φ, h φ))
          (hf.contMDiffAt_bandMap (q := (φ, h φ)) hr (h3 (hh' φ))).continuousAt
          (continuous_id.prodMk hhc).continuousAt).continuousWithinAt).isClosed
    · subst hy
      obtain ⟨q, ⟨hq, hq2⟩, e⟩ := bandMap_mem_bandSet f r (q := (φ, h φ)) (s := 3) (hh' φ)
      obtain ⟨e1, e2, e3⟩ := (hf.bandMap_eq_iff hr (h3 hq2) (h3 (hh' φ))).1 e
      refine ⟨q.1, hq, ?_⟩
      show bandMap f r (q.1, h q.1) = _
      rw [hper q.1 φ e2 e3, ← show q.2 = h φ from e1]
      exact e
  refine ⟨hclosed, fun x hx => ?_⟩
  by_cases hxB : x ∈ bandSet f r 1
  · obtain ⟨⟨φ, a⟩, ⟨-, ha⟩, rfl⟩ := hxB
    simp only at ha
    rw [hmem φ a ha, not_or, not_or, not_or] at hx
    obtain ⟨h1, h2, h4, h5⟩ := hx
    have ha' := abs_lt.1 (lt_of_le_of_ne ha h1)
    -- the angle in a period from `φ₀`, which is not its end
    have hred : ∀ φ₀ : ℝ, cos φ ≠ cos φ₀ →
        ∃ ψ ∈ Ioo φ₀ (φ₀ + 2 * π), cos ψ = cos φ ∧ sin ψ = sin φ ∧
          bandMap f r (ψ, a) = bandMap f r (φ, a) := by
      intro φ₀ hne
      have e : toIcoMod two_pi_pos φ₀ φ =
          φ + ((-toIcoDiv two_pi_pos φ₀ φ : ℤ) : ℝ) * (2 * π) := by
        rw [← self_sub_toIcoDiv_zsmul two_pi_pos φ₀ φ, zsmul_eq_mul]
        push_cast
        ring
      have hm := toIcoMod_mem_Ico two_pi_pos φ₀ φ
      refine ⟨_, ⟨hm.1.lt_of_ne fun e' => hne ?_, hm.2⟩, ?_, ?_, ?_⟩
      · rw [e', e, cos_add_int_mul_two_pi]
      · rw [e, cos_add_int_mul_two_pi]
      · rw [e, sin_add_int_mul_two_pi]
      · rw [e, bandMap_add_two_pi]
    have hend : ∀ {φ₀ ψ : ℝ}, ψ ∈ Icc φ₀ (φ₀ + 2 * π) → ψ = φ₀ ∨ ψ = φ₀ + 2 * π →
        cos ψ = cos φ₀ := by
      rintro φ₀ ψ - (rfl | rfl)
      exacts [rfl, cos_add_two_pi _]
    have hint : ∀ {φ₀ ψ : ℝ}, ψ ∈ Ioo φ₀ (φ₀ + 2 * π) → cos ψ = cos φ₀ → sin ψ = sin φ₀ →
        False := by
      intro φ₀ ψ hψ hc hs
      have h : cos (ψ - φ₀) = 1 := by
        rw [cos_sub, hc, hs]
        linarith [cos_sq_add_sin_sq φ₀]
      linarith [hψ.1, (cos_eq_one_iff_of_lt_of_lt (x := ψ - φ₀) (by linarith [hψ.1, pi_pos])
        (by linarith [hψ.2])).1 h]
    rcases lt_or_gt_of_ne h2 with hlt | hgt
    · -- below the loop
      obtain ⟨ψ, hψ, hc, hs, e⟩ := hred (-π) fun hc => h4 ⟨by simpa using hc, hlt.le⟩
      rw [← e]
      refine hf.nonempty_homeomorph_graphFace hr hr3 (lo := fun _ => -1) (hi := h)
        continuous_const hhc (fun t => by linarith [(hh t).1]) (fun _ => le_rfl)
        (fun t => by linarith [(hh t).2]) (-π) ?_ ?_ hψ ⟨ha'.1, hper ψ φ hc hs ▸ hlt⟩
      · rintro t ht b ⟨hb1, hb2⟩ hN
        have hb : |b| ≤ 1 := abs_le.2 ⟨hb1.le, by linarith [(hh t).2]⟩
        rcases (hmem t b hb).1 hN with hb' | hb' | ⟨hc', -⟩ | ⟨-, hb'⟩
        · rcases (abs_eq zero_le_one).1 hb' with hb' | hb' <;> linarith [(hh t).2]
        · exact hb2.ne hb'
        · have hs' : sin t = 0 := by
            have := sin_sq_add_cos_sq t
            rw [hc'] at this
            nlinarith
          exact hint ht (by simp [hc']) (by simp [hs'])
        · linarith
      · rintro t ht b ⟨hb1, hb2⟩ hcase
        have hb : |b| ≤ 1 := abs_le.2 ⟨hb1, by linarith [(hh t).2]⟩
        rw [hmem t b hb]
        rcases hcase with hcase | hcase | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨by simp [hend ht (Or.inl hcase)], hb2⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨by simp [hend ht (Or.inr hcase)], hb2⟩))
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inl rfl)
    · -- above it
      obtain ⟨ψ, hψ, hc, hs, e⟩ := hred 0 fun hc => h5 ⟨by simpa using hc, hgt.le⟩
      rw [← e]
      refine hf.nonempty_homeomorph_graphFace hr hr3 (lo := h) (hi := fun _ => 1) hhc
        continuous_const (fun t => by linarith [(hh t).2]) (fun t => by linarith [(hh t).1])
        (fun _ => le_rfl) 0 ?_ ?_ hψ ⟨hper ψ φ hc hs ▸ hgt, ha'.2⟩
      · rintro t ht b ⟨hb1, hb2⟩ hN
        have hb : |b| ≤ 1 := abs_le.2 ⟨by linarith [(hh t).1], hb2.le⟩
        rcases (hmem t b hb).1 hN with hb' | hb' | ⟨-, hb'⟩ | ⟨hc', -⟩
        · rcases (abs_eq zero_le_one).1 hb' with hb' | hb' <;> linarith [(hh t).1]
        · exact hb1.ne' hb'
        · linarith
        · have hs' : sin t = 0 := by
            have := sin_sq_add_cos_sq t
            rw [hc'] at this
            nlinarith
          exact hint ht (by simp [hc']) (by simp [hs'])
      · rintro t ht b ⟨hb1, hb2⟩ hcase
        have hb : |b| ≤ 1 := abs_le.2 ⟨by linarith [(hh t).1], hb2⟩
        rw [hmem t b hb]
        rcases hcase with hcase | hcase | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr ⟨by simp [hend ht (Or.inl hcase)], hb1⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by simp [hend ht (Or.inr hcase)], hb1⟩))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (by simp)
  · have hxG : x ∉ G := fun hG => hx ((hout x hxB).2 hG)
    have key : ∀ S : Set X.carrier, (∀ q : ℝ × ℝ, |q.2| = 1 → bandMap f r q ∈ S) → x ∉ S →
        connectedComponentIn Sᶜ x ⊆ (bandSet f r 1)ᶜ := by
      intro S hS hxS
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hBset.isOpen_compl
        hBo (disjoint_right.2 ?_) (fun y hy => ?_) ⟨x, mem_connectedComponentIn hxS, hxB⟩
      · rintro _ ⟨q, hq, rfl⟩ hn
        exact hn (bandMap_mem_bandSet f r (le_of_lt hq))
      · by_cases hyb : y ∈ bandSet f r 1
        · obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hyb
          rcases hq.lt_or_eq with hq | hq
          · exact Or.inr ⟨q, hq, rfl⟩
          · exact absurd (hS q hq) (connectedComponentIn_subset _ _ hy)
        · exact Or.inl hyb
    have e : connectedComponentIn Nᶜ x = connectedComponentIn Gᶜ x := by
      refine Subset.antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hx) fun y hy hG => ?_)
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hxG) fun y hy hN => ?_)
      · exact connectedComponentIn_subset _ _ hy
          ((hout y (key N (fun q hq => (hmem q.1 q.2 hq.le).2 (Or.inl hq)) hx hy)).2 hG)
      · exact connectedComponentIn_subset _ _ hy
          ((hout y (key G (fun q hq => (hband q hq.le).2 (Or.inl hq)) hxG hy)).1 hN)
    rw [e]
    exact hfaces x hxG

end IsCircleCollar

end DefectTQFT.FRS

end
