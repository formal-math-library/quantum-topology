/-
Pushing thin tubes and balls onto their boundaries, and the complements on the sphere of
directions.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.DeepFunctions
import Canon.Lemmas.FloerApplications.HaydenSundberg.SphereTransfer
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.SphereComplementGroup
import Canon.Lemmas.Knot.TubeTransfer

/-!
# Collapsing tubes and balls

The complement of round circles retracts onto the outside of thin tubes round them, along the
meridian planes, and the complement of the centres onto the outside of the balls.  A retraction
of this kind onto the part `c ≤ F` of space, with the point at infinity, shows that the sphere of
directions less the part `F < c` is path connected and receives the group of the open set that is
retracted.

## Main results

* `FarFloer.HaydenSundberg.exists_tubeRetraction`, `FarFloer.HaydenSundberg.exists_ballRetraction`;
* `FarFloer.HaydenSundberg.exists_sphereCollapse`.
-/

open Set Function Metric Knot
open scoped Topology

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The four-dimensional Euclidean space, of whose directions the sphere consists. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- **Pushes of separate pieces together**: pushes of separate sublevels onto their levels, still
outside, add up to a retraction of the complement of the zeros onto the complement of the
sublevels. -/
theorem exists_retraction_of_pieces {ι : Type*} [Fintype ι] (Q : ι → E3 → ℝ) (a : ι → ℝ)
    (f : ι → E3 → E3) (hapart : ∀ i j p, Q i p ≤ a i → Q j p ≤ a j → i = j)
    (hf : ∀ i, ContinuousOn (f i) {p | 0 < Q i p}) (hfix : ∀ i p, a i ≤ Q i p → f i p = p)
    (hrim : ∀ i p, 0 < Q i p → Q i p ≤ a i → Q i (f i p) = a i) :
    ∃ P : E3 → E3, ContinuousOn P {p | ∀ i, 0 < Q i p} ∧
      (∀ p, (∀ i, 0 < Q i p) → ∀ i, a i ≤ Q i (P p)) ∧
      ∀ p, (∀ i, a i ≤ Q i p) → P p = p := by
  refine ⟨fun p => p + ∑ i, (f i p - p), ?_, fun p hp j => ?_,
    fun p hp => by simp [fun i => hfix i p (hp i)]⟩
  · exact continuousOn_id.add (continuousOn_finsetSum _ fun i _ =>
      ((hf i).mono fun p (hp : ∀ j, 0 < Q j p) => hp i).sub continuousOn_id)
  by_cases h : ∃ i, Q i p < a i
  · obtain ⟨i, hi⟩ := h
    show a j ≤ Q j (p + ∑ k, (f k p - p))
    rw [Finset.sum_eq_single i (fun k _ hk => sub_eq_zero.2 (hfix k p (le_of_not_ge fun hle =>
      hk (hapart k i p hle hi.le)))) (by simp), add_sub_cancel]
    have hr := hrim i p (hp i) hi.le
    rcases eq_or_ne j i with rfl | hj
    · exact hr.ge
    · exact le_of_not_ge fun hle => hj (hapart j i _ hle hr.le)
  · simp only [not_exists, not_lt] at h
    simp [fun i => hfix i p (h i), h j]

/-- **The push of a round tube onto its boundary**, along the meridian planes. -/
theorem exists_torusPush {c : E3} {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (ha' : a < ρ ^ 2 / 4) :
    ∃ f : E3 → E3, ContinuousOn f {p | 0 < torusQ c ρ p} ∧
      (∀ p, a ≤ torusQ c ρ p → f p = p) ∧
      ∀ p, 0 < torusQ c ρ p → torusQ c ρ p ≤ a → torusQ c ρ (f p) = a := by
  have hsa : Real.sqrt a < ρ / 2 := (Real.sqrt_lt' (half_pos hρ)).2 (ha'.trans_eq (by ring))
  have hm : 0 < ρ ^ 2 - 2 * ρ * Real.sqrt a := by nlinarith
  let μ : E3 → ℝ := fun p => max 1 (Real.sqrt (a / torusQ c ρ p))
  let κ : E3 → ℝ := fun p => Real.sqrt
    (1 + (μ p - 1) * (1 - ρ ^ 2 / max (shadowSq c p) (ρ ^ 2 - 2 * ρ * Real.sqrt a)))
  refine ⟨fun p => !₂[c 0 + κ p * (p 0 - c 0), c 1 + κ p * (p 1 - c 1),
    c 2 + μ p * (p 2 - c 2)], ?_, fun p hp => ?_, fun p h0 hp => ?_⟩
  · have hμ : ContinuousOn μ {p | 0 < torusQ c ρ p} := continuousOn_const.sup
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.div
        contDiff_torusQ.continuous.continuousOn fun p hp => hp.ne'))
    have hs : Continuous fun p : E3 => shadowSq c p := by
      unfold shadowSq
      fun_prop
    have hκ : ContinuousOn κ {p | 0 < torusQ c ρ p} :=
      Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add
        ((hμ.sub continuousOn_const).mul (continuousOn_const.sub (continuousOn_const.div
          (hs.max continuous_const).continuousOn fun p _ =>
            (hm.trans_le (le_max_right _ _)).ne'))))
    have hc : ∀ k : Fin 3, ContinuousOn (fun p : E3 => p k - c k) {p | 0 < torusQ c ρ p} :=
      fun k => ((PiLp.continuous_apply 2 _ k).sub continuous_const).continuousOn
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun k => ?_)
    fin_cases k
    exacts [continuousOn_const.add (hκ.mul (hc 0)), continuousOn_const.add (hκ.mul (hc 1)),
      continuousOn_const.add (hμ.mul (hc 2))]
  · have h1 : μ p = 1 := max_eq_left (Real.sqrt_le_one.2 ((div_le_one (ha.trans_le hp)).2 hp))
    have h2 : κ p = 1 := by simp [κ, h1]
    ext k
    fin_cases k <;> simp [h1, h2]
  set σ := shadowSq c p with hσ
  set q := torusQ c ρ p with hq
  have hμ : μ p = Real.sqrt (a / q) := max_eq_right (Real.one_le_sqrt.2 ((one_le_div h0).2 hp))
  have hμ1 : 1 ≤ μ p := le_max_left _ _
  have hdev : |σ - ρ ^ 2| ≤ 2 * ρ * Real.sqrt q := by
    rw [← abs_of_nonneg (show 0 ≤ 2 * ρ * Real.sqrt q by positivity), ← sq_le_sq, mul_pow,
      Real.sq_sqrt h0.le]
    have h : ((σ - ρ ^ 2) / (2 * ρ)) ^ 2 ≤ q := by
      rw [hq, torusQ, ← hσ]
      linarith [sq_nonneg (p 2 - c 2)]
    rw [div_pow, div_le_iff₀ (by positivity)] at h
    linarith
  have hbig : μ p * |σ - ρ ^ 2| < ρ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hdev (zero_le_one.trans hμ1)).trans_lt ?_
    have e : μ p * (2 * ρ * Real.sqrt q) = 2 * ρ * Real.sqrt a := by
      rw [hμ, Real.sqrt_div ha.le, mul_comm, mul_assoc,
        mul_div_cancel₀ _ (Real.sqrt_pos.2 h0).ne']
    linarith
  have hmσ : ρ ^ 2 - 2 * ρ * Real.sqrt a ≤ σ := by
    linarith [(abs_le.1 hdev).1,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp) (show 0 ≤ 2 * ρ by linarith)]
  have hσ0 : 0 < σ := hm.trans_le hmσ
  have hκ : κ p ^ 2 = (ρ ^ 2 + μ p * (σ - ρ ^ 2)) / σ := by
    have e : 1 + (μ p - 1) * (1 - ρ ^ 2 / σ) = (ρ ^ 2 + μ p * (σ - ρ ^ 2)) / σ := by
      field_simp
      ring
    simp only [κ, ← hσ, max_eq_left hmσ]
    rw [e, Real.sq_sqrt (div_nonneg ?_ hσ0.le)]
    nlinarith [neg_abs_le (σ - ρ ^ 2)]
  show torusQ c ρ !₂[c 0 + κ p * (p 0 - c 0), c 1 + κ p * (p 1 - c 1),
    c 2 + μ p * (p 2 - c 2)] = a
  have hsh : shadowSq c !₂[c 0 + κ p * (p 0 - c 0), c 1 + κ p * (p 1 - c 1),
      c 2 + μ p * (p 2 - c 2)] = ρ ^ 2 + μ p * (σ - ρ ^ 2) := by
    have e : shadowSq c !₂[c 0 + κ p * (p 0 - c 0), c 1 + κ p * (p 1 - c 1),
        c 2 + μ p * (p 2 - c 2)] = κ p ^ 2 * σ := by
      simp [hσ, shadowSq]
      ring
    rw [e, hκ, div_mul_cancel₀ _ hσ0.ne']
  have e : μ p ^ 2 * q = a := by
    rw [hμ, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ h0.ne']
  rw [torusQ, hsh]
  refine Eq.trans ?_ e
  rw [hq, torusQ, ← hσ]
  simp
  ring

variable {n : ℕ} {C : Fin n → E3} {R : Fin n → ℝ} {r : ℝ}

section separate

variable (hR : ∀ i, 0 < R i) (hsep : ∀ i j, i ≠ j → 2 * R i + 2 * R j ≤ dist (C i) (C j))

include hR hsep in
/-- Thin tubes round separate circles are apart. -/
theorem eq_of_torusQ_lt {i j : Fin n} {p : E3} (hi : torusQ (C i) (R i) p < R i ^ 2 / 4)
    (hj : torusQ (C j) (R j) p < R j ^ 2 / 4) : i = j := by
  by_contra hij
  have key : ∀ k, torusQ (C k) (R k) p < R k ^ 2 / 4 → dist p (C k) < 2 * R k := fun k hk => by
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith [hR k])
      ((norm_sub_sq_le_of_torusQ_lt (hR k) hk).trans_le ?_)
    nlinarith [hR k]
  linarith [hsep i j hij, dist_triangle_left (C i) (C j) p, key i hi, key j hj]

include hR hsep in
/-- **The low level of thin tubes** consists of the tubes below one threshold. -/
theorem exists_roundTube_lt_one_iff (hr : 0 < r) (hrR : ∀ i, r ≤ R i / 2) :
    ∃ a, 0 < a ∧ (∀ i, a < R i ^ 2 / 4) ∧
      ∀ p, roundTube C R r p < 1 ↔ ∃ i, torusQ (C i) (R i) p < a := by
  obtain ⟨a, ⟨ha₁, ha₂⟩, key⟩ := exists_hump_lt_iff (show r ^ 2 / 2 < r ^ 2 by nlinarith)
    (show (0 : ℝ) < 4/5 by norm_num) (by norm_num)
  have hsmall : ∀ i, r ^ 2 ≤ R i ^ 2 / 4 := fun i => by nlinarith [hrR i]
  refine ⟨a, lt_trans (by positivity) ha₁, fun i => ha₂.trans_le (hsmall i), fun p => ?_⟩
  by_cases h : ∃ i, torusQ (C i) (R i) p < r ^ 2
  · obtain ⟨i, hi⟩ := h
    rw [roundTube, Finset.sum_eq_single i (fun j _ hj => hump_eq_zero (by nlinarith)
      (le_of_not_gt fun hlt => hj (eq_of_torusQ_lt hR hsep (hlt.trans_le (hsmall j))
        (hi.trans_le (hsmall i))))) (by simp)]
    refine ⟨fun hlt => ⟨i, (key _).1 (by linarith)⟩, fun ⟨j, hj⟩ => ?_⟩
    obtain rfl := eq_of_torusQ_lt hR hsep ((hj.trans ha₂).trans_le (hsmall j))
      (hi.trans_le (hsmall i))
    linarith [(key _).2 hj]
  · simp only [not_exists, not_lt] at h
    rw [roundTube_eq_three hr h]
    exact iff_of_false (by norm_num) fun ⟨j, hj⟩ => (h j).not_gt (hj.trans ha₂)

include hR hsep in
/-- **The complement of the circles retracts onto the outside of the tubes.** -/
theorem exists_tubeRetraction (hr : 0 < r) (hrR : ∀ i, r ≤ R i / 2) :
    ∃ P : E3 → E3, ContinuousOn P {p | ∀ i, torusQ (C i) (R i) p ≠ 0} ∧
      (∀ p, (∀ i, torusQ (C i) (R i) p ≠ 0) → 1 ≤ roundTube C R r (P p)) ∧
      ∀ p, 1 ≤ roundTube C R r p → P p = p := by
  obtain ⟨a, ha, ha', hiff⟩ := exists_roundTube_lt_one_iff hR hsep hr hrR
  choose f hf hfix hrim using fun i => exists_torusPush (c := C i) (hR i) ha (ha' i)
  obtain ⟨P, hP, hPa, hPid⟩ := exists_retraction_of_pieces (fun i => torusQ (C i) (R i))
    (fun _ => a) f (fun i j p hi hj => eq_of_torusQ_lt hR hsep (hi.trans_lt (ha' i))
      (hj.trans_lt (ha' j))) hf hfix hrim
  have hpos : ∀ {p i}, torusQ (C i) (R i) p ≠ 0 → 0 < torusQ (C i) (R i) p := fun h =>
    lt_of_le_of_ne (torusQ_nonneg _ _ _) h.symm
  refine ⟨P, hP.mono fun p hp i => hpos (hp i), fun p hp => not_lt.1 fun hlt => ?_,
    fun p hp => hPid p fun i => not_lt.1 fun hlt => hp.not_gt ((hiff p).2 ⟨i, hlt⟩)⟩
  obtain ⟨i, hi⟩ := (hiff _).1 hlt
  exact (hPa p (fun j => hpos (hp j)) i).not_gt hi

/-- The low level of thin tubes is bounded. -/
theorem isCompact_roundTube_le (hR : ∀ i, 0 < R i) (hr : 0 < r) (hrR : ∀ i, r ≤ R i / 2) :
    IsCompact {p | roundTube C R r p ≤ 1} := by
  refine (isCompact_iUnion fun i => isCompact_torusQ_le (c := C i) (hR i)).of_isClosed_subset
    (isClosed_le contDiff_roundTube.continuous continuous_const) fun p hp => ?_
  by_contra hn
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hn
  have h3 : roundTube C R r p = 3 := roundTube_eq_three hr fun i => by
    nlinarith [hn i, hrR i, hR i]
  linarith [show roundTube C R r p ≤ 1 from hp]

include hR hsep in
/-- **The low level of the balls** consists of the balls below their thresholds. -/
theorem exists_ballFun_lt_two_iff :
    ∃ d : Fin n → ℝ, (∀ i, 0 < d i ∧ d i < 4 * R i ^ 2) ∧
      ∀ p, ballFun C R p < 2 ↔ ∃ i, ‖p - C i‖ ^ 2 < d i := by
  choose d hd key using fun i => exists_hump_lt_iff
    (show 9/4 * R i ^ 2 < 4 * R i ^ 2 by nlinarith [hR i])
    (show (0 : ℝ) < 2/5 by norm_num) (by norm_num)
  refine ⟨d, fun i => ⟨lt_trans (by have := hR i; positivity) (hd i).1, (hd i).2⟩, fun p => ?_⟩
  constructor
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, ‖p - C i‖ ^ 2 < 4 * R i ^ 2 := by
      by_contra hn
      rw [ballFun_eq_three hR (by simpa using hn)] at h
      norm_num at h
    rw [ballFun_eq hR hsep hi] at h
    exact ⟨i, (key i _).1 (by linarith)⟩
  · rintro ⟨i, hi⟩
    rw [ballFun_eq hR hsep (hi.trans (hd i).2)]
    linarith [(key i _).2 hi]

include hR hsep in
/-- **The complement of the centres retracts onto the outside of the balls.** -/
theorem exists_ballRetraction :
    ∃ P : E3 → E3, ContinuousOn P (range C)ᶜ ∧ (∀ p ∉ range C, 2 ≤ ballFun C R (P p)) ∧
      ∀ p, 2 ≤ ballFun C R p → P p = p := by
  obtain ⟨d, hd, hiff⟩ := exists_ballFun_lt_two_iff hR hsep
  obtain ⟨P, hP, hPa, hPid⟩ := exists_retraction_of_pieces (fun i p => ‖p - C i‖ ^ 2) d
    (fun i p => C i + max 1 (Real.sqrt (d i / ‖p - C i‖ ^ 2)) • (p - C i))
    (fun i j p hi hj => by
      by_contra hij
      have key : ∀ k, ‖p - C k‖ ^ 2 ≤ d k → dist p (C k) < 2 * R k := fun k hk => by
        rw [dist_eq_norm]
        exact lt_of_pow_lt_pow_left₀ 2 (by linarith [hR k])
          ((hk.trans_lt (hd k).2).trans_eq (by ring))
      linarith [hsep i j hij, dist_triangle_left (C i) (C j) p, key i hi, key j hj])
    (fun i => continuousOn_const.add ((continuousOn_const.sup
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.div
        ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
          fun p hp => hp.ne'))).smul (continuous_id.sub continuous_const).continuousOn))
    (fun i p hp => by
      rw [max_eq_left (Real.sqrt_le_one.2 ((div_le_one ((hd i).1.trans_le hp)).2 hp)), one_smul,
        add_sub_cancel])
    (fun i p h0 hp => by
      rw [max_eq_right (Real.one_le_sqrt.2 ((one_le_div h0).2 hp)), add_sub_cancel_left, norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (div_nonneg (hd i).1.le h0.le),
        div_mul_cancel₀ _ h0.ne'])
  have hpos : ∀ {p}, p ∉ range C → ∀ i, 0 < ‖p - C i‖ ^ 2 := fun {p} hp i =>
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h => hp ⟨i, h.symm⟩)) 2
  refine ⟨P, hP.mono fun p hp => hpos hp, fun p hp => not_lt.1 fun hlt => ?_,
    fun p hp => hPid p fun i => not_lt.1 fun hlt => hp.not_gt ((hiff p).2 ⟨i, hlt⟩)⟩
  obtain ⟨i, hi⟩ := (hiff _).1 hlt
  exact (hPa p (hpos hp) i).not_gt hi

/-- The low level of the balls is bounded. -/
theorem isCompact_ballFun_le (hR : ∀ i, 0 < R i) : IsCompact {p | ballFun C R p ≤ 2} := by
  refine (isCompact_iUnion fun i => isCompact_closedBall (C i) (2 * R i)).of_isClosed_subset
    (isClosed_le contDiff_ballFun.continuous continuous_const) fun p hp => ?_
  by_contra hn
  simp only [mem_iUnion, mem_closedBall, not_exists, not_le] at hn
  rw [mem_ofPred_eq, ballFun_eq_three hR fun i => by
    rw [← dist_eq_norm]
    nlinarith [hn i, hR i]] at hp
  norm_num at hp

end separate

/-- **From a retraction in space to the sphere of directions.**  If a retraction of an open path
connected set `U` onto the part `c ≤ F` of space, both carried by a homeomorphism `Z`, is given,
then the sphere of directions less the directions of `F < c` is path connected, and the inverse
stereographic projection after the retraction maps the group of `U` onto its group. -/
theorem exists_sphereCollapse {F : E3 → ℝ} {c : ℝ} (Z : E3 ≃ₜ E3) (hF : Continuous F)
    (hK : IsCompact {p | F p ≤ c}) {U : Set E3} (hUo : IsOpen U) (hUc : IsPathConnected U)
    (hFU : ∀ p, c ≤ F p → Z p ∈ U) {P : E3 → E3} (hP : ContinuousOn P (Z ⁻¹' U))
    (hPc : ∀ p, Z p ∈ U → c ≤ F (P p)) (hfix : ∀ p, c ≤ F p → P p = p) {K : Set E4}
    (hKset : ∀ u : E4, ‖u‖ = 1 → (u ∈ K ↔ ∃ p, F p < c ∧ u = stereoInv (Z p))) :
    IsPathConnected (sphere (0 : E4) 1 \ K) ∧
      ∃ ι : C(U, ↥(sphere (0 : E4) 1 \ K)),
        (∀ y : U, c ≤ F (Z.symm y) → (ι y : E4) = stereoInv (y : E3)) ∧
        ∀ x : U, c ≤ F (Z.symm x) → Surjective (FundamentalGroup.map ι x) := by
  classical
  obtain ⟨C₀, rfl⟩ : ∃ C₀, U = C₀ᶜ := ⟨Uᶜ, (compl_compl U).symm⟩
  have hC₀ : C₀ ⊆ Z '' {p | F p < c} := fun y hy => ⟨Z.symm y,
    not_le.1 fun h => hFU _ h (by rwa [Z.apply_symm_apply]), Z.apply_symm_apply y⟩
  have hCc : IsCompact C₀ := (hK.image Z.continuous).of_isClosed_subset
    (isOpen_compl_iff.1 hUo) (hC₀.trans (image_mono fun p (hp : F p < c) => hp.le))
  set A := stereoInv '' C₀
  have hA : IsClosed A := (hCc.image continuous_stereoInv).isClosed
  have hTc := isPathConnected_compl_image_stereoInv hCc hUc
  have : PathConnectedSpace ↥Aᶜ := isPathConnected_iff_pathConnectedSpace.1 hTc
  have hpole : spherePole ∉ A := fun ⟨y, _, hy⟩ =>
    (range_stereoInv_eq_compl_pole ▸ mem_range_self y :
      stereoInv y ∈ ({spherePole}ᶜ : Set (sphere (0 : E4) 1))) hy
  let ι₀ : C(↥C₀ᶜ, ↥Aᶜ) := ⟨fun y => ⟨stereoInv y, fun ⟨z, hz, he⟩ =>
    y.2 (stereoInv_injective he ▸ hz)⟩,
    (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  have hbij := map_bijective_of_coe_eq_stereoInv hA hpole
    (fun y => stereoInv_injective.mem_set_image) ι₀ fun _ => rfl
  -- the retraction on the sphere
  set O := stereoInv '' (Z '' {p | F p < c}) with hO
  set B := stereoInv '' (Z '' {p | F p ≤ c}) with hB
  let g : sphere (0 : E4) 1 → E4 := fun u =>
    if u ∈ O then stereoInv (Z (P (Z.symm (stereoProj (u : E4))))) else u
  have hgmem : ∀ u : ↥Aᶜ, g u.1 ∈ sphere (0 : E4) 1 \ K := by
    rintro ⟨u, hu⟩
    simp only [g]
    split_ifs with hO'
    · obtain ⟨y, ⟨p, -, rfl⟩, rfl⟩ := hO'
      refine ⟨(stereoInv _).2, fun hK' => ?_⟩
      obtain ⟨q, hq, he⟩ := (hKset _ (norm_coe_stereoInv _)).1 hK'
      have := congrArg stereoProj he
      rw [stereoProj_stereoInv, stereoProj_stereoInv, stereoProj_stereoInv,
        Z.symm_apply_apply] at this
      rw [← Z.injective this] at hq
      exact hq.not_ge (hPc p fun h => hu ⟨_, h, rfl⟩)
    · refine ⟨u.2, fun hK' => hO' ?_⟩
      obtain ⟨q, hq, he⟩ := (hKset _ (mem_sphere_zero_iff_norm.1 u.2)).1 hK'
      exact ⟨_, mem_image_of_mem Z hq, Subtype.ext he.symm⟩
  have hOo : IsOpen O := isOpenEmbedding_stereoInv.isOpenMap _
    (Z.isOpenMap _ (isOpen_lt hF continuous_const))
  have hBc : IsClosed B := ((hK.image Z.continuous).image continuous_stereoInv).isClosed
  have hgc : Continuous fun u : ↥Aᶜ => g u.1 := by
    have h₁ : ContinuousOn (fun u : ↥Aᶜ => g u.1) (Subtype.val ⁻¹' B) := by
      have hval : ∀ u : ↥Aᶜ, u.1 ∈ B → ∃ p, F p ≤ c ∧ Z p ∈ C₀ᶜ ∧ stereoInv (Z p) = u.1 := by
        rintro ⟨u, hu⟩ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, fun h => hu ⟨_, h, rfl⟩, rfl⟩
      refine ContinuousOn.congr (f := fun u : ↥Aᶜ =>
        (stereoInv (Z (P (Z.symm (stereoProj (u.1 : E4))))) : E4)) ?_ fun u hu => ?_
      · refine (continuous_subtype_val.comp (continuous_stereoInv.comp
          Z.continuous)).comp_continuousOn (hP.comp (t := Z ⁻¹' C₀ᶜ)
            (Z.symm.continuous.comp_continuousOn fun u hu => ?_) fun u hu => ?_)
        · obtain ⟨p, -, -, he⟩ := hval u hu
          exact ((contDiffAt_stereoProj (he ▸ stereoInv_apply_three_ne_one _)).continuousAt.comp
            (f := fun u : ↥Aᶜ => (u.1 : E4)) (by fun_prop)).continuousWithinAt
        · obtain ⟨p, -, hp, he⟩ := hval u hu
          simpa [← he, stereoProj_stereoInv] using hp
      · obtain ⟨p, hp, -, he⟩ := hval u hu
        show g u.1 = _
        simp only [g]
        split_ifs with hO'
        · rfl
        · have hp' : c ≤ F p := not_lt.1 fun h => hO' ⟨_, mem_image_of_mem Z h, he⟩
          simp only [← he, stereoProj_stereoInv, Z.symm_apply_apply, hfix p hp']
    have h₂ : ContinuousOn (fun u : ↥Aᶜ => g u.1) (Subtype.val ⁻¹' Oᶜ) :=
      (continuous_subtype_val.comp continuous_subtype_val).continuousOn.congr fun u hu => if_neg hu
    refine continuousOn_univ.1 ((h₁.union_of_isClosed h₂ (hBc.preimage continuous_subtype_val)
      (hOo.isClosed_compl.preimage continuous_subtype_val)).mono fun u _ => ?_)
    by_cases h : u.1 ∈ O
    · exact Or.inl (image_mono (image_mono fun p (hp : F p < c) => hp.le) h)
    · exact Or.inr h
  let ρ : C(↥Aᶜ, ↥(sphere (0 : E4) 1 \ K)) := ⟨fun u => ⟨g u.1, hgmem u⟩, hgc.subtype_mk _⟩
  have hS : ∀ u : ↥(sphere (0 : E4) 1 \ K), (⟨u.1, u.2.1⟩ : sphere (0 : E4) 1) ∈ Oᶜ := by
    rintro u ⟨_, ⟨p, hp, rfl⟩, he⟩
    exact u.2.2 ((hKset _ (mem_sphere_zero_iff_norm.1 u.2.1)).2
      ⟨p, hp, (congrArg Subtype.val he).symm⟩)
  let j : C(↥(sphere (0 : E4) 1 \ K), ↥Aᶜ) := ⟨fun u => ⟨⟨u.1, u.2.1⟩,
    fun h => hS u (image_mono hC₀ h)⟩, by fun_prop⟩
  have hρj : ρ.comp j = ContinuousMap.id _ :=
    ContinuousMap.ext fun u => Subtype.ext (if_neg (hS u))
  refine ⟨isPathConnected_iff_pathConnectedSpace.2 (Surjective.pathConnectedSpace (f := ρ)
    (fun u => ⟨j u, ContinuousMap.congr_fun hρj u⟩) ρ.continuous), ρ.comp ι₀, ?_, fun x hx => ?_⟩
  · intro y hy
    refine if_neg ?_
    rintro ⟨_, ⟨p, hp, rfl⟩, he⟩
    rw [← stereoInv_injective he, Z.symm_apply_apply] at hy
    exact hy.not_gt hp
  · have hx' : ι₀ x = j (ρ (ι₀ x)) := by
      refine Subtype.ext (Subtype.ext (if_neg ?_).symm)
      rintro ⟨_, ⟨p, hp, rfl⟩, he⟩
      rw [← stereoInv_injective he, Z.symm_apply_apply] at hx
      exact hx.not_gt hp
    have key : ∀ t, t = j (ρ (ι₀ x)) → Surjective (FundamentalGroup.map ρ t) := by
      rintro t rfl
      exact FundamentalGroup.map_surjective_of_comp_eq_id ρ j hρj _
    intro z
    obtain ⟨w, hw⟩ := key _ hx' z
    obtain ⟨v, rfl⟩ := (hbij x).2 w
    exact ⟨v, by rw [← hw, FundamentalGroup.map_comp_apply]⟩

end FarFloer.HaydenSundberg

end
