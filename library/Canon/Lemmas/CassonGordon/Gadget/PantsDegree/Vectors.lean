/-
Homogeneous coordinates of the degree map on the pants centre and its legs.
-/
import Canon.Lemmas.CassonGordon.Gadget.PantsArmChart
import Canon.Lemmas.CassonGordon.Gadget.PantsDegree.Target

/-!
# The coordinates of the degree map

For arms `(Nᵢ, tᵢ)` take `E, d` with `tᵢ E = Nᵢ Bᵢ` and `d = -ΣBᵢ > 0`.  The point `(x, w, y)`
of the centre goes to `[1 : x ^ d : w̄ ^ E φ(x)]`, where `φ` turns `-B₀`, `-B₁` times round `0`,
`1` and has the size `1 + |x| ^ d`.  On the region of a leg this is a continuous function of the
disc coordinate and of `z̄₂ ^ E`, defined on the whole leg.

## Main definitions and results

* `CassonGordon.PantsDegree.Degrees`, `Degrees.exists_of_sum_neg`.
* `CassonGordon.PantsDegree.Degrees.centreVec`, `endVec`, `legDisc`, `legVec`.
* `CassonGordon.PantsDegree.Degrees.proj_centreVec_map`: they agree on the regions.
* `CassonGordon.PantsDegree.Degrees.legVec_rot`.
-/

open Set Function Topology Filter Complex
open scoped ComplexConjugate Manifold ContDiff

noncomputable section

namespace CassonGordon.PantsDegree

/-- The direction of a complex number. -/
def dir (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem norm_dir {z : ℂ} (h : z ≠ 0) : ‖dir z‖ = 1 := by
  rw [dir, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

theorem dir_ne_zero {z : ℂ} (h : z ≠ 0) : dir z ≠ 0 :=
  norm_ne_zero_iff.1 ((norm_dir h).trans_ne one_ne_zero)

theorem dir_mul (z w : ℂ) : dir (z * w) = dir z * dir w := by
  rw [dir, dir, dir, norm_mul, ofReal_mul, div_mul_div_comm]

theorem dir_inv (z : ℂ) : dir z⁻¹ = (dir z)⁻¹ := by
  rw [dir, dir, norm_inv, ofReal_inv, inv_div_inv, inv_div]

/-- The direction of a positive multiple of a unit number. -/
theorem dir_ofReal_mul {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : ‖u‖ = 1) : dir ((r : ℂ) * u) = u := by
  rw [dir, norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg hr.le,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hr.ne')]

theorem continuousAt_dir {z : ℂ} (h : z ≠ 0) : ContinuousAt dir z :=
  continuousAt_id.div (continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
    (ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))

theorem contDiffAt_dir {z : ℂ} (h : z ≠ 0) : ContDiffAt ℝ ∞ dir z :=
  contDiffAt_id.mul ((ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ h)).inv
    (ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)))

variable {n : ℕ} {a b : ℤ}

/-- The exponents of the map. -/
structure Degrees (A : ∀ i, PantsArm n a b (PantsCentre.endOf i)) where
  /-- The power of the fibre. -/
  fibrePow : ℕ
  /-- It is positive. -/
  fibrePow_pos : 0 < fibrePow
  /-- The power of the base. -/
  basePow : ℕ
  /-- It is positive. -/
  basePow_pos : 0 < basePow
  /-- The windings. -/
  wind : Fin 3 → ℤ
  /-- The windings undo the weights. -/
  weight_mul : ∀ i, (A i).weight * fibrePow = (A i).order * wind i
  /-- The base takes up the sum of the windings. -/
  basePow_add : (basePow : ℤ) + wind 0 + wind 1 + wind 2 = 0

namespace Degrees

variable {A : ∀ i, PantsArm n a b (PantsCentre.endOf i)}

/-- **Exponents exist** when the sum of the slopes is negative. -/
theorem exists_of_sum_neg (h : ∑ i, ((A i).weight : ℚ) / (A i).order < 0) :
    Nonempty (Degrees A) := by
  let B : Fin 3 → ℤ := ![(A 0).weight * (A 1).order * (A 2).order,
    (A 1).weight * (A 0).order * (A 2).order, (A 2).weight * (A 0).order * (A 1).order]
  have hN : ∀ i, (0 : ℚ) < (A i).order := fun i => by exact_mod_cast NeZero.pos (A i).order
  have hneg : B 0 + B 1 + B 2 < 0 := by
    have e : ((B 0 + B 1 + B 2 : ℤ) : ℚ) = (∑ i, ((A i).weight : ℚ) / (A i).order) *
        ((A 0).order * (A 1).order * (A 2).order) := by
      have h0 := (hN 0).ne'
      have h1 := (hN 1).ne'
      have h2 := (hN 2).ne'
      rw [Fin.sum_univ_three]
      simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast
      field_simp
    have : ((B 0 + B 1 + B 2 : ℤ) : ℚ) < 0 := by
      rw [e]
      exact mul_neg_of_neg_of_pos h (mul_pos (mul_pos (hN 0) (hN 1)) (hN 2))
    exact_mod_cast this
  refine ⟨{
    fibrePow := (A 0).order * (A 1).order * (A 2).order
    fibrePow_pos := Nat.mul_pos (Nat.mul_pos (NeZero.pos _) (NeZero.pos _)) (NeZero.pos _)
    basePow := (-(B 0 + B 1 + B 2)).toNat
    basePow_pos := by omega
    wind := B
    weight_mul := fun i => by fin_cases i <;> simp [B] <;> ring
    basePow_add := by rw [Int.toNat_of_nonneg (by omega)]; ring }⟩

variable (P : Degrees A)

/-- The factor on the last coordinate over the base. -/
def winding (x : ℂ) : ℂ :=
  dir x ^ (-P.wind 0) * dir (x - 1) ^ (-P.wind 1) * ((1 + ‖x‖ ^ P.basePow : ℝ) : ℂ)

/-- The coordinates of the image of a point of the centre. -/
def centreVec (p : PantsCentre n a b) : Fin 3 → ℂ :=
  ![1, p.x ^ P.basePow, conj p.fibre ^ P.fibrePow * P.winding p.x]

/-- The coordinates near an end, from the disc coordinate and the power of the fibre. -/
def endVec : PantsEnd → ℂ → ℂ → Fin 3 → ℂ
  | .zero, c, s => ![1, c ^ P.basePow,
      s * (dir (c - 1) ^ (-P.wind 1) * ((1 + ‖c‖ ^ P.basePow : ℝ) : ℂ))]
  | .one, c, s => ![1, (1 + c) ^ P.basePow,
      s * (dir (1 + c) ^ (-P.wind 0) * ((1 + ‖1 + c‖ ^ P.basePow : ℝ) : ℂ))]
  | .infty, c, s => ![c ^ P.basePow, 1,
      s * (dir (1 - c) ^ (-P.wind 1) * ((1 + ‖c‖ ^ P.basePow : ℝ) : ℂ))]

theorem centreVec_ne_zero (p : PantsCentre n a b) : P.centreVec p ≠ 0 := fun h => by
  simpa [centreVec] using congrFun h 0

theorem endVec_ne_zero (e : PantsEnd) (c s : ℂ) : P.endVec e c s ≠ 0 := fun h => by
  cases e
  · simpa [endVec] using congrFun h 0
  · simpa [endVec] using congrFun h 0
  · simpa [endVec] using congrFun h 1

theorem continuous_centreVec : Continuous P.centreVec := by
  have hx := PantsCentre.continuous_x (n := n) (a := a) (b := b)
  have hd : ∀ {f : PantsCentre n a b → ℂ}, Continuous f → (∀ p, f p ≠ 0) → ∀ m : ℤ,
      Continuous fun p => dir (f p) ^ m := fun {f} hf h0 m =>
    continuous_iff_continuousAt.2 fun p => ContinuousAt.zpow₀
      (ContinuousAt.comp' (continuousAt_dir (h0 p)) hf.continuousAt) m
      (.inl (dir_ne_zero (h0 p)))
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact hx.pow _
  · exact ((continuous_conj.comp PantsCentre.continuous_fibre).pow _).mul
      (((hd hx (fun p => p.x_ne_zero) _).mul (hd (hx.sub continuous_const)
        (fun p => sub_ne_zero.2 p.x_ne_one) _)).mul
        (continuous_ofReal.comp (continuous_const.add (hx.norm.pow _))))

theorem continuousAt_endVec (e : PantsEnd) {q : ℂ × ℂ} (hq : ‖q.1‖ < 1) :
    ContinuousAt (fun q : ℂ × ℂ => P.endVec e q.1 q.2) q := by
  have h0 : 1 + q.1 ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one hq)
  have h1 : (1 : ℂ) ≠ q.1 := fun h => by simp [← h] at hq
  have hd : ∀ {f : ℂ × ℂ → ℂ}, Continuous f → f q ≠ 0 → ∀ m : ℤ,
      ContinuousAt (fun q => dir (f q) ^ m) q := fun {f} hf h0 m =>
    ContinuousAt.zpow₀ (ContinuousAt.comp' (continuousAt_dir h0) hf.continuousAt) m
      (.inl (dir_ne_zero h0))
  refine continuousAt_pi.2 fun i => ?_
  cases e <;> fin_cases i
  · exact continuousAt_const
  · exact (continuous_fst.pow _).continuousAt
  · exact continuous_snd.continuousAt.mul ((hd (f := fun q => q.1 - 1) (by fun_prop)
      (sub_ne_zero.2 h1.symm) _).mul (by fun_prop))
  · exact continuousAt_const
  · exact ((continuous_const.add continuous_fst).pow _).continuousAt
  · exact continuous_snd.continuousAt.mul ((hd (f := fun q => 1 + q.1) (by fun_prop)
      h0 _).mul (by fun_prop))
  · exact (continuous_fst.pow _).continuousAt
  · exact continuousAt_const
  · exact continuous_snd.continuousAt.mul ((hd (f := fun q => 1 - q.1) (by fun_prop)
      (sub_ne_zero.2 h1) _).mul (by fun_prop))

/-- The disc coordinate, zero where `|z₁| ≤ 1`. -/
def legDisc (_P : Degrees A) (i : Fin 3) (v : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  (((1 - (max 1 ‖Leg.fst v‖)⁻¹) / 4 : ℝ) : ℂ) * Leg.unit v ^ (A i).order

/-- The coordinates of the image of a point of a leg. -/
def legVec (i : Fin 3) (v : EuclideanSpace ℝ (Fin 4)) : Fin 3 → ℂ :=
  P.endVec (PantsCentre.endOf i) (P.legDisc i v) (conj (Leg.snd v) ^ P.fibrePow)

theorem legVec_ne_zero (i : Fin 3) (v : EuclideanSpace ℝ (Fin 4)) : P.legVec i v ≠ 0 :=
  P.endVec_ne_zero _ _ _

theorem legDisc_of_mem {i : Fin 3} {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ Leg.region) :
    P.legDisc i v = (A i).discCoord v := by
  rw [legDisc, max_eq_right (Leg.mem_region.1 hv).le]
  rfl

theorem norm_legDisc_lt (i : Fin 3) (v : EuclideanSpace ℝ (Fin 4)) :
    ‖P.legDisc i v‖ < 1 / 4 := by
  by_cases hv : v ∈ Leg.region
  · rw [P.legDisc_of_mem hv]
    exact (A i).norm_discCoord_lt hv
  · rw [legDisc, max_eq_left (not_lt.1 hv)]
    norm_num

theorem continuous_legDisc (i : Fin 3) : Continuous (P.legDisc i) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  have hn : Continuous fun v : EuclideanSpace ℝ (Fin 4) => ‖Leg.fst v‖ :=
    Leg.contDiff_fst.continuous.norm
  by_cases hv : ‖Leg.fst v‖ < 1
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [(isOpen_lt hn continuous_const).mem_nhds hv] with w hw
    rw [legDisc, max_eq_left (le_of_lt hw)]
    norm_num
  · have h0 : ‖Leg.fst v‖ ≠ 0 := fun h => hv (by rw [h]; exact one_pos)
    have h1 : max 1 ‖Leg.fst v‖ ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
    refine (continuous_ofReal.continuousAt.comp' ((continuousAt_const.sub
      ((continuous_const.max hn).continuousAt.inv₀ h1)).div_const 4)).mul ?_
    exact (Leg.contDiff_fst.continuous.continuousAt.div
      (continuous_ofReal.comp hn).continuousAt (ofReal_ne_zero.2 h0)).pow _

theorem continuous_legVec (i : Fin 3) : Continuous (P.legVec i) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  exact ContinuousAt.comp' (g := fun q : ℂ × ℂ => P.endVec (PantsCentre.endOf i) q.1 q.2)
    (P.continuousAt_endVec _ ((P.norm_legDisc_lt i v).trans (by norm_num)))
    ((P.continuous_legDisc i).continuousAt.prodMk
      ((continuous_conj.comp Leg.contDiff_snd.continuous).pow _).continuousAt)

/-- **The rotations do not move the image.** -/
theorem legVec_rot (i : Fin 3) (h : Multiplicative (ZMod (A i).leg.order))
    (v : EuclideanSpace ℝ (Fin 4)) : P.legVec i ((A i).leg.rot h v) = P.legVec i v := by
  set ζ : ℂ := (ZMod.toCircle h.toAdd : ℂ) with hζdef
  have hζ : ζ ^ (A i).order = 1 := by
    show (ZMod.toCircle h.toAdd : ℂ) ^ (A i).leg.order = 1
    rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one, Circle.coe_one]
  have hn : ‖Leg.fst ((A i).leg.rot h v)‖ = ‖Leg.fst v‖ := by
    rw [Leg.fst_rot, norm_mul, Circle.norm_coe, one_mul]
  have hc : P.legDisc i ((A i).leg.rot h v) = P.legDisc i v := by
    rw [legDisc, legDisc, hn, Leg.unit, Leg.unit, hn, Leg.fst_rot, mul_div_assoc, mul_pow,
      ← hζdef, hζ, one_mul]
  have hs : conj (Leg.snd ((A i).leg.rot h v)) ^ P.fibrePow = conj (Leg.snd v) ^ P.fibrePow := by
    have hw : (ζ ^ (A i).weight) ^ P.fibrePow = 1 := by
      rw [← zpow_natCast (ζ ^ (A i).weight), ← zpow_mul, P.weight_mul, zpow_mul, zpow_natCast, hζ,
        one_zpow]
    rw [Leg.snd_rot, map_mul, mul_pow, ← hζdef]
    show conj (ζ ^ (A i).weight) ^ _ * _ = _
    rw [← map_pow, hw, map_one, one_mul]
  rw [legVec, legVec, hc, hs]

/-- **On a region the two sets of coordinates give one point.** -/
theorem proj_centreVec_map [NeZero n] (i : Fin 3) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ Leg.region) : proj (P.centreVec ((A i).map v)) = proj (P.legVec i v) := by
  have hv' := hv
  set c := (A i).discCoord v with hc
  set u := Leg.unit v
  have hu := Leg.norm_unit hv
  have hu0 : u ≠ 0 := Leg.unit_ne_zero hv
  have hc0 : c ≠ 0 := (A i).discCoord_ne_zero hv
  have hdir : dir c = u ^ (A i).order :=
    dir_ofReal_mul (PantsArm.discRadius_mem hv).1 (by rw [norm_pow, hu, one_pow])
  have hfib : conj ((A i).map v).fibre ^ P.fibrePow =
      conj (Leg.snd v) ^ P.fibrePow * dir c ^ P.wind i := by
    rw [(A i).fibre_map hv, PantsArm.lineCoord, map_mul, mul_pow, hdir]
    congr 1
    rw [map_zpow₀, ← inv_eq_conj hu, inv_zpow', neg_neg, ← zpow_natCast (u ^ (A i).weight),
      ← zpow_mul, P.weight_mul, zpow_mul, zpow_natCast]
  have key : ∀ e : PantsEnd, ((A i).map v).x = e.point c → PantsCentre.endOf i = e →
      proj (P.centreVec ((A i).map v)) = proj (P.legVec i v) := by
    intro e hx he
    have hend : ∀ c s, P.endVec (PantsCentre.endOf i) c s = P.endVec e c s := fun c s => by
      rw [he]
    rw [legVec, P.legDisc_of_mem hv', hend, centreVec, hx, hfib, winding, ← hc]
    cases e
    · have hi : i = 0 := PantsCentre.injective_endOf he
      subst hi
      simp only [endVec, PantsEnd.point]
      rw [show conj (Leg.snd v) ^ P.fibrePow * dir c ^ P.wind 0 *
          (dir c ^ (-P.wind 0) * dir (c - 1) ^ (-P.wind 1) * ((1 + ‖c‖ ^ P.basePow : ℝ) : ℂ)) =
        conj (Leg.snd v) ^ P.fibrePow *
          (dir (c - 1) ^ (-P.wind 1) * ((1 + ‖c‖ ^ P.basePow : ℝ) : ℂ)) by
        rw [zpow_neg (dir c)]
        field_simp [dir_ne_zero hc0]]
    · have hi : i = 1 := PantsCentre.injective_endOf he
      subst hi
      simp only [endVec, PantsEnd.point, add_sub_cancel_left]
      rw [show conj (Leg.snd v) ^ P.fibrePow * dir c ^ P.wind 1 *
          (dir (1 + c) ^ (-P.wind 0) * dir c ^ (-P.wind 1) *
            ((1 + ‖1 + c‖ ^ P.basePow : ℝ) : ℂ)) =
        conj (Leg.snd v) ^ P.fibrePow *
          (dir (1 + c) ^ (-P.wind 0) * ((1 + ‖1 + c‖ ^ P.basePow : ℝ) : ℂ)) by
        rw [zpow_neg (dir c)]
        field_simp [dir_ne_zero hc0]]
    · have hi : i = 2 := PantsCentre.injective_endOf he
      subst hi
      simp only [PantsEnd.point]
      have h1 : 1 - c ≠ 0 := sub_ne_zero.2 fun h => by
        have := (A 2).norm_discCoord_lt hv
        rw [← hc, ← h] at this
        norm_num at this
      refine (congrArg proj ?_).trans (proj_smul (pow_ne_zero P.basePow (inv_ne_zero hc0))
        (P.endVec_ne_zero .infty c _))
      have hsum : P.wind 2 + P.wind 0 + P.wind 1 = -(P.basePow : ℤ) := by
        linarith [P.basePow_add]
      have hd : dir (c⁻¹ - 1) = (dir c)⁻¹ * dir (1 - c) := by
        rw [← dir_inv, ← dir_mul]
        congr 1
        field_simp
      funext k
      fin_cases k
      · simp [endVec, hc0]
      · simp [endVec]
      · simp only [endVec, Pi.smul_apply, smul_eq_mul]
        rw [hd, dir_inv, mul_zpow, inv_zpow', inv_zpow', neg_neg, neg_neg]
        have hn : (‖c‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc0)
        have hpow : dir c ^ P.wind 2 * (dir c ^ P.wind 0 * dir c ^ P.wind 1) =
            ((‖c‖ : ℂ) / c) ^ P.basePow := by
          rw [← zpow_add₀ (dir_ne_zero hc0), ← zpow_add₀ (dir_ne_zero hc0), ← add_assoc, hsum,
            zpow_neg, zpow_natCast, ← inv_pow, dir, inv_div]
        calc conj (Leg.snd v) ^ P.fibrePow * dir c ^ P.wind 2 *
              (dir c ^ P.wind 0 * (dir c ^ P.wind 1 * dir (1 - c) ^ (-P.wind 1)) *
                ((1 + ‖c⁻¹‖ ^ P.basePow : ℝ) : ℂ))
            = conj (Leg.snd v) ^ P.fibrePow * dir (1 - c) ^ (-P.wind 1) *
              ((dir c ^ P.wind 2 * (dir c ^ P.wind 0 * dir c ^ P.wind 1)) *
                ((1 + ‖c⁻¹‖ ^ P.basePow : ℝ) : ℂ)) := by ring
          _ = _ := by
            rw [hpow, norm_inv, inv_pow, inv_pow, div_pow]
            push_cast
            field_simp
            ring
  exact key _ ((A i).x_map hv) rfl

end Degrees

end CassonGordon.PantsDegree

end
