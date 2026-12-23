/-
Moves of the plane used to bring a crossing and its smoothings into standard position.
-/
import Canon.Bridge.Proofs.Skein.CrossingModels
import Canon.Other.Proofs.Skein.Marked.Relations
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Moves of the square

A move of the square is a smooth family of orientation preserving injective maps of the plane
which start at the identity and fix the points outside a compact part of the open square
`(-1, 1)²`.  Two kinds are needed: the move which carries the smoothings drawn in the curve
diagrams to the standard smoothings at a small scale, and the moves which change a coordinate
near the centre by a given function with derivative one there.

## Main definitions and results

* `Canon.MarkedSurface.IsSquareMove F`: the moves, closed under composition;
* `Canon.MarkedSurface.exists_isSquareMove_smoothingLine`: from the drawn smoothing to the
  scaled standard one;
* `Canon.MarkedSurface.exists_isSquareMove_straighten`: a move which is a given map near the
  centre on both axes.
-/

noncomputable section

open Set Filter Topology
open Canon.Skein (smoothingWidth bend)
open Skein (smoothAbs)
open Skein.OtherBridge (plateau profileRatio alongCoord acrossCoord)
open scoped ContDiff

namespace Canon.MarkedSurface

/-- The closed square of half side `7/8`, outside which a move fixes all points. -/
def moveSupport : Set (EuclideanSpace ℝ (Fin 2)) := {z | ∀ i, |z i| ≤ 7 / 8}

/-- A smooth family of orientation preserving injective maps of the plane which starts at the
identity and fixes the points outside `Canon.MarkedSurface.moveSupport`. -/
structure IsSquareMove (F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop where
  contDiff : ContDiff ℝ ∞ fun q : ℝ × (EuclideanSpace ℝ (Fin 2)) => F q.1 q.2
  zero : ∀ z, F 0 z = z
  injective : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (F s)
  det_pos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, 0 < (fderiv ℝ (F s) z).det
  fixed : ∀ s, ∀ z ∉ moveSupport, F s z = z

namespace IsSquareMove

variable {F G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- The members of a move are smooth. -/
lemma contDiff_apply (h : IsSquareMove F) (s : ℝ) : ContDiff ℝ ∞ (F s) :=
  h.contDiff.comp (contDiff_prodMk_right s)

/-- A member of a move carries the support into itself. -/
lemma mapsTo (h : IsSquareMove F) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ moveSupport) : F s z ∈ moveSupport := by
  by_contra hF
  exact hF ((h.injective s hs (h.fixed s _ hF)).symm ▸ hz)

/-- A point is fixed or stays in the support. -/
lemma eq_or_mem (h : IsSquareMove F) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (z : EuclideanSpace ℝ (Fin 2)) :
    F s z = z ∨ z ∈ moveSupport ∧ F s z ∈ moveSupport := by
  by_cases hz : z ∈ moveSupport
  · exact .inr ⟨hz, h.mapsTo hs hz⟩
  · exact .inl (h.fixed s z hz)

/-- A member of a move keeps the open square and its outside. -/
lemma mem_modelSquare_iff (h : IsSquareMove F) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {z : EuclideanSpace ℝ (Fin 2)} :
    F s z ∈ modelSquare ↔ z ∈ modelSquare := by
  rcases h.eq_or_mem hs z with e | ⟨h1, h2⟩
  · rw [e]
  · exact iff_of_true (fun i => (h2 i).trans_lt (by norm_num))
      fun i => (h1 i).trans_lt (by norm_num)

/-- A move followed by a move is a move. -/
theorem comp (hG : IsSquareMove G) (hF : IsSquareMove F) :
    IsSquareMove fun s z => G s (F s z) where
  contDiff := hG.contDiff.comp (contDiff_fst.prodMk hF.contDiff)
  zero z := by rw [hF.zero, hG.zero]
  injective s hs := (hG.injective s hs).comp (hF.injective s hs)
  det_pos s hs z := by
    rw [show (fun z => G s (F s z)) = G s ∘ F s from rfl,
      fderiv_comp z ((hG.contDiff_apply s).differentiable (by simp) _)
        ((hF.contDiff_apply s).differentiable (by simp) _)]
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hG.det_pos s hs _) (hF.det_pos s hs z)
  fixed s z hz := by rw [hF.fixed s z hz, hG.fixed s z hz]

end IsSquareMove

/-! ### Moves along one direction -/

/-- The determinant of the identity plus a functional times a vector. -/
lemma det_id_add_smulRight (ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (e : EuclideanSpace ℝ (Fin 2)) :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + ℓ.smulRight e).det = 1 + ℓ e := by
  have he : ℓ e = e 0 * ℓ (EuclideanSpace.single 0 1) + e 1 * ℓ (EuclideanSpace.single 1 1) := by
    conv_lhs => rw [show e = e 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      e 1 • EuclideanSpace.single (1 : Fin 2) 1 by ext i; fin_cases i <;> simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, he]
  ring

/-- **A move along one direction.**  If `q e = 1` and `p e = 0`, the maps which add to the
coordinate `q` a multiple of `w q * a p` are a move, as long as their derivative in `q` stays
positive and `w q * a p` vanishes outside the support. -/
theorem isSquareMove_shear (q p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (e : EuclideanSpace ℝ (Fin 2))
    (hq : q e = 1) (hp : p e = 0)
    {w a : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (ha : ContDiff ℝ ∞ a)
    (hpos : ∀ x y, -1 < deriv w x * a y)
    (hsupp : ∀ z ∉ moveSupport, w (q z) * a (p z) = 0) :
    IsSquareMove fun s z => z + (s * (w (q z) * a (p z))) • e where
  contDiff := contDiff_snd.add ((contDiff_fst.mul ((hw.comp (q.contDiff.comp contDiff_snd)).mul
    (ha.comp (p.contDiff.comp contDiff_snd)))).smul contDiff_const)
  zero z := by simp
  injective s hs z z' h := by
    have hP := congrArg p h
    have hQ := congrArg q h
    simp only [map_add, map_smul, hp, hq, smul_eq_mul, mul_zero, add_zero, mul_one] at hP hQ
    have hmono : StrictMono fun x => x + s * (w x * a (p z')) := by
      refine strictMono_of_deriv_pos fun x => ?_
      have hd : HasDerivAt (fun x => x + s * (w x * a (p z')))
          (1 + s * (deriv w x * a (p z'))) x :=
        (hasDerivAt_id x).add
          ((((hw.differentiable (by simp)) x).hasDerivAt.mul_const _).const_mul s)
      rw [hd.deriv]
      rcases hs.1.eq_or_lt with rfl | hs0
      · simp
      · nlinarith [hpos x (p z'), hs.2]
    rw [hP] at hQ
    have e' : w (q z) * a (p z) = w (q z') * a (p z') := by rw [hmono.injective hQ, hP]
    simpa [e'] using h
  det_pos s hs z := by
    have hd : HasFDerivAt (fun z => z + (s * (w (q z) * a (p z))) • e)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + (s • (w (q z) • (deriv a (p z) • p) +
          a (p z) • (deriv w (q z) • q))).smulRight e) z := by
      have h1 := ((hw.differentiable (by simp)) (q z)).hasDerivAt.comp_hasFDerivAt z q.hasFDerivAt
      have h2 := ((ha.differentiable (by simp)) (p z)).hasDerivAt.comp_hasFDerivAt z p.hasFDerivAt
      exact (hasFDerivAt_id z).add (((h1.mul h2).const_mul s).smul_const e)
    rw [hd.fderiv, det_id_add_smulRight]
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, hp, hq, mul_zero, zero_add, mul_one]
    rcases hs.1.eq_or_lt with rfl | hs0
    · simp
    · nlinarith [hpos (q z) (p z), hs.2]
  fixed s z hz := by simp [hsupp z hz]

/-! ### From the drawn smoothing to the standard one -/

/-- The smoothing drawn in diagrams, in the coordinates along and across it. -/
def smoothingLine (κ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | |acrossCoord κ (z 0) (z 1)| = smoothingWidth (alongCoord κ (z 0) (z 1))}

/-- The standard smoothing at scale `k`. -/
def scaledLine (k κ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | |acrossCoord κ (z 0) (z 1)| = k * smoothAbs (alongCoord κ (z 0) (z 1) / k)}

/-- At a small scale the standard profile is below the drawn one. -/
lemma profileRatio_le_one {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1 / 12) (p : ℝ) :
    profileRatio k p ≤ 1 := by
  rw [profileRatio, div_le_one (Canon.Skein.smoothingWidth_pos p)]
  refine (pow_le_pow_iff_left₀ (mul_pos hk (Skein.smoothAbs_pos _)).le
    (Canon.Skein.smoothingWidth_pos p).le two_ne_zero).1 ?_
  rw [mul_pow, sq (smoothAbs _), Skein.smoothAbs_mul_self, Canon.Skein.sq_smoothingWidth]
  have hb := Canon.Skein.bend_nonneg (p ^ 2)
  have hs1 := Real.smoothTransition.le_one (2 - p / k * (p / k))
  rw [mul_add, show k ^ 2 * (p / k * (p / k)) = p ^ 2 by field_simp]
  rcases le_or_gt 2 (p / k * (p / k)) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]
    linarith
  · have hp : p ^ 2 ≤ 2 * k ^ 2 := by
      rw [div_mul_div_comm, div_lt_iff₀ (mul_pos hk hk)] at h
      nlinarith
    have hh := Skein.OtherBridge.half_le_smoothTransition
      (show 1 / 2 ≤ 1 - 4 * p ^ 2 by nlinarith)
    rw [bend]
    nlinarith [Real.smoothTransition.nonneg (2 - p / k * (p / k))]

/-- The cut-off decreases away from zero. -/
lemma mul_deriv_plateau_nonpos (x : ℝ) : x * deriv plateau x ≤ 0 := by
  have h1 : HasDerivAt (fun x : ℝ => (49 / 64 - x ^ 2) * (64 / 13)) (-(2 * x) * (64 / 13)) x := by
    simpa using (((hasDerivAt_id x).pow 2).const_sub (49 / 64)).mul_const (64 / 13)
  have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((49 / 64 - x ^ 2) * (64 / 13))).hasDerivAt.comp x h1
  rw [show plateau = Real.smoothTransition ∘ fun x : ℝ => (49 / 64 - x ^ 2) * (64 / 13) from rfl,
    h2.deriv]
  nlinarith [sq_nonneg x,
    Monotone.deriv_nonneg Real.smoothTransition.monotone (x := (49 / 64 - x ^ 2) * (64 / 13))]

/-- **The smoothings compared**: a move carries the drawn smoothing in the square onto the
standard one at scale `k`. -/
theorem exists_isSquareMove_smoothingLine {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1 / 12) {κ : ℝ}
    (hκ : κ = 1 ∨ κ = -1) : ∃ F, IsSquareMove F ∧
      F 1 '' (smoothingLine κ ∩ modelSquare) = scaledLine k κ ∩ modelSquare := by
  have hκ2 : κ * κ = 1 := by rcases hκ with h | h <;> norm_num [h]
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2) + κ •
      EuclideanSpace.proj (0 : Fin 2)
  let Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2) - κ •
      EuclideanSpace.proj (0 : Fin 2)
  let e : EuclideanSpace ℝ (Fin 2) := !₂[-κ / 2, 1 / 2]
  have hQe : Q e = 1 := by simp [Q, e]; linear_combination (1 / 2 : ℝ) * hκ2
  have hPe : P e = 0 := by simp [P, e]; linear_combination (-1 / 2 : ℝ) * hκ2
  have hPd : ∀ z, P z = alongCoord κ (z 0) (z 1) := fun z => rfl
  have hQd : ∀ z, Q z = acrossCoord κ (z 0) (z 1) := fun z => rfl
  have hw : ContDiff ℝ ∞ fun x : ℝ => x * plateau x := by
    have : ContDiff ℝ ∞ plateau := Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.pow 2)).mul contDiff_const)
    exact contDiff_id.mul this
  have hpl : Differentiable ℝ plateau :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).comp
      (((differentiable_const _).sub (differentiable_id.pow 2)).mul (differentiable_const _))
  have hr : ContDiff ℝ ∞ fun p => profileRatio k p - 1 :=
    ((contDiff_const.mul (Skein.contDiff_smoothAbs.comp (contDiff_id.div_const k))).div
      Canon.Skein.contDiff_smoothingWidth fun p => (Canon.Skein.smoothingWidth_pos p).ne').sub
      contDiff_const
  have hF := isSquareMove_shear Q P e hQe hPe hw hr (fun x y => by
      rw [show (fun x => x * plateau x) = id * plateau from rfl,
        ((hasDerivAt_id x).mul (hpl x).hasDerivAt).deriv]
      have h1 : plateau x ≤ 1 := Real.smoothTransition.le_one _
      have h2 := mul_deriv_plateau_nonpos x
      have h3 := profileRatio_le_one hk hk' y
      have h4 := Skein.OtherBridge.profileRatio_pos hk y
      simp only [id_eq]
      rcases le_total 0 (1 * plateau x + x * deriv plateau x) with h5 | h5
      · nlinarith
      · nlinarith [mul_nonneg_of_nonpos_of_nonpos h5 (sub_nonpos.2 h3)])
    (fun z hz => by
      by_cases hp : 1 / 2 ≤ |P z|
      · simp [Skein.OtherBridge.profileRatio_eq_one hk hk' hp]
      · have hq : 7 / 8 ≤ |Q z| := by
          by_contra hq
          obtain ⟨hx, hy⟩ := Skein.OtherBridge.abs_le_of_coord hκ (z 0) (z 1)
          rw [← hPd, ← hQd] at hx hy
          exact hz fun i => by fin_cases i <;> simp <;> linarith
        simp [Skein.OtherBridge.plateau_of_ge hq])
  refine ⟨_, hF, Set.ext fun y => ⟨?_, fun ⟨hy, hsq⟩ => ?_⟩⟩
  · rintro ⟨z, ⟨hz, hsq⟩, rfl⟩
    refine ⟨?_, (hF.mem_modelSquare_iff (right_mem_Icc.2 zero_le_one)).2 hsq⟩
    rw [scaledLine, mem_ofPred_eq, ← hPd, ← hQd]
    simp only [map_add, map_smul, hPe, hQe, smul_eq_mul, mul_zero, add_zero, mul_one, one_mul]
    rw [smoothingLine, mem_ofPred_eq, ← hPd, ← hQd] at hz
    rcases le_or_gt (1 / 2) |P z| with hp | hp
    · rw [Skein.OtherBridge.profileRatio_eq_one hk hk' hp, sub_self, mul_zero, add_zero, hz,
        Canon.Skein.smoothingWidth_of_half_le_abs hp,
        Skein.smoothAbs_eq_abs_of_le (by
          rw [abs_div, abs_of_pos hk, le_div_iff₀ hk]; linarith), abs_div, abs_of_pos hk]
      field_simp
    · have hq : |Q z| ≤ 3 / 4 := by
        refine abs_le_of_sq_le_sq ?_ (by norm_num)
        rw [← sq_abs, hz, Canon.Skein.sq_smoothingWidth]
        nlinarith [Canon.Skein.bend_le (P z ^ 2), sq_abs (P z), abs_nonneg (P z)]
      rw [Skein.OtherBridge.plateau_of_le hq, mul_one, mul_sub, mul_one, add_sub_cancel, abs_mul,
        abs_of_pos (Skein.OtherBridge.profileRatio_pos hk _), hz, profileRatio,
        mul_div_cancel₀ _ (Canon.Skein.smoothingWidth_pos _).ne']
  · rw [scaledLine, mem_ofPred_eq, ← hPd, ← hQd] at hy
    have hr0 := Skein.OtherBridge.profileRatio_pos hk (P y)
    set z : EuclideanSpace ℝ (Fin 2) := y + (Q y / profileRatio k (P y) - Q y) • e with hzdef
    have hzP : P z = P y := by simp [hzdef, hPe]
    have hzQ : Q z = Q y / profileRatio k (P y) := by simp [hzdef, hQe]
    have hzl : |Q z| = smoothingWidth (P z) := by
      rw [hzP, hzQ, abs_div, abs_of_pos hr0, hy, profileRatio]
      have := Canon.Skein.smoothingWidth_pos (P y)
      have := Skein.smoothAbs_pos (P y / k)
      field_simp
    have hcut : Q z * plateau (Q z) * (profileRatio k (P z) - 1) =
        Q z * (profileRatio k (P z) - 1) := by
      rcases le_or_gt (1 / 2) |P z| with hp | hp
      · simp [Skein.OtherBridge.profileRatio_eq_one hk hk' hp]
      · have hq : |Q z| ≤ 3 / 4 := by
          refine abs_le_of_sq_le_sq ?_ (by norm_num)
          rw [← sq_abs, hzl, Canon.Skein.sq_smoothingWidth]
          nlinarith [Canon.Skein.bend_le (P z ^ 2), sq_abs (P z), abs_nonneg (P z)]
        rw [Skein.OtherBridge.plateau_of_le hq, mul_one]
    have hmove : z + ((1 : ℝ) * (Q z * plateau (Q z) * (profileRatio k (P z) - 1))) • e = y := by
      rw [one_mul, hcut, hzP, hzQ, hzdef, add_assoc, ← add_smul, mul_sub, mul_one,
        div_mul_cancel₀ _ hr0.ne']
      simp
    refine ⟨z, ⟨hzl, (hF.mem_modelSquare_iff (right_mem_Icc.2 zero_le_one)).1 ?_⟩, hmove⟩
    rwa [hmove]

/-- Outside the scaled ball the standard smoothing is the two axes. -/
lemma mem_scaledLine_iff {k : ℝ} (hk : 0 < k) {κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    {z : EuclideanSpace ℝ (Fin 2)}
    (hz : ∃ i, 3 * k < |z i|) : z ∈ scaledLine k κ ↔ z ∈ crossingShape := by
  set P := alongCoord κ (z 0) (z 1)
  set Q := acrossCoord κ (z 0) (z 1)
  have hκ' : |κ| = 1 := by rcases hκ with h | h <;> simp [h]
  have hax : |P / k| ≥ 3 / 2 → (z ∈ scaledLine k κ ↔ z ∈ crossingShape) := fun hbig => by
    rw [scaledLine, mem_ofPred_eq, Skein.smoothAbs_eq_abs_of_le hbig, abs_div, abs_of_pos hk,
      mul_div_cancel₀ _ hk.ne', ← sq_eq_sq_iff_abs_eq_abs]
    have h := Skein.OtherBridge.across_sq_sub_along_sq κ (z 0) (z 1)
    constructor
    · intro he
      rcases Skein.OtherBridge.eq_zero_or_eq_zero_of_across hκ he with h0 | h0 <;>
        simp [crossingShape, h0]
    · intro (he : z 0 * z 1 = 0)
      linear_combination h - (4 * κ) * he
  obtain ⟨i, hi⟩ := hz
  by_cases hbig : 3 / 2 ≤ |P / k|
  · exact hax hbig
  have hP : |P| < 3 / 2 * k := by
    rw [not_le, abs_div, abs_of_pos hk, div_lt_iff₀ hk] at hbig
    exact hbig
  obtain ⟨hx, hy⟩ := Skein.OtherBridge.abs_le_of_coord hκ (z 0) (z 1)
  have hQ : 4 * k < |Q| := by
    fin_cases i
    · change 3 * k < |z 0| at hi; linarith
    · change 3 * k < |z 1| at hi; linarith
  refine iff_of_false (fun h => ?_) fun (h : z 0 * z 1 = 0) => ?_
  · rw [scaledLine, mem_ofPred_eq] at h
    have := Skein.smoothAbs_le (P / k)
    rw [abs_div, abs_of_pos hk] at this
    nlinarith [mul_le_mul_of_nonneg_left this hk.le, show k * (|P| / k) = |P| by field_simp]
  · have h' : |Q| = |P| := (sq_eq_sq_iff_abs_eq_abs _ _).1 (by
      linear_combination Skein.OtherBridge.across_sq_sub_along_sq κ (z 0) (z 1) - (4 * κ) * h)
    linarith

/-! ### Straightening the two axes -/

/-- A function which is small to first order at zero is cut off to one with derivative less
than one, supported near zero. -/
lemma exists_cutoff {g : ℝ → ℝ} {W : Set ℝ} (hW : IsOpen W) (h0 : (0 : ℝ) ∈ W)
    (hg : ContDiffOn ℝ ∞ g W) (hg0 : g 0 = 0) (hg1 : HasDerivAt g 1 0) :
    ∃ f : ℝ → ℝ, ∃ ρ > 0, ContDiff ℝ ∞ f ∧ (∀ x, |deriv f x| < 1) ∧
      (∀ x, 1 / 2 ≤ |x| → f x = 0) ∧ ∀ x, |x| ≤ ρ → x + f x = g x := by
  let η₁ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hη : ContDiff ℝ ∞ η₁ := η₁.contDiff
  obtain ⟨B₀, hB₀⟩ := η₁.hasCompactSupport.deriv.exists_bound_of_continuous
    (hη.continuous_deriv (by simp))
  set B := max B₀ 0
  have hB : ∀ x, ‖deriv η₁ x‖ ≤ B := fun x => (hB₀ x).trans (le_max_left _ _)
  have hB0 : 0 ≤ B := le_max_right _ _
  have hgd : ∀ x ∈ W, DifferentiableAt ℝ g x := fun x hx =>
    (hg.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx)
  have hgc : ContinuousAt (deriv g) 0 :=
    (hg.continuousOn_deriv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds h0)
  set ε := 1 / (2 * (1 + 2 * B)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((hW.eventually_mem h0).and (hgc.tendsto.eventually (Metric.ball_mem_nhds _ hε0)))
  simp only [hg1.deriv] at hball
  obtain ⟨ρ, hρ, hρr, hρ4⟩ : ∃ ρ, 0 < ρ ∧ 2 * ρ < r ∧ 2 * ρ ≤ 1 / 2 :=
    ⟨min (r / 3) (1 / 4), lt_min (by linarith) (by norm_num),
      by linarith [min_le_left (r / 3) (1 / 4)], by linarith [min_le_right (r / 3) (1 / 4)]⟩
  have hin : ∀ y, |y| ≤ 2 * ρ → y ∈ W ∧ |deriv g y - 1| < ε := fun y hy => by
    obtain ⟨h1, h2⟩ := hball (show dist y 0 < r by rw [dist_zero_right, Real.norm_eq_abs]; linarith)
    exact ⟨h1, by rwa [Real.dist_eq] at h2⟩
  have hbd : ∀ y, |y| ≤ 2 * ρ → |g y - y| ≤ ε * (2 * ρ) := fun y hy => by
    have h := (convex_closedBall (0 : ℝ) (2 * ρ)).norm_image_sub_le_of_norm_deriv_le
      (f := fun y => g y - y) (C := ε)
      (fun z hz => (hgd z (hin z (by simpa [Real.dist_eq] using hz)).1).sub differentiableAt_id)
      (fun z hz => by
        have hz' : |z| ≤ 2 * ρ := by simpa [Real.dist_eq] using hz
        rw [show (fun y => g y - y) = g - id from rfl,
          ((hgd z (hin z hz').1).hasDerivAt.sub (hasDerivAt_id z)).deriv]
        exact (hin z hz').2.le)
      (Metric.mem_closedBall_self (by linarith)) (show y ∈ _ by simpa [Real.dist_eq] using hy)
    simp only [hg0, sub_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left hy hε0.le)
  let f : ℝ → ℝ := fun x => η₁ (x / ρ) * (g x - x)
  have hzero : ∀ x, 2 * ρ ≤ |x| → η₁ (x / ρ) = 0 := fun x hx => η₁.zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hρ]
    exact (le_div_iff₀ hρ).2 hx)
  have hloc : ∀ x, 2 * ρ < |x| → f =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    simp [f, hzero y (le_of_lt hy)]
  refine ⟨f, ρ, hρ, contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_,
    fun x hx => by simp [f, hzero x (by linarith)], fun x hx => ?_⟩
  · by_cases hx : |x| ≤ 2 * ρ
    · exact ((hη.comp (contDiff_id.div_const ρ)).contDiffAt).mul
        ((hg.contDiffAt (hW.mem_nhds (hin x hx).1)).sub contDiffAt_id)
    · exact contDiffAt_const.congr_of_eventuallyEq (hloc x (not_le.1 hx))
  · by_cases hx : |x| ≤ 2 * ρ
    · have h1 : HasDerivAt (fun x => η₁ (x / ρ)) (deriv η₁ (x / ρ) * (1 / ρ)) x :=
        HasDerivAt.comp (h₂ := (η₁ : ℝ → ℝ)) (h := fun x : ℝ => x / ρ) x
          ((hη.differentiable (by simp)) (x / ρ)).hasDerivAt ((hasDerivAt_id x).div_const ρ)
      have h2 := h1.mul ((hgd x (hin x hx).1).hasDerivAt.sub (hasDerivAt_id x))
      have e1 : |deriv η₁ (x / ρ) * (1 / ρ) * (g x - x)| ≤ B * (2 * ε) := by
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hρ), mul_assoc]
        refine mul_le_mul (hB _) ?_ (by positivity) hB0
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hρ]
        linarith [hbd x hx]
      have e2 : |η₁ (x / ρ) * (deriv g x - 1)| ≤ ε := by
        rw [abs_mul, abs_of_nonneg η₁.nonneg]
        nlinarith [η₁.le_one (x := x / ρ), (hin x hx).2, abs_nonneg (deriv g x - 1),
          η₁.nonneg (x := x / ρ)]
      rw [show f = (fun x => η₁ (x / ρ)) * (g - id) from rfl, h2.deriv]
      refine (abs_add_le _ _).trans_lt ?_
      calc _ ≤ B * (2 * ε) + ε := add_le_add e1 e2
        _ = (1 + 2 * B) * ε := by ring
        _ = 1 / 2 := by rw [hε]; field_simp
        _ < 1 := by norm_num
    · rw [(hloc x (not_le.1 hx)).deriv_eq]
      simp
  · simp only [f]
    rw [η₁.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hρ,
        div_le_one hρ]
      exact hx), one_mul, add_sub_cancel]

/-- **Straightening**: for two functions with value `0` and derivative `1` at `0` some move is
their product near the centre and carries each axis onto itself in the square. -/
theorem exists_isSquareMove_straighten {g : Fin 2 → ℝ → ℝ} {W : Fin 2 → Set ℝ}
    (hW : ∀ i, IsOpen (W i)) (h0 : ∀ i, (0 : ℝ) ∈ W i) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (W i))
    (hg0 : ∀ i, g i 0 = 0) (hg1 : ∀ i, HasDerivAt (g i) 1 0) :
    ∃ F, IsSquareMove F ∧ F 1 '' (crossingShape ∩ modelSquare) = crossingShape ∩ modelSquare ∧
      ∃ ρ > 0, ∀ z : EuclideanSpace ℝ (Fin 2), (∀ i, |z i| ≤ ρ) → F 1 z = !₂[g 0 (z 0), g 1 (z 1)]
          := by
  choose f ρ hρ hf hd hs he using fun i => exists_cutoff (hW i) (h0 i) (hg i) (hg0 i) (hg1 i)
  have hf0 : ∀ i, f i 0 = 0 := fun i => by
    have := he i 0 (by simpa using (hρ i).le)
    simpa [hg0] using this
  have hpl : ContDiff ℝ ∞ plateau := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).mul contDiff_const)
  have hmove : ∀ i j : Fin 2, i ≠ j → IsSquareMove fun s (z : EuclideanSpace ℝ (Fin 2)) =>
      z + (s * (f i (z i) * plateau (z j))) • EuclideanSpace.single i 1 := fun i j hij =>
    isSquareMove_shear (EuclideanSpace.proj i) (EuclideanSpace.proj j) (EuclideanSpace.single i 1)
      (by simp) (by simp [hij.symm]) (hf i) hpl
      (fun x y => by
        have h1 : plateau y ∈ Icc (0 : ℝ) 1 :=
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        nlinarith [abs_lt.1 (hd i x), h1.1, h1.2])
      fun z hz => by
        simp only [moveSupport, mem_ofPred_eq, not_forall, not_le] at hz
        obtain ⟨m, hm⟩ := hz
        rcases (by omega : m = i ∨ m = j) with rfl | rfl
        · simp [hs m (z m) (by linarith)]
        · simp [Skein.OtherBridge.plateau_of_ge hm.le]
  have hA := hmove 0 1 (by decide)
  have hB := hmove 1 0 (by decide)
  have hF := hB.comp hA
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hp0 : plateau 0 = 1 := Skein.OtherBridge.plateau_of_le (by norm_num)
  have hsurj : ∀ i y, ∃ x, x + f i x = y := fun i y => by
    have hc : Continuous fun x => x + f i x := continuous_id.add (hf i).continuous
    have ha : ∀ x, 1 / 2 ≤ |x| → x + f i x = x := fun x hx => by rw [hs i x hx, add_zero]
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -(|y| + 1) ≤ |y| + 1 by
      linarith [abs_nonneg y]) hc.continuousOn (show y ∈ Icc _ _ by
        rw [ha _ (by rw [abs_neg, abs_of_pos (by positivity)]; linarith [abs_nonneg y]),
          ha _ (by rw [abs_of_pos (by positivity)]; linarith [abs_nonneg y])]
        constructor <;> linarith [neg_abs_le y, le_abs_self y])
    exact ⟨x, hx⟩
  refine ⟨_, hF, Set.ext fun y => ⟨?_, fun ⟨hy, hsq⟩ => ?_⟩, min (min (ρ 0) (ρ 1)) (1 / 4),
    lt_min (lt_min (hρ 0) (hρ 1)) (by norm_num), fun z hz => ?_⟩
  · rintro ⟨z, ⟨hz, hsq⟩, rfl⟩
    refine ⟨?_, (hF.mem_modelSquare_iff hone).2 hsq⟩
    rcases mul_eq_zero.1 (show z 0 * z 1 = 0 from hz) with h | h <;>
      simp [crossingShape, h, hf0]
  · rcases mul_eq_zero.1 (show y 0 * y 1 = 0 from hy) with h | h
    · obtain ⟨x, hx⟩ := hsurj 1 (y 1)
      refine ⟨!₂[0, x], ⟨by simp [crossingShape], (hF.mem_modelSquare_iff hone).1 ?_⟩, ?_⟩ <;>
        [convert hsq; skip] <;> ext i <;> fin_cases i <;> simp [hf0, hp0, h, hx]
    · obtain ⟨x, hx⟩ := hsurj 0 (y 0)
      refine ⟨!₂[x, 0], ⟨by simp [crossingShape], (hF.mem_modelSquare_iff hone).1 ?_⟩, ?_⟩ <;>
        [convert hsq; skip] <;> ext i <;> fin_cases i <;> simp [hf0, hp0, h, hx]
  · have h0' := he 0 (z 0) ((hz 0).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h1' := he 1 (z 1) ((hz 1).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hg0' : |g 0 (z 0)| ≤ 3 / 4 → plateau (g 0 (z 0)) = 1 := Skein.OtherBridge.plateau_of_le
    have hp1 : plateau (z 1) = 1 :=
      Skein.OtherBridge.plateau_of_le (((hz 1).trans (min_le_right _ _)).trans (by norm_num))
    have hgb : |g 0 (z 0)| ≤ 3 / 4 := by
      have hle := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := f 0) (C := 1)
        (fun x _ => (hf 0).differentiable (by simp) x) (fun x _ => (hd 0 x).le)
        (mem_univ 0) (mem_univ (z 0))
      simp only [hf0, sub_zero, Real.norm_eq_abs, one_mul] at hle
      rw [← h0']
      linarith [abs_add_le (z 0) (f 0 (z 0)), (hz 0).trans (min_le_right _ _)]
    ext i
    fin_cases i <;> simp [hp1, h0', h1', hg0' hgb]

end Canon.MarkedSurface
