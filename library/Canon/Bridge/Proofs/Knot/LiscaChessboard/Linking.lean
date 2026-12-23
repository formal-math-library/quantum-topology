/-
The linking numbers of different loops of the swept surface.
-/
import Canon.Lemmas.GordonLitherland.CrosscapLinking
import Canon.Lemmas.GordonLitherland.Nudge
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Bridge.Proofs.Knot.LiscaChessboard.Loop
import Canon.Bridge.Proofs.Knot.LiscaChessboard.Spanning

/-!
# The linking numbers of different core loops

Two core loops lie in perpendicular planes through the vertical axis if they are neighbours, and at
separated heights if not.  Neighbours meet at one saddle, where the normal of the surface is
vertical: the transfer linking number is the sum of the linking numbers with the loop shifted up
and with the loop shifted down, that is of a split link and of a Hopf link.

## Main results

* `Knot.SliceRibbon.Lisca.Chessboard.transfer_coreLoop_of_lt`: the transfer linking number of
  separated loops is zero.
* `Knot.SliceRibbon.Lisca.Chessboard.transfer_coreLoop_succ`: that of neighbours is `± 1`,
  alternately.
-/

open scoped ContDiff Topology
open Set Filter Real

noncomputable section

namespace Knot.SliceRibbon.Lisca.Chessboard

open Knot.GordonLitherland

variable {n : ℕ} {c : Fin n → ℤ}

/-! ### Tangent vectors of the surface off the turns -/

/-- A function that vanishes on a set near a point is critical on its tangent vectors. -/
theorem fderiv_eq_zero_of_tangent {S U : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {p w : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f p) (hU : U ∈ 𝓝 p) (hp : f p = 0) (h : ∀ q ∈ S ∩ U, f q = 0)
    (hw : w ∈ tangentConeAt ℝ S p) : fderiv ℝ f p w = 0 := by
  rw [← tangentConeAt_inter_nhds hU] at hw
  have h1 := (hf.hasFDerivAt.hasFDerivWithinAt (s := S ∩ U)).mapsTo_tangent_cone hw
  have h2 := tangentConeAt_mono (t := ({0} : Set ℝ)) (by
    rintro _ ⟨q, hq, rfl⟩
    exact h q hq) h1
  rw [hp] at h2
  refine tangentConeAt_subset_zero (fun hc => ?_) h2
  obtain ⟨y, hy, hne⟩ := accPt_iff_nhds.1 hc Set.univ univ_mem
  exact hne hy.2

/-- The gradient of the equation of the standard surface. -/
def levelGrad (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(1 + pattern n (p 2)) * p 0, (1 - pattern n (p 2)) * p 1,
    deriv (pattern n) (p 2) / 2 * ((1 - p 0 ^ 2) + (1 - p 1 ^ 2))]

theorem inner_levelGrad (p w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (levelGrad n p) w = fderiv ℝ (level n) p w := by
  rw [fderiv_level_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp [levelGrad]
  ring

theorem contDiff_levelGrad (n : ℕ) : ContDiff ℝ ∞ (levelGrad n) := by
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => pattern n (p 2) :=
    (contDiff_pattern n).comp (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2) (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => deriv (pattern n) (p 2) :=
    (contDiff_infty_iff_deriv.1 (contDiff_pattern n)).2.comp
      (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2) (by fun_prop)
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [levelGrad] <;> fun_prop

/-- Off the turns the gradient is normal to the twisted surface. -/
theorem levelGrad_normal {p w : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ surface n c)
    (hh : ∀ i < n, p 2 ∉ Set.Icc ((i : ℝ) + 1 / 3) (i + 2 / 3))
    (hw : w ∈ tangentConeAt ℝ (surface n c) p) : inner ℝ (levelGrad n p) w = 0 := by
  set U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {q | q 2 ∈ ⋂ i ∈ Finset.range n, (Set.Icc ((i : ℝ) + 1 / 3) (i + 2 / 3))ᶜ}
  have hstd : ∀ q ∈ surface n c ∩ U, level n q = 0 := fun q hq =>
    ((mem_surface_iff_of_notMem fun i hi hm => mem_iInter₂.1 hq.2 i (Finset.mem_range.2 hi)
      (Ioo_subset_Icc_self hm)).1.1 hq.1).1
  have hU : U ∈ 𝓝 p :=
    ((isOpen_biInter_finset fun _ _ => isClosed_Icc.isOpen_compl).preimage
      (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2)).mem_nhds
        (mem_iInter₂.2 fun i hi => hh i (Finset.mem_range.1 hi))
  rw [inner_levelGrad]
  exact fderiv_eq_zero_of_tangent ((contDiff_level n).differentiable (by simp) p) hU
    (hstd p ⟨hp, mem_of_mem_nhds hU⟩) hstd hw

theorem isLoopIn_loopPoint {i : ℕ} (hi : i < n) : IsLoopIn (surface n c) (loopPoint n i) :=
  ⟨contDiff_loopPoint n i, periodic_loopPoint n i, fun t => (loopPoint_mem_surface hi t).1⟩

/-! ### Loops in perpendicular planes -/

theorem bandSide_succ {i : ℕ} (hi : i < n) : bandSide n (i + 1) = !bandSide n i := by
  rw [bandSide, bandSide, show n - i = n - (i + 1) + 1 by omega]
  by_cases h : Even (n - (i + 1)) <;> simp [h, Nat.even_add_one]

/-- Perpendicular planes meet in the axis. -/
theorem sidePoint_cross {h : Bool} {a a' u u' : ℝ}
    (e : sidePoint h (a, 0) u = sidePoint (!h) (a', 0) u') : a = 0 ∧ a' = 0 ∧ u = u' := by
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
  have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
  cases h <;> simp [sidePoint, bandCoord] at e0 e1 e2 <;> simp_all

theorem contDiff_sidePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : WithTop ℕ∞}
    (h : Bool) {a b u : E → ℝ} (ha : ContDiff ℝ m a) (hb : ContDiff ℝ m b) (hu : ContDiff ℝ m u) :
    ContDiff ℝ m fun x => sidePoint h (a x, b x) (u x) := by
  refine contDiff_euclidean.2 fun j => ?_
  cases h <;> fin_cases j <;> simp [sidePoint, bandCoord] <;> fun_prop

theorem loopWidth_pos {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) : 0 < loopWidth a :=
  sqrt_pos.2 (loopWidth_pos_arg ha)

theorem loopX_eq_zero_iff {t : ℝ} : loopX t = 0 ↔ sin t = 0 := by
  simp [loopX, (loopWidth_pos ⟨neg_one_le_cos t, cos_le_one t⟩).ne']

theorem loopPlace_of_sin {t : ℝ} (h : sin t = 0) : loopPlace t = 0 ∨ loopPlace t = 1 := by
  have : cos t ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq t]
  rcases sq_eq_one_iff.1 this with e | e <;> simp [loopPlace, e]

/-- Curves with separated heights are not linked. -/
theorem curveLinkingNumber_eq_zero_of_above {z y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hz : ContDiff ℝ ∞ z)
    (hzp : Function.Periodic z (2 * π)) (hy : ContDiff ℝ ∞ y) (hyp : Function.Periodic y (2 * π))
    {h : ℝ} (hzh : ∀ s, z s 2 ≤ h) (hyh : ∀ t, h < y t 2) : curveLinkingNumber z y = 0 := by
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ => z)
    (g₂ := fun u t => (1 - smoothTransition u) • y t + smoothTransition u • y 0)
    ((hz.comp contDiff_snd).of_le ENat.LEInfty.out)
    ((((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).smul
      (hy.comp contDiff_snd)).add ((smoothTransition.contDiff.comp contDiff_fst).smul
        contDiff_const)).of_le ENat.LEInfty.out)
    (fun _ => hzp) (fun u t => by simp only [hyp t]) (fun u s t e => by
      have e2 : z s 2 = (1 - smoothTransition u) * y t 2 + smoothTransition u * y 0 2 := by
        simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
      rcases (smoothTransition.le_one u).eq_or_lt with h1 | h1
      · rw [h1] at e2
        linarith [hzh s, hyh 0]
      · linarith [hzh s, mul_lt_mul_of_pos_left (hyh t) (sub_pos.2 h1),
          mul_le_mul_of_nonneg_left (hyh 0).le (smoothTransition.nonneg u)]) 0 1
  simp only [smoothTransition.zero, smoothTransition.one, sub_zero, one_smul, zero_smul,
    add_zero, sub_self, zero_add] at key
  rw [curveLinkingNumber, key, linkingIntegral_const_right]
  simp

/-- **Separated loops.** -/
theorem transfer_coreLoop_of_lt {i j : ℕ} (hij : i + 1 < j) (hj : j < n) {m : ℤ}
    (hm : IsTransferLinkingNumber (surface n c) (loopPoint n i) (loopPoint n j) m) : m = 0 := by
  have hi : i < n := by omega
  have hhi : ∀ s, loopPoint n i s 2 ≤ (i : ℝ) + 1 := fun s => by
    simp only [loopPoint, sidePoint_apply_two]
    linarith [(loopPlace_mem s).2]
  have hhj : ∀ t, (i : ℝ) + 1 < loopPoint n j t 2 := fun t => by
    have : (i : ℝ) + 2 ≤ j := by exact_mod_cast hij
    simp only [loopPoint, sidePoint_apply_two]
    linarith [(loopPlace_mem t).1]
  obtain ⟨ε, -, he⟩ := (eventually_transfer_eq_add_nudge (C := edge n c) (isCompact_surface n c)
    (fun p hp => isSurfaceAt_surface hp) (fun p hp => isSurfaceWithEdgeAt_surface hp)
    (isLoopIn_loopPoint hi) (isLoopIn_loopPoint hj) (N' := fun _ => 0) contDiff_const
    (fun _ => rfl) (fun t w _ => inner_zero_left w)
    (fun s t e => absurd (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e)
      (by linarith [hhi s, hhj t])) hm).exists
  simp only [smul_zero, add_zero, sub_zero] at he
  rw [he, curveLinkingNumber_eq_zero_of_above (contDiff_loopPoint n i) (periodic_loopPoint n i)
    (contDiff_loopPoint n j) (periodic_loopPoint n j) hhi hhj]
  rfl

/-! ### Neighbours -/

/-- The nudge of a loop at its lower saddle, off the surface. -/
def nudge (n j : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  stepCutoff (loopPlace t) • levelGrad n (loopPoint n j t)

/-- A factor of the horizontal part of the nudge. -/
def levelFactor (h : Bool) (D : ℝ) : ℝ := if h then 1 - D else -(1 + D)

theorem abs_levelFactor_le (h : Bool) (n : ℕ) (u : ℝ) : |levelFactor h (pattern n u)| ≤ 2 := by
  obtain ⟨h1, h2⟩ := pattern_mem_Icc n u
  rw [abs_le]
  cases h <;> simp [levelFactor] <;> constructor <;> linarith

/-- The loop with a multiple of its nudge added, in coordinates. -/
theorem loopPoint_add_smul_nudge (n j : ℕ) (e t : ℝ) :
    loopPoint n j t + e • nudge n j t = sidePoint (bandSide n j)
      (loopX t * (1 + e * stepCutoff (loopPlace t) *
        levelFactor (bandSide n j) (pattern n (j + loopPlace t))), 0)
      (j + loopPlace t + e * stepCutoff (loopPlace t) *
        (deriv (pattern n) (j + loopPlace t) / 2 * (2 - loopX t ^ 2))) := by
  ext k
  cases hb : bandSide n j <;> fin_cases k <;>
    simp [nudge, levelGrad, loopPoint, sidePoint, bandCoord, levelFactor, hb] <;> ring

theorem contDiff_nudge (n j : ℕ) : ContDiff ℝ ∞ (nudge n j) :=
  (contDiff_stepCutoff.comp (f := loopPlace) (by unfold loopPlace; fun_prop)).smul
    ((contDiff_levelGrad n).comp (contDiff_loopPoint n j))

theorem periodic_nudge (n j : ℕ) : Function.Periodic (nudge n j) (2 * π) := fun t => by
  simp only [nudge, periodic_loopPoint n j t, loopPlace, cos_add_two_pi]

theorem nudge_normal {j : ℕ} (hj : j < n) (t : ℝ) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ tangentConeAt ℝ (surface n c) (loopPoint n j t)) :
    inner ℝ (nudge n j t) w = 0 := by
  rw [nudge, real_inner_smul_left, mul_eq_zero]
  rcases le_or_gt (1 / 4) (loopPlace t) with h | h
  · exact Or.inl (stepCutoff_of_le_abs (h.trans (le_abs_self _)))
  refine Or.inr (levelGrad_normal (loopPoint_mem_surface hj t).1 (fun i _ hm => ?_) hw)
  simp only [loopPoint, sidePoint_apply_two] at hm
  have h0 := (loopPlace_mem t).1
  rcases Nat.lt_or_ge i j with h' | h'
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h'
    linarith [hm.2]
  · have : (j : ℝ) ≤ i := by exact_mod_cast h'
    linarith [hm.1]

/-- A loop shifted vertically. -/
def shiftedLoop (n j : ℕ) (r t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  sidePoint (bandSide n j) (loopX t, 0) (j + loopPlace t + r)

theorem contDiff_shiftedLoop (n j : ℕ) (r : ℝ) : ContDiff ℝ ∞ (shiftedLoop n j r) :=
  contDiff_sidePoint _ contDiff_loopX contDiff_const (by unfold loopPlace; fun_prop)

theorem abs_scaled_le {a b d e K : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (he : |e| ≤ 1 / 16) (hd : |d| ≤ K) : |a * e * b * d| ≤ K / 16 := by
  have hK : (0 : ℝ) ≤ K := (abs_nonneg d).trans hd
  have hab : a * b ≤ 1 := mul_le_one₀ ha.2 hb.1 hb.2
  calc |a * e * b * d| = a * b * (|e| * |d|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg hb.1]
        ring
    _ ≤ 1 * (1 / 16 * K) := mul_le_mul hab (mul_le_mul he hd (abs_nonneg d) (by norm_num))
        (by positivity) zero_le_one
    _ = K / 16 := by ring

/-- A small nudge links the neighbour below as a vertical shift to the same side does. -/
theorem curveLinkingNumber_nudge {i j : ℕ} (hj : j = i + 1) (hjn : j < n) {e r : ℝ}
    (he : |e| ≤ 1 / 16) (hr : |r| < 1) (hdir : 0 < e * deriv (pattern n) j * r) :
    curveLinkingNumber (loopPoint n i) (fun t => loopPoint n j t + e • nudge n j t) =
      curveLinkingNumber (loopPoint n i) (shiftedLoop n j r) := by
  have hside : bandSide n j = !bandSide n i := by
    rw [hj]
    exact bandSide_succ (by omega)
  have hji : (j : ℝ) = i + 1 := by rw [hj]; push_cast; ring
  let v : ℝ × ℝ → ℝ := fun p => loopPlace p.2
  let g : ℝ × ℝ → (EuclideanSpace ℝ (Fin 3)) := fun p => sidePoint (bandSide n j)
    (loopX p.2 * (1 + (1 - smoothTransition p.1) * e * stepCutoff (v p) *
      levelFactor (bandSide n j) (pattern n (j + v p))), 0)
    (j + v p + ((1 - smoothTransition p.1) * e * stepCutoff (v p) *
      (deriv (pattern n) (j + v p) / 2 * (2 - loopX p.2 ^ 2)) + smoothTransition p.1 * r))
  have hg : ContDiff ℝ ∞ g := by
    have hX : ContDiff ℝ ∞ fun p : ℝ × ℝ => loopX p.2 := contDiff_loopX.comp contDiff_snd
    have hv : ContDiff ℝ ∞ v := by simp only [v, loopPlace]; fun_prop
    have hc := contDiff_stepCutoff.comp hv
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    have hp : ContDiff ℝ ∞ fun p => pattern n (j + v p) :=
      (contDiff_pattern n).comp (contDiff_const.add hv)
    have hd : ContDiff ℝ ∞ fun p => deriv (pattern n) (j + v p) :=
      (contDiff_infty_iff_deriv.1 (contDiff_pattern n)).2.comp (contDiff_const.add hv)
    refine contDiff_sidePoint _ ?_ contDiff_const ?_
    · cases bandSide n j <;> simp only [levelFactor, if_true, Bool.false_eq_true, if_false] <;>
        fun_prop
    · fun_prop
  have hdisj : ∀ u s t, loopPoint n i s ≠ g (u, t) := fun u s t heq => by
    simp only [g, v, loopPoint] at heq
    rw [hside] at heq
    obtain ⟨ha, ha', hu⟩ := sidePoint_cross heq
    have hS : 1 - smoothTransition u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 (smoothTransition.le_one u), by linarith [smoothTransition.nonneg u]⟩
    have hC : stepCutoff (loopPlace t) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨stepCutoff_nonneg _, stepCutoff_le_one _⟩
    have hfac := abs_le.1 (abs_scaled_le hS hC he
      (abs_levelFactor_le (!bandSide n i) n (j + loopPlace t)))
    have hX := (mul_eq_zero.1 ha').resolve_right (by linarith [hfac.1])
    rw [loopX_eq_zero_iff] at ha hX
    obtain ⟨hr1, hr2⟩ := abs_lt.1 hr
    have h0 := smoothTransition.nonneg u
    have h1 := smoothTransition.le_one u
    rcases loopPlace_of_sin hX with hvt | hvt
    · rw [hvt, stepCutoff_of_abs_le (by norm_num), loopX_eq_zero_iff.2 hX,
        add_zero (j : ℝ)] at hu
      set δ := deriv (pattern n) (j : ℝ)
      have hδ : |δ| ≤ 4 := by
        rw [show δ = deriv (pattern n) (j : ℝ) from rfl,
          (hasDerivAt_pattern (show j ≤ n by omega)).deriv, abs_mul, abs_neg, abs_pow, abs_neg,
          abs_one, one_pow, one_mul, abs_of_pos (by norm_num)]
      have hb := abs_le.1 (abs_scaled_le (right_mem_Icc.2 (zero_le_one (α := ℝ)))
        (right_mem_Icc.2 zero_le_one) he hδ)
      rcases loopPlace_of_sin ha with hvs | hvs <;> rw [hvs] at hu
      · rcases h1.eq_or_lt with h1' | h1'
        · simp only [h1', sub_self, zero_mul, zero_add, one_mul] at hu
          linarith
        · nlinarith [mul_le_mul_of_nonneg_left hr1.le h0,
            mul_le_mul_of_nonneg_left hb.1 hS.1]
      · have h3 : (1 - smoothTransition u) * (e * δ) + smoothTransition u * r = 0 := by linarith
        have h4 : (1 - smoothTransition u) * (e * δ * r) + smoothTransition u * r ^ 2 = 0 := by
          linear_combination r * h3
        have hr0 : r ≠ 0 := fun h => by simp [h] at hdir
        rcases h0.eq_or_lt with h0' | h0'
        · rw [← h0'] at h4
          linarith
        · linarith [mul_pos h0' (sq_pos_of_ne_zero hr0), mul_nonneg (sub_nonneg.2 h1) hdir.le]
    · rw [hvt, stepCutoff_of_le_abs (v := 1) (by norm_num), mul_zero, zero_mul, zero_add] at hu
      rcases loopPlace_of_sin ha with hvs | hvs <;> rw [hvs] at hu <;>
        nlinarith [mul_le_mul_of_nonneg_left hr1.le h0]
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ => loopPoint n i)
    (g₂ := fun u t => g (u, t)) (((contDiff_loopPoint n i).comp contDiff_snd).of_le
      ENat.LEInfty.out) (hg.of_le ENat.LEInfty.out) (fun _ => periodic_loopPoint n i)
    (fun u t => by simp [g, v, periodic_loopX t, loopPlace]) hdisj 0 1
  simp only [g, v, smoothTransition.zero, smoothTransition.one, sub_zero, one_mul, zero_mul,
    add_zero, sub_self, zero_add, mul_one] at key
  rw [curveLinkingNumber, curveLinkingNumber, funext (loopPoint_add_smul_nudge n j e), key]
  rfl

/-- The linear map that carries the Hopf circles to the model of two neighbours. -/
def hopfMap (h : Bool) : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[if h then -x 2 else -x 1, if h then x 1 else x 2, x 0]
      map_add' := fun x y => by ext i; cases h <;> fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; cases h <;> fin_cases i <;> simp }

theorem hopfMap_apply (h : Bool) (x : EuclideanSpace ℝ (Fin 3)) :
    hopfMap h x = !₂[if h then -x 2 else -x 1, if h then x 1 else x 2, x 0] := rfl

theorem det_hopfMap (h : Bool) : (hopfMap h).det = -sideValue h := by
  show LinearMap.det (hopfMap h : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3))) = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  cases h <;> simp [LinearMap.toMatrix_apply, hopfMap_apply, sideValue]

/-- A loop and its neighbour above shifted down form a Hopf link. -/
theorem curveLinkingNumber_shifted_down {i : ℕ} (hi : i + 1 < n) :
    (curveLinkingNumber (loopPoint n i) (shiftedLoop n (i + 1) (-(1 / 2))) : ℝ) =
      sideValue (bandSide n i) := by
  set h := bandSide n i with hh
  have hh' : bandSide n (i + 1) = !h := bandSide_succ (by omega)
  let w : ℝ × ℝ → ℝ := fun p => (1 - smoothTransition p.1) * loopX p.2 +
    smoothTransition p.1 * (sin p.2 / 2)
  have hw : ContDiff ℝ ∞ w := by
    have := smoothTransition.contDiff (n := ⊤)
    have := contDiff_loopX
    fun_prop
  have hwz : ∀ u t, w (u, t) = 0 → sin t = 0 := fun u t e => by
    have hW := loopWidth_pos ⟨neg_one_le_cos t, cos_le_one t⟩
    have h0 := smoothTransition.nonneg u
    have h1 := smoothTransition.le_one u
    simp only [w, loopX] at e
    have e' : sin t * ((1 - smoothTransition u) * loopWidth (cos t) + smoothTransition u / 2) = 0 :=
      by linear_combination e
    refine (mul_eq_zero.1 e').resolve_right (ne_of_gt ?_)
    rcases h0.eq_or_lt with h0' | h0'
    · rw [← h0']; linarith
    · have := mul_nonneg (sub_nonneg.2 h1) hW.le; linarith
  -- to round circles
  have hv : ContDiff ℝ ∞ fun p : ℝ × ℝ => loopPlace p.2 := by unfold loopPlace; fun_prop
  have key₁ := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u s => sidePoint h (w (u, s), 0) (i + loopPlace s))
    (g₂ := fun u t => sidePoint (!h) (w (u, t), 0) (i + 1 / 2 + loopPlace t))
    ((contDiff_sidePoint h hw contDiff_const (contDiff_const.add hv)).of_le ENat.LEInfty.out)
    ((contDiff_sidePoint (!h) hw contDiff_const (contDiff_const.add hv)).of_le ENat.LEInfty.out)
    (fun u s => by simp [w, periodic_loopX s, loopPlace])
    (fun u t => by simp [w, periodic_loopX t, loopPlace]) (fun u s t e => by
      obtain ⟨ha, ha', he⟩ := sidePoint_cross e
      rcases loopPlace_of_sin (hwz u s ha) with e1 | e1 <;>
        rcases loopPlace_of_sin (hwz u t ha') with e2 | e2 <;> rw [e1, e2] at he <;> linarith) 0 1
  -- to the Hopf circles
  let k : ℝ → ℝ := fun u => 1 + smoothTransition u
  let z : ℝ × ℝ → ℝ := fun p => p.2 + smoothTransition p.1 * π
  have hz : ContDiff ℝ ∞ z := contDiff_snd.add
    ((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
  have hzp : ContDiff ℝ ∞ fun p => loopPlace (z p) := by unfold loopPlace; fun_prop
  have hk : ContDiff ℝ ∞ fun p : ℝ × ℝ => k p.1 :=
    contDiff_const.add (smoothTransition.contDiff.comp contDiff_fst)
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have key₂ := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u s => sidePoint h (k u * (sin (z (u, s)) / 2), 0)
      (k u * (i + loopPlace (z (u, s)) - smoothTransition u * (i + 1 / 2))))
    (g₂ := fun u t => sidePoint (!h) (k u * (sin (z (u, t)) / 2), 0)
      (k u * (i + 1 / 2 + loopPlace (z (u, t)) - smoothTransition u * (i + 1 / 2))))
    ((contDiff_sidePoint h (hk.mul ((contDiff_sin.comp hz).div_const 2)) contDiff_const
      (hk.mul ((contDiff_const.add hzp).sub (hs.mul contDiff_const)))).of_le ENat.LEInfty.out)
    ((contDiff_sidePoint (!h) (hk.mul ((contDiff_sin.comp hz).div_const 2)) contDiff_const
      (hk.mul ((contDiff_const.add hzp).sub (hs.mul contDiff_const)))).of_le ENat.LEInfty.out)
    (fun u s => by simp [z, loopPlace, add_right_comm s (2 * π), sin_add_two_pi, cos_add_two_pi])
    (fun u t => by simp [z, loopPlace, add_right_comm t (2 * π), sin_add_two_pi, cos_add_two_pi])
    (fun u s t e => by
      obtain ⟨ha, ha', he⟩ := sidePoint_cross e
      have hk0 : 0 < k u := add_pos_of_pos_of_nonneg one_pos (smoothTransition.nonneg u)
      have he' := mul_left_cancel₀ hk0.ne' he
      have hsin : ∀ y, k u * (sin y / 2) = 0 → sin y = 0 := fun y hy => by
        simpa [hk0.ne'] using hy
      rcases loopPlace_of_sin (hsin _ ha) with e1 | e1 <;>
        rcases loopPlace_of_sin (hsin _ ha') with e2 | e2 <;> rw [e1, e2] at he' <;> linarith) 0 1
  have hopf := linkingIntegral_comp_linearMap (A := hopfMap h) (c₁ := hopfCurve 0)
    (c₂ := hopfCurve 1) (by rw [det_hopfMap]; exact neg_ne_zero.2 (sideValue_ne_zero h))
    ((contDiff_hopfCurve 0).of_le ENat.LEInfty.out)
    ((contDiff_hopfCurve 1).of_le ENat.LEInfty.out)
    (fun t => by simp [hopfCurve]) (fun t => by simp [hopfCurve])
    (fun s t e => by simpa using (hopfCurve_injective e).1)
  simp only [w, k, z, smoothTransition.zero, smoothTransition.one, sub_zero, one_mul, zero_mul,
    add_zero, sub_self, zero_add] at key₁ key₂
  have e1 : (fun s => hopfMap h (hopfCurve 0 s)) = fun s => sidePoint h
      ((1 + 1) * (sin (s + π) / 2), 0)
      ((1 + 1) * ((i : ℝ) + loopPlace (s + π) - (i + 1 / 2))) := by
    funext s
    ext q
    cases h <;> fin_cases q <;>
      simp [hopfMap_apply, hopfCurve, sidePoint, bandCoord, loopPlace] <;> ring
  have e2 : (fun t => hopfMap h (hopfCurve 1 t)) = fun t => sidePoint (!h)
      ((1 + 1) * (sin (t + π) / 2), 0)
      ((1 + 1) * ((i : ℝ) + 1 / 2 + loopPlace (t + π) - (i + 1 / 2))) := by
    funext t
    ext q
    cases h <;> fin_cases q <;>
      simp [hopfMap_apply, hopfCurve, sidePoint, bandCoord, loopPlace] <;> ring
  rw [e1, e2, linkingIntegral_hopfCurve (by decide), det_hopfMap] at hopf
  have hy : shiftedLoop n (i + 1) (-(1 / 2)) =
      fun t => sidePoint (!h) (loopX t, 0) ((i : ℝ) + 1 / 2 + loopPlace t) := by
    funext t
    rw [shiftedLoop, hh']
    congr 1
    push_cast
    ring
  rw [curveLinkingNumber, hy, show loopPoint n i = fun s => sidePoint h (loopX s, 0)
    (i + loopPlace s) from rfl, key₁, key₂, hopf]
  cases h <;> simp [sideValue, Real.sign_of_neg, show round (-1 : ℝ) = -1 from by norm_num]

/-- **Neighbours.** -/
theorem transfer_coreLoop_succ {i : ℕ} (hi : i + 1 < n) {m : ℤ}
    (hm : IsTransferLinkingNumber (surface n c) (loopPoint n i) (loopPoint n (i + 1)) m) :
    (m : ℝ) = sideValue (bandSide n i) := by
  set δ := deriv (pattern n) ((i + 1 : ℕ) : ℝ) with hδ
  have hδ0 : δ ≠ 0 := by
    rw [hδ, (hasDerivAt_pattern (show i + 1 ≤ n by omega)).deriv]
    simp
  have hzero : ∀ s t, loopPoint n i s = loopPoint n (i + 1) t → nudge n (i + 1) t ≠ 0 :=
    fun s t e => by
    simp only [loopPoint] at e
    rw [bandSide_succ (show i < n by omega)] at e
    obtain ⟨hs, ht, hu⟩ := sidePoint_cross e
    rw [loopX_eq_zero_iff] at hs ht
    push_cast at hu
    have hp0 : loopPlace t = 0 := by
      rcases loopPlace_of_sin ht with e' | e'
      · exact e'
      · linarith [(loopPlace_mem s).2]
    intro h0
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h0
    simp [nudge, levelGrad, loopPoint, hp0, stepCutoff_of_abs_le, loopX_eq_zero_iff.2 ht,
      sidePoint, bandCoord] at h2
    apply hδ0
    rw [hδ]
    simpa using h2
  obtain ⟨ε, ⟨-, he⟩, hε0, hε⟩ := ((eventually_transfer_eq_add_nudge (C := edge n c)
    (isCompact_surface n c) (fun p hp => isSurfaceAt_surface hp)
    (fun p hp => isSurfaceWithEdgeAt_surface hp) (isLoopIn_loopPoint (by omega : i < n))
    (isLoopIn_loopPoint hi) (contDiff_nudge n (i + 1)) (periodic_nudge n (i + 1))
    (fun t w hw => nudge_normal hi t hw) hzero hm).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num))).exists
  have h1 : ∀ r, |r| < 1 → 0 < ε * δ * r → curveLinkingNumber (loopPoint n i)
      (fun t => loopPoint n (i + 1) t + ε • nudge n (i + 1) t) =
        curveLinkingNumber (loopPoint n i) (shiftedLoop n (i + 1) r) := fun r hr h =>
    curveLinkingNumber_nudge rfl hi (by rw [abs_of_pos hε0]; linarith) hr h
  have h2 : ∀ r, |r| < 1 → 0 < -ε * δ * r → curveLinkingNumber (loopPoint n i)
      (fun t => loopPoint n (i + 1) t - ε • nudge n (i + 1) t) =
        curveLinkingNumber (loopPoint n i) (shiftedLoop n (i + 1) r) := fun r hr h => by
    simpa [sub_eq_add_neg] using
      curveLinkingNumber_nudge rfl hi (e := -ε) (by rw [abs_neg, abs_of_pos hε0]; linarith) hr h
  have hup : curveLinkingNumber (loopPoint n i) (shiftedLoop n (i + 1) (1 / 2)) = 0 :=
    curveLinkingNumber_eq_zero_of_above (contDiff_loopPoint n i) (periodic_loopPoint n i)
      (contDiff_shiftedLoop n (i + 1) _)
      (fun t => by simp [shiftedLoop, periodic_loopX t, loopPlace]) (h := (i : ℝ) + 1)
      (fun s => by simp [loopPoint]; linarith [(loopPlace_mem s).2])
      fun t => by simp [shiftedLoop]; linarith [(loopPlace_mem t).1]
  rcases lt_or_gt_of_ne hδ0 with hd | hd
  · rw [he, h1 (-(1 / 2)) (by norm_num) (by nlinarith),
      h2 (1 / 2) (by norm_num) (by nlinarith), hup, Int.cast_add, Int.cast_zero, add_zero]
    exact curveLinkingNumber_shifted_down hi
  · rw [he, h1 (1 / 2) (by norm_num) (by nlinarith),
      h2 (-(1 / 2)) (by norm_num) (by nlinarith), hup, Int.cast_add, Int.cast_zero, zero_add]
    exact curveLinkingNumber_shifted_down hi

end Knot.SliceRibbon.Lisca.Chessboard
