import Canon.Bridge.Proofs.CGP.Exists.Moves
import Canon.Lemmas.Tangle.Tube.Ring

/-!
# Turning a small ball to a given direction

The composite of the reflections in the planes normal to `a u + e` and to `e`, for unit vectors
`u ≠ -e`, is a rotation that is the identity for `a = 0` and takes `u` to `e` for `a = 1`. Doing
these rotations on spheres about a centre, with `a` falling to `0` outwards, gives a move of space
that turns a small ball about the centre and moves nothing outside a larger one.

## Main definitions

* `RibbonGraphB.Exists.turn`: the rotation.

## Main results

* `RibbonGraphB.Exists.exists_turnMove`: the move.
-/

open Set Function
open scoped ContDiff
open TangleB.Tube (dot)

noncomputable section

namespace RibbonGraphB.Exists

/-- The reflection in the plane normal to `w`. -/
def reflectIn (w x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  x - (2 * dot w x / dot w w) • w

/-- The composite of the reflections in the planes normal to `a • u + e` and to `e`. -/
def turn (e u : ℝ × ℝ × ℝ) (a : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  reflectIn e (reflectIn (a • u + e) x)

theorem dot_comm (a b : ℝ × ℝ × ℝ) : dot a b = dot b a := by
  simp only [dot]; ring

theorem dot_add_right (a b c : ℝ × ℝ × ℝ) : dot a (b + c) = dot a b + dot a c := by
  simp only [dot, Prod.fst_add, Prod.snd_add]; ring

theorem dot_smul_right (a b : ℝ × ℝ × ℝ) (t : ℝ) : dot a (t • b) = t * dot a b := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem reflectIn_add (w x y : ℝ × ℝ × ℝ) :
    reflectIn w (x + y) = reflectIn w x + reflectIn w y := by
  simp only [reflectIn, dot_add_right, mul_add, add_div, add_smul]
  abel

theorem reflectIn_smul (w x : ℝ × ℝ × ℝ) (t : ℝ) : reflectIn w (t • x) = t • reflectIn w x := by
  simp only [reflectIn, dot_smul_right, smul_sub, smul_smul]
  congr 2
  ring

/-- A reflection keeps scalar products. -/
theorem dot_reflectIn {w : ℝ × ℝ × ℝ} (hw : w ≠ 0) (x y : ℝ × ℝ × ℝ) :
    dot (reflectIn w x) (reflectIn w y) = dot x y := by
  have hpos := (TangleB.Tube.dot_self_pos hw).ne'
  have e : dot (reflectIn w x) (reflectIn w y) = dot x y - 2 * dot w y / dot w w * dot w x -
      2 * dot w x / dot w w * dot w y +
        2 * dot w x / dot w w * (2 * dot w y / dot w w) * dot w w := by
    simp only [reflectIn, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  rw [e]
  field_simp
  ring

variable {e u : ℝ × ℝ × ℝ}

/-- The vector that defines a turn does not vanish. -/
theorem smul_add_ne_zero (he : dot e e = 1) (hu : dot u u = 1) (hne : u ≠ -e) {a : ℝ}
    (ha : 0 ≤ a) : a • u + e ≠ 0 := by
  intro h
  have e1 : e = (-a) • u := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right h
  have e2 : a * a = 1 := by
    have := he
    rw [e1, dot_smul_right, dot_comm, dot_smul_right, hu] at this
    linarith
  obtain rfl : a = 1 := by nlinarith
  exact hne (by rw [e1]; simp)

theorem turn_add (a : ℝ) (x y : ℝ × ℝ × ℝ) : turn e u a (x + y) = turn e u a x + turn e u a y := by
  simp only [turn, reflectIn_add]

theorem turn_sub (a : ℝ) (x y : ℝ × ℝ × ℝ) : turn e u a (x - y) = turn e u a x - turn e u a y :=
  eq_sub_of_add_eq (by rw [← turn_add, sub_add_cancel])

theorem turn_smul (a t : ℝ) (x : ℝ × ℝ × ℝ) : turn e u a (t • x) = t • turn e u a x := by
  simp only [turn, reflectIn_smul]

/-- A turn keeps scalar products. -/
theorem dot_turn (he : dot e e = 1) (hu : dot u u = 1) (hne : u ≠ -e) {a : ℝ} (ha : 0 ≤ a)
    (x y : ℝ × ℝ × ℝ) : dot (turn e u a x) (turn e u a y) = dot x y := by
  have he0 : e ≠ 0 := fun h => by simp [h, dot] at he
  rw [turn, turn, dot_reflectIn he0, dot_reflectIn (smul_add_ne_zero he hu hne ha)]

/-- The turn at `0` is the identity. -/
theorem turn_zero (he : dot e e = 1) (x : ℝ × ℝ × ℝ) : turn e u 0 x = x := by
  have h : ∀ y, reflectIn e y = y - (2 * dot e y) • e := fun y => by
    rw [reflectIn, he, div_one]
  rw [turn, zero_smul, zero_add, h x, h]
  have : dot e (x - (2 * dot e x) • e) = -dot e x := by
    rw [sub_eq_add_neg, ← neg_smul, dot_add_right, dot_smul_right, he]
    ring
  rw [this]
  simp

/-- The image of `u` under a turn lies on the arc from `u` to `e`. -/
theorem turn_self (he : dot e e = 1) (hu : dot u u = 1) (hne : u ≠ -e) {a : ℝ} (ha : a ∈ Icc 0 1) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 < p + q ∧ turn e u a u = p • u + q • e := by
  have hW := TangleB.Tube.dot_self_pos (smul_add_ne_zero he hu hne ha.1)
  have eW : dot (a • u + e) (a • u + e) = a ^ 2 + 2 * a * dot e u + 1 := by
    have h : dot (a • u + e) (a • u + e) = a ^ 2 * dot u u + 2 * a * dot e u + dot e e := by
      simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [h, hu, he, mul_one]
  have ew : dot (a • u + e) u = a + dot e u := by
    rw [dot_comm, dot_add_right, dot_smul_right, hu, mul_one, dot_comm u e]
  rw [eW] at hW
  set c := dot e u
  set W := a ^ 2 + 2 * a * c + 1
  have hc : -1 ≤ c := by
    have h := mul_self_nonneg (u.1 + e.1)
    have h' := mul_self_nonneg (u.2.1 + e.2.1)
    have h'' := mul_self_nonneg (u.2.2 + e.2.2)
    simp only [dot] at he hu
    simp only [c, dot]
    nlinarith
  refine ⟨(1 - a ^ 2) / W, 2 * a * (1 + a * c) / W, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (by nlinarith [ha.1, ha.2]) hW.le
  · exact div_nonneg (mul_nonneg (by linarith [ha.1]) (by nlinarith [ha.1, ha.2])) hW.le
  · rw [← add_div]
    refine div_pos ?_ hW
    rcases eq_or_lt_of_le ha.2 with rfl | h1
    · simp only [W] at hW
      linarith
    · nlinarith [mul_nonneg ha.1 (show 0 ≤ 1 + a * c by nlinarith [ha.1, ha.2]),
        mul_pos (sub_pos.2 h1) (show 0 < 1 + a by linarith [ha.1])]
  · have e1 : reflectIn (a • u + e) u =
        (1 - 2 * (a + c) / W * a) • u + (-(2 * (a + c) / W)) • e := by
      rw [reflectIn, ew, eW]
      module
    rw [turn, e1, reflectIn_add, reflectIn_smul, reflectIn_smul]
    simp only [reflectIn, he, div_one, show dot e u = c from rfl]
    match_scalars <;> field_simp <;> simp only [W] <;> ring

theorem contDiff_dot {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => dot (f x) (g x) :=
  ((hf.fst.mul hg.fst).add (hf.snd.fst.mul hg.snd.fst)).add (hf.snd.snd.mul hg.snd.snd)

theorem contDiff_turn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ × ℝ × ℝ} {a : X → ℝ} (he : e ≠ 0) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ha : ContDiff ℝ ∞ a) (hw : ∀ p, a p • f p + e ≠ 0) :
    ContDiff ℝ ∞ fun p => turn e (f p) (a p) (g p) := by
  have hW : ContDiff ℝ ∞ fun p => a p • f p + e := (ha.smul hf).add contDiff_const
  have h1 : ContDiff ℝ ∞ fun p => reflectIn (a p • f p + e) (g p) :=
    hg.sub (((contDiff_const.mul (contDiff_dot hW hg)).div (contDiff_dot hW hW)
      fun p => (TangleB.Tube.dot_self_pos (hw p)).ne').smul hW)
  exact h1.sub (((contDiff_const.mul (contDiff_dot contDiff_const h1)).div contDiff_const
    fun _ => (TangleB.Tube.dot_self_pos he).ne').smul contDiff_const)

/-- **Turning a small ball.** Along a moving centre `c` with a moving unit vector `u`, never `-e`,
and radii `0 < r < R`, a move turns the points within `r` of the centre by `turn` and fixes
those beyond `R`. -/
theorem exists_turnMove (he : dot e e = 1) {c u : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ ∞ c)
    (hu : ContDiff ℝ ∞ u) (hu1 : ∀ s, dot (u s) (u s) = 1) (hne : ∀ s, u s ≠ -e) {r R : ℝ}
    (hrR : r < R) :
    ∃ G, IsMove G ∧
      (∀ τ s x, R ≤ dot (x - c s) (x - c s) → G τ s x = x) ∧
      ∀ τ s x, dot (x - c s) (x - c s) ≤ r →
        G τ s x = c s + turn e (u s) (Real.smoothTransition τ) (x - c s) := by
  set β : ℝ → ℝ → ℝ := fun τ ρ =>
    Real.smoothTransition τ * Real.smoothTransition ((R - ρ) / (R - r)) with hβ
  have hβ0 : ∀ τ ρ, β τ ρ ∈ Icc (0 : ℝ) 1 := fun τ ρ =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  set G : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun τ s x =>
    c s + turn e (u s) (β τ (dot (x - c s) (x - c s))) (x - c s) with hG
  have hnorm : ∀ τ s x, dot (G τ s x - c s) (G τ s x - c s) = dot (x - c s) (x - c s) :=
    fun τ s x => by
      simp only [hG, add_sub_cancel_left]
      exact dot_turn he (hu1 s) (hne s) (hβ0 _ _).1 _ _
  have he0 : e ≠ 0 := fun h => by simp [h, dot] at he
  have hw : ∀ τ ρ s, β τ ρ • u s + e ≠ 0 := fun τ ρ s =>
    smul_add_ne_zero he (hu1 s) (hne s) (hβ0 _ _).1
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ × (ℝ × ℝ × ℝ) => G p.1 p.2.1 p.2.2 := by
    have hc' : ContDiff ℝ ∞ fun p : ℝ × ℝ × (ℝ × ℝ × ℝ) => c p.2.1 :=
      hc.comp (contDiff_fst.comp contDiff_snd)
    have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ × (ℝ × ℝ × ℝ) => p.2.2 - c p.2.1 :=
      (contDiff_snd.comp contDiff_snd).sub hc'
    have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ × (ℝ × ℝ × ℝ) =>
        β p.1 (dot (p.2.2 - c p.2.1) (p.2.2 - c p.2.1)) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_dot hz hz)).div_const _))
    exact hc'.add (contDiff_turn he0 (hu.comp (contDiff_fst.comp contDiff_snd)) hz hb
      fun p => hw _ _ _)
  refine ⟨G, ⟨hsm, fun τ hτ s x => ?_, fun τ s x y h => ?_, fun τ s x => ?_⟩, fun τ s x hx => ?_,
    fun τ s x hx => ?_⟩
  · simp [hG, hβ, Real.smoothTransition.zero_of_nonpos hτ, turn_zero he]
  · have e1 : dot (x - c s) (x - c s) = dot (y - c s) (y - c s) := by
      rw [← hnorm τ s x, h, hnorm]
    simp only [hG, e1, add_right_inj] at h
    have e2 : turn e (u s) (β τ (dot (y - c s) (y - c s))) ((x - c s) - (y - c s)) = 0 := by
      rw [turn_sub, h, sub_self]
    have e3 := dot_turn he (hu1 s) (hne s) (hβ0 τ (dot (y - c s) (y - c s))).1
      ((x - c s) - (y - c s)) ((x - c s) - (y - c s))
    rw [e2, sub_sub_sub_cancel_right] at e3
    by_contra hxy
    have hp := TangleB.Tube.dot_self_pos (sub_ne_zero.2 hxy)
    rw [← e3] at hp
    simp [dot] at hp
  · refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
    set z := x - c s with hz
    set b := β τ (dot z z) with hb
    -- the derivative of the square of the distance
    have hGd : Differentiable ℝ (G τ s) :=
      (hsm.comp ((contDiff_const (c := τ)).prodMk
        ((contDiff_const (c := s)).prodMk contDiff_id))).differentiable (by simp)
    have hρ : ∀ {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {f' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ}
        (_ : HasFDerivAt f f' x) (v : ℝ × ℝ × ℝ),
        fderiv ℝ (fun y => dot (f y) (f y)) x v = 2 * dot (f x) (f' v) := by
      intro f f' hf v
      have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp x hf
      have h23 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp x hf
      have h2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp x h23
      have h3 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp x h23
      have hsum := ((h1.mul h1).add (h2.mul h2)).add (h3.mul h3)
      rw [show (fun y => dot (f y) (f y)) = _ from rfl,
        show fderiv ℝ (fun y => dot (f y) (f y)) x = _ from hsum.fderiv]
      simp [dot]
      ring
    have hA : HasFDerivAt (fun y => G τ s y - c s) (fderiv ℝ (G τ s) x) x :=
      (hGd x).hasFDerivAt.sub_const _
    have hB : HasFDerivAt (fun y => y - c s) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) x :=
      (hasFDerivAt_id x).sub_const _
    have key := hρ hA h
    rw [funext (hnorm τ s), hρ hB h, hh] at key
    have hzh : dot z h = 0 := by simpa [dot, hz] using key
    -- in that direction the move is linear
    have hH : fderiv ℝ (G τ s) x h = turn e (u s) b h := by
      have hq : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) =>
          c s + turn e (u s) (β τ p.1) (p.2 - c s) :=
        contDiff_const.add (contDiff_turn he0 contDiff_const (contDiff_snd.sub contDiff_const)
          ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
            ((contDiff_const.sub contDiff_fst).div_const _)))) fun p => hw _ _ _)
      set Q := fun p : ℝ × (ℝ × ℝ × ℝ) => c s + turn e (u s) (β τ p.1) (p.2 - c s)
      have hcomp : G τ s = fun y => Q (dot (y - c s) (y - c s), y) := rfl
      have hd2 : DifferentiableAt ℝ (fun y => dot (y - c s) (y - c s)) x :=
        (contDiff_dot (contDiff_id.sub contDiff_const)
          (contDiff_id.sub contDiff_const)).differentiable (by simp) x
      have hin : DifferentiableAt ℝ (fun y => (dot (y - c s) (y - c s), y)) x :=
        hd2.prodMk differentiableAt_id
      have hh1 : fderiv ℝ (fun y => (dot (y - c s) (y - c s), y)) x h = (0, h) := by
        rw [DifferentiableAt.fderiv_prodMk hd2 differentiableAt_fun_id]
        simp only [ContinuousLinearMap.prod_apply, fderiv_fun_id, ContinuousLinearMap.id_apply]
        rw [hρ hB h]
        simp [← hz, hzh]
      rw [hcomp, fderiv_fun_comp x (hq.differentiable (by simp) _) hin,
        ContinuousLinearMap.comp_apply, hh1]
      have hline : HasDerivAt (fun t : ℝ => Q (dot z z, x + t • h)) (turn e (u s) b h) 0 := by
        have e' : (fun t : ℝ => Q (dot z z, x + t • h)) =
            fun t : ℝ => c s + turn e (u s) b z + t • turn e (u s) b h := funext fun t => by
          simp only [Q, ← hb]
          rw [show x + t • h - c s = z + t • h by simp [hz]; abel, turn_add, turn_smul, add_assoc]
        rw [e']
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (turn e (u s) b h)).const_add
          (c s + turn e (u s) b z)
      have hch : HasDerivAt (fun t : ℝ => (dot z z, x + t • h)) ((0 : ℝ), h) 0 := by
        refine (hasDerivAt_const (0 : ℝ) (dot z z)).prodMk ?_
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
      have := (hq.differentiable (by simp) (dot z z, x + (0 : ℝ) • h)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hch
      rw [zero_smul, add_zero] at this
      exact this.unique hline
    rw [hH] at hh
    by_contra hh0
    have hp := TangleB.Tube.dot_self_pos hh0
    rw [← dot_turn he (hu1 s) (hne s) (hβ0 τ (dot z z)).1, ← hb, hh] at hp
    simp [dot] at hp
  · have h0 : Real.smoothTransition ((R - dot (x - c s) (x - c s)) / (R - r)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith))
    simp [hG, hβ, h0, turn_zero he]
  · have h1 : Real.smoothTransition ((R - dot (x - c s) (x - c s)) / (R - r)) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
    simp [hG, hβ, h1]

end RibbonGraphB.Exists

end
