import Canon.HigherFusion.Ribbon.Proofs.EndsIdentity
import Canon.HigherFusion.Ribbon.Proofs.EndsTurn
import Canon.HigherFusion.Ribbon.Truncation

/-!
# A configuration turned once in the gap square

The full turn of the gap square, read in the coordinates of the boxes of tangles, carries moving
points and their framings to turned ones.  A family that turns a configuration once between its
faces has, for any straightening at both faces, the class of the twist of the straightened word:
the straightening retracts under the turn, which leaves a turned block of the middle line.

## Main definitions

* `HigherFusion.Ribbon.turnBox`, `HigherFusion.Ribbon.turnBoxFrame`: the turn of the square in
  those coordinates and its derivative.
* `HigherFusion.Ribbon.EndMoves.turn`, `HigherFusion.Ribbon.PointConfig.turned`: turned moving
  points.

## Main results

* `HigherFusion.Ribbon.IsEndsClass.eq_twist`: the class of a configuration turned once.
-/

open Set Filter Topology Function
open scoped ContDiff Real Matrix

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

/-! ### The turn in the coordinates of the boxes -/

/-- The point of space over a point of the box at a height, for the gap square `(-1, 1)²`. -/
def squareCoord (p : ℝ × ℝ) (h : ℝ) : Fin 3 → ℝ :=
  ![2 * p.1 - 1, p.2, h]

/-- The turn of the square by an angle, in the coordinates of the boxes. -/
def turnBox (α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((turnSquare (squareCoord p 0) α 0 + 1) / 2, turnSquare (squareCoord p 0) α 1)

/-- The derivative of the turn in these coordinates. -/
def turnBoxFrame (α : ℝ) (p w : ℝ × ℝ) : ℝ × ℝ :=
  ((turnMatrix (squareCoord p 0) α *ᵥ ![2 * w.1, w.2, 0]) 0 / 2,
    (turnMatrix (squareCoord p 0) α *ᵥ ![2 * w.1, w.2, 0]) 1)

/-- The points of the open box are those over the open square. -/
theorem squareCoord_mem {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1) (h : ℝ) :
    squareCoord p h 0 ∈ Ioo (-1 : ℝ) 1 ∧ squareCoord p h 1 ∈ Ioo (-1 : ℝ) 1 :=
  ⟨⟨by simp [squareCoord]; linarith [hp.1.1], by simp [squareCoord]; linarith [hp.1.2]⟩,
    by simpa [squareCoord] using hp.2⟩

/-- The turn in the boxes is the turn of the square. -/
theorem turnSquare_squareCoord (α : ℝ) (p : ℝ × ℝ) (h : ℝ) :
    turnSquare (squareCoord p h) α = squareCoord (turnBox α p) h := by
  ext i
  fin_cases i <;> simp [turnBox, turnSquare, turnedPlane, squareCoord]
  ring

/-- The derivative does not depend on the height. -/
theorem turnMatrix_squareCoord (α : ℝ) (p : ℝ × ℝ) (h : ℝ) :
    turnMatrix (squareCoord p h) α = turnMatrix (squareCoord p 0) α := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnMatrix, turnedPlane, squareCoord]

/-- Turned points are in the box. -/
theorem turnBox_mem (α : ℝ) (p : ℝ × ℝ) :
    (turnBox α p).1 ∈ Ioo (0 : ℝ) 1 ∧ (turnBox α p).2 ∈ Ioo (-1 : ℝ) 1 := by
  refine ⟨?_, planeToSquare_mem _⟩
  have h := planeToSquare_mem (turnedPlane (squareCoord p 0) α 0)
  simp only [turnBox, turnSquare, Matrix.cons_val_zero]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Turning twice is turning by the sum. -/
theorem turnBox_turnBox (α β : ℝ) (p : ℝ × ℝ) :
    turnBox β (turnBox α p) = turnBox (β + α) p := by
  have e := turnSquare_turnSquare (squareCoord p 0) α β
  rw [turnSquare_squareCoord] at e
  simp only [turnBox] at e ⊢
  rw [e]

/-- A whole number of turns changes nothing in the box. -/
theorem turnBox_eq_self {α : ℝ} {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1)
    (hc : Real.cos α = 1) (hs : Real.sin α = 0) : turnBox α p = p := by
  obtain ⟨h0, h1⟩ := squareCoord_mem hp 0
  simp only [squareCoord, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  simp [turnBox, turnSquare, turnedPlane, squareCoord, hc, hs, planeToSquare_squareToPlane, h0, h1]

/-- Turning back undoes the turn. -/
theorem turnBox_neg_turnBox {α : ℝ} {p : ℝ × ℝ}
    (hp : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1) : turnBox (-α) (turnBox α p) = p := by
  rw [turnBox_turnBox, neg_add_cancel, turnBox_eq_self hp Real.cos_zero Real.sin_zero]

/-- The derivative is injective on the box. -/
theorem turnBoxFrame_ne {α : ℝ} {p w : ℝ × ℝ}
    (hp : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1) (hw : w ≠ 0) : turnBoxFrame α p w ≠ 0 := by
  intro e
  obtain ⟨h0, h1⟩ := squareCoord_mem hp 0
  have e0 := congrArg Prod.fst e
  have e1 := congrArg Prod.snd e
  simp only [turnBoxFrame, Prod.fst_zero, Prod.snd_zero, div_eq_zero_iff,
    OfNat.ofNat_ne_zero, or_false] at e0 e1
  have hz : turnMatrix (squareCoord p 0) α *ᵥ ![2 * w.1, w.2, 0] = 0 := by
    refine funext fun i => ?_
    obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
    exacts [e0, e1, by simp [turnMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
  have h2 := Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (det_turnMatrix_pos h0 h1 α).ne'.isUnit)
    (hz.trans (Matrix.mulVec_zero _).symm)
  exact hw (Prod.ext (by simpa using congrFun h2 0) (by simpa using congrFun h2 1))

/-- A whole number of turns changes no framing. -/
theorem turnBoxFrame_eq_self {α : ℝ} {p : ℝ × ℝ}
    (hp : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1) (hc : Real.cos α = 1)
    (hs : Real.sin α = 0) (w : ℝ × ℝ) : turnBoxFrame α p w = w := by
  obtain ⟨h0, h1⟩ := squareCoord_mem hp 0
  simp only [squareCoord, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  simp [turnBoxFrame, turnMatrix, turnedPlane, squareCoord, hc, hs, planeToSquareDeriv_mul h0,
    planeToSquareDeriv_mul h1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The derivative at the turn back undoes the derivative. -/
theorem turnMatrix_neg_mulVec {α : ℝ} {p : ℝ × ℝ}
    (hp : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (-1 : ℝ) 1) (h : ℝ) (w : ℝ × ℝ) :
    turnMatrix (squareCoord (turnBox α p) h) (-α) *ᵥ
      ![2 * (turnBoxFrame α p w).1, (turnBoxFrame α p w).2, 0] = ![2 * w.1, w.2, 0] := by
  obtain ⟨h0, h1⟩ := squareCoord_mem hp 0
  simp only [squareCoord, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have k0 := planeToSquareDeriv_mul h0
  have k1 := planeToSquareDeriv_mul h1
  have hcs := Real.sin_sq_add_cos_sq α
  set a := squareToPlane (2 * p.1 - 1)
  set b := squareToPlane p.2
  set c₀ := Real.cos α * a - Real.sin α * b
  set c₁ := Real.sin α * a + Real.cos α * b
  have hd : ∀ v, squareToPlaneDeriv (planeToSquare v) * planeToSquareDeriv v = 1 := fun v => by
    have := planeToSquareDeriv_mul (planeToSquare_mem v)
    rwa [squareToPlane_planeToSquare, mul_comm] at this
  have ea : Real.cos α * c₀ + Real.sin α * c₁ = a := by
    simp only [c₀, c₁]; linear_combination a * hcs
  have eb : -(Real.sin α * c₀) + Real.cos α * c₁ = b := by
    simp only [c₀, c₁]; linear_combination b * hcs
  rw [turnMatrix_squareCoord]
  ext i
  fin_cases i <;>
    simp [turnBoxFrame, turnBox, turnSquare, turnMatrix, turnedPlane, squareCoord,
      squareToPlane_planeToSquare, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_div_cancel₀]
  all_goals simp only [c₀, c₁] at ea eb
  · rw [ea]
    linear_combination planeToSquareDeriv a * Real.cos α *
        (Real.cos α * squareToPlaneDeriv (2 * p.1 - 1) * (2 * w.1) -
          Real.sin α * squareToPlaneDeriv p.2 * w.2) * hd c₀ +
      planeToSquareDeriv a * Real.sin α *
        (Real.sin α * squareToPlaneDeriv (2 * p.1 - 1) * (2 * w.1) +
          Real.cos α * squareToPlaneDeriv p.2 * w.2) * hd c₁ +
      planeToSquareDeriv a * squareToPlaneDeriv (2 * p.1 - 1) * (2 * w.1) * hcs + 2 * w.1 * k0
  · rw [eb]
    linear_combination -(planeToSquareDeriv b * Real.sin α *
        (Real.cos α * squareToPlaneDeriv (2 * p.1 - 1) * (2 * w.1) -
          Real.sin α * squareToPlaneDeriv p.2 * w.2)) * hd c₀ +
      planeToSquareDeriv b * Real.cos α *
        (Real.sin α * squareToPlaneDeriv (2 * p.1 - 1) * (2 * w.1) +
          Real.cos α * squareToPlaneDeriv p.2 * w.2) * hd c₁ +
      planeToSquareDeriv b * squareToPlaneDeriv p.2 * w.2 * hcs + w.2 * k1

/-- The coordinate of the box of a coordinate of the plane, in the first direction. -/
def planeToBox (r : ℝ) : ℝ :=
  (planeToSquare r + 1) / 2

/-- A turned point of the middle line. -/
theorem turnBox_line (α x : ℝ) :
    turnBox α (x, 0) = (planeToBox (Real.cos α * squareToPlane (2 * x - 1)),
      planeToSquare (Real.sin α * squareToPlane (2 * x - 1))) := by
  simp [turnBox, turnSquare, turnedPlane, squareCoord, planeToBox, squareToPlane]

/-- The standard framing turns, stretched along the axes. -/
theorem turnBoxFrame_line (α x : ℝ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      turnBoxFrame α (x, 0) (0, -1) = (A * Real.sin α, -(B * Real.cos α)) := by
  refine ⟨planeToSquareDeriv (turnedPlane (squareCoord (x, 0) 0) α 0) * squareToPlaneDeriv 0 / 2,
    planeToSquareDeriv (turnedPlane (squareCoord (x, 0) 0) α 1) * squareToPlaneDeriv 0,
    div_pos (mul_pos (planeToSquareDeriv_pos _) (squareToPlaneDeriv_pos (by norm_num))) two_pos,
    mul_pos (planeToSquareDeriv_pos _) (squareToPlaneDeriv_pos (by norm_num)), ?_⟩
  simp [turnBoxFrame, turnMatrix, squareCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  constructor <;> ring

/-! ### Turned moving points -/

variable {m : ℕ}

/-- Moving points turned by an angle that depends on the height and the parameter. -/
def EndMoves.turn (Γ : EndMoves m) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) : EndMoves m where
  point i q := turnBox (φ q) (Γ.point i q)
  frame i q := turnBoxFrame (φ q) (Γ.point i q) (Γ.frame i q)
  speed := Γ.speed
  point_contDiff i := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    obtain ⟨h0, h1⟩ := squareCoord_mem (Γ.point_mem i q) 0
    simp only [squareCoord, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have ht : ∀ {u : ℝ × ℝ → ℝ}, ContDiffAt ℝ ∞ u q → u q ∈ Ioo (-1 : ℝ) 1 →
        ContDiffAt ℝ ∞ (fun z => squareToPlane (u z)) q := fun hu hq =>
      (Real.contDiffAt_tan.2 (cos_pos_of_mem_square hq).ne').comp q (contDiffAt_const.mul hu)
    have ha := ht ((contDiffAt_const.mul (Γ.point_contDiff i).fst.contDiffAt).sub
      contDiffAt_const) h0
    have hb := ht (Γ.point_contDiff i).snd.contDiffAt h1
    have hc := (Real.contDiff_cos.comp hφ).contDiffAt (x := q)
    have hs := (Real.contDiff_sin.comp hφ).contDiffAt (x := q)
    have hp : ∀ {u : ℝ × ℝ → ℝ}, ContDiffAt ℝ ∞ u q →
        ContDiffAt ℝ ∞ (fun z => planeToSquare (u z)) q := fun hu =>
      contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp q hu)
    simp only [turnBox, turnSquare, turnedPlane, squareCoord, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact (((hp ((hc.mul ha).sub (hs.mul hb))).add contDiffAt_const).div_const 2).prodMk
      (hp ((hs.mul ha).add (hc.mul hb)))
  frame_continuous i := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    obtain ⟨h0, h1⟩ := squareCoord_mem (Γ.point_mem i q) 0
    simp only [squareCoord, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hp := (Γ.point_contDiff i).continuous
    have hw := Γ.frame_continuous i
    have hc := hφ.continuous
    have hS : ∀ {u : ℝ × ℝ → ℝ}, Continuous u → u q ∈ Ioo (-1 : ℝ) 1 →
        ContinuousAt (fun z => squareToPlane (u z)) q ∧
          ContinuousAt (fun z => squareToPlaneDeriv (u z)) q := fun {u} hu hq => by
      have hl : ContinuousAt (fun z => π / 2 * u z) q := (continuous_const.mul hu).continuousAt
      exact ⟨(Real.continuousAt_tan.2 (cos_pos_of_mem_square hq).ne').comp_of_eq hl rfl,
        continuousAt_const.mul (continuousAt_const.div
          ((Real.continuous_cos.continuousAt.comp hl).pow 2)
          (pow_ne_zero 2 (cos_pos_of_mem_square hq).ne'))⟩
    obtain ⟨a0, b0⟩ := hS (u := fun z => 2 * (Γ.point i z).1 - 1) (by fun_prop) h0
    obtain ⟨a1, b1⟩ := hS (u := fun z => (Γ.point i z).2) (by fun_prop) h1
    have hD : Continuous planeToSquareDeriv :=
      continuous_const.mul (continuous_const.div (continuous_const.add (continuous_pow 2))
        fun v => by positivity)
    simp only [turnBoxFrame, turnMatrix, turnedPlane, squareCoord, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
    fun_prop
  speed_continuous := Γ.speed_continuous
  frame_ne i q := turnBoxFrame_ne (Γ.point_mem i q) (Γ.frame_ne i q)
  speed_ne := Γ.speed_ne
  point_injective q i j e := Γ.point_injective q <| by
    have := congrArg (turnBox (-φ q)) e
    rwa [turnBox_neg_turnBox (Γ.point_mem i q), turnBox_neg_turnBox (Γ.point_mem j q)] at this
  point_mem i q := turnBox_mem _ _

/-- Two graphs that agree near a height have there the same velocity. -/
theorem EndMoves.velocity_congr {Γ Γ' : EndMoves m} {i : Fin m} {h u u' : ℝ}
    (hp : ∀ᶠ t in 𝓝 h, Γ.point i (t, u) = Γ'.point i (t, u'))
    (hs : Γ.speed i u = Γ'.speed i u') : Γ.velocity i (h, u) = Γ'.velocity i (h, u') := by
  simp only [EndMoves.velocity, hs,
    ((Γ.hasDerivAt_point i h u).congr_of_eventuallyEq
      (hp.mono fun t e => e.symm)).unique (Γ'.hasDerivAt_point i h u')]

variable {P : PointConfig m}

/-- The graphs of a configuration turned by an angle that depends on the height. -/
def PointConfig.turned (P : PointConfig m) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) : EndMoves m :=
  EndMoves.turn
    { point := fun i _ => P.point i
      frame := fun i _ => P.frame i
      speed := fun i _ => P.speed i
      point_contDiff := fun _ => contDiff_const
      frame_continuous := fun _ => continuous_const
      speed_continuous := fun _ => continuous_const
      frame_ne := fun i _ => P.frame_ne i
      speed_ne := fun i _ => P.speed_ne i
      point_injective := fun _ => P.point_injective
      point_mem := fun i _ => P.point_mem i }
    (fun q => φ q.1) (hφ.comp contDiff_fst)

/-- The word of a straightening is that of its places on the line. -/
theorem Straightening.word_eq_lineWord (S : Straightening P) :
    S.word = lineWord S.base P.speed := by
  rw [lineWord, linePairs, List.map_map]
  rfl

/-- **One turn.**  A member that turns a configuration once between the collars, with the fields
of the turned graphs up to positive factors and tangents, has the class of the twist of the word
of the straightening at its faces. -/
theorem IsEndsClass.eq_twist {M : Set (EuclideanThree × ℝ)}
    {v ν : EuclideanThree × ℝ → EuclideanThree} {S : Straightening P} {u : ℝ}
    {f : FramedHom S.word S.word} (hf : IsEndsClass M v ν S S u f) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (h₀ : ∀ h < 1 / 4, φ h = 0) (h₁ : ∀ h, 3 / 4 < h → φ h = 2 * π)
    (hM : ∀ x, height x ∈ Ioo (1 / 9 : ℝ) (8 / 9) →
      ((x, u) ∈ M ↔ (x, 0) ∈ (P.turned φ hφ).graphSet (Ioo (-1) 2)))
    (hF : ∀ x, (x, u) ∈ M → height x ∈ Ioo (1 / 6 : ℝ) (5 / 6) →
      (∃ c : ℝ, 0 < c ∧
        (P.turned φ hφ).field (P.turned φ hφ).velocity (x, 0) = c • v (x, u)) ∧
      ∃ s : ℝ, (P.turned φ hφ).field (P.turned φ hφ).normalVector (x, 0) =
        ν (x, u) + s • v (x, u)) :
    f = FT.twist.hom.app (S.word : FT) := by
  set st := Real.smoothTransition
  have hst : ContDiff ℝ ∞ st := Real.smoothTransition.contDiff
  -- the two collars as one function of the height
  let τ : ℝ → ℝ := fun h =>
    (1 - st (3 * h - 1)) * (18 * h - 1) + st (3 * h - 1) * (18 * (1 - h) - 1)
  let θ : ℝ × ℝ → ℝ := fun q => (1 - st q.2) * τ q.1
  have hτ : ContDiff ℝ ∞ τ := by
    have hw := hst.comp ((contDiff_const.mul contDiff_id).sub contDiff_const :
      ContDiff ℝ ∞ fun h : ℝ => 3 * h - 1)
    exact ((contDiff_const.sub hw).mul ((contDiff_const.mul contDiff_id).sub contDiff_const)).add
      (hw.mul ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const))
  have hθ : ContDiff ℝ ∞ θ := (contDiff_const.sub (hst.comp contDiff_snd)).mul
    (hτ.comp contDiff_fst)
  have hτ₀ : ∀ h < 1 / 4, τ h = 18 * h - 1 := fun h hh => by
    simp [τ, st, Real.smoothTransition.zero_of_nonpos (show 3 * h - 1 ≤ 0 by linarith)]
  have hτ₁ : ∀ h, 3 / 4 < h → τ h = 18 * (1 - h) - 1 := fun h hh => by
    simp [τ, st, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * h - 1 by linarith)]
  have hτm : ∀ h ∈ Ioo (1 / 9 : ℝ) (8 / 9), 1 ≤ τ h := fun h hh => by
    have a := Real.smoothTransition.nonneg (3 * h - 1)
    have b := Real.smoothTransition.le_one (3 * h - 1)
    simp only [τ]
    nlinarith [hh.1, hh.2]
  have hθ0 : ∀ h, θ (h, 0) = τ h := fun h => by simp [θ, st]
  set T := P.turned φ hφ
  set Γ := (S.moves.comap θ hθ).turn (fun q => φ q.1) (hφ.comp contDiff_fst)
  -- where the turn stands still it changes nothing, and in the middle it is that of `P`
  have hlow : ∀ i, ∀ h < 1 / 4, Γ.point i (h, 0) = S.bottom.point i (h, u) ∧
      Γ.frame i (h, 0) = S.bottom.frame i (h, u) := fun i h hh => by
    have hm := (S.moves.comap θ hθ).point_mem i (h, 0)
    simp only [Γ, EndMoves.turn, h₀ h hh, turnBox_eq_self hm Real.cos_zero Real.sin_zero,
      turnBoxFrame_eq_self hm Real.cos_zero Real.sin_zero]
    simp only [EndMoves.comap, Straightening.bottom, hθ0, hτ₀ h hh]
    exact S.still i _ 0 u
  have hhigh : ∀ i h, 3 / 4 < h → Γ.point i (h, 0) = S.top.point i (h, u) ∧
      Γ.frame i (h, 0) = S.top.frame i (h, u) := fun i h hh => by
    have hm := (S.moves.comap θ hθ).point_mem i (h, 0)
    simp only [Γ, EndMoves.turn, h₁ h hh, turnBox_eq_self hm Real.cos_two_pi Real.sin_two_pi,
      turnBoxFrame_eq_self hm Real.cos_two_pi Real.sin_two_pi]
    simp only [EndMoves.comap, Straightening.top, hθ0, hτ₁ h hh]
    exact S.still i _ 0 u
  have hmid : ∀ i, ∀ h ∈ Ioo (1 / 9 : ℝ) (8 / 9), Γ.point i (h, 0) = T.point i (h, 0) ∧
      Γ.frame i (h, 0) = T.frame i (h, 0) := fun i h hh => by
    obtain ⟨e1, e2⟩ := S.comap_fixed hθ i (q := (h, 0)) (by rw [hθ0]; exact hτm h hh)
    simp only [Γ, T, PointConfig.turned, EndMoves.turn, e1, e2, and_self]
  have hspeed : ∀ i w, Γ.speed i w = P.speed i := fun i w => S.speed_eq i w
  have hΓ : Γ.IsStandard := fun i w => by
    have key : ∀ h, h = 0 ∨ h = 1 → (Γ.point i (h, w)).2 = 0 ∧ Γ.frame i (h, w) = (0, -1) := by
      intro h hh
      have hle : θ (h, w) ≤ 0 := by
        have := Real.smoothTransition.le_one w
        rcases hh with rfl | rfl <;> simp only [θ]
        · rw [hτ₀ 0 (by norm_num)]; nlinarith
        · rw [hτ₁ 1 (by norm_num)]; nlinarith
      obtain ⟨e1, e2⟩ := S.comap_standard hθ i (q := (h, w)) hle
      have hm := (S.moves.comap θ hθ).point_mem i (h, w)
      obtain ⟨hc, hs⟩ : Real.cos (φ h) = 1 ∧ Real.sin (φ h) = 0 := by
        rcases hh with rfl | rfl
        · simp [h₀ 0 (by norm_num)]
        · simp [h₁ 1 (by norm_num)]
      simp only [Γ, EndMoves.turn, turnBox_eq_self hm hc hs, turnBoxFrame_eq_self hm hc hs]
      exact ⟨by rw [e1], e2⟩
    exact ⟨key 0 (.inl rfl), key 1 (.inr rfl)⟩
  have hC : IsCollared M v ν S.bottom S.top :=
    hf.1.isCollared _ isBottomFn_standard _ isTopFn_standard S S
  -- the class is that of the turned straightening
  have key : ∀ x, height x ∈ Icc (0 : ℝ) 1 →
      ((x, u) ∈ collared M S.bottom S.top ↔ (x, 0) ∈ Γ.graphSet (Ioo (-1) 2)) ∧
      ((x, u) ∈ collared M S.bottom S.top →
        (∃ c : ℝ, 0 < c ∧ Γ.field Γ.velocity (x, 0) =
          c • collaredField S.bottom S.top v S.bottom.velocity S.top.velocity (x, u)) ∧
        ∃ s : ℝ, Γ.field Γ.normalVector (x, 0) =
          collaredField S.bottom S.top ν S.bottom.normalVector S.top.normalVector (x, u) +
            s • collaredField S.bottom S.top v S.bottom.velocity S.top.velocity (x, u)) := by
    intro x hx
    have hx' : height x ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hlift : ∀ {Δ : EndMoves m} {w : ℝ} i, Γ.point i (height x, 0) = Δ.point i (height x, w) →
        ((x, w) = Δ.lift i (height x, w) ↔ (x, (0 : ℝ)) = Γ.lift i (height x, 0)) :=
      fun i e => by simp [EndMoves.lift, e]
    have hmem : (x, (0 : ℝ)) ∈ Γ.graphSet (Ioo (-1) 2) ↔
        ∃ i, (x, (0 : ℝ)) = Γ.lift i (height x, 0) := and_iff_right hx'
    have hval : ∀ {Δ : EndMoves m} {w : ℝ} {i} {J : Set ℝ}, IsOpen J → height x ∈ J →
        (∀ t ∈ J, Γ.point i (t, 0) = Δ.point i (t, w) ∧ Γ.frame i (t, 0) = Δ.frame i (t, w)) →
        Γ.speed i 0 = Δ.speed i w → (x, (0 : ℝ)) = Γ.lift i (height x, 0) →
        Γ.field Γ.velocity (x, 0) = Δ.velocity i (height x, w) ∧
          Γ.field Γ.normalVector (x, 0) = Δ.normalVector i (height x, w) := by
      intro Δ w i J hJ hxJ he hs hi
      constructor <;> conv_lhs => rw [hi, EndMoves.field_lift]
      · exact EndMoves.velocity_congr
          (eventually_of_mem (hJ.mem_nhds hxJ) fun t ht => (he t ht).1) hs
      · simp only [EndMoves.normalVector, (he _ hxJ).2]
    rcases le_or_gt (height x) (1 / 6) with h | h
    · have hq : height x < 1 / 4 := by linarith
      refine ⟨(hC.mem_bottom ⟨hx.1, h⟩).trans
        ((exists_congr fun i => hlift i (hlow i _ hq).1).trans hmem.symm), fun hm => ?_⟩
      obtain ⟨i, hi⟩ := (hC.mem_bottom ⟨hx.1, h⟩).1 hm
      obtain ⟨e1, e2⟩ := hval isOpen_Iio hq (hlow i)
        ((hspeed i 0).trans (S.speed_eq i u).symm) ((hlift i (hlow i _ hq).1).1 hi)
      rw [collaredField_bottom _ _ _ _ _ h hi, collaredField_bottom _ _ _ _ _ h hi, e1, e2]
      exact ⟨⟨1, one_pos, (one_smul _ _).symm⟩, 0, by rw [zero_smul, add_zero]⟩
    rcases le_or_gt (5 / 6) (height x) with h' | h'
    · have hq : 3 / 4 < height x := by linarith
      refine ⟨(hC.mem_top ⟨h', hx.2⟩).trans
        ((exists_congr fun i => hlift i (hhigh i _ hq).1).trans hmem.symm), fun hm => ?_⟩
      obtain ⟨i, hi⟩ := (hC.mem_top ⟨h', hx.2⟩).1 hm
      obtain ⟨e1, e2⟩ := hval isOpen_Ioi hq (hhigh i)
        ((hspeed i 0).trans (S.speed_eq i u).symm) ((hlift i (hhigh i _ hq).1).1 hi)
      rw [collaredField_top _ _ _ _ _ h' hi, collaredField_top _ _ _ _ _ h' hi, e1, e2]
      exact ⟨⟨1, one_pos, (one_smul _ _).symm⟩, 0, by rw [zero_smul, add_zero]⟩
    · have hq : height x ∈ Ioo (1 / 9 : ℝ) (8 / 9) := ⟨by linarith, by linarith⟩
      have hT : (x, (0 : ℝ)) ∈ Γ.graphSet (Ioo (-1) 2) ↔ (x, (0 : ℝ)) ∈ T.graphSet (Ioo (-1) 2) :=
        and_congr_right fun _ => exists_congr fun i => (hlift i (hmid i _ hq).1).symm
      refine ⟨(hC.mem_middle ⟨h, h'⟩).trans ((hM x hq).trans hT.symm), fun hm => ?_⟩
      have hxM := (hC.mem_middle ⟨h, h'⟩).1 hm
      obtain ⟨-, i, hi⟩ := (hM x hq).1 hxM
      replace hi : (x, (0 : ℝ)) = T.lift i (height x, 0) := hi
      obtain ⟨e1, e2⟩ := hval (w := (0 : ℝ)) isOpen_Ioo hq (hmid i) (hspeed i 0)
        ((hlift i (hmid i _ hq).1).1 hi)
      have hF' := hF x hxM ⟨h, h'⟩
      rw [hi, EndMoves.field_lift, EndMoves.field_lift, ← e1, ← e2] at hF'
      rw [collaredField_middle _ _ _ _ _ ⟨h, h'⟩, collaredField_middle _ _ _ _ _ ⟨h, h'⟩]
      exact hF'
  have hg0 : Γ.HasClass 0 f :=
    hf.2.congr_mod (hC.isBoxFamily.toIsCurveFamily.isTangentField_slice hC.isFibreField u)
      (Set.ext fun x => and_congr_left fun hx => (key x hx).1)
      (fun x hx hh => ((key x hh).2 hx).1) fun x hx hh => ((key x hh).2 hx).2
  -- retracted, it is a turned block of the line
  have hg1 := hg0.of_family hΓ
  set s : Fin m → ℝ := fun i => squareToPlane (2 * S.base i - 1)
  have hsq : ∀ i, 2 * S.base i - 1 ∈ Ioo (-1 : ℝ) 1 := fun i => by
    have := S.base_injective.2 i
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hback : planeToBox ∘ s = S.base := funext fun i => by
    simp [s, planeToBox, planeToSquare_squareToPlane (hsq i)]
  have hmono : StrictMono planeToSquare := fun a b h =>
    mul_lt_mul_of_pos_left (Real.arctan_strictMono h) (by positivity)
  have hbox : StrictMono planeToBox := fun a b h => by
    simp only [planeToBox]; linarith [hmono h]
  have hsmooth : ContDiff ℝ ∞ planeToSquare := contDiff_const.mul Real.contDiff_arctan
  have ht : IsTurn planeToBox planeToSquare φ s :=
    { smooth₁ := (hsmooth.add contDiff_const).div_const 2
      smooth₂ := hsmooth
      mono₁ := hbox
      mono₂ := hmono
      centre₂ := by simp [planeToSquare]
      smooth := hφ
      phase₀ := h₀ 0 (by norm_num)
      phase₁ := h₁ 1 (by norm_num)
      injective := fun i j e => S.base_injective.1 <| by
        rw [← hback]; exact congrArg planeToBox e
      mem := fun i r _ => ⟨⟨by simp only [planeToBox]; linarith [(planeToSquare_mem r).1],
        by simp only [planeToBox]; linarith [(planeToSquare_mem r).2]⟩, planeToSquare_mem r⟩ }
  have hend : ∀ i h, (S.moves.comap θ hθ).point i (h, 1) = (S.base i, 0) ∧
      (S.moves.comap θ hθ).frame i (h, 1) = (0, -1) := fun i h =>
    S.comap_standard hθ i (by simp [θ, st])
  have h := ht.heq_twist hΓ (u := 1)
    (fun i h => by simp [Γ, EndMoves.turn, (hend i h).1, turnBox_line, turnPoint, s])
    (fun i h => by
      obtain ⟨A, B, hA, hB, e⟩ := turnBoxFrame_line (φ h) (S.base i)
      exact ⟨A, B, hA, hB, by simp [Γ, EndMoves.turn, (hend i h).1, (hend i h).2, e]⟩) hg1
  rw [show (fun i => Γ.speed i 1) = P.speed from funext fun i => hspeed i 1,
    ← lineWord_comp hbox, hback, ← S.word_eq_lineWord] at h
  exact eq_of_heq h

end HigherFusion.Ribbon
