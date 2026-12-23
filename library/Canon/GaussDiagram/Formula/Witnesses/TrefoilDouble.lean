/-
A singular long trefoil with two double points.
-/
import Canon.GaussDiagram.Formula.LongFiniteType
import Canon.GaussDiagram.Formula.LongVirtualKnot.Sanity
import Canon.GaussDiagram.Formula.LongGaussDiagram.Sanity
import Canon.GaussDiagram.Formula.Witnesses.TrefoilSwitch
import Canon.Lemmas.GaussDiagram.Formula.Restriction

/-!
# A trefoil with two double points

The heights of the long trefoil are changed so that the differences over its two crossings off
the axis are the two parameters.  At `0` this is a singular long knot with two double points,
whose four resolutions are the trefoil and three knots on which the count of crossed pairs of
arrows is zero.

## Main results

* `Knot.LongKnot.Trefoil.exists_resolution_two`: the resolution with its Gauss diagrams.
* `Knot.LongKnot.Trefoil.exists_isVassilievOfOrderLE_two`: an invariant of order exactly two.
-/

open scoped ContDiff

namespace Knot.LongKnot.Trefoil

/-- The sums of the parameters over the two crossings off the axis. -/
noncomputable def pairSum (j : Fin 2) : ℝ := if j = 0 then -√2 else √2

/-- The lift which changes only the height difference over one of these crossings. -/
noncomputable def bump (j : Fin 2) (t : ℝ) : ℝ := (t ^ 5 - 9 * t + pairSum j * t ^ 2) / 4

/-- The height of the member `u` of the family. -/
noncomputable def coordD (u : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  cutoff t * (t ^ 5 - 10 * t + ∑ j, (u j - 1) * bump j t)

/-- The member `u` of the family. -/
noncomputable def curveD (u : Fin 2 → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[coordX t, coordY t, coordD u t]

theorem pairSum_sq (j : Fin 2) : pairSum j ^ 2 = 2 := by
  fin_cases j <;> simp [pairSum]

theorem pairSum_rev (j : Fin 2) : pairSum j.rev = -pairSum j := by
  fin_cases j <;> simp [pairSum, Fin.rev]

theorem pairSum_injective : Function.Injective pairSum := by
  have h : (0 : ℝ) < √2 := by positivity
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pairSum] <;> linarith

/-- The height differences over the crossings. -/
theorem coordD_sub (u : Fin 2 → ℝ) {s t : ℝ} (hs : |s| < 5 / 2) (ht : |t| < 5 / 2) :
    (t = -s → s ^ 2 = 3 → coordD u s - coordD u t = -2 * s) ∧
      ∀ j, s * t = -1 → s + t = pairSum j → coordD u s - coordD u t = u j * (s - t) := by
  have q0 := pairSum_sq 0
  have hr : pairSum 1 = -pairSum 0 := by simp [pairSum]
  have key : coordD u s - coordD u t = (s ^ 5 - 10 * s - (t ^ 5 - 10 * t)) +
      (u 0 - 1) * (bump 0 s - bump 0 t) + (u 1 - 1) * (bump 1 s - bump 1 t) := by
    simp only [coordD, cutoff_eq_one hs.le, cutoff_eq_one ht.le, Fin.sum_univ_two]
    ring
  rw [key]
  constructor
  · rintro rfl h
    simp only [bump]
    linear_combination (2 * s * (s ^ 2 + 3) + (u 0 - 1 + (u 1 - 1)) / 2 * s * (s ^ 2 + 3)) * h
  · intro j h h'
    have hsum : (s + t) ^ 2 = 2 := by rw [h', pairSum_sq]
    have q : s ^ 4 + s ^ 3 * t + s ^ 2 * t ^ 2 + s * t ^ 3 + t ^ 4 = 11 := by
      have e : s ^ 2 + t ^ 2 = 4 := by linarith
      linear_combination (s ^ 2 + t ^ 2 + 4 - 1) * e + (-(s * t - 1) + (s ^ 2 + t ^ 2)) * h
    simp only [bump, hr]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · linear_combination ((s - t) * (1 + (u 0 - 1) / 4 + (u 1 - 1) / 4)) * q +
        ((u 0 - 1) * (s - t) * pairSum 0 / 4 - (u 1 - 1) * (s - t) * pairSum 0 / 4) * h' +
        ((u 0 - 1) * (s - t) / 4 - (u 1 - 1) * (s - t) / 4) * q0
    · rw [hr] at h'
      linear_combination ((s - t) * (1 + (u 0 - 1) / 4 + (u 1 - 1) / 4)) * q +
        ((u 0 - 1) * (s - t) * pairSum 0 / 4 - (u 1 - 1) * (s - t) * pairSum 0 / 4) * h' -
        ((u 0 - 1) * (s - t) / 4 - (u 1 - 1) * (s - t) / 4) * q0

/-- The family is smooth. -/
theorem contDiff_curveD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → Fin 2 → ℝ} {t : E → ℝ} (hu : ContDiff ℝ ∞ u) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun x => curveD (u x) (t x) := by
  refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
  fin_cases i
  · exact contDiff_coordX.comp ht
  · exact (contDiff_cutoff.comp ht).mul
      ((ht.pow 4).sub (contDiff_const.mul (ht.pow 2)))
  · exact (contDiff_cutoff.comp ht).mul (((ht.pow 5).sub (contDiff_const.mul ht)).add
      (ContDiff.sum fun j _ => ((contDiff_pi.1 hu j).sub contDiff_const).mul
        ((((ht.pow 5).sub (contDiff_const.mul ht)).add
          (contDiff_const.mul (ht.pow 2))).div_const 4)))

/-- The members all have the projection of the trefoil. -/
theorem vertProj_curveD (u : Fin 2 → ℝ) (t : ℝ) :
    Diagram.vertProj (curveD u t) = knot.proj t := by
  ext i
  fin_cases i <;> simp [proj_knot, curveD, Diagram.vertProj]

/-- The velocities project to those of the projection of the trefoil. -/
theorem vertProj_deriv_curveD (u : Fin 2 → ℝ) (t : ℝ) :
    Diagram.vertProj (deriv (curveD u) t) = deriv knot.proj t := by
  have h := ((contDiff_curveD (u := fun _ : ℝ => u) contDiff_const contDiff_id).differentiable
    (by simp) t).hasDerivAt
  have h2 : HasDerivAt (fun x => Diagram.vertProjL (curveD u x))
      (Diagram.vertProjL (deriv (curveD u) t)) t := Diagram.vertProjL.hasFDerivAt.comp_hasDerivAt t h
  rw [← funext (vertProj_curveD u)]
  exact h2.deriv.symm

/-- No member has a zero velocity. -/
theorem deriv_curveD_ne_zero (u : Fin 2 → ℝ) (t : ℝ) : deriv (curveD u) t ≠ 0 := fun e => by
  refine isRegular_knot.1 t ?_
  rw [← vertProj_deriv_curveD u t, e]
  exact Diagram.vertProjL.map_zero

/-- The branches over the crossings off the axis. -/
noncomputable def pairParam (j : Fin 2) (b : Bool) : ℝ :=
  (pairSum j + if b then -√6 else √6) / 2

theorem pairParam_spec (j : Fin 2) (b : Bool) :
    pairParam j b + pairParam j (!b) = pairSum j ∧ pairParam j b * pairParam j (!b) = -1 ∧
      |pairParam j b| < 5 / 2 := by
  have h6 := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have h2 := pairSum_sq j
  have h6' := Real.sqrt_nonneg (6 : ℝ)
  refine ⟨?_, ?_, ?_⟩
  · cases b <;> simp [pairParam] <;> ring
  · cases b <;> simp [pairParam] <;> linear_combination (1 / 4 : ℝ) * h2 - (1 / 4 : ℝ) * h6
  · have h6b : √6 < 49 / 20 := by nlinarith
    have hp : |pairSum j| < 3 / 2 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    rw [abs_lt] at hp ⊢
    cases b <;> simp [pairParam] <;> constructor <;> linarith [hp.1, hp.2]

/-- Two parameters with the sum and product of a crossing off the axis are its branches. -/
theorem exists_pairParam {j : Fin 2} {s t : ℝ} (hp : s * t = -1) (hs : s + t = pairSum j) :
    ∃ b, s = pairParam j b ∧ t = pairParam j !b := by
  obtain ⟨h1, h2, -⟩ := pairParam_spec j true
  simp only [Bool.not_true] at h1 h2
  rcases mul_eq_zero.1 (show (s - pairParam j true) * (s - pairParam j false) = 0 by
    linear_combination s * (hs - h1) - hp + h2) with h | h
  · exact ⟨true, by linarith, by simp only [Bool.not_true]; linarith⟩
  · exact ⟨false, by linarith, by simp only [Bool.not_false]; linarith⟩

/-- The crossings off the axis are told apart by the sums of their parameters. -/
theorem exists_pairSum {s t : ℝ} (h : (s + t) ^ 2 = 2) : ∃ j, s + t = pairSum j := by
  rcases mul_eq_zero.1 (show (s + t - pairSum 0) * (s + t + pairSum 0) = 0 by
    linear_combination h - pairSum_sq 0) with h' | h'
  · exact ⟨0, by linarith⟩
  · exact ⟨1, by rw [show pairSum 1 = -pairSum 0 from pairSum_rev 0]; linarith⟩

/-- A member meets itself exactly over the crossings whose parameter is zero. -/
theorem curveD_eq_iff (u : Fin 2 → ℝ) (s t : ℝ) :
    curveD u s = curveD u t ↔
      s = t ∨ ∃ j b, u j = 0 ∧ s = pairParam j b ∧ t = pairParam j !b := by
  constructor
  · intro e
    by_cases hst : s = t
    · exact Or.inl hst
    have hp : knot.proj s = knot.proj t := by
      rw [← vertProj_curveD u s, ← vertProj_curveD u t, e]
    have hz : coordD u s = coordD u t := by
      simpa [curveD] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    obtain ⟨hs, ht, ⟨hc, hc'⟩ | ⟨hc, hc'⟩⟩ := crossing_proj hst hp
    · exact absurd (by linarith [(coordD_sub u hs ht).1 hc hc']) hst
    · obtain ⟨j, hj⟩ := exists_pairSum hc'
      obtain ⟨b, hb⟩ := exists_pairParam hc hj
      refine Or.inr ⟨j, b, ?_, hb⟩
      have := (coordD_sub u hs ht).2 j hc hj
      exact (mul_eq_zero.1 (show u j * (s - t) = 0 by linarith)).resolve_right (sub_ne_zero.2 hst)
  · rintro (rfl | ⟨j, b, hj, rfl, rfl⟩)
    · rfl
    obtain ⟨h1, h2, hs⟩ := pairParam_spec j b
    have ht := (pairParam_spec j !b).2.2
    set s := pairParam j b
    set t := pairParam j !b
    have hsum : (s + t) ^ 2 = 2 := by rw [h1, pairSum_sq]
    have hz := (coordD_sub u hs ht).2 j h2 h1
    rw [hj, zero_mul] at hz
    ext i
    fin_cases i
    · simp [curveD, coordX, cutoff_eq_one hs.le, cutoff_eq_one ht.le]
      linear_combination (s - t) * hsum - (s - t) * h2
    · simp [curveD, coordY, cutoff_eq_one hs.le, cutoff_eq_one ht.le]
      linear_combination (s - t) * (s + t) * hsum - 2 * (s - t) * (s + t) * h2
    · simp [curveD]
      linarith

/-- Lifting the first branch over a crossing off the axis makes it positive. -/
theorem pair_tripleProduct_pos (u : Fin 2 → ℝ) (j : Fin 2) (b : Bool) :
    0 < tripleProduct (deriv (curveD u) (pairParam j b)) (deriv (curveD u) (pairParam j !b))
      (deriv (fun a => curveD (Function.update u j a) (pairParam j b)) 0 -
        deriv (fun a => curveD (Function.update u j a) (pairParam j !b)) 0) := by
  obtain ⟨h1, h2, hs⟩ := pairParam_spec j b
  have ht := (pairParam_spec j !b).2.2
  set s := pairParam j b with hsdef
  set t := pairParam j !b with htdef
  have hsum : (s + t) ^ 2 = 2 := by rw [h1, pairSum_sq]
  have hd : ∀ b, HasDerivAt
      (fun a => curveD (Function.update u j a) (pairParam j b))
      (deriv (fun a => curveD (Function.update u j a) (pairParam j b)) 0) 0 := fun b =>
    ((contDiff_curveD ((contDiff_update (k := ∞) u j)) contDiff_const).differentiable
      (by simp) 0).hasDerivAt
  have hcoord : ∀ i : Fin 3, (deriv (fun a => curveD (Function.update u j a) s) 0 -
      deriv (fun a => curveD (Function.update u j a) t) 0) i =
      deriv (fun a => curveD (Function.update u j a) s i -
        curveD (Function.update u j a) t i) 0 := fun i =>
    (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : _ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
      ((hd b).sub (hd !b)))).deriv.symm
  have e0 : (fun a => curveD (Function.update u j a) s 0 -
      curveD (Function.update u j a) t 0) = fun _ => coordX s - coordX t := by
    funext a; simp [curveD]
  have e1 : (fun a => curveD (Function.update u j a) s 1 -
      curveD (Function.update u j a) t 1) = fun _ => coordY s - coordY t := by
    funext a; simp [curveD]
  have e2 : (fun a => curveD (Function.update u j a) s 2 -
      curveD (Function.update u j a) t 2) = fun a => a * (s - t) := by
    funext a
    simpa [curveD] using (coordD_sub (Function.update u j a) hs ht).2 j h2 h1
  have w2 : (deriv (fun a => curveD (Function.update u j a) s) 0 -
      deriv (fun a => curveD (Function.update u j a) t) 0) 2 = s - t := by
    rw [hcoord, e2]
    simp
  have w0 := hcoord 0
  have w1 := hcoord 1
  rw [e0, deriv_const] at w0
  rw [e1, deriv_const] at w1
  have hdet := (planeDet_velocity hs ht).2 h2 hsum
  rw [← vertProj_deriv_curveD u s, ← vertProj_deriv_curveD u t] at hdet
  simp only [Diagram.planeDet, Diagram.vertProj] at hdet
  simp at hdet
  have hst : s ≠ t := fun e => by rw [e] at h2; nlinarith
  simp only [tripleProduct, Matrix.det_fin_three]
  simp [w0, w1, w2]
  have hsq : 0 < (s - t) * (s - t) := mul_self_pos.2 (sub_ne_zero.2 hst)
  nlinarith [congrArg (· * (s - t)) hdet]

/-- The trefoil with two double points. -/
noncomputable def doubleSingular : SingularLongKnot 2 where
  toFun := curveD 0
  branch := pairParam
  contDiff' := contDiff_curveD contDiff_const contDiff_id
  deriv_ne_zero' := deriv_curveD_ne_zero 0
  eq_iff' s t := (curveD_eq_iff 0 s t).trans (or_congr_right
    ⟨fun ⟨j, b, _, h⟩ => ⟨j, b, h⟩, fun ⟨j, b, h⟩ => ⟨j, b, rfl, h⟩⟩)
  branch_injective' j b j' b' h := by
    obtain ⟨a1, a2, -⟩ := pairParam_spec j b
    obtain ⟨c1, c2, -⟩ := pairParam_spec j' b'
    have hne : pairParam j b ≠ 0 := fun e => by rw [e, zero_mul] at a2; norm_num at a2
    have h' : pairParam j (!b) = pairParam j' (!b') := by
      refine mul_left_cancel₀ hne (a2.trans ?_)
      rw [h, c2]
    obtain rfl : j = j' := pairSum_injective (by rw [← a1, ← c1, h, h'])
    refine ⟨rfl, ?_⟩
    have h6 : (0 : ℝ) < √6 := by positivity
    cases b <;> cases b' <;> simp [pairParam] at h ⊢ <;> linarith
  branch_lt' j := by
    have h6 : (0 : ℝ) < √6 := by positivity
    simp [pairParam]; linarith
  branch_strictMono' i j hij := by
    have h2 : (0 : ℝ) < √2 := by positivity
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    simp [pairParam, pairSum]; linarith
  transversal' j := by
    have h := pair_tripleProduct_pos 0 j true
    simp only [Bool.not_true] at h
    exact Vassiliev.linearIndependent_pair_of_tripleProduct_ne_zero h.ne'
  eq_line' := ⟨7 / 2, fun t ht => by
    simp [curveD, line, coordX, coordY, coordD, cutoff_eq_zero ht]⟩

/-- The family unfolds the trefoil with two double points. -/
theorem isUnfolding_doubleSingular : doubleSingular.IsUnfolding curveD :=
  ⟨contDiff_curveD contDiff_fst contDiff_snd, fun _ => rfl, deriv_curveD_ne_zero,
    ⟨7 / 2, fun u t ht => by simp [curveD, line, coordX, coordY, coordD, cutoff_eq_zero ht]⟩,
    curveD_eq_iff, fun u j _ => pair_tripleProduct_pos u j true⟩

/-- A member with no zero parameter is a long knot. -/
noncomputable def memberD (ε : Fin 2 → Bool) : LongKnot where
  toFun := curveD fun j => if ε j then 1 else -1
  contDiff' := contDiff_curveD contDiff_const contDiff_id
  deriv_ne_zero' := deriv_curveD_ne_zero _
  injective' s t h := ((curveD_eq_iff _ s t).1 h).resolve_right fun ⟨j, _, hj, _⟩ => by
    cases h' : ε j <;> simp [h'] at hj
  eq_line' := ⟨7 / 2, fun t ht => by
    simp [curveD, line, coordX, coordY, coordD, cutoff_eq_zero ht]⟩

/-- Whether an end of the trefoil diagram is switched by the choice of signs. -/
def switchedEnd (ε : Fin 2 → Bool) : Fin 6 → Bool := ![!ε 0, false, !ε 1, !ε 0, false, !ε 1]

/-- The trefoil diagram with the arrows off the axis switched where the sign is negative. -/
def diagramD (ε : Fin 2 → Bool) : BasedGaussDiagram where
  arrows := 3
  partner := ![3, 4, 5, 0, 1, 2]
  isHead i := xor (diagram.isHead i) (switchedEnd ε i)
  sign i := if switchedEnd ε i then -1 else 1
  partner_partner := by decide
  isHead_partner := by revert ε; decide
  sign_partner := by revert ε; decide

/-- The values of the count on the four diagrams. -/
theorem crossedSum_diagramD :
    ∀ ε, (diagramD ε).crossedSum = if ε 0 && ε 1 then 1 else 0 := by decide

/-- The four members have the four diagrams. -/
theorem hasGaussDiagram_memberD (ε : Fin 2 → Bool) :
    (memberD ε).HasGaussDiagram (diagramD ε) := by
  obtain ⟨hreg, θ, hθ, hi, hsign, hall⟩ := hasGaussDiagram_knot
  have hp : (memberD ε).proj = knot.proj := funext fun t => vertProj_curveD _ t
  have hmono : ∀ {i i' : Fin 6}, i < i' → θ i < θ i' := fun h => hθ h
  have hpart : ∀ i : Fin 6, i ≠ diagram.partner i ∧ ((i : ℕ) < 3 → i < diagram.partner i) ∧
      (¬ (i : ℕ) < 3 → diagram.partner i < i) ∧
      ((i : ℕ) % 3 = 1 ↔ (diagram.isHead i = true ↔ ¬ (i : ℕ) < 3)) := fun i => by
    fin_cases i <;> simp [diagram]
  have hne : ∀ i : Fin 6, θ i ≠ θ (diagram.partner i) := fun i e =>
    (hpart i).1 (hθ.injective e)
  -- the crossing of each end
  have hkind : ∀ i : Fin 6, |θ i| < 5 / 2 ∧ |θ (diagram.partner i)| < 5 / 2 ∧
      (((i : ℕ) % 3 = 1 ∧ θ (diagram.partner i) = -θ i ∧ θ i ^ 2 = 3) ∨
        ((i : ℕ) % 3 ≠ 1 ∧ θ i * θ (diagram.partner i) = -1 ∧
          (θ i + θ (diagram.partner i)) ^ 2 = 2)) := by
    intro i
    obtain ⟨hs, ht, hc⟩ := crossing_proj (hne i) (hi i).1
    refine ⟨hs, ht, ?_⟩
    have hh := (hi i).2
    change (diagram.isHead i = true ↔
      coordZ (θ i) < coordZ (θ (diagram.partner i))) at hh
    have horder : ((i : ℕ) < 3 → θ i < θ (diagram.partner i)) ∧
        (¬ (i : ℕ) < 3 → θ (diagram.partner i) < θ i) :=
      ⟨fun h => hmono ((hpart i).2.1 h), fun h => hmono ((hpart i).2.2.1 h)⟩
    have hz : ((i : ℕ) % 3 = 1 ↔
        (coordZ (θ i) < coordZ (θ (diagram.partner i)) ↔ ¬ (i : ℕ) < 3)) := by
      rw [← hh]
      exact (hpart i).2.2.2
    rcases hc with ⟨hc, hc'⟩ | ⟨hc, hc'⟩
    · refine Or.inl ⟨hz.2 ?_, hc, hc'⟩
      have := (coordZ_sub hs ht).1 hc hc'
      constructor
      · intro hlt h3
        linarith [horder.1 h3]
      · intro h3
        linarith [horder.2 h3]
    · refine Or.inr ⟨fun h1 => ?_, hc, hc'⟩
      have := (coordZ_sub hs ht).2 hc hc'
      have h' := hz.1 h1
      by_cases h3 : (i : ℕ) < 3
      · exact absurd (h'.1 (by linarith [horder.1 h3])) (by simpa using h3)
      · linarith [h'.2 h3, horder.2 h3]
  obtain ⟨-, -, ⟨h, -⟩ | ⟨-, -, h0⟩⟩ := hkind 0
  · simp at h
  obtain ⟨-, -, ⟨h, -⟩ | ⟨-, -, h2⟩⟩ := hkind 2
  · simp at h
  have e03 : diagram.partner (0 : Fin 6) = (3 : Fin 6) := rfl
  have e25 : diagram.partner (2 : Fin 6) = (5 : Fin 6) := rfl
  rw [e03] at h0
  rw [e25] at h2
  obtain ⟨hs0, hs2⟩ : θ (0 : Fin 6) + θ (3 : Fin 6) = pairSum 0 ∧
      θ (2 : Fin 6) + θ (5 : Fin 6) = pairSum 1 := by
    have hlt : θ (0 : Fin 6) + θ (3 : Fin 6) < θ (2 : Fin 6) + θ (5 : Fin 6) :=
      add_lt_add (hmono (by decide)) (hmono (by decide))
    obtain ⟨a, ha⟩ := exists_pairSum h0
    obtain ⟨c, hc⟩ := exists_pairSum h2
    have hp2 : (0 : ℝ) < √2 := by positivity
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ c = 1 := by
      rw [ha, hc] at hlt
      fin_cases a <;> fin_cases c <;> simp [pairSum] at hlt ⊢
      linarith
    exact ⟨ha, hc⟩
  -- the height differences
  let x : Fin 2 → ℝ := fun j => if ε j then 1 else -1
  have hsw : ∀ i : Fin 6, coordD x (θ i) - coordD x (θ (diagram.partner i)) =
      (if switchedEnd ε i then -1 else 1) *
        (coordZ (θ i) - coordZ (θ (diagram.partner i))) := by
    intro i
    obtain ⟨hs, ht, ⟨hm, hc, hc'⟩ | ⟨hm, hc, hc'⟩⟩ := hkind i
    · rw [(coordD_sub x hs ht).1 hc hc', (coordZ_sub hs ht).1 hc hc',
        show switchedEnd ε i = false by fin_cases i <;> simp [switchedEnd] at hm ⊢]
      simp
    · obtain ⟨j, hj, hj'⟩ : ∃ j, θ i + θ (diagram.partner i) = pairSum j ∧
          switchedEnd ε i = !ε j := by
        fin_cases i <;> simp at hm
        · exact ⟨0, hs0, rfl⟩
        · exact ⟨1, hs2, rfl⟩
        · exact ⟨0, (add_comm _ _).trans hs0, rfl⟩
        · exact ⟨1, (add_comm _ _).trans hs2, rfl⟩
      rw [(coordD_sub x hs ht).2 j hc hj, (coordZ_sub hs ht).2 hc hc', hj']
      cases hε : ε j <;> simp [x, hε]
  refine ⟨?_, θ, hθ, fun i => ⟨?_, ?_⟩, fun i hhead => ?_, fun s t hst h => ?_⟩
  · simpa only [IsRegular, hp] using hreg
  · rw [hp]; exact (hi i).1
  · change xor (diagram.isHead i) (switchedEnd ε i) = true ↔
      coordD x (θ i) < coordD x (θ (diagram.partner i))
    have h := hsw i
    have hh : diagram.isHead i = true ↔ coordZ (θ i) < coordZ (θ (diagram.partner i)) :=
      (hi i).2
    have hz : coordZ (θ i) ≠ coordZ (θ (diagram.partner i)) := by
      obtain ⟨hs, ht, ⟨-, hc, hc'⟩ | ⟨-, hc, hc'⟩⟩ := hkind i
      · intro e
        exact hne i (by linarith [(coordZ_sub hs ht).1 hc hc'])
      · intro e
        exact hne i (by linarith [(coordZ_sub hs ht).2 hc hc'])
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · rw [hh.2 hlt]
      cases hb : switchedEnd ε i <;> simp [hb] at h ⊢ <;> linarith
    · rw [show diagram.isHead i = false from Bool.eq_false_iff.2 fun e => by linarith [hh.1 e]]
      cases hb : switchedEnd ε i <;> simp [hb] at h ⊢ <;> linarith
  · rw [hp]
    change (if switchedEnd ε i then -1 else 1 : ℤˣ) = 1 ↔
      0 < Diagram.planeDet (deriv knot.proj (θ (diagram.partner i))) (deriv knot.proj (θ i))
    change xor (diagram.isHead i) (switchedEnd ε i) = true at hhead
    cases hb : switchedEnd ε i
    · simpa [diagram] using hsign i (by simpa [hb] using hhead)
    · have hpp := diagram.partner_partner i
      have hH : diagram.isHead (diagram.partner i) = true := by
        have := diagram.isHead_partner i
        simp [hb] at hhead
        simp [this, hhead]
      have h := (hsign _ hH).1 rfl
      rw [hpp] at h
      refine iff_of_false (by decide) (not_lt.2 ?_)
      simp only [Diagram.planeDet] at h ⊢
      linarith
  · rw [hp] at h
    exact hall s t hst h

/-- A singular long knot with two double points and the Gauss diagrams of its resolutions. -/
theorem exists_resolution_two :
    ∃ (K : SingularLongKnot 2) (T : (Fin 2 → Bool) → LongKnot), K.IsResolution T ∧
      T (fun _ => true) = knot ∧ ∀ ε, (T ε).HasGaussDiagram (diagramD ε) :=
  ⟨doubleSingular, memberD, ⟨curveD, isUnfolding_doubleSingular, fun _ _ => rfl⟩,
    LongKnot.ext fun t => by
      ext i
      fin_cases i <;> simp [memberD, curveD, knot, curve, coordD, coordZ],
    hasGaussDiagram_memberD⟩

/-- An invariant of order exactly two: it is `1` on the trefoil and `0` on the straight line. -/
theorem exists_isVassilievOfOrderLE_two :
    ∃ v : LongKnot → ℤ, IsVassilievOfOrderLE 2 v ∧ ¬ IsVassilievOfOrderLE 1 v ∧
      v knot = 1 ∧ v Sanity.straight = 0 ∧
      ∀ K G, K.HasGaussDiagram G → v K = G.crossedSum := by
  obtain ⟨φ, -, hφ, hv⟩ := GaussDiagramFormula.exists_toVirtual
  have hval : ∀ K G, HasGaussDiagram K G →
      Virtual.VirtualLongKnot.crossedInvariant (φ K) = G.crossedSum := fun K G hG => by
    rw [hφ K K G (LongKnot.Isotopic.refl K) hG]
    rfl
  refine ⟨_, hv 2 _ Virtual.VirtualLongKnot.Sanity.isFiniteTypeLE_two_crossedInvariant, fun h => ?_,
    (hval _ _ hasGaussDiagram_knot).trans (by decide),
    (hval _ _ GaussSanity.hasGaussDiagram_straight).trans (by decide), hval⟩
  obtain ⟨K, T, hT, -, hG⟩ := exists_resolution_two
  have e := h.2 2 K T one_lt_two hT
  simp only [Function.comp_apply, hval _ _ (hG _), crossedSum_diagramD] at e
  revert e
  decide

end Knot.LongKnot.Trefoil
