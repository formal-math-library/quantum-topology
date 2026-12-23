import Canon.GaussDiagram.Formula.LongFiniteType
import Canon.GaussDiagram.Formula.Witnesses.Trefoil
import Canon.GaussDiagram.Formula.Witnesses.SecondOrder
import Canon.Lemmas.GaussDiagram.Long.Isotopy
import Canon.Lemmas.GaussDiagram.Formula.LongIsotopy

/-!
# A singular trefoil

Changing the crossing over the axis of symmetry of the long trefoil: a family of long curves with
one projection, in which the height difference over that crossing is proportional to the
parameter and the other two are constant.  Its member at `0` is a singular long knot whose
resolutions are the trefoil and a long knot that is not isotopic to it.

## Main results

* `Knot.LongKnot.Trefoil.exists_resolution`: the resolution and the two diagrams.
-/

open scoped ContDiff

namespace Knot.LongKnot.Trefoil

/-- The height of the member `u` of the family. -/
noncomputable def coordW (u t : ℝ) : ℝ :=
  cutoff t * (t ^ 5 - 10 * t + (u - 1) / 2 * (t ^ 5 - 11 * t))

/-- The member `u` of the family. -/
noncomputable def curveAt (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[coordX t, coordY t, coordW u t]

/-- The member `1` is the trefoil. -/
theorem curveAt_one (t : ℝ) : curveAt 1 t = curve t := by
  simp [curveAt, curve, coordW, coordZ]

/-- The height differences over the crossings. -/
theorem coordW_sub (u : ℝ) {s t : ℝ} (hs : |s| < 5 / 2) (ht : |t| < 5 / 2) :
    (t = -s → s ^ 2 = 3 → coordW u s - coordW u t = -2 * u * s) ∧
      (s * t = -1 → (s + t) ^ 2 = 2 → coordW u s - coordW u t = s - t) := by
  simp only [coordW, cutoff_eq_one hs.le, cutoff_eq_one ht.le]
  constructor
  · rintro rfl h
    linear_combination ((u + 1) * s * (s ^ 2 + 3)) * h
  · intro h h'
    have e : s ^ 2 + t ^ 2 = 4 := by linarith
    have key : s ^ 4 + s ^ 3 * t + s ^ 2 * t ^ 2 + s * t ^ 3 + t ^ 4 - 11 = 0 := by
      linear_combination (s ^ 2 + t ^ 2 + 4 - 1) * e + (-(s * t - 1) + (s ^ 2 + t ^ 2)) * h
    linear_combination (s - t) * ((u + 1) / 2) * key

/-- The family is smooth. -/
theorem contDiff_curveAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u t : E → ℝ}
    (hu : ContDiff ℝ ∞ u) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun x => curveAt (u x) (t x) := by
  refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
  fin_cases i
  · exact contDiff_coordX.comp ht
  · exact (contDiff_cutoff.comp ht).mul
      ((ht.pow 4).sub (contDiff_const.mul (ht.pow 2)))
  · exact (contDiff_cutoff.comp ht).mul (((ht.pow 5).sub (contDiff_const.mul ht)).add
      (((hu.sub contDiff_const).div_const 2).mul ((ht.pow 5).sub (contDiff_const.mul ht))))

/-- The first two coordinates of a velocity. -/
theorem deriv_curveAt_apply (u t : ℝ) :
    deriv (curveAt u) t 0 = deriv knot.proj t 0 ∧ deriv (curveAt u) t 1 = deriv knot.proj t 1 := by
  have h := (contDiff_curveAt (u := fun _ : ℝ => u) contDiff_const contDiff_id).differentiable
    (by simp) t
  have hp : knot.proj = fun x => Diagram.vertProj (curveAt u x) := by
    funext x
    ext i
    fin_cases i <;> simp [proj_knot, curveAt, Diagram.vertProj]
  obtain ⟨x', y', hx, hy, -, -⟩ := hasDerivAt_coord t
  have h0 : HasDerivAt (fun x => curveAt u x 0) (deriv (curveAt u) t 0) t :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : _ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt
  have h1 : HasDerivAt (fun x => curveAt u x 1) (deriv (curveAt u) t 1) t :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : _ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt
  rw [deriv_proj_knot hx hy]
  constructor
  · simpa using h0.unique (by simpa [curveAt] using hx)
  · simpa using h1.unique (by simpa [curveAt] using hy)

/-- No member has a zero velocity. -/
theorem deriv_curveAt_ne_zero (u t : ℝ) : deriv (curveAt u) t ≠ 0 := by
  intro e
  obtain ⟨h0, h1⟩ := deriv_curveAt_apply u t
  refine isRegular_knot.1 t ?_
  ext i
  fin_cases i
  · simpa [e] using h0.symm
  · simpa [e] using h1.symm

/-- The branches over the crossing on the axis. -/
noncomputable def axisParam (b : Bool) : ℝ := if b then -√3 else √3

/-- Members meet themselves only over the axis crossing and only at `0`. -/
theorem curveAt_eq_iff (u s t : ℝ) :
    curveAt u s = curveAt u t ↔
      s = t ∨ ∃ b, u = 0 ∧ s = axisParam b ∧ t = axisParam !b := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  constructor
  · intro e
    by_cases hst : s = t
    · exact Or.inl hst
    have hp : knot.proj s = knot.proj t := by
      rw [proj_knot, proj_knot]
      ext i
      fin_cases i
      · simpa [curveAt] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
      · simpa [curveAt] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
    have hz : coordW u s = coordW u t := by
      simpa [curveAt] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    obtain ⟨hs, ht, ⟨hc, hc'⟩ | ⟨hc, hc'⟩⟩ := crossing_proj hst hp
    · have h := (coordW_sub u hs ht).1 hc hc'
      have hu : u = 0 := by
        have hs0 : s ≠ 0 := fun h0 => by rw [h0] at hc'; norm_num at hc'
        exact (mul_eq_zero.1 (show u * s = 0 by linarith)).resolve_right hs0
      rcases mul_eq_zero.1 (show (s - √3) * (s + √3) = 0 by linear_combination hc' - h3) with
        h | h
      · exact Or.inr ⟨false, hu, by simp [axisParam]; linarith, by simp [axisParam]; linarith⟩
      · exact Or.inr ⟨true, hu, by simp [axisParam]; linarith, by simp [axisParam]; linarith⟩
    · exact absurd (by linarith [(coordW_sub u hs ht).2 hc hc']) hst
  · rintro (rfl | ⟨b, rfl, rfl, rfl⟩)
    · rfl
    · have hlt : √3 < 5 / 2 := by nlinarith [Real.sqrt_nonneg 3]
      have hs : |√3| < 5 / 2 := by rwa [abs_of_nonneg (Real.sqrt_nonneg 3)]
      have hs' : |(-√3)| < 5 / 2 := by rwa [abs_neg]
      have hz := (coordW_sub 0 hs hs').1 rfl h3
      have e : curveAt 0 √3 = curveAt 0 (-√3) := by
        ext i
        fin_cases i
        · simp [curveAt, coordX, cutoff_eq_one hs.le, cutoff_eq_one hs'.le]
          linear_combination (2 * √3) * h3
        · simp [curveAt, coordY, cutoff_eq_one hs.le, cutoff_eq_one hs'.le]
          ring
        · simp [curveAt]
          linarith
      cases b
      · simpa [axisParam] using e
      · simpa [axisParam] using e.symm

/-- The branch parameters are opposite and have square `3`. -/
theorem axisParam_spec (b : Bool) :
    axisParam (!b) = -axisParam b ∧ axisParam b ^ 2 = 3 ∧ |axisParam b| < 5 / 2 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h : √3 < 5 / 2 := by nlinarith [Real.sqrt_nonneg 3]
  cases b <;> simp [axisParam, h3, abs_of_nonneg (Real.sqrt_nonneg 3), h]

/-- Lifting one branch over the axis crossing makes it positive. -/
theorem axis_tripleProduct_pos : 0 < tripleProduct (deriv (curveAt 0) (axisParam true))
    (deriv (curveAt 0) (axisParam false))
    (deriv (fun a => curveAt a (axisParam true)) 0 -
      deriv (fun a => curveAt a (axisParam false)) 0) := by
  obtain ⟨hn, h3, hlt⟩ := axisParam_spec true
  obtain ⟨-, -, hlt'⟩ := axisParam_spec false
  have hd : ∀ t, deriv (fun a => curveAt a t) 0 =
      !₂[0, 0, cutoff t * ((t ^ 5 - 11 * t) / 2)] := fun t => by
    have hd : HasDerivAt (fun a : ℝ => ![coordX t, coordY t, coordW a t])
        ![0, 0, cutoff t * ((t ^ 5 - 11 * t) / 2)] 0 := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
      · exact ((((((hasDerivAt_id (0 : ℝ)).sub_const 1).div_const 2).mul_const
          (t ^ 5 - 11 * t)).const_add (t ^ 5 - 10 * t)).const_mul (cutoff t)).congr_deriv
            (by simp; ring_nf; tauto)
    exact ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt 0 hd).deriv
  have hdet := (planeDet_velocity hlt hlt').1 hn h3
  obtain ⟨a0, a1⟩ := deriv_curveAt_apply 0 (axisParam true)
  obtain ⟨b0, b1⟩ := deriv_curveAt_apply 0 (axisParam false)
  rw [show (axisParam false) = -axisParam true from hn] at hdet b0 b1 ⊢
  rw [hd, hd, cutoff_eq_one hlt.le, cutoff_eq_one (by rw [abs_neg]; exact hlt.le)]
  simp only [Diagram.planeDet] at hdet
  simp [tripleProduct, Matrix.det_fin_three]
  rw [a0, a1, b0, b1]
  have hw : (axisParam true ^ 5 - 11 * axisParam true) / 2 -
      ((-axisParam true) ^ 5 + 11 * axisParam true) / 2 = -2 * axisParam true := by
    linear_combination (axisParam true * (axisParam true ^ 2 + 3)) * h3
  have hm := congrArg (· * (-2 * axisParam true)) hdet
  rw [hw]
  nlinarith [h3, hm]

/-- The singular trefoil. -/
noncomputable def singular : SingularLongKnot 1 where
  toFun := curveAt 0
  branch _ := axisParam
  contDiff' := contDiff_curveAt contDiff_const contDiff_id
  deriv_ne_zero' := deriv_curveAt_ne_zero 0
  eq_iff' s t := (curveAt_eq_iff 0 s t).trans
    (or_congr_right ⟨fun ⟨b, _, h⟩ => ⟨0, b, h⟩, fun ⟨_, b, h⟩ => ⟨b, rfl, h⟩⟩)
  branch_injective' j b j' b' h := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    obtain ⟨hn, h3, -⟩ := axisParam_spec true
    cases b <;> cases b' <;> try rfl
    all_goals
      have := (axisParam_spec true).1
      rw [show (axisParam false) = -axisParam true from this] at h
      nlinarith
  branch_lt' _ := by
    have h : (0 : ℝ) < √3 := by positivity
    simp [axisParam]
  branch_strictMono' _ _ h := absurd h (by simp [Subsingleton.elim (α := Fin 1) _ 0])
  transversal' _ := by
    have h := axis_tripleProduct_pos
    rw [LinearIndependent.pair_iff]
    intro p q hpq
    by_contra hne
    have e : ∀ i, p * deriv (curveAt 0) (axisParam true) i +
        q * deriv (curveAt 0) (axisParam false) i = 0 := fun i => by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) hpq
    obtain ⟨a0, a1⟩ := deriv_curveAt_apply 0 (axisParam true)
    obtain ⟨b0, b1⟩ := deriv_curveAt_apply 0 (axisParam false)
    obtain ⟨hn, h3, hlt⟩ := axisParam_spec true
    have hdet := (planeDet_velocity hlt (axisParam_spec false).2.2).1 hn h3
    simp only [Diagram.planeDet] at hdet
    have e0 := e 0
    have e1 := e 1
    rw [a0, b0] at e0
    rw [a1, b1] at e1
    have hd0 : -(24 / 5 * axisParam true) ≠ 0 := by
      intro h0
      nlinarith
    refine hne ⟨?_, ?_⟩
    · refine (mul_eq_zero.1 (?_ : p * -(24 / 5 * axisParam true) = 0)).resolve_right hd0
      rw [← hdet]
      linear_combination (deriv knot.proj (axisParam false) 1) * e0 -
        (deriv knot.proj (axisParam false) 0) * e1
    · refine (mul_eq_zero.1 (?_ : q * -(24 / 5 * axisParam true) = 0)).resolve_right hd0
      rw [← hdet]
      linear_combination (deriv knot.proj (axisParam true) 0) * e1 -
        (deriv knot.proj (axisParam true) 1) * e0
  eq_line' := ⟨7 / 2, fun t ht => by
    simp [curveAt, line, coordX, coordY, coordW, cutoff_eq_zero ht]⟩

/-- The family unfolds the singular trefoil. -/
theorem isUnfolding_singular : singular.IsUnfolding fun u => curveAt (u 0) := by
  refine ⟨contDiff_curveAt ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst) contDiff_snd,
    fun t => rfl, fun u => deriv_curveAt_ne_zero (u 0),
    ⟨7 / 2, fun u t ht => by
      simp [curveAt, line, coordX, coordY, coordW, cutoff_eq_zero ht]⟩,
    fun u s t => (curveAt_eq_iff (u 0) s t).trans (or_congr_right
      ⟨fun ⟨b, h⟩ => ⟨0, b, h⟩, fun ⟨j, b, hj, h⟩ => ⟨b, Subsingleton.elim j 0 ▸ hj, h⟩⟩),
    fun u j hj => ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp only [Function.update_self, hj]
  exact axis_tripleProduct_pos

/-- A member other than the one at `0` is a long knot. -/
noncomputable def member (u : ℝ) (hu : u ≠ 0) : LongKnot where
  toFun := curveAt u
  contDiff' := contDiff_curveAt contDiff_const contDiff_id
  deriv_ne_zero' := deriv_curveAt_ne_zero u
  injective' s t h := ((curveAt_eq_iff u s t).1 h).resolve_right fun ⟨_, h0, _⟩ => hu h0
  eq_line' := ⟨7 / 2, fun t ht => by
    simp [curveAt, line, coordX, coordY, coordW, cutoff_eq_zero ht]⟩

/-- The diagram of the trefoil with the arrow on the axis switched. -/
def switchedDiagram : BasedGaussDiagram where
  arrows := 3
  partner := ![3, 4, 5, 0, 1, 2]
  isHead := ![true, true, true, false, false, false]
  sign := ![1, -1, 1, 1, -1, 1]
  partner_partner := by decide
  isHead_partner := by decide
  sign_partner := by decide

/-- With the crossing on the axis changed the diagram is the switched one. -/
theorem hasGaussDiagram_switched :
    (member (-1) (by norm_num)).HasGaussDiagram switchedDiagram := by
  have hp : (member (-1) (by norm_num)).proj = knot.proj := by
    funext x
    ext i
    fin_cases i <;> simp [proj, member, curveAt, knot, curve, Diagram.vertProj]
  obtain ⟨hreg, θ, hθ, hi, hsign, hall⟩ := hasGaussDiagram_knot
  have key : ∀ i : Fin 6, (i : ℕ) < 3 →
      ∃ s t, s = θ i ∧ t = θ (diagram.partner i) ∧ |s| < 5 / 2 ∧ |t| < 5 / 2 ∧ s < t ∧
        ((diagram.isHead i = false ∧ t = -s ∧ s ^ 2 = 3) ∨
          (diagram.isHead i = true ∧ s * t = -1 ∧ (s + t) ^ 2 = 2)) := by
    intro i hi3
    have hlt : θ i < θ (diagram.partner i) := by
      refine hθ ?_
      revert hi3
      revert i
      decide
    refine ⟨_, _, rfl, rfl, ?_⟩
    obtain ⟨hs, ht, hc⟩ := crossing_proj hlt.ne (hi i).1
    refine ⟨hs, ht, hlt, ?_⟩
    have hh := (hi i).2
    change (diagram.isHead i = true ↔ coordZ (θ i) < coordZ (θ (diagram.partner i))) at hh
    rcases hc with ⟨hc, hc'⟩ | ⟨hc, hc'⟩
    · refine Or.inl ⟨?_, hc, hc'⟩
      rw [← Bool.not_eq_true, hh, not_lt]
      linarith [(coordZ_sub hs ht).1 hc hc']
    · refine Or.inr ⟨?_, hc, hc'⟩
      rw [hh]
      linarith [(coordZ_sub hs ht).2 hc hc']
  have hw : ∀ i : Fin 6, (switchedDiagram.isHead i = true ↔
      coordW (-1) (θ i) < coordW (-1) (θ (diagram.partner i))) := by
    have low : ∀ i : Fin 6, (i : ℕ) < 3 →
        coordW (-1) (θ i) < coordW (-1) (θ (diagram.partner i)) := by
      intro i hi3
      obtain ⟨s, t, rfl, rfl, hs, ht, hlt, ⟨-, hc, hc'⟩ | ⟨-, hc, hc'⟩⟩ := key i hi3
      · linarith [(coordW_sub (-1) hs ht).1 hc hc']
      · linarith [(coordW_sub (-1) hs ht).2 hc hc']
    intro i
    by_cases hi3 : (i : ℕ) < 3
    · refine iff_of_true ?_ (low i hi3)
      fin_cases i <;> simp_all [switchedDiagram]
    · have h' : ((diagram.partner i : Fin 6) : ℕ) < 3 ∧ switchedDiagram.isHead i = false := by
        fin_cases i <;> simp_all [switchedDiagram, diagram]
      have hl := low _ h'.1
      rw [show diagram.partner (diagram.partner i) = i from diagram.partner_partner i] at hl
      exact iff_of_false (by simp [h'.2]) (not_lt.2 hl.le)
  refine ⟨?_, θ, hθ, fun i => ⟨?_, hw i⟩, fun i hhead => ?_, fun s t hst h => ?_⟩
  · simpa only [IsRegular, hp] using hreg
  · rw [hp]
    exact (hi i).1
  · rw [hp]
    have hi3 : (i : ℕ) < 3 := by
      revert hhead
      change Fin 6 at i
      fin_cases i <;> simp [switchedDiagram]
    obtain ⟨s, t, hs', ht', hs, ht, hlt, ⟨hH, hc, hc'⟩ | ⟨hH, hc, hc'⟩⟩ := key i hi3
    · have hneg : switchedDiagram.sign i = -1 := by
        revert hH hi3
        clear hs' ht' hhead
        change Fin 6 at i
        fin_cases i <;> simp [switchedDiagram, diagram]
      refine iff_of_false (by rw [hneg]; decide) ?_
      change ¬ 0 < Diagram.planeDet (deriv knot.proj (θ (diagram.partner i)))
        (deriv knot.proj (θ i))
      rw [← hs', ← ht', (planeDet_velocity ht hs).1 (by linarith) (by rw [hc]; linarith)]
      linarith
    · have hpos : switchedDiagram.sign i = 1 := by
        revert hH hi3
        clear hs' ht' hhead
        change Fin 6 at i
        fin_cases i <;> simp [switchedDiagram, diagram]
      refine iff_of_true hpos ?_
      change 0 < Diagram.planeDet (deriv knot.proj (θ (diagram.partner i)))
        (deriv knot.proj (θ i))
      rw [← hs', ← ht', (planeDet_velocity ht hs).2 (by linarith) (by rw [add_comm]; exact hc')]
      linarith
  · rw [hp] at h
    exact hall s t hst h

/-- A singular long knot whose two resolutions are not isotopic. -/
theorem exists_resolution :
    ∃ (K : SingularLongKnot 1) (T : (Fin 1 → Bool) → LongKnot), K.IsResolution T ∧
      T (fun _ => true) = knot ∧ ¬ knot.Isotopic (T fun _ => false) := by
  have hne : ∀ b : Bool, (if b then (1 : ℝ) else -1) ≠ 0 := fun b => by cases b <;> norm_num
  refine ⟨singular, fun ε => member _ (hne (ε 0)), ⟨_, isUnfolding_singular, fun ε t => rfl⟩,
    LongKnot.ext fun t => curveAt_one t, fun h => ?_⟩
  have h1 := congrArg Virtual.VirtualLongKnot.crossedInvariant
    (ofDiagram_eq_of_isotopic h hasGaussDiagram_knot hasGaussDiagram_switched)
  rw [Virtual.VirtualLongKnot.crossedInvariant_ofDiagram,
    Virtual.VirtualLongKnot.crossedInvariant_ofDiagram] at h1
  have h2 : diagram.crossedSum = 1 ∧ switchedDiagram.crossedSum ≠ 1 := by decide
  exact h2.2 (h1.symm.trans h2.1)

open Classical in
/-- Some invariant of long knots is not of order at most `0`: being isotopic to the trefoil. -/
theorem exists_invariant_not_isVassilievOfOrderLE_zero :
    ∃ v : LongKnot → ℤ, (∀ K K' : LongKnot, K.Isotopic K' → v K = v K') ∧
      ¬ IsVassilievOfOrderLE 0 v := by
  refine ⟨fun K => if knot.Isotopic K then 1 else 0, fun K K' h => ?_, fun hv => ?_⟩
  · refine if_congr ⟨fun h' => ?_, fun h' => ?_⟩ rfl rfl
    · exact LongKnot.Isotopic.trans h' h
    · exact LongKnot.Isotopic.trans h' (LongKnot.Isotopic.symm h)
  · obtain ⟨K, T, hT, htrue, hfalse⟩ := exists_resolution
    have h := hv.2 1 K T Nat.one_pos hT
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm, Fintype.sum_bool] at h
    have hrefl : knot.Isotopic knot := LongKnot.Isotopic.refl knot
    have e : ∀ b, (Equiv.funUnique (Fin 1) Bool).symm b = fun _ => b := fun _ => rfl
    simp [e, htrue, hfalse, hrefl] at h

end Knot.LongKnot.Trefoil
