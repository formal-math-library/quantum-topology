/-
The Gauss diagrams of the mirror images and of the reverse of a long knot.
-/
import Canon.Lemmas.Diagram.PlaneDet
import Canon.Lemmas.GaussDiagram.Formula.DiagramCode

/-!
# Mirror images and the reverse of a long knot

A symmetry `(x, y, z) ↦ (a x, b y, c z)` of space, with `a`, `b`, `c` signs, carries a long knot to
a long knot, which is traversed backwards for `a = -1`.  The Gauss diagram is read backwards for
`a = -1`, its arrows are reversed for `c = -1`, and their signs change when the symmetry reverses
the orientation of space.

## Main results

* `Checks.LongSymmetry.hasGaussDiagram_moved`: the Gauss diagram of the moved long knot.
* `Checks.LongSymmetry.hasGaussDiagram_mirror`: in the mirror image in the plane of the diagram all
  arrows and all signs are reversed.
* `Checks.LongSymmetry.hasGaussDiagram_verticalMirror`: in the mirror image in a vertical plane only
  the signs are.
* `Checks.LongSymmetry.hasGaussDiagram_reverse`: the reversed long knot has the same arrows with the
  same signs, met in the opposite order.
-/

open Knot Diagram
open scoped ContDiff

noncomputable section

namespace Checks.LongSymmetry

/-- The symmetry `(x, y, z) ↦ (a x, b y, c z)` of space. -/
def symmetry (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[a * p 0, b * p 1, c * p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r p => by ext i; fin_cases i <;> simp [mul_left_comm] }

/-- The symmetry in coordinates. -/
theorem symmetry_apply (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    symmetry a b c p = !₂[a * p 0, b * p 1, c * p 2] := rfl

variable (a b c : ℤˣ)

/-- A sign is its own inverse. -/
theorem coe_mul_coe (a : ℤˣ) : (a : ℝ) * a = 1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> simp

/-- The symmetry is its own inverse. -/
theorem symmetry_symmetry (p : EuclideanSpace ℝ (Fin 3)) :
    symmetry a b c (symmetry a b c p) = p := by
  ext i
  fin_cases i <;> simp [symmetry_apply, ← mul_assoc, coe_mul_coe]

/-- The velocity of the moved curve. -/
theorem hasDerivAt_symmetry (K : LongKnot) (t : ℝ) :
    HasDerivAt (fun t => symmetry a b c (K (a * t)))
      ((a : ℝ) • symmetry a b c (deriv K.toFun (a * t))) t := by
  rw [← map_smul]
  have h : HasDerivAt (fun t => (a : ℝ) * t) (a * 1) t := (hasDerivAt_id t).const_mul _
  rw [mul_one] at h
  exact (symmetry a b c).hasFDerivAt.comp_hasDerivAt t
    (((K.contDiff'.differentiable (by simp) (a * t)).hasDerivAt).scomp t h)

/-- The long knot moved by the symmetry, run from left to right. -/
def moved (K : LongKnot) : LongKnot where
  toFun t := symmetry a b c (K (a * t))
  contDiff' := (symmetry a b c).contDiff.comp (K.contDiff'.comp (contDiff_const.mul contDiff_id))
  deriv_ne_zero' t := by
    rw [(hasDerivAt_symmetry a b c K t).deriv, smul_ne_zero_iff]
    refine ⟨by simp, fun h => K.deriv_ne_zero' (a * t) ?_⟩
    rw [← symmetry_symmetry a b c (deriv K.toFun (a * t)), h, map_zero]
  injective' s t h := by
    have h1 := congrArg (symmetry a b c) h
    simp only [symmetry_symmetry] at h1
    simpa using K.injective' h1
  eq_line' := by
    obtain ⟨R, hR⟩ := K.eq_line'
    refine ⟨R, fun t ht => ?_⟩
    rw [hR _ (by rcases Int.units_eq_one_or a with rfl | rfl <;> simpa)]
    ext i
    fin_cases i <;> simp [symmetry_apply, LongKnot.line, ← mul_assoc, coe_mul_coe]

/-- The order of the points along the line: reversed for `a = -1`. -/
def order {m : ℕ} (i : Fin m) : Fin m :=
  if a = 1 then i else i.rev

/-- Reversing the order twice changes nothing. -/
@[simp] theorem order_order {m : ℕ} (i : Fin m) : order a (order a i) = i := by
  unfold order
  split_ifs <;> simp

/-- The Gauss diagram read backwards for `a = -1`, the arrows reversed for `c = -1`, the signs
multiplied by `ε`. -/
abbrev turned (ε : ℤˣ) (G : BasedGaussDiagram) : BasedGaussDiagram where
  arrows := G.arrows
  partner i := order a (G.partner (order a i))
  isHead i := xor (decide (c = -1)) (G.isHead (order a i))
  sign i := ε * G.sign (order a i)
  partner_partner i := by simp [G.partner_partner]
  isHead_partner i := by simp [G.isHead_partner]
  sign_partner i := by simp [G.sign_partner]

variable {K : LongKnot} {G : BasedGaussDiagram}

/-- The projection of the moved long knot. -/
theorem proj_moved (t : ℝ) :
    (moved a b c K).proj t = !₂[a * K.proj (a * t) 0, b * K.proj (a * t) 1] := rfl

/-- The moved long knot has the same double points. -/
theorem proj_moved_eq_iff {s t : ℝ} :
    (moved a b c K).proj s = (moved a b c K).proj t ↔ K.proj (a * s) = K.proj (a * t) := by
  refine ⟨fun h => ?_, fun h => by rw [proj_moved, proj_moved, h]⟩
  rw [proj_moved, proj_moved] at h
  have h0 := congrArg (fun v => (a : ℝ) * v 0) h
  have h1 := congrArg (fun v => (b : ℝ) * v 1) h
  ext i
  fin_cases i
  · simpa [← mul_assoc, coe_mul_coe] using h0
  · simpa [← mul_assoc, coe_mul_coe] using h1

/-- The velocity of the projection of the moved long knot. -/
theorem deriv_proj_moved (t : ℝ) : deriv (moved a b c K).proj t =
    (a : ℝ) • !₂[a * deriv K.proj (a * t) 0, b * deriv K.proj (a * t) 1] := by
  rw [LongKnot.deriv_proj_eq, LongKnot.deriv_proj_eq, moved, (hasDerivAt_symmetry a b c K t).deriv]
  ext i
  fin_cases i <;> simp [vertProj, symmetry_apply]

/-- The determinant of two velocities changes with the orientation of the plane. -/
theorem planeDet_moved (s t : ℝ) :
    planeDet (deriv (moved a b c K).proj s) (deriv (moved a b c K).proj t) =
      a * b * planeDet (deriv K.proj (a * s)) (deriv K.proj (a * t)) := by
  rw [deriv_proj_moved, deriv_proj_moved, planeDet, planeDet]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (a * b * (deriv K.proj (a * s) 0 * deriv K.proj (a * t) 1 -
    deriv K.proj (a * s) 1 * deriv K.proj (a * t) 0) : ℝ) * coe_mul_coe a

/-- The moved long knot has a regular projection. -/
theorem isRegular_moved (h : K.IsRegular) : (moved a b c K).IsRegular := by
  refine ⟨fun t h0 => h.1 (a * t) ?_, fun s t hst he => ?_, fun s t u h1 h2 => ?_⟩
  · rw [deriv_proj_moved, smul_eq_zero_iff_right (by simp)] at h0
    ext i
    have := congrArg (fun v => v i) h0
    fin_cases i <;> simpa using this
  · refine linearIndependent_of_planeDet_ne_zero ?_
    rw [planeDet_moved]
    refine mul_ne_zero (by simp) (planeDet_ne_zero_of_linearIndependent (h.2.1 _ _ ?_
      ((proj_moved_eq_iff a b c).1 he)))
    simpa using hst
  · simpa using h.2.2 _ _ _ ((proj_moved_eq_iff a b c).1 h1) ((proj_moved_eq_iff a b c).1 h2)

/-- A sign that is `1` exactly for a positive number changes with it. -/
theorem mul_eq_one_iff_pos {ε x : ℤˣ} {d : ℝ} (hd : d ≠ 0) (h : x = 1 ↔ 0 < d) :
    ε * x = 1 ↔ 0 < (ε : ℝ) * d := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using h
  · have h1 : -1 * x = 1 ↔ ¬ x = 1 := by
      rcases Int.units_eq_one_or x with rfl | rfl <;> decide
    rw [h1, h, not_lt]
    simpa using hd.le_iff_lt

/-- **The Gauss diagram of a moved long knot.** -/
theorem hasGaussDiagram_moved (h : K.HasGaussDiagram G) :
    (moved a b c K).HasGaussDiagram (turned a c (a * b * c) G) := by
  obtain ⟨hK, θ, hθ, hp, hs, hall⟩ := h
  have ha : ∀ x : ℝ, (a : ℝ) * (a * x) = x := fun x => by rw [← mul_assoc, coe_mul_coe, one_mul]
  refine ⟨isRegular_moved a b c hK, fun i => a * θ (order a i), fun i j hij => ?_, fun i => ?_,
    fun i hi => ?_, fun s t hst he => ?_⟩
  · rcases Int.units_eq_one_or a with rfl | rfl
    · simpa [order] using hθ hij
    · simpa [order] using hθ (Fin.rev_lt_rev.2 hij)
  · have hp' := hp (G.partner (order a i))
    rw [G.partner_partner, G.isHead_partner] at hp'
    refine ⟨(proj_moved_eq_iff a b c).2 (by simpa [ha] using (hp (order a i)).1), ?_⟩
    have h2 : ∀ t, moved a b c K t 2 = c * K (a * t) 2 := fun t => rfl
    rw [h2, h2, ha, ha, order_order]
    rcases Int.units_eq_one_or c with rfl | rfl
    · simpa using (hp (order a i)).2
    · simpa using hp'.2
  · set j := order a i
    have hd : planeDet (deriv K.proj (θ (G.partner j))) (deriv K.proj (θ j)) ≠ 0 := by
      refine planeDet_ne_zero_of_linearIndependent (hK.2.1 _ _ (fun h => ?_) (hp _).1.symm)
      have := G.isHead_partner j
      rw [hθ.injective h] at this
      simp at this
    have hc : c * G.sign j = 1 ↔
        0 < planeDet (deriv K.proj (θ (G.partner j))) (deriv K.proj (θ j)) := by
      rcases Int.units_eq_one_or c with rfl | rfl
      · simpa using hs j (by simpa using hi)
      · have h := hs (G.partner j) (by simpa [G.isHead_partner] using hi)
        rw [G.partner_partner, G.sign_partner, planeDet_swap] at h
        simpa using mul_eq_one_iff_pos (ε := -1) (neg_ne_zero.2 hd) h
    rw [planeDet_moved, ha, ha, order_order]
    show a * b * c * G.sign j = 1 ↔ _
    rw [mul_assoc (a * b)]
    simpa using mul_eq_one_iff_pos (ε := a * b) hd hc
  · obtain ⟨i, hi⟩ := hall (a * s) (a * t) (by simpa using hst) ((proj_moved_eq_iff a b c).1 he)
    exact ⟨order a i, by simp [hi, ha]⟩

/-- **The mirror image** in the plane of the diagram: all arrows are reversed and all signs
change. -/
theorem hasGaussDiagram_mirror (h : K.HasGaussDiagram G) :
    (moved 1 1 (-1) K).HasGaussDiagram
      { G with
        isHead := fun i => !G.isHead i
        sign := fun i => -G.sign i
        isHead_partner := fun i => by rw [G.isHead_partner]
        sign_partner := fun i => by rw [G.sign_partner] } := by
  simpa [turned, order] using hasGaussDiagram_moved 1 1 (-1) h

/-- The mirror image in a vertical plane: the arrows stay and all signs change. -/
theorem hasGaussDiagram_verticalMirror (h : K.HasGaussDiagram G) :
    (moved 1 (-1) 1 K).HasGaussDiagram
      { G with
        sign := fun i => -G.sign i
        sign_partner := fun i => by rw [G.sign_partner] } := by
  simpa [turned, order] using hasGaussDiagram_moved 1 (-1) 1 h

/-- **The reversed long knot**, turned by a half turn about a vertical axis: the arrows keep their
directions and signs, and their ends are met in the opposite order. -/
theorem hasGaussDiagram_reverse (h : K.HasGaussDiagram G) :
    (moved (-1) (-1) 1 K).HasGaussDiagram
      { arrows := G.arrows
        partner := fun i => (G.partner i.rev).rev
        isHead := fun i => G.isHead i.rev
        sign := fun i => G.sign i.rev
        partner_partner := fun i => by simp [G.partner_partner]
        isHead_partner := fun i => by simp [G.isHead_partner]
        sign_partner := fun i => by simp [G.sign_partner] } := by
  simpa [turned, order] using hasGaussDiagram_moved (-1) (-1) 1 h

end Checks.LongSymmetry
