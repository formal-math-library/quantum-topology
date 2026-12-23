/-
Two circles lying one over the other, with further circles, as a diagram of the trivial link.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.OverlappingCircles
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Sphere

/-!
# Two circles over one another present the trivial link

A code with two crossings, joined by four arcs in reversed order, in which one strand is over at
both crossings, is the code of two overlapping round circles lying one over the other, beside
circles without crossings.  So with every orientation it is a diagram of a trivial link.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Proposition 6.2.

## Main results

* `Diagram.OverlapUnlink.link_isotopicB_unlink`: the circles form a trivial link.
* `Diagram.PD.isDiagramOfSphere_unlink_of_overlap`: such a code is a diagram of a trivial link.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Diagram

namespace OverlapUnlink

open Real

/-- The centres of the circles: `0` and `1` for the first two and `3 i` for the others. -/
def centre (i : ℕ) : ℝ := if i = 1 then 1 else 3 * (i : ℝ)

/-- The unit circle at the height `i` about the centre `centre i` on the first axis. -/
def curve (i : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[centre i + cos t, sin t, (i : ℝ)]

/-- The centre of the first circle. -/
theorem centre_zero : centre 0 = 0 := by simp [centre]

/-- The centre of the second circle. -/
theorem centre_one : centre 1 = 1 := if_pos rfl

/-- The velocity of a circle of the link. -/
theorem hasDerivAt_curve (i : ℕ) (t : ℝ) :
    HasDerivAt (curve i) (!₂[-sin t, cos t, 0] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · exact (hasDerivAt_cos t).const_add (centre i)
  · exact hasDerivAt_sin t
  · exact hasDerivAt_const t (i : ℝ)

/-- The vector `(-sin t, cos t)` of the plane does not vanish. -/
theorem planarVelocity_ne_zero (t : ℝ) :
    (!₂[-sin t, cos t] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h
  have h0 : -sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
  nlinarith [sin_sq_add_cos_sq t]

/-- The velocity of a circle of the link does not vanish. -/
theorem deriv_curve_ne_zero (i : ℕ) (t : ℝ) : deriv (curve i) t ≠ 0 := by
  rw [(hasDerivAt_curve i t).deriv]
  intro h
  apply planarVelocity_ne_zero t
  have h0 : -sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
  ext k
  fin_cases k <;> simp [h1, neg_eq_zero.1 h0]

/-- The circles of the link are smooth. -/
theorem contDiff_curve (i : ℕ) : ContDiff ℝ ∞ (curve i) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact contDiff_const.add contDiff_cos
  · exact contDiff_sin
  · exact contDiff_const

/-- Two overlapping circles, the second above the first, and circles beside them. -/
def link (n : ℕ) : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  Knot.Link.ofContDiff (fun i => curve i) (fun i => contDiff_curve i)
    (fun i t => by simp only [curve, cos_add_two_pi, sin_add_two_pi])
    (fun i t => deriv_curve_ne_zero i t) fun i j s t h => by
      have h0 : centre i + cos s = centre j + cos t := congrFun (congrArg WithLp.ofLp h) 0
      have h1 : sin s = sin t := congrFun (congrArg WithLp.ofLp h) 1
      have h2 : (i : ℝ) = (j : ℝ) := congrFun (congrArg WithLp.ofLp h) 2
      obtain rfl : i = j := Fin.ext (by exact_mod_cast h2)
      exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) h1⟩

/-- The circle `i` of the link. -/
theorem link_apply {n : ℕ} (i : Fin n) (t : ℝ) : link n i t = curve i t := rfl

/-- **The circles form a trivial link**: they are lowered into one plane and moved apart. -/
theorem link_isotopicB_unlink (n : ℕ) : (link n).IsotopicB (Knot.unlink n) := by
  refine Knot.Link.isotopic_of_affineFamily (Knot.unlink n) (link n) (Knot.unlink n)
    (fun _ _ => ContinuousLinearMap.id ℝ _)
    (fun i u => (1 - u) • (!₂[centre i - 3 * ((i : ℕ) : ℝ), 0, ((i : ℕ) : ℝ)] :
      EuclideanSpace ℝ (Fin 3)))
    (fun _ => contDiff_snd) (fun i => (contDiff_const.sub contDiff_id).smul contDiff_const)
    (fun _ _ _ => Function.injective_id) (fun u hu i j s t h => ?_) (fun i t => ?_)
    (fun i t => ?_)
  · by_cases hu1 : u = 1
    · exact ((Knot.unlink n).injective (i := i) (j := j) (s := s) (t := t)
        (by simpa [hu1] using h)).1
    · have h2 : (1 - u) * ((i : ℕ) : ℝ) = (1 - u) * ((j : ℕ) : ℝ) := by
        have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
        simpa [Knot.unlink_apply_two] using this
      exact Fin.ext (by exact_mod_cast mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hu1)) h2)
  · rw [link_apply]
    show _ = Knot.unlinkCurve i t + (1 - (0 : ℝ)) • _
    rw [Knot.unlinkCurve_eq_xyCircle]
    ext k
    fin_cases k <;> simp [curve, Knot.xyCircle]
    ring
  · simp

/-- The vertical projection of a point of the link. -/
theorem vertProj_link {n : ℕ} (i : Fin n) (t : ℝ) :
    vertProj (link n i t) = !₂[centre i + cos t, sin t] := by
  rw [link_apply]
  simp [vertProj, curve]

/-- The planar part of the velocity of the link. -/
theorem vertProj_deriv_link {n : ℕ} (i : Fin n) (t : ℝ) :
    vertProj (deriv (link n i) t) = !₂[-sin t, cos t] := by
  have h : (link n i : ℝ → EuclideanSpace ℝ (Fin 3)) = curve i := funext (link_apply i)
  rw [h, (hasDerivAt_curve i t).deriv]
  simp [vertProj]

/-- Unit circles about two of the centres meet only if they are the first two circles. -/
theorem eq_zero_and_eq_one {i j : ℕ} (hij : i < j) (h : centre j - centre i ≤ 2) :
    i = 0 ∧ j = 1 := by
  have hi : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  by_contra hne
  have h2 : 2 ≤ j := by omega
  have h2' : (2 : ℝ) ≤ j := by exact_mod_cast h2
  unfold centre at h
  rw [if_neg (show j ≠ 1 by omega)] at h
  split_ifs at h <;> linarith

/-- Two points of the link with one projection lie on the first two circles, at parameters with
equal sines and with cosines `1 / 2` and `-1 / 2`. -/
theorem double_point {n : ℕ} {i j : Fin n} {s t : ℝ}
    (h : vertProj (link n i s) = vertProj (link n j t)) (hne : ¬ SameParam i j s t) :
    sin s = sin t ∧ (((i : ℕ) = 0 ∧ (j : ℕ) = 1 ∧ cos s = 1 / 2 ∧ cos t = -(1 / 2)) ∨
      ((i : ℕ) = 1 ∧ (j : ℕ) = 0 ∧ cos s = -(1 / 2) ∧ cos t = 1 / 2)) := by
  rw [vertProj_link, vertProj_link] at h
  have h0 : centre i + cos s = centre j + cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : sin s = sin t := congrFun (congrArg WithLp.ofLp h) 1
  have hc : cos s ^ 2 = cos t ^ 2 := by
    nlinarith [sin_sq_add_cos_sq s, sin_sq_add_cos_sq t, congrArg (· ^ 2) h1]
  have b1 := cos_le_one s
  have b2 := neg_one_le_cos s
  have b3 := cos_le_one t
  have b4 := neg_one_le_cos t
  refine ⟨h1, ?_⟩
  rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
  · obtain ⟨ei, ej⟩ := eq_zero_and_eq_one hij (by linarith)
    rw [ei, ej] at h0
    rw [centre_zero, centre_one] at h0
    exact Or.inl ⟨ei, ej, by nlinarith, by nlinarith⟩
  · obtain rfl : i = j := Fin.ext hij
    exact absurd ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) h1⟩ hne
  · obtain ⟨ej, ei⟩ := eq_zero_and_eq_one hij (by linarith)
    rw [ei, ej] at h0
    rw [centre_zero, centre_one] at h0
    exact Or.inr ⟨ei, ej, by nlinarith, by nlinarith⟩

/-- The plane diagram of the two overlapping circles and `m` circles beside them. -/
def diagram (m : ℕ) : PlaneDiagram (m + 2) :=
  PlaneDiagram.ofLink (link (m + 2))
    (fun i t => by
      rw [vertProj_deriv_link]
      exact planarVelocity_ne_zero t)
    (fun i j s t h hne => by
      obtain ⟨hsin, hcs⟩ := double_point h hne
      have hcos : cos t = -cos s ∧ cos s ≠ 0 ∧ cos s ^ 2 = 1 / 4 := by
        rcases hcs with ⟨-, -, e, e'⟩ | ⟨-, -, e, e'⟩ <;> rw [e, e'] <;> norm_num
      have hs0 : sin s ≠ 0 := fun h' => by nlinarith [sin_sq_add_cos_sq s]
      rw [vertProj_deriv_link, vertProj_deriv_link, LinearIndependent.pair_iff]
      intro a b hab
      have h0 : a * -sin s + b * -sin t = 0 := by
        simpa using congrFun (congrArg WithLp.ofLp hab) 0
      have h1 : a * cos s + b * cos t = 0 := by
        simpa using congrFun (congrArg WithLp.ofLp hab) 1
      rw [← hsin] at h0
      rw [hcos.1] at h1
      have e3 : a + b = 0 :=
        (mul_eq_zero.1 (show (a + b) * sin s = 0 by linarith)).resolve_right hs0
      have e4 : a - b = 0 :=
        (mul_eq_zero.1 (show (a - b) * cos s = 0 by linarith)).resolve_right hcos.2.1
      constructor <;> linarith)
    (fun i j k s t u h h' => by
      by_contra hcon
      have e1 := (double_point h fun hc => hcon (Or.inl hc)).2
      have e2 := (double_point h' fun hc => hcon (Or.inr (Or.inl hc))).2
      have e3 := (double_point (h.trans h') fun hc => hcon (Or.inr (Or.inr hc))).2
      omega)

/-- The curves of the diagram. -/
theorem diagram_apply (m : ℕ) (i : Fin (m + 2)) (t : ℝ) :
    diagram m i t = !₂[centre i + cos t, sin t] := by
  rw [diagram, PlaneDiagram.ofLink_apply, vertProj_link]

/-- The velocities of the curves of the diagram. -/
theorem deriv_diagram (m : ℕ) (i : Fin (m + 2)) (t : ℝ) :
    deriv (diagram m i) t = !₂[-sin t, cos t] := by
  have h : (diagram m i : ℝ → EuclideanSpace ℝ (Fin 2)) =
      fun s => vertProj (link (m + 2) i s) := funext fun s => rfl
  rw [h, deriv_vertProj_comp (((link (m + 2)).contDiff i).differentiable (by simp) t),
    vertProj_deriv_link]

/-- The diagram presents the trivial link. -/
theorem isDiagramOf_diagram (m : ℕ) : (diagram m).IsDiagramOf (Knot.unlink (m + 2)) :=
  (PlaneDiagram.isDiagramOf_ofLink (link (m + 2)) _ _ _).of_isotopic (link_isotopicB_unlink _)

/-- The two circles meet at parameters with equal sines and cosines `1 / 2` and `-1 / 2`. -/
theorem diagram_meet (m : ℕ) {s t : ℝ} (hs : cos s = 1 / 2) (ht : cos t = -(1 / 2))
    (h : sin s = sin t) : diagram m 0 s = diagram m 1 t := by
  rw [diagram_apply, diagram_apply, Fin.val_zero, Fin.val_one, hs, ht, h]
  rw [centre_zero, centre_one]
  norm_num

/-- A crossing lies on the line `x = 1 / 2`, and only the first two curves reach it. -/
theorem of_mem_crossings {m : ℕ} {i : Fin (m + 2)} {t : ℝ}
    (h : diagram m i t ∈ (diagram m).crossings) :
    (i = 0 ∧ cos t = 1 / 2) ∨ (i = 1 ∧ cos t = -(1 / 2)) := by
  obtain ⟨i', j', s', t', h1, h2, hne⟩ := h
  have key : centre i + cos t = 1 / 2 := by
    rw [diagram_apply, diagram_apply] at h1
    have e0 : centre i' + cos s' = centre i + cos t := congrFun (congrArg WithLp.ofLp h1) 0
    rw [← diagram_apply, ← diagram_apply] at h1
    obtain ⟨-, ⟨ei, -, es, -⟩ | ⟨ei, -, es, -⟩⟩ := double_point (h1.trans h2.symm) hne <;>
      rw [ei, es] at e0 <;>
      simp only [centre_zero, centre_one] at e0 <;>
      linarith
  have b1 := cos_le_one t
  have b2 := neg_one_le_cos t
  by_cases h0 : i = 0
  · subst h0
    exact Or.inl ⟨rfl, by simpa [centre] using key⟩
  by_cases h1 : i = 1
  · subst h1
    refine Or.inr ⟨rfl, ?_⟩
    simp only [Fin.val_one, centre_one] at key
    linarith
  · exfalso
    have hi : (i : ℕ) ≠ 0 ∧ (i : ℕ) ≠ 1 :=
      ⟨fun e => h0 (Fin.ext e), fun e => h1 (Fin.ext e)⟩
    have h2' : (2 : ℝ) ≤ ((i : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ (i : ℕ) by omega)
    simp only [centre, if_neg hi.2] at key
    linarith

/-- The curves without crossings are those after the first two. -/
theorem natCard_loops (m : ℕ) :
    Nat.card {i : Fin (m + 2) // ∀ t, diagram m i t ∉ (diagram m).crossings} = m := by
  have hc3 := cos_pi_div_three
  have hc23 : cos (π - π / 3) = -(1 / 2) := by rw [cos_pi_sub, hc3]
  have hmem : diagram m 0 (π / 3) ∈ (diagram m).crossings :=
    ⟨0, 1, π / 3, π - π / 3, rfl,
      (diagram_meet m hc3 hc23 (sin_pi_sub _).symm).symm, fun h => absurd h.1 (by simp)⟩
  have h : ∀ i : Fin (m + 2),
      (∀ t, diagram m i t ∉ (diagram m).crossings) ↔ 2 ≤ (i : ℕ) := by
    intro i
    constructor
    · intro h
      by_contra hi
      rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with e | e
      · obtain rfl : i = 0 := Fin.ext e
        exact h _ hmem
      · obtain rfl : i = 1 := Fin.ext e
        refine h (π - π / 3) ?_
        rw [← diagram_meet m hc3 hc23 (sin_pi_sub _).symm]
        exact hmem
    · intro hi t ht
      rcases of_mem_crossings ht with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hi
  rw [Nat.card_congr ((Equiv.subtypeEquivRight h).trans
    ⟨fun i => (⟨(i.1 : ℕ) - 2, by omega⟩ : Fin m), fun j => ⟨⟨(j : ℕ) + 2, by omega⟩, by simp⟩,
      fun i => Subtype.ext (Fin.ext (by have := i.2; simp; omega)),
      fun j => Fin.ext (by simp)⟩), Nat.card_fin]

/-! ### The code -/

/-- The arcs of two circles meeting twice. -/
def arcs (d : Fin 2 × ZMod 4) : Fin 2 × ZMod 4 := (1 - d.1, 2 - d.2)

/-- The arcs of two circles meeting twice are planar. -/
instance isPlanarPairing_arcs : Fact (IsPlanarPairing arcs) := ⟨by decide⟩

/-- The code of two circles, one over the other, and `m` circles without crossings. -/
abbrev code (m : ℕ) : PD :=
  ⟨2, arcs, by decide, by decide, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, m⟩

/-- The directions of the darts when both circles run counterclockwise. -/
def dartOut (d : Fin 2 × ZMod 4) : Bool :=
  decide (d.2 = 0 ∨ d.2 = if d.1 = 0 then 1 else 3)

/-- The orientation in which both circles run counterclockwise. -/
def orientation (m : ℕ) : (code m).Orientation :=
  ⟨dartOut, (by decide : ∀ d, dartOut (arcs d) = !dartOut d),
    (by decide : ∀ d : Fin 2 × ZMod 4, dartOut (d.1, d.2 + 2) = !dartOut d), fun _ => true⟩

/-- The circle of a dart. -/
def dartComp (m : ℕ) (d : Fin 2 × ZMod 4) : Fin (m + 2) :=
  if d.2 = 0 ∨ d.2 = 2 then 0 else 1

/-- The parameter of a dart. -/
def dartPar (d : Fin 2 × ZMod 4) : ℝ :=
  if d.1 = 0 then (if d.2 = 0 ∨ d.2 = 2 then π / 3 else π - π / 3)
  else (if d.2 = 0 ∨ d.2 = 2 then 2 * π - π / 3 else π + π / 3)

/-- No solution of `cos u = cos a`, `0 ≤ a ≤ π`, lies between `a` and `2 π - a` or between
`2 π - a` and `2 π + a`. -/
theorem cos_ne_of_between {u a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ π)
    (hu : a < u ∧ u < 2 * π - a ∨ 2 * π - a < u ∧ u < 2 * π + a) : cos u ≠ cos a := by
  intro h
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases PlaneExample.eq_or_eq_of_cos_eq (by linarith) (by linarith) ha0 ha1 h with e | e <;>
      linarith
  · rcases le_or_gt (2 * π) u with h3 | h3
    · have h' : cos (u - 2 * π) = cos a := by rw [cos_sub_two_pi, h]
      rcases PlaneExample.eq_or_eq_of_cos_eq (by linarith) (by linarith) ha0 ha1 h' with e | e <;>
        linarith
    · rcases PlaneExample.eq_or_eq_of_cos_eq (by linarith [pi_pos]) h3 ha0 ha1 h with e | e <;>
        linarith

/-- **The code is read off the diagram of the circles.** -/
theorem isMarking_code (m : ℕ) :
    (code m).IsMarking (orientation m) (diagram m) (dartComp m) dartPar := by
  have hπ := pi_pos
  have hc : cos (π / 3) = 1 / 2 := cos_pi_div_three
  have hs : 0 < sin (π / 3) := by rw [sin_pi_div_three]; positivity
  have u1 : cos (π - π / 3) = -(1 / 2) := by rw [cos_pi_sub, hc]
  have l0 : cos (2 * π - π / 3) = 1 / 2 := by rw [cos_two_pi_sub, hc]
  have l1 : cos (π + π / 3) = -(1 / 2) := by rw [add_comm, cos_add_pi, hc]
  have sl : sin (2 * π - π / 3) = sin (π + π / 3) := by
    rw [sin_two_pi_sub, add_comm, sin_add_pi]
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hne : ∀ s t : ℝ, ¬ SameParam (0 : Fin (m + 2)) 1 s t :=
    fun s t h => absurd h.1 (by simp)
  have meetU := diagram_meet m hc u1 (sin_pi_sub _).symm
  have meetL := diagram_meet m l0 l1 sl
  have over : ∀ s t, diagram m 0 s = diagram m 1 t → (diagram m).IsOver 1 t := fun s t h =>
    ⟨0, s, h.symm, fun h' => hne _ _ h'.symm, by simp [link_apply, curve]⟩
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  refine ⟨fun d => ?_, fun c => ?_, fun c => ?_, fun c => ?_, ?_, ?_, (natCard_loops m).symm⟩
  · obtain ⟨c, i⟩ := d
    have key : ∀ i : ZMod 4, (i + 2 = 0 ∨ i + 2 = 2) = (i = 0 ∨ i = 2) :=
      fun i => propext ((by decide : ∀ i : ZMod 4, (i + 2 = 0 ∨ i + 2 = 2) ↔ (i = 0 ∨ i = 2)) i)
    show dartComp m (c, i + 2) = dartComp m (c, i) ∧ dartPar (c, i + 2) = dartPar (c, i)
    simp only [dartComp, dartPar, key, and_self]
  · show diagram m 0 _ = diagram m 1 _ ∧ ¬ SameParam (0 : Fin (m + 2)) 1 _ _
    refine ⟨?_, hne _ _⟩
    fin_cases c
    exacts [meetU, meetL]
  · refine iff_of_true rfl ?_
    fin_cases c
    exacts [over _ _ meetU, over _ _ meetL]
  · have e1 : dartComp m (c, 0) = 0 := rfl
    have e2 : dartComp m (c, 1) = 1 := rfl
    rw [e1, e2, deriv_diagram, deriv_diagram]
    fin_cases c
    · refine iff_of_true rfl ?_
      show 0 < planeDet !₂[-sin (π / 3), cos (π / 3)] !₂[-sin (π - π / 3), cos (π - π / 3)]
      rw [u1, hc, sin_pi_sub]
      simp [planeDet]
      linarith
    · refine iff_of_false (fun h => Bool.noConfusion h) ?_
      show ¬ 0 < planeDet !₂[-sin (2 * π - π / 3), cos (2 * π - π / 3)]
        !₂[-sin (π + π / 3), cos (π + π / 3)]
      rw [l0, l1, ← sl, sin_two_pi_sub]
      simp [planeDet]
      linarith
  · refine ⟨fun c _ => ?_, fun c _ c' _ h => ?_, fun p hp => ?_⟩
    · fin_cases c
      exacts [⟨0, 1, _, _, rfl, meetU.symm, hne _ _⟩, ⟨0, 1, _, _, rfl, meetL.symm, hne _ _⟩]
    · have hdiff : diagram m 0 (π / 3) ≠ diagram m 0 (2 * π - π / 3) := fun h => by
        rw [diagram_apply, diagram_apply] at h
        have h1 : sin (π / 3) = sin (2 * π - π / 3) := congrFun (congrArg WithLp.ofLp h) 1
        rw [sin_two_pi_sub] at h1
        linarith
      fin_cases c <;> fin_cases c'
      exacts [rfl, absurd h hdiff, absurd h.symm hdiff, rfl]
    · obtain ⟨i, j, s, t, h1, h2, hst⟩ := hp
      obtain ⟨s₀, hs₀, he⟩ : ∃ s₀, cos s₀ = 1 / 2 ∧ diagram m 0 s₀ = p := by
        obtain ⟨-, ⟨ei, -, es, -⟩ | ⟨-, ej, -, et⟩⟩ := double_point (h1.trans h2.symm) hst
        · exact ⟨s, es, by rwa [show (0 : Fin (m + 2)) = i from Fin.ext ei.symm]⟩
        · exact ⟨t, et, by rwa [show (0 : Fin (m + 2)) = j from Fin.ext ej.symm]⟩
      have hsin : sin s₀ = sin (π / 3) ∨ sin s₀ = -sin (π / 3) := by
        have := sin_sq_add_cos_sq s₀
        have := sin_sq_add_cos_sq (π / 3)
        exact sq_eq_sq_iff_eq_or_eq_neg.1 (by nlinarith)
      rcases hsin with e | e
      · refine ⟨0, Set.mem_univ _, ?_⟩
        show diagram m 0 (π / 3) = p
        rw [← he, diagram_apply, diagram_apply, hs₀, e, hc]
      · refine ⟨1, Set.mem_univ _, ?_⟩
        show diagram m 0 (2 * π - π / 3) = p
        rw [← he, diagram_apply, diagram_apply, hs₀, e, l0, sin_two_pi_sub]
  · rintro ⟨c, i⟩ hd
    have free0 : ∀ u, cos u ≠ cos (π / 3) → diagram m 0 u ∉ (diagram m).crossings := by
      intro u hu h
      rcases of_mem_crossings h with ⟨-, e⟩ | ⟨e, -⟩
      exacts [hu (e.trans hc.symm), absurd e (by simp)]
    have free1 : ∀ u, cos u ≠ cos (π - π / 3) → diagram m 1 u ∉ (diagram m).crossings := by
      intro u hu h
      rcases of_mem_crossings h with ⟨e, -⟩ | ⟨-, e⟩
      exacts [absurd e (by simp), hu (e.trans u1.symm)]
    revert hd
    fin_cases c <;> rcases h4 i with rfl | rfl | rfl | rfl <;> intro hd
    any_goals
      simp +decide [orientation, dartOut] at hd
      done
    · refine ⟨4 * π / 3, by positivity, ⟨rfl, 0, ?_⟩, fun θ hθ => free0 _ ?_⟩
      · show 2 * π - π / 3 - (π / 3 + 4 * π / 3) = ((0 : ℤ) : ℝ) * (2 * π)
        push_cast
        ring
      · show cos (π / 3 + θ) ≠ _
        exact cos_ne_of_between (by positivity) (by linarith)
          (Or.inl ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    · refine ⟨2 * π / 3, by positivity, ⟨rfl, 0, ?_⟩, fun θ hθ => free1 _ ?_⟩
      · show π + π / 3 - (π - π / 3 + 2 * π / 3) = ((0 : ℤ) : ℝ) * (2 * π)
        push_cast
        ring
      · show cos (π - π / 3 + θ) ≠ _
        exact cos_ne_of_between (by linarith) (by linarith)
          (Or.inl ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    · refine ⟨2 * π / 3, by positivity, ⟨rfl, -1, ?_⟩, fun θ hθ => free0 _ ?_⟩
      · show π / 3 - (2 * π - π / 3 + 2 * π / 3) = ((-1 : ℤ) : ℝ) * (2 * π)
        push_cast
        ring
      · show cos (2 * π - π / 3 + θ) ≠ _
        exact cos_ne_of_between (by positivity) (by linarith)
          (Or.inr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    · refine ⟨4 * π / 3, by positivity, ⟨rfl, -1, ?_⟩, fun θ hθ => free1 _ ?_⟩
      · show π - π / 3 - (π + π / 3 + 4 * π / 3) = ((-1 : ℤ) : ℝ) * (2 * π)
        push_cast
        ring
      · show cos (π + π / 3 + θ) ≠ _
        exact cos_ne_of_between (by linarith) (by linarith)
          (Or.inr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)

/-- With each orientation the code is a diagram of the trivial link. -/
theorem isDiagramOf_code (m : ℕ) (o : (code m).Orientation) :
    ∃ o' : (code m).Orientation, o'.out = o.out ∧
      (code m).IsDiagramOf o' (Knot.unlink (m + 2)) := by
  let ε : Fin (m + 2) → Bool := fun i =>
    if i = 0 then !o.out (0, 0) else if i = 1 then !o.out (0, 1) else false
  obtain ⟨o', ho'⟩ := (isMarking_code m).exists_orientation_reorient ε
  refine ⟨o', funext fun d => ?_, (diagram m).reorient ε,
    ⟨_, _, (isMarking_code m).reorient ε ho'⟩,
    ((isDiagramOf_diagram m).reorient ε).of_isotopic ?_⟩
  · have hopp : ∀ (c : Fin 2) (i : ZMod 4), o.out (c, i + 2) = !o.out (c, i) :=
      fun c i => o.out_opp (c, i)
    have hedge : ∀ d, o.out (arcs d) = !o.out d := o.out_edge
    have a2 : o.out (0, 2) = !o.out (0, 0) := hopp 0 0
    have a3 : o.out (0, 3) = !o.out (0, 1) := hopp 0 1
    have b2 : o.out (1, 2) = !o.out (0, 0) := by
      rw [← hedge (0, 0), show arcs (0, 0) = (1, 2) by decide]
    have b1 : o.out (1, 1) = !o.out (0, 1) := by
      rw [← hedge (0, 1), show arcs (0, 1) = (1, 1) by decide]
    have b0 : o.out (1, 0) = o.out (0, 0) := by
      have := hopp 1 0
      rw [show (0 : ZMod 4) + 2 = 2 from rfl, b2] at this
      simpa using this.symm
    have b3 : o.out (1, 3) = o.out (0, 1) := by
      rw [show (3 : ZMod 4) = 1 + 2 from rfl, hopp, b1, Bool.not_not]
    rw [ho']
    obtain ⟨c, i⟩ := d
    have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    fin_cases c <;> rcases h4 i with rfl | rfl | rfl | rfl <;>
      simp [orientation, dartOut, dartComp, ε, a2, a3, b0, b1, b2, b3] <;>
      (first | (cases o.out (0, 0) <;> rfl) | (cases o.out (0, 1) <;> rfl))
  · exact Knot.Link.reorient_isotopic_of_xyCircle _ (fun i => 3 * ((i : ℕ) : ℝ))
      (fun _ _ => rfl) ε

end OverlapUnlink

namespace PD

/-- **Two crossings joined in reversed order, with one strand over at both, give the unlink**
with two components more than the diagram has circles without crossings. -/
theorem isDiagramOfSphere_unlink_of_overlap {D : PD} (hD : D.numCrossings = 2) {c g : D.Crossing}
    (hcg : c ≠ g) {k i : ZMod 4} (hk : ∀ j, D.edge (c, j) = (g, k - j))
    (hc : D.isOver (c, i) = false) (hg : D.isOver (g, k - i - 1) = true) {n : ℕ}
    (hn : n = D.loops + 2) (o : D.Orientation) :
    D.IsDiagramOfSphere o (Knot.unlink n).toSphere := by
  subst hn
  have hk' : ∀ j, D.edge (g, j) = (c, k - j) := fun j => by
    have := hk (k - j)
    rw [sub_sub_cancel] at this
    rw [← this, D.edge_edge]
  let f : Fin 2 → D.Crossing := fun x => if x = 0 then c else g
  have hf : Function.Injective f := fun x y h => by
    fin_cases x <;> fin_cases y
    exacts [rfl, absurd h hcg, absurd h.symm hcg, rfl]
  let e : (OverlapUnlink.code D.loops).Crossing ≃ D.Crossing := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp [hD]⟩)
  let r : Fin 2 → ZMod 4 := fun x => if x = 0 then i else k - i - 2
  have hv : (OverlapUnlink.code D.loops).IsIsoVia D e r := by
    refine ⟨rfl, fun x j => ?_, fun x j => ?_⟩
    · fin_cases x
      · show D.edge (c, j + i) = (g, 2 - j + (k - i - 2))
        rw [hk]
        exact Prod.ext rfl (by ring)
      · show D.edge (g, j + (k - i - 2)) = (c, 2 - j + i)
        rw [hk']
        exact Prod.ext rfl (by ring)
    · have hg2 : D.isOver (g, k - i - 2) = false := by
        have := D.isOver_rot g (k - i - 2)
        rw [show k - i - 2 + 1 = k - i - 1 by ring, hg] at this
        simpa using this.symm
      have key : ∀ (x : D.Crossing) (a : ZMod 4), D.isOver (x, a) = false → ∀ j,
          D.isOver (x, j + a) = (decide (j = 1 ∨ j = 3) == true) := fun x a h => by
        have e1 : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → f 0 = false →
            ∀ j, f j = (decide (j = 1 ∨ j = 3) == true) := by decide
        refine e1 (fun j => D.isOver (x, j + a)) (fun j => ?_) ?_
        · show D.isOver (x, j + 1 + a) = !D.isOver (x, j + a)
          rw [show j + 1 + a = j + a + 1 by ring, D.isOver_rot]
        · show D.isOver (x, 0 + a) = false
          rw [zero_add, h]
      fin_cases x
      exacts [key c i hc j, key g (k - i - 2) hg2 j]
  let o₀ : (OverlapUnlink.code D.loops).Orientation :=
    { out := fun d => o.out (hv.dartEquiv d)
      out_edge := fun d => by rw [← hv.edge_dartEquiv, o.out_edge]
      out_opp := fun d => by rw [← hv.opp_dartEquiv, o.out_opp]
      loopDir := fun _ => true }
  obtain ⟨o₁, ho₁, P, hP, hL⟩ := OverlapUnlink.isDiagramOf_code D.loops o₀
  obtain ⟨comp, par, hm⟩ := hv.presents hP
  refine IsDiagramOf.toSphere ⟨P, ⟨comp, par, ?_⟩, hL⟩
  have hout : (hv.mapOrientation o₁).out = o.out := funext fun d => by
    show o₁.out (hv.dartEquiv.symm d) = o.out d
    rw [ho₁]
    exact congrArg o.out (hv.dartEquiv.apply_symm_apply d)
  unfold IsMarking at hm ⊢
  rw [← hout]
  exact hm

end PD

end Diagram
