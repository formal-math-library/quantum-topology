/-
The one-crossing diagram of a trivial link and its skein triple.
-/
import Canon.Diagram.Presents
import Canon.Diagram.Skein
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.ExampleCodes
import Canon.Lemmas.Diagram.ExamplePlanar
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.Diagram.SkeinWrithe
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.Knot.KinkedUnlink

/-!
# The kink: a skein triple of diagrams of trivial links

The trivial link with `n + 1` components has a diagram with one positive crossing, the figure
eight in its first component.  Changing the crossing gives a diagram of the same link, and
smoothing it gives the diagram without crossings of the trivial link with `n + 2` components.
These three diagrams form a skein triple; it is the triple that computes the value of a skein
invariant on the trivial links.

## Main definitions and results

* `Diagram.kinkedUnlinkDiagram n`: the plane diagram with one crossing of the trivial link.
* `Diagram.kinkCode n`, `Diagram.kinkOrientation n`: its oriented code.
* `Diagram.exists_isSkeinTriple_unlink`: the skein triple of diagrams of the trivial links with
  `n + 1`, `n + 1` and `n + 2` components.
* `Diagram.PD.numComponents_resolve_pos`: a diagram with a crossing smoothed has a component.
* `Diagram.PD.IsSkeinTriple.numComponents_pos`: the third diagram of a skein triple has a
  component, so it is never the empty diagram.
* `Diagram.PD.IsDiagramOfSphere.of_equivalent`: a diagram of a link in the 3-sphere is a diagram
  of every equivalent oriented link.
* `Diagram.PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero`: a code without crossings is a
  diagram of a trivial link.
* `Diagram.PD.IsSkeinTriple.totalLinkingNumber_sub`: the first link of a skein triple has the
  total linking number of the second, or one more.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Diagram

open Knot

/-- The planar part of the velocity of the curl. -/
theorem vertProj_deriv_curlCurve (t : ℝ) :
    vertProj (deriv curlCurve t) = !₂[-Real.sin t, 2 * Real.cos (2 * t)] := by
  rw [(hasDerivAt_curlCurve t).deriv]
  simp [vertProj]

/-- The planar part of the velocity of one of the coplanar circles. -/
theorem vertProj_deriv_unlinkCurve (i : ℕ) (t : ℝ) :
    vertProj (deriv (unlinkCurve i) t) = !₂[-Real.sin t, Real.cos t] := by
  rw [unlinkCurve_eq_xyCircle, (hasDerivAt_xyCircle _ t).deriv]
  simp [vertProj]

theorem kinkedUnlink_zero_eq (n : ℕ) :
    (kinkedUnlink n 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = curlCurve :=
  funext fun t => kinkedUnlink_zero_apply n t

theorem kinkedUnlink_eq_of_ne (n : ℕ) {i : Fin (n + 1)} (h : i ≠ 0) :
    (kinkedUnlink n i : ℝ → EuclideanSpace ℝ (Fin 3)) = unlinkCurve i :=
  funext fun t => kinkedUnlink_apply_of_ne n h t

/-- The vertical projection of a point of the curl. -/
theorem vertProj_curlCurve (t : ℝ) : vertProj (curlCurve t) = !₂[Real.cos t, Real.sin (2 * t)] := by
  simp [vertProj, curlCurve]

/-- Two distinct parameter points of the trivial link with a curl that have the same vertical
projection lie on the curl, at zeros of the cosine with opposite sines. -/
theorem kinkedUnlink_double_point (n : ℕ) {i j : Fin (n + 1)} {s t : ℝ}
    (h : vertProj (kinkedUnlink n i s) = vertProj (kinkedUnlink n j t))
    (hne : ¬ SameParam i j s t) :
    i = 0 ∧ j = 0 ∧ Real.cos s = 0 ∧ Real.cos t = 0 ∧ Real.sin t = -Real.sin s := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi hj
    rw [kinkedUnlink_zero_apply, kinkedUnlink_zero_apply] at h
    have hne' : ¬ SameParam (0 : Fin 1) 0 s t := fun h' => hne ⟨rfl, h'.2⟩
    exact ⟨rfl, rfl, curl_double_point (i := 0) (j := 0) h hne'⟩
  · subst hi
    rw [kinkedUnlink_zero_apply, kinkedUnlink_apply_of_ne n hj] at h
    have h0 : Real.cos s = 3 * ((j : ℕ) : ℝ) + Real.cos t := by
      simpa [vertProj, curlCurve, unlinkCurve] using congrFun (congrArg WithLp.ofLp h) 0
    exact absurd h0 (cos_ne_unlinkCurve_apply_zero (fun h0 => hj (Fin.ext h0)) s t)
  · subst hj
    rw [kinkedUnlink_zero_apply, kinkedUnlink_apply_of_ne n hi] at h
    have h0 : 3 * ((i : ℕ) : ℝ) + Real.cos s = Real.cos t := by
      simpa [vertProj, curlCurve, unlinkCurve] using congrFun (congrArg WithLp.ofLp h) 0
    exact absurd h0.symm (cos_ne_unlinkCurve_apply_zero (fun h0 => hi (Fin.ext h0)) t s)
  · exfalso
    rw [kinkedUnlink_apply_of_ne n hi, kinkedUnlink_apply_of_ne n hj] at h
    have h2 := unlinkCurve_injective (eq_of_vertProj_eq_of_apply_two_eq h rfl)
    exact hne ⟨Fin.ext h2.1, h2.2⟩

/-- The planar part of the velocity of the trivial link with a curl vanishes nowhere. -/
theorem vertProj_deriv_kinkedUnlink_ne_zero (n : ℕ) (i : Fin (n + 1)) (t : ℝ) :
    vertProj (deriv (kinkedUnlink n i) t) ≠ 0 := by
  by_cases hi : i = 0
  · subst hi
    rw [kinkedUnlink_zero_eq, vertProj_deriv_curlCurve]
    intro h
    have h0 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : 2 * Real.cos (2 * t) = 0 := congrFun (congrArg WithLp.ofLp h) 1
    rw [Real.cos_two_mul] at h1
    nlinarith [Real.sin_sq_add_cos_sq t]
  · rw [kinkedUnlink_eq_of_ne n hi, vertProj_deriv_unlinkCurve]
    intro h
    have h0 : -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h) 1
    nlinarith [Real.sin_sq_add_cos_sq t]

/-- The plane diagram with one crossing of the trivial link with `n + 1` components: the figure
eight `t ↦ (cos t, sin 2t)` and the circles `t ↦ (3 i + cos t, sin t)`, `1 ≤ i ≤ n`; at the
crossing the branch through the parameter `π / 2` passes over. -/
def kinkedUnlinkDiagram (n : ℕ) : PlaneDiagram (n + 1) :=
  PlaneDiagram.ofLink (kinkedUnlink n) (vertProj_deriv_kinkedUnlink_ne_zero n)
    (fun i j s t h hne => by
      obtain ⟨rfl, rfl, hs, ht, hst⟩ := kinkedUnlink_double_point n h hne
      rw [kinkedUnlink_zero_eq, vertProj_deriv_curlCurve, vertProj_deriv_curlCurve,
        LinearIndependent.pair_iff]
      intro a b hab
      have h0 : a * -Real.sin s + b * -Real.sin t = 0 := by
        simpa using congrFun (congrArg WithLp.ofLp hab) 0
      have h1 : a * (2 * Real.cos (2 * s)) + b * (2 * Real.cos (2 * t)) = 0 := by
        simpa using congrFun (congrArg WithLp.ofLp hab) 1
      rw [Real.cos_two_mul, Real.cos_two_mul, hs, ht] at h1
      rw [hst] at h0
      have hs1 : Real.sin s ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq s]
      have hs0 : Real.sin s ≠ 0 := by
        intro h'
        rw [h'] at hs1
        norm_num at hs1
      have hab' : (b - a) * Real.sin s = 0 := by linarith
      have hba : b - a = 0 := (mul_eq_zero.1 hab').resolve_right hs0
      constructor <;> linarith)
    (fun i j k s t u h h' => by
      by_contra hcon
      have h1 : ¬ SameParam i j s t := fun hc => hcon (Or.inl hc)
      have h2 : ¬ SameParam j k t u := fun hc => hcon (Or.inr (Or.inl hc))
      have h3 : ¬ SameParam i k s u := fun hc => hcon (Or.inr (Or.inr hc))
      obtain ⟨rfl, rfl, hs, ht, hst⟩ := kinkedUnlink_double_point n h h1
      obtain ⟨_, rfl, _, hu, htu⟩ := kinkedUnlink_double_point n h' h2
      exact h3 ⟨rfl,
        exists_int_sub_eq_of_cos_eq_of_sin_eq (hs.trans hu.symm) (by rw [htu, hst, neg_neg])⟩)

theorem kinkedUnlinkDiagram_apply (n : ℕ) (i : Fin (n + 1)) (t : ℝ) :
    kinkedUnlinkDiagram n i t = vertProj (kinkedUnlink n i t) := rfl

theorem kinkedUnlinkDiagram_zero_apply (n : ℕ) (t : ℝ) :
    kinkedUnlinkDiagram n 0 t = !₂[Real.cos t, Real.sin (2 * t)] := by
  rw [kinkedUnlinkDiagram_apply, kinkedUnlink_zero_apply, vertProj_curlCurve]

/-- The one-crossing diagram is a diagram of the trivial link. -/
theorem kinkedUnlinkDiagram_isDiagramOf (n : ℕ) :
    (kinkedUnlinkDiagram n).IsDiagramOf (unlink (n + 1)) :=
  (PlaneDiagram.isDiagramOf_ofLink (kinkedUnlink n) _ _ _).of_isotopic
    (kinkedUnlink_isotopic_unlink n)

/-! ### The crossing of the one-crossing diagram -/

theorem two_mul_pi_div_two : 2 * (Real.pi / 2) = Real.pi := by ring

theorem two_mul_neg_pi_div_two : 2 * -(Real.pi / 2) = -Real.pi := by ring

/-- The figure eight passes through the origin at the parameter `π / 2`. -/
theorem kinkedUnlinkDiagram_pi_div_two (n : ℕ) : kinkedUnlinkDiagram n 0 (Real.pi / 2) = 0 := by
  rw [kinkedUnlinkDiagram_zero_apply, two_mul_pi_div_two, Real.cos_pi_div_two, Real.sin_pi]
  ext k
  fin_cases k <;> simp

/-- The figure eight passes through the origin at the parameter `-π / 2`. -/
theorem kinkedUnlinkDiagram_neg_pi_div_two (n : ℕ) :
    kinkedUnlinkDiagram n 0 (-(Real.pi / 2)) = 0 := by
  rw [kinkedUnlinkDiagram_zero_apply, two_mul_neg_pi_div_two, Real.cos_neg, Real.cos_pi_div_two,
    Real.sin_neg, Real.sin_pi]
  ext k
  fin_cases k <;> simp

/-- The parameters `-π / 2` and `π / 2` are different points of a circle. -/
theorem not_sameParam_neg_pi_div_two {k : ℕ} (i j : Fin k) :
    ¬ SameParam i j (-(Real.pi / 2)) (Real.pi / 2) := by
  rintro ⟨_, m, hm⟩
  have hpi : -Real.pi = m * (2 * Real.pi) := by linarith
  have h1 : (-1 : ℝ) = 2 * m := by
    have := Real.pi_pos
    have h' : Real.pi * (-1) = Real.pi * (2 * m) := by linarith
    exact mul_left_cancel₀ this.ne' h'
  have h2 : (-1 : ℤ) = 2 * m := by exact_mod_cast h1
  omega

/-- The figure eight passes through the origin exactly at the zeros of the cosine. -/
theorem kinkedUnlinkDiagram_zero_apply_eq_zero_iff (n : ℕ) (t : ℝ) :
    kinkedUnlinkDiagram n 0 t = 0 ↔ Real.cos t = 0 := by
  rw [kinkedUnlinkDiagram_zero_apply]
  constructor
  · intro h
    exact congrFun (congrArg WithLp.ofLp h) 0
  · intro h
    rw [Real.sin_two_mul, h]
    ext k
    fin_cases k <;> simp

/-- The circles of the one-crossing diagram do not pass through the origin. -/
theorem kinkedUnlinkDiagram_apply_ne_zero (n : ℕ) {i : Fin (n + 1)} (hi : i ≠ 0) (t : ℝ) :
    kinkedUnlinkDiagram n i t ≠ 0 := by
  rw [kinkedUnlinkDiagram_apply, kinkedUnlink_apply_of_ne n hi]
  intro h
  have h0 : 3 * ((i : ℕ) : ℝ) + Real.cos t = 0 := by
    simpa [vertProj, unlinkCurve] using congrFun (congrArg WithLp.ofLp h) 0
  have h1 : (1 : ℝ) ≤ ((i : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h0 => hi (Fin.ext h0)
  have h3 := Real.neg_one_le_cos t
  linarith

/-- The only crossing of the one-crossing diagram is the origin. -/
theorem crossings_kinkedUnlinkDiagram (n : ℕ) : (kinkedUnlinkDiagram n).crossings = {0} := by
  ext p
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    obtain ⟨rfl, rfl, hs, -, -⟩ := kinkedUnlink_double_point n (h1.trans h2.symm) hne
    rw [← h1]
    exact (kinkedUnlinkDiagram_zero_apply_eq_zero_iff n s).2 hs
  · rintro rfl
    exact ⟨0, 0, -(Real.pi / 2), Real.pi / 2, kinkedUnlinkDiagram_neg_pi_div_two n,
      kinkedUnlinkDiagram_pi_div_two n, not_sameParam_neg_pi_div_two 0 0⟩

/-- At the crossing the branch through the parameter `π / 2` passes over. -/
theorem isOver_kinkedUnlinkDiagram (n : ℕ) : (kinkedUnlinkDiagram n).IsOver 0 (Real.pi / 2) := by
  refine ⟨0, -(Real.pi / 2), ?_, fun h => not_sameParam_neg_pi_div_two 0 0 h.symm, ?_⟩
  · exact (kinkedUnlinkDiagram_pi_div_two n).trans (kinkedUnlinkDiagram_neg_pi_div_two n).symm
  · rw [kinkedUnlink_zero_apply, kinkedUnlink_zero_apply, curlCurve_apply_two,
      curlCurve_apply_two, Real.sin_neg, Real.sin_pi_div_two]
    norm_num

/-- The velocity of the figure eight. -/
theorem deriv_kinkedUnlinkDiagram_zero (n : ℕ) (t : ℝ) :
    deriv (kinkedUnlinkDiagram n 0) t = !₂[-Real.sin t, 2 * Real.cos (2 * t)] := by
  have h : (kinkedUnlinkDiagram n 0 : ℝ → EuclideanSpace ℝ (Fin 2)) =
      fun s => vertProj (curlCurve s) := funext fun s => by
    rw [kinkedUnlinkDiagram_apply, kinkedUnlink_zero_apply]
  rw [h, deriv_vertProj_comp (contDiff_curlCurve.differentiable (by simp) t),
    vertProj_deriv_curlCurve]

/-! ### The code of the one-crossing diagram -/

/-- The code of the one-crossing diagram of the trivial link with `n + 1` components: one
crossing, whose strand through the darts `1` and `3` passes over, joined to itself by two arcs,
and `n` circles without crossings. -/
abbrev kinkCode (n : ℕ) : PD :=
  ⟨1, Example.kinkEdge, Example.kinkEdge_edge, Example.kinkEdge_ne, PD.overOfOdd (fun _ => true),
    PD.overOfOdd_rot _, n⟩

/-- The directions of the darts of the one-crossing code: the strands leave the crossing at the
darts `0` and `3`. -/
def kinkOut (d : Fin 1 × ZMod 4) : Bool := decide (d.2 = 0 ∨ d.2 = 3)

theorem kinkOut_edge : ∀ d, kinkOut (Example.kinkEdge d) = !kinkOut d := by decide

theorem kinkOut_opp : ∀ d : Fin 1 × ZMod 4, kinkOut (d.1, d.2 + 2) = !kinkOut d := by decide

/-- The orientation of the one-crossing code for which the crossing is positive. -/
def kinkOrientation (n : ℕ) : (kinkCode n).Orientation where
  out := kinkOut
  out_edge := kinkOut_edge
  out_opp := kinkOut_opp
  loopDir _ := true

/-- The parameter of the figure eight at which a dart of the one-crossing code sits: `-π / 2` for
the darts `0` and `2`, `π / 2` for the darts `1` and `3`. -/
def kinkPar (d : Fin 1 × ZMod 4) : ℝ :=
  if d.2 = 0 ∨ d.2 = 2 then -(Real.pi / 2) else Real.pi / 2

theorem kinkPar_zero (c : Fin 1) : kinkPar (c, 0) = -(Real.pi / 2) := if_pos (Or.inl rfl)

theorem kinkPar_one (c : Fin 1) : kinkPar (c, 1) = Real.pi / 2 :=
  if_neg (show ¬ ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) by decide)

theorem kinkPar_two (c : Fin 1) : kinkPar (c, 2) = -(Real.pi / 2) := if_pos (Or.inr rfl)

theorem kinkPar_three (c : Fin 1) : kinkPar (c, 3) = Real.pi / 2 :=
  if_neg (show ¬ ((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2) by decide)

theorem zmod_four_cases' (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

theorem kinkPar_opp (d : Fin 1 × ZMod 4) : kinkPar (d.1, d.2 + 2) = kinkPar d := by
  obtain ⟨c, i⟩ := d
  rcases zmod_four_cases' i with rfl | rfl | rfl | rfl
  · exact (kinkPar_two c).trans (kinkPar_zero c).symm
  · exact (kinkPar_three c).trans (kinkPar_one c).symm
  · exact (kinkPar_zero c).trans (kinkPar_two c).symm
  · exact (kinkPar_one c).trans (kinkPar_three c).symm

/-- The components of the one-crossing diagram that avoid the crossing are the `n` circles. -/
theorem natCard_kinkedUnlinkDiagram_loops (n : ℕ) :
    Nat.card {i : Fin (n + 1) //
      ∀ t, kinkedUnlinkDiagram n i t ∉ (kinkedUnlinkDiagram n).crossings} = n := by
  have h : ∀ i : Fin (n + 1),
      (∀ t, kinkedUnlinkDiagram n i t ∉ (kinkedUnlinkDiagram n).crossings) ↔ i ≠ 0 := by
    intro i
    rw [crossings_kinkedUnlinkDiagram]
    constructor
    · rintro h rfl
      exact h (Real.pi / 2) (kinkedUnlinkDiagram_pi_div_two n)
    · intro hi t
      exact kinkedUnlinkDiagram_apply_ne_zero n hi t
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_congr (finSuccAboveEquiv 0).symm,
    Nat.card_fin]

/-- The one-crossing code, with its orientation, is read off the one-crossing diagram: the darts
`0` and `2` sit at the parameter `-π / 2` of the figure eight and the darts `1` and `3` at the
parameter `π / 2`. -/
theorem isMarking_kinkCode (n : ℕ) :
    (kinkCode n).IsMarking (kinkOrientation n) (kinkedUnlinkDiagram n) (fun _ => 0) kinkPar := by
  refine ⟨fun d => ⟨rfl, kinkPar_opp d⟩, fun c => ?_, fun c => ?_, fun c => ?_, ?_, ?_, ?_⟩
  · rw [kinkPar_zero, kinkPar_one]
    exact ⟨(kinkedUnlinkDiagram_neg_pi_div_two n).trans (kinkedUnlinkDiagram_pi_div_two n).symm,
      not_sameParam_neg_pi_div_two 0 0⟩
  · rw [kinkPar_one]
    exact iff_of_true rfl (isOver_kinkedUnlinkDiagram n)
  · rw [kinkPar_zero, kinkPar_one, deriv_kinkedUnlinkDiagram_zero, deriv_kinkedUnlinkDiagram_zero]
    refine iff_of_false (show ¬ (decide ((0 : ZMod 4) = 0 ∨ (0 : ZMod 4) = 3) =
      decide ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 3)) by decide) ?_
    rw [two_mul_neg_pi_div_two, two_mul_pi_div_two]
    simp [planeDet, Real.cos_pi]
  · rw [crossings_kinkedUnlinkDiagram]
    refine ⟨fun c _ => ?_, fun c _ c' _ _ => Subsingleton.elim c c', fun p hp => ?_⟩
    · show kinkedUnlinkDiagram n 0 (kinkPar (c, 0)) ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2)))
      rw [kinkPar_zero]
      exact kinkedUnlinkDiagram_neg_pi_div_two n
    · refine ⟨0, Set.mem_univ _, ?_⟩
      show kinkedUnlinkDiagram n 0 (kinkPar (0, 0)) = p
      rw [kinkPar_zero, kinkedUnlinkDiagram_neg_pi_div_two]
      exact hp.symm
  · rintro ⟨c, i⟩ hd
    rw [crossings_kinkedUnlinkDiagram]
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    rcases zmod_four_cases' i with rfl | rfl | rfl | rfl
    · refine ⟨Real.pi, Real.pi_pos, ⟨rfl, 0, ?_⟩, fun θ hθ h0 => ?_⟩
      · show kinkPar (0, 1) - (kinkPar (0, 0) + Real.pi) = ((0 : ℤ) : ℝ) * (2 * Real.pi)
        rw [kinkPar_zero, kinkPar_one]
        push_cast
        ring
      · have h1 := (kinkedUnlinkDiagram_zero_apply_eq_zero_iff n _).1 h0
        rw [kinkPar_zero, neg_add_eq_sub, Real.cos_sub_pi_div_two] at h1
        exact (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne' h1
    · exact absurd hd (show ¬ (decide ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 3) = true) by decide)
    · exact absurd hd (show ¬ (decide ((2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 3) = true) by decide)
    · refine ⟨Real.pi, Real.pi_pos, ⟨rfl, -1, ?_⟩, fun θ hθ h0 => ?_⟩
      · show kinkPar (0, 2) - (kinkPar (0, 3) + Real.pi) = ((-1 : ℤ) : ℝ) * (2 * Real.pi)
        rw [kinkPar_two, kinkPar_three]
        push_cast
        ring
      · have h1 := (kinkedUnlinkDiagram_zero_apply_eq_zero_iff n _).1 h0
        rw [kinkPar_three, add_comm, Real.cos_add_pi_div_two] at h1
        exact (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne' (neg_eq_zero.1 h1)
  · exact (natCard_kinkedUnlinkDiagram_loops n).symm

/-- The one-crossing code is the code of the one-crossing diagram. -/
theorem presents_kinkCode (n : ℕ) :
    (kinkCode n).Presents (kinkOrientation n) (kinkedUnlinkDiagram n) :=
  ⟨_, _, isMarking_kinkCode n⟩

/-! ### The crossing changed -/

/-- The trivial link is its own mirror image, as a parametrized link. -/
theorem mirror_unlink_eq (n : ℕ) : (unlink n).mirror = unlink n := by
  ext i t j
  fin_cases j
  · rfl
  · rfl
  · show -(0 : ℝ) = 0
    exact neg_zero

/-- The one-crossing diagram with its crossing changed is a diagram of the trivial link. -/
theorem mirror_kinkedUnlinkDiagram_isDiagramOf (n : ℕ) :
    (kinkedUnlinkDiagram n).mirror.IsDiagramOf (unlink (n + 1)) := by
  have h := (kinkedUnlinkDiagram_isDiagramOf n).mirror
  rwa [mirror_unlink_eq] at h

theorem oddOver_crossingChange_kinkCode (n : ℕ) (c : Fin 1) :
    ((kinkCode n).crossingChange 0).oddOver c = false := by
  have h : ∀ c : Fin 1, (if c = 0 then !PD.overOfOdd (fun _ : Fin 1 => true) (c, (1 : ZMod 4))
      else PD.overOfOdd (fun _ : Fin 1 => true) (c, 1)) = false := by decide
  exact h c

/-- The one-crossing code with its crossing changed is read off the one-crossing diagram with its
crossing changed, with the same directions. -/
theorem isMarking_crossingChange_kinkCode (n : ℕ) :
    ((kinkCode n).crossingChange 0).IsMarking ((kinkOrientation n).crossingChange 0)
      (kinkedUnlinkDiagram n).mirror (fun _ => 0) kinkPar := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := isMarking_kinkCode n
  refine ⟨h1, h2, fun (c : Fin 1) => ?_, h4, h5, h6, h7⟩
  show ((kinkCode n).crossingChange 0).oddOver c = true ↔
    (kinkedUnlinkDiagram n).mirror.IsOver 0 (kinkPar (c, 1))
  rw [kinkPar_one, oddOver_crossingChange_kinkCode]
  exact iff_of_false (by simp) fun h => h.2 (isOver_kinkedUnlinkDiagram n)

/-! ### Codes without crossings -/

/-- A code without crossings is the code of every plane diagram without crossings that has as
many components as the code has circles. -/
theorem PD.presents_of_numCrossings_eq_zero {k : ℕ} (P : PD) (o : P.Orientation)
    (D : PlaneDiagram k) (hP : P.numCrossings = 0) (hl : P.loops = k) (hD : D.crossings = ∅) :
    P.Presents o D := by
  have : IsEmpty P.Crossing := by
    rw [PD.Crossing, hP]
    infer_instance
  refine ⟨fun d => isEmptyElim d.1, fun d => isEmptyElim d.1, fun d => isEmptyElim d.1,
    fun c => isEmptyElim c, fun c => isEmptyElim c, fun c => isEmptyElim c, ?_,
    fun d => isEmptyElim d.1, ?_⟩
  · rw [hD]
    exact ⟨fun c _ => isEmptyElim c, fun c _ => isEmptyElim c,
      fun p hp => absurd hp (Set.notMem_empty p)⟩
  · rw [hl, hD]
    simp

/-! ### The skein triple -/

theorem sign_kinkCode (n : ℕ) : (kinkCode n).sign (kinkOrientation n) 0 = 1 := by
  have h : (if ((kinkOut ((0 : Fin 1), (0 : ZMod 4)) == kinkOut ((0 : Fin 1), (1 : ZMod 4))) !=
      PD.overOfOdd (fun _ : Fin 1 => true) ((0 : Fin 1), (1 : ZMod 4))) then (1 : ℤ) else -1) =
      1 := by
    decide
  exact h

theorem orientedState_kinkCode (n : ℕ) :
    (kinkCode n).orientedState (kinkOrientation n) 0 = false := by
  have h : ((kinkOut ((0 : Fin 1), (0 : ZMod 4)) == kinkOut ((0 : Fin 1), (1 : ZMod 4))) ==
      PD.overOfOdd (fun _ : Fin 1 => true) ((0 : Fin 1), (1 : ZMod 4))) = false := by decide
  exact h

theorem resolveLoops_kinkCode (n : ℕ) : (kinkCode n).resolveLoops 0 false = 2 := by
  have h : (kinkCode 0).resolveLoops 0 false = 2 := by decide
  exact h

/-- **The kink triple.**  The one-crossing diagram of the trivial link with `n + 1` components,
the same diagram with its crossing changed, and the diagram without crossings of the trivial link
with `n + 2` components form a skein triple of diagrams. -/
theorem exists_isSkeinTriple_unlink (n : ℕ) :
    ∃ P M Z : Σ D : PD, D.Orientation, PD.IsSkeinTriple P M Z ∧
      P.1.IsDiagramOfSphere P.2 (unlink (n + 1)).toSphere ∧
      M.1.IsDiagramOfSphere M.2 (unlink (n + 1)).toSphere ∧
      Z.1.IsDiagramOfSphere Z.2 (unlink (n + 2)).toSphere := by
  have hZ : ∀ o' : ((kinkCode n).resolve 0
      ((kinkCode n).orientedState (kinkOrientation n) 0)).Orientation,
      ((kinkCode n).resolve 0 ((kinkCode n).orientedState (kinkOrientation n) 0)).IsDiagramOfSphere
        o' (unlink (n + 2)).toSphere := by
    intro o'
    obtain ⟨D, hD, hc⟩ := exists_isDiagramOf_unlink_crossingNumber_eq_zero (n + 2)
    refine ⟨unlink (n + 2), Link.IsotopicB.refl _, D,
      PD.presents_of_numCrossings_eq_zero _ _ D rfl ?_ (D.crossingNumber_eq_zero_iff.1 hc), hD⟩
    rw [orientedState_kinkCode]
    show n + (kinkCode n).resolveLoops 0 false = n + 2
    rw [resolveLoops_kinkCode]
  have hl : ((kinkCode n).resolve 0 ((kinkCode n).orientedState (kinkOrientation n) 0)).loops =
      n + 2 := by
    rw [orientedState_kinkCode]
    show n + (kinkCode n).resolveLoops 0 false = n + 2
    rw [resolveLoops_kinkCode]
  refine ⟨⟨kinkCode n, kinkOrientation n⟩,
    ⟨(kinkCode n).crossingChange 0, (kinkOrientation n).crossingChange 0⟩,
    ⟨(kinkCode n).resolve 0 ((kinkCode n).orientedState (kinkOrientation n) 0),
      ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun i => decide (i.1 ≤ n)⟩⟩,
    ⟨0, sign_kinkCode n, rfl, _, ⟨fun x => x.1.elim0,
      fun i hi _ => decide_eq_true (Nat.le_of_lt hi), fun j hj => ?_⟩, rfl⟩, ?_, ?_, hZ _⟩
  · have hj' : j = 0 ∨ j = 1 := by
      have h2 : n + j < n + 2 := hl ▸ hj
      omega
    rcases hj' with rfl | rfl
    · exact (decide_eq_true (Nat.le_refl n)).trans (Eq.symm rfl)
    · exact (decide_eq_false (Nat.not_succ_le_self n)).trans (Eq.symm rfl)
  · exact ⟨unlink (n + 1), Link.IsotopicB.refl _, kinkedUnlinkDiagram n, presents_kinkCode n,
      kinkedUnlinkDiagram_isDiagramOf n⟩
  · exact ⟨unlink (n + 1), Link.IsotopicB.refl _, (kinkedUnlinkDiagram n).mirror,
      ⟨_, _, isMarking_crossingChange_kinkCode n⟩, mirror_kinkedUnlinkDiagram_isDiagramOf n⟩

end Diagram

namespace Diagram

namespace PD

/-- A diagram with a crossing smoothed has at least one component. -/
theorem numComponents_resolve_pos (D : PD) (c : D.Crossing) (b : Bool) :
    0 < (D.resolve c b).numComponentsB := by
  by_contra h0
  obtain ⟨hc, hl⟩ := (numComponents_eq_zero_iff _).1 (Nat.eq_zero_of_not_pos h0)
  have h1 := D.numCircles_resolve c (fun _ => b)
  have h2 := D.one_le_numCircles_of_crossing (fun _ => b) c
  have h3 : (D.resolve c b).numCircles (fun x => (fun _ : D.Crossing => b) (skip c x)) =
      (D.resolve c b).loops := by
    have hE : IsEmpty (D.resolve c b).Dart := ⟨fun d => by have := d.1.2; omega⟩
    have hQ : IsEmpty (Quotient (StateCircles.circleSetoid (D.resolve c b).edge
        ((D.resolve c b).smooth fun x => (fun _ : D.Crossing => b) (skip c x)))) :=
      ⟨fun q => Quotient.inductionOn q fun d => hE.false d⟩
    rw [numCircles_eq]
    unfold StateCircles.numCircles
    rw [Nat.card_of_isEmpty, zero_add]
  rw [h3, hl] at h1
  omega

/-- The third diagram of a skein triple of diagrams has at least one component. -/
theorem IsSkeinTriple.numComponents_pos {P M Z : Σ D : PD, D.Orientation}
    (h : IsSkeinTriple P M Z) : 0 < Z.1.numComponentsB := by
  obtain ⟨c, -, -, o', -, rfl⟩ := h
  exact numComponents_resolve_pos _ _ _

end PD

end Diagram

namespace Diagram

namespace PD

open scoped Manifold

/-! ### Diagrams of links in the 3-sphere -/

/-- A diagram of a link in the 3-sphere is a diagram of every equivalent oriented link. -/
theorem IsDiagramOfSphere.of_equivalent {k : ℕ} {P : PD} {o : P.Orientation}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) (hK : K.Equivalent K') : P.IsDiagramOfSphere o K' := by
  obtain ⟨σ, hσ⟩ := hK
  obtain ⟨L, h1, h2⟩ := h
  exact IsDiagramOfSphere.of_isotopic ⟨L.reindex σ, h1.reindex σ, h2.reindex σ⟩ hσ

/-- A code without crossings is a diagram of the trivial link with as many components as the code
has circles, whatever the directions of the circles. -/
theorem isDiagramOfSphere_unlink_of_numCrossings_eq_zero (P : PD) (o : P.Orientation)
    (hP : P.numCrossings = 0) :
    P.IsDiagramOfSphere o (Knot.unlink P.loops).toSphere := by
  obtain ⟨D, hD, hc⟩ := Knot.exists_isDiagramOf_unlink_crossingNumber_eq_zero P.loops
  exact ⟨Knot.unlink P.loops, Knot.Link.IsotopicB.refl _, D,
    PD.presents_of_numCrossings_eq_zero _ _ D hP rfl (D.crossingNumber_eq_zero_iff.1 hc), hD⟩

/-! ### Linking numbers of a skein triple -/

/-- A crossing change lowers the sum of the signs of the crossings between different components
by twice the sign of the crossing, if the crossing lies on two components, and keeps it
otherwise. -/
theorem mixedSign_crossingChange (P : PD) (o : P.Orientation) (c : P.Crossing)
    [DecidablePred fun v : P.Crossing => StateCircles.circleSetoid P.edge P.opp (v, 0) (v, 1)] :
    (∑ v : P.Crossing,
        if StateCircles.circleSetoid P.edge P.opp (v, 0) (v, 1) then 0 else P.sign o v) -
      (∑ v : P.Crossing,
        if StateCircles.circleSetoid P.edge P.opp (v, 0) (v, 1) then 0
          else (P.crossingChange c).sign (o.crossingChange c) v) =
      if StateCircles.circleSetoid P.edge P.opp (c, 0) (c, 1) then 0 else 2 * P.sign o c := by
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single c]
  · by_cases hc : StateCircles.circleSetoid P.edge P.opp (c, 0) (c, 1)
    · rw [if_pos hc, if_pos hc, if_pos hc, sub_zero]
    · rw [if_neg hc, if_neg hc, if_neg hc, sign_crossingChange_self]
      ring
  · intro v _ hv
    rw [sign_crossingChange_of_ne P o hv, sub_self]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- In a skein triple of diagrams of links in `ℝ³`, the total linking number of the first link
exceeds that of the second by `1` if the crossing lies on two components, and is equal to it if
the crossing lies on one component. -/
theorem IsSkeinTriple.totalLinkingNumber_sub {n : ℕ} {X M Z : Σ D : PD, D.Orientation}
    (h : IsSkeinTriple X M Z)
    {Lp Lm : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hp : X.1.IsDiagramOf X.2 Lp)
    (hm : M.1.IsDiagramOf M.2 Lm) :
    Lp.totalLinkingNumber - Lm.totalLinkingNumber = 0 ∨
      Lp.totalLinkingNumber - Lm.totalLinkingNumber = 1 := by
  classical
  obtain ⟨P, o⟩ := X
  obtain ⟨c, hc, rfl, -⟩ := h
  have h1 := hp.sum_sign_mixed_eq
  have h2 := hm.sum_sign_mixed_eq
  have h3 := mixedSign_crossingChange P o c
  have h4 : (∑ v : P.Crossing,
      if StateCircles.circleSetoid P.edge P.opp (v, 0) (v, 1) then 0
        else (P.crossingChange c).sign (o.crossingChange c) v) = 2 * Lm.totalLinkingNumber := by
    rw [← h2]
    rfl
  rw [h1, h4, hc] at h3
  by_cases hmix : StateCircles.circleSetoid P.edge P.opp (c, 0) (c, 1)
  · rw [if_pos hmix] at h3
    left
    omega
  · rw [if_neg hmix] at h3
    right
    omega

end PD

end Diagram
