/-
Continuous angles of the tangent of a plane curve; the round circle and the curl.
-/
import Canon.Lemmas.Diagram.SelfCrossings
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Diagram.PlaneSymmetry
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The angle of the tangent of a plane curve

A plane curve with nowhere vanishing velocity has at most one continuous angle of its velocity
with a prescribed value at one parameter (`Diagram.angle_unique`).  The file computes this angle
for the round circle `t ↦ (cos t, sin t)`, where it is `t + π / 2`, and for the figure eight
`t ↦ (cos t, sin 2t)` of the curl, where it is `Knot.curlAngle`; it locates the two passages of
the figure eight through its crossing, and it shows that a knot diagram is determined by these
curves and, for the figure eight, by the choice of the overcrossing
(`Diagram.PlaneDiagram.eq_roundCircle`, `Knot.eq_curlDiagram`, `Knot.eq_mirror_curlDiagram`).
Everything is stated with the notions of `Canon.Diagram.Plane` alone.
-/

namespace Diagram

open Real

/-- Two continuous real functions with the same cosine and the same sine everywhere differ by a
constant. -/
theorem sub_eq_sub_of_cos_eq_of_sin_eq {θ θ' : ℝ → ℝ} (hθ : Continuous θ) (hθ' : Continuous θ')
    (hc : ∀ t, cos (θ t) = cos (θ' t)) (hs : ∀ t, sin (θ t) = sin (θ' t)) (t u : ℝ) :
    θ t - θ' t = θ u - θ' u := by
  choose k hk using fun t => Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (hc t) (hs t)
  have hpi : (2 * π) ≠ 0 := by positivity
  have hkc : Continuous fun t => (k t : ℝ) := by
    have : (fun t => (k t : ℝ)) = fun t => (θ t - θ' t) / (2 * π) := by
      funext t
      rw [hk t, mul_div_assoc, div_self hpi, mul_one]
    rw [this]
    exact (hθ.sub hθ').div_const _
  have hkc' : Continuous k := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hkc
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace ℝ) hkc' (x := t) (y := u)
  rw [hk t, hk u, this]

/-- An angle of `[0, 2π)` is determined by its cosine and its sine. -/
theorem eq_of_cos_eq_of_sin_eq_of_mem_Ico {x y : ℝ} (hx : x ∈ Set.Ico 0 (2 * π))
    (hy : y ∈ Set.Ico 0 (2 * π)) (hc : cos x = cos y) (hs : sin x = sin y) : x = y := by
  obtain ⟨k, hk⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq hc hs
  have hpos := Real.pi_pos
  have h1 : (k : ℝ) * (2 * π) < 1 * (2 * π) := by
    have := hx.2
    have := hy.1
    linarith
  have h2 : (-1 : ℝ) * (2 * π) < k * (2 * π) := by
    have := hx.1
    have := hy.2
    linarith
  have h3 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h1 (by positivity)
  have h4 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right h2 (by positivity)
  have h5 : k < 1 := by exact_mod_cast h3
  have h6 : -1 < k := by exact_mod_cast h4
  have h7 : k = 0 := by omega
  rw [h7] at hk
  simp at hk
  linarith

/-- A nonzero multiple of the unit vector of angle `a` determines its cosine and its sine. -/
theorem cos_sin_eq_of_smul_eq {r a b : ℝ} (hr : r ≠ 0)
    (h : r • (!₂[cos a, sin a] : EuclideanSpace ℝ (Fin 2)) = r • !₂[cos b, sin b]) :
    cos a = cos b ∧ sin a = sin b := by
  have h' := smul_right_injective _ hr h
  exact ⟨by simpa using congrFun (congrArg WithLp.ofLp h') 0,
    by simpa using congrFun (congrArg WithLp.ofLp h') 1⟩

/-- A plane curve with nowhere vanishing velocity has at most one continuous angle of its
velocity whose value at a given parameter lies in `[0, 2π)`. -/
theorem angle_unique {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ∀ t, deriv γ t ≠ 0)
    {θ θ' : ℝ → ℝ} (hθ : Continuous θ) (hθ' : Continuous θ')
    (h : ∀ t, deriv γ t = ‖deriv γ t‖ • !₂[cos (θ t), sin (θ t)])
    (h' : ∀ t, deriv γ t = ‖deriv γ t‖ • !₂[cos (θ' t), sin (θ' t)]) {b : ℝ}
    (hb : θ b ∈ Set.Ico 0 (2 * π)) (hb' : θ' b ∈ Set.Ico 0 (2 * π)) : θ = θ' := by
  have hcs : ∀ t, cos (θ t) = cos (θ' t) ∧ sin (θ t) = sin (θ' t) := fun t =>
    cos_sin_eq_of_smul_eq (norm_ne_zero_iff.2 (hγ t)) ((h t).symm.trans (h' t))
  have h0 : θ b = θ' b := eq_of_cos_eq_of_sin_eq_of_mem_Ico hb hb' (hcs b).1 (hcs b).2
  funext t
  have := sub_eq_sub_of_cos_eq_of_sin_eq hθ hθ' (fun t => (hcs t).1) (fun t => (hcs t).2) t b
  linarith

/-- The velocity of the round circle at `t` is `(-sin t, cos t)`. -/
theorem deriv_roundCircle (i : Fin 1) (t : ℝ) :
    deriv (roundCircle i) t = !₂[-sin t, cos t] := by
  have hdiff : DifferentiableAt ℝ (Knot.unknot i) t :=
    (Knot.unknot.contDiff i).differentiable (by simp) t
  have h := deriv_vertProj_comp hdiff
  rw [deriv_unknot] at h
  have h2 : roundCircle i = fun t => vertProj (Knot.unknot i t) :=
    funext fun t => roundCircle_isProjectionOf_unknot.1 i t
  rw [h2]
  rw [h]
  simp [vertProj]

/-- The velocity of the round circle is the unit vector of angle `t + π / 2`. -/
theorem deriv_roundCircle_eq_smul (i : Fin 1) (t : ℝ) :
    deriv (roundCircle i) t =
      ‖deriv (roundCircle i) t‖ • !₂[cos (t + π / 2), sin (t + π / 2)] := by
  have hn : ‖deriv (roundCircle i) t‖ = 1 := by
    rw [deriv_roundCircle, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  rw [hn, one_smul, deriv_roundCircle, cos_add_pi_div_two, sin_add_pi_div_two]

namespace PlaneDiagram

/-- Diagrams with the same curves have the same crossings. -/
theorem crossings_congr {n : ℕ} {D D' : PlaneDiagram n} (h : ∀ i t, D i t = D' i t) :
    D.crossings = D'.crossings := by
  ext p
  simp only [crossings, Set.mem_ofPred_eq, h]

/-- A knot diagram whose curve is the round circle `t ↦ (cos t, sin t)` is the diagram
`Diagram.roundCircle`. -/
theorem eq_roundCircle (D : PlaneDiagram 1) (hD : ∀ t, D 0 t = !₂[cos t, sin t]) :
    D = roundCircle := by
  have hfun : ∀ i t, D i t = roundCircle i t := fun i t => by
    rw [Subsingleton.elim i 0, hD, roundCircle_apply]
  have hc : D.crossings = ∅ := (crossings_congr hfun).trans crossings_roundCircle
  refine ext hfun fun i t => ?_
  exact iff_of_false (D.not_over_of_crossings_eq_empty hc i t)
    (roundCircle.not_over_of_crossings_eq_empty crossings_roundCircle i t)

end PlaneDiagram

end Diagram

namespace Knot

open Real Diagram

/-- A continuous angle of the velocity `(-sin t, 2 cos 2t)` of the diagram of the curl: the
velocity is `i (2 cos 2t + i sin t)` as a complex number, and `2 cos 2t + i sin t` never lies on
the negative real axis. -/
noncomputable def curlAngle (t : ℝ) : ℝ := π / 2 + Complex.arg ⟨2 * cos (2 * t), sin t⟩

/-- The complex number `2 cos 2t + i sin t` never lies on the closed negative real axis. -/
theorem curlAngle_mem_slitPlane (t : ℝ) :
    (⟨2 * cos (2 * t), sin t⟩ : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : sin t = 0
  · left
    show 0 < 2 * cos (2 * t)
    rw [cos_two_mul']
    nlinarith [sin_sq_add_cos_sq t]
  · exact Or.inr h

/-- The angle of the velocity of the curl is continuous. -/
theorem continuous_curlAngle : Continuous curlAngle := by
  refine continuous_const.add (continuous_iff_continuousAt.2 fun t => ?_)
  have hc : Continuous fun t : ℝ => Complex.equivRealProdCLM.symm (2 * cos (2 * t), sin t) := by
    fun_prop
  have he : ∀ t : ℝ, Complex.equivRealProdCLM.symm (2 * cos (2 * t), sin t) =
      (⟨2 * cos (2 * t), sin t⟩ : ℂ) := fun t => by
    apply Complex.ext <;> simp
  have hc' : ContinuousAt (fun t : ℝ => (⟨2 * cos (2 * t), sin t⟩ : ℂ)) t := by
    simp only [← he]
    exact hc.continuousAt
  exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (curlAngle_mem_slitPlane t))
    hc'

/-- The velocity of the diagram of the curl is a positive multiple of the unit vector of angle
`curlAngle t`. -/
theorem deriv_curlDiagram_eq_smul (i : Fin 1) (t : ℝ) :
    deriv (curlDiagram i) t =
      ‖deriv (curlDiagram i) t‖ • !₂[cos (curlAngle t), sin (curlAngle t)] := by
  have hz0 := Complex.slitPlane_ne_zero (curlAngle_mem_slitPlane t)
  rw [curlAngle, cos_add, sin_add, cos_pi_div_two, sin_pi_div_two, Complex.cos_arg hz0,
    Complex.sin_arg]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟨2 * cos (2 * t), sin t⟩ := ⟨_, rfl⟩
  rw [← hz] at hz0 ⊢
  have hre : 2 * cos (2 * t) = z.re := by rw [hz]
  have him : sin t = z.im := by rw [hz]
  have hn : ‖deriv (curlDiagram i) t‖ = ‖z‖ := by
    rw [deriv_curlDiagram, EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq, hre, him]
    congr 1
    simp [Fin.sum_univ_two]
    ring
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
  rw [hn, deriv_curlDiagram, hre, him]
  ext k
  fin_cases k
  · simp
    field_simp
  · simp
    field_simp

/-- At the parameter `0` the curl goes straight up. -/
theorem curlAngle_zero : curlAngle 0 = π / 2 := by
  have : (⟨2 * cos (2 * 0), sin 0⟩ : ℂ) = ((2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [curlAngle, this, Complex.arg_ofReal_of_nonneg (by norm_num), add_zero]

/-- The angle of the velocity of the curl has period `2π`: the curl has Whitney degree `0`. -/
theorem curlAngle_add_two_pi (t : ℝ) : curlAngle (t + 2 * π) = curlAngle t := by
  have h : 2 * (t + 2 * π) = 2 * t + 2 * π + 2 * π := by ring
  rw [curlAngle, curlAngle, h, cos_add_two_pi, cos_add_two_pi, sin_add_two_pi]

/-- At the parameter `π / 2` the tangent of the curl has made one half-turn. -/
theorem floor_curlAngle_pi_div_two : ⌊curlAngle (π / 2) / π⌋ = 1 := by
  have hz : (⟨2 * cos (2 * (π / 2)), sin (π / 2)⟩ : ℂ) = ⟨-2, 1⟩ := by
    have : 2 * (π / 2) = π := by ring
    rw [this, cos_pi, sin_pi_div_two]
    norm_num
  have h1 : π / 2 < Complex.arg ⟨-2, 1⟩ := by
    rw [← not_le, Complex.arg_le_pi_div_two_iff]
    norm_num
  have h2 : Complex.arg ⟨-2, 1⟩ ≤ π := Complex.arg_le_pi _
  have hpos := pi_pos
  rw [curlAngle, hz, Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hpos]
    push_cast
    linarith
  · rw [div_lt_iff₀ hpos]
    push_cast
    linarith

/-- At the parameter `3π / 2` the tangent of the curl has made one half-turn backwards. -/
theorem floor_curlAngle_three_pi_div_two : ⌊curlAngle (3 * π / 2) / π⌋ = -1 := by
  have hz : (⟨2 * cos (2 * (3 * π / 2)), sin (3 * π / 2)⟩ : ℂ) = ⟨-2, -1⟩ := by
    have h1 : 2 * (3 * π / 2) = π + 2 * π := by ring
    have h2 : 3 * π / 2 = π / 2 + π := by ring
    rw [h1, cos_add_two_pi, cos_pi, h2, sin_add_pi, sin_pi_div_two]
    norm_num
  have h1 : Complex.arg ⟨-2, -1⟩ < -(π / 2) := by
    rw [← not_le, Complex.neg_pi_div_two_le_arg_iff]
    norm_num
  have h2 : -π < Complex.arg ⟨-2, -1⟩ := Complex.neg_pi_lt_arg _
  have hpos := pi_pos
  rw [curlAngle, hz, Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hpos]
    push_cast
    linarith
  · rw [div_lt_iff₀ hpos]
    push_cast
    linarith

/-- The diagram of the curl passes through the origin at the parameter `3π / 2`. -/
theorem curlDiagram_three_pi_div_two : curlDiagram 0 (3 * π / 2) = 0 := by
  have h : 3 * π / 2 = -(π / 2) + 2 * π := by ring
  rw [h, curlDiagram.periodic 0, curlDiagram_neg_pi_div_two]

/-- The branch of the diagram of the curl through the parameter `3π / 2` is the
undercrossing. -/
theorem curlDiagram_not_isOver_three_pi_div_two : ¬ curlDiagram.IsOver 0 (3 * π / 2) := by
  have h : 3 * π / 2 = -(π / 2) + 2 * π := by ring
  rw [h, curlDiagram.isOver_periodic]
  exact curlDiagram_not_isOver_neg_pi_div_two

/-- Within one period from `0`, the diagram of the curl passes through its crossing exactly at
the parameters `π / 2` and `3π / 2`. -/
theorem curlDiagram_eq_zero_iff {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 2 * π) :
    curlDiagram 0 u = 0 ↔ u = π / 2 ∨ u = 3 * π / 2 := by
  constructor
  · intro h
    have hv : vertProj (curl 0 u) = 0 := h
    rw [vertProj_curl] at hv
    have hc : cos u = 0 := by simpa using congrFun (congrArg WithLp.ofLp hv) 0
    obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 hc
    have hn := hn.symm
    have hpos := pi_pos
    have hn1 : (-1 : ℝ) < 2 * n + 1 := by
      by_contra hcon
      rw [not_lt] at hcon
      have : (2 * (n : ℝ) + 1) * π / 2 ≤ -1 * π / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hcon hpos.le
      linarith
    have hn2 : 2 * (n : ℝ) + 1 < 4 := by
      by_contra hcon
      rw [not_lt] at hcon
      have : 4 * π / 2 ≤ (2 * (n : ℝ) + 1) * π / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hcon hpos.le
      linarith
    have hn1' : -1 < 2 * n + 1 := by exact_mod_cast hn1
    have hn2' : 2 * n + 1 < 4 := by exact_mod_cast hn2
    have hn3 : n = 0 ∨ n = 1 := by omega
    rcases hn3 with rfl | rfl
    · left
      rw [← hn]
      push_cast
      ring
    · right
      rw [← hn]
      push_cast
      ring
  · rintro (rfl | rfl)
    · exact curlDiagram_pi_div_two
    · exact curlDiagram_three_pi_div_two

/-- Every continuous angle of the velocity of the diagram of the curl is `Knot.curlAngle` up to
a constant multiple of `2π`. -/
theorem exists_eq_curlAngle_add {θ : ℝ → ℝ} (hθ : Continuous θ)
    (h : ∀ t, deriv (curlDiagram 0) t =
      ‖deriv (curlDiagram 0) t‖ • !₂[cos (θ t), sin (θ t)]) :
    ∃ k : ℤ, ∀ t, θ t = curlAngle t + k * (2 * π) := by
  have hcs : ∀ t, cos (θ t) = cos (curlAngle t) ∧ sin (θ t) = sin (curlAngle t) := fun t =>
    cos_sin_eq_of_smul_eq (norm_ne_zero_iff.2 (curlDiagram.deriv_ne_zero 0 t))
      ((h t).symm.trans (deriv_curlDiagram_eq_smul 0 t))
  obtain ⟨k, hk⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq (hcs 0).1 (hcs 0).2
  refine ⟨k, fun t => ?_⟩
  have := sub_eq_sub_of_cos_eq_of_sin_eq hθ continuous_curlAngle (fun t => (hcs t).1)
    (fun t => (hcs t).2) t 0
  linarith

/-- Adding `k` full turns to an angle adds `2k` to its number of half-turns. -/
theorem floor_add_int_mul_two_pi_div_pi (x : ℝ) (k : ℤ) :
    ⌊(x + k * (2 * π)) / π⌋ = ⌊x / π⌋ + 2 * k := by
  have h : (x + k * (2 * π)) / π = x / π + ((2 * k : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [h, Int.floor_add_intCast]

/-- Within one period from `0`, the parameters at which the diagram of the curl passes through a
crossing are `π / 2` and `3π / 2`. -/
theorem curlDiagram_mem_crossings_iff (u : ℝ) :
    (0 ≤ u ∧ u < 0 + 2 * π ∧ curlDiagram 0 u ∈ curlDiagram.crossings) ↔
      u = π / 2 ∨ u = 3 * π / 2 := by
  have hpi := pi_pos
  rw [crossings_curlDiagram, zero_add, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact (curlDiagram_eq_zero_iff h0 h1).1 h2
  · rintro (rfl | rfl)
    · exact ⟨by positivity, by linarith, curlDiagram_pi_div_two⟩
    · exact ⟨by positivity, by linarith, curlDiagram_three_pi_div_two⟩

/-- The increasing list of the parameters of `[0, 2π)` at which the diagram of the curl passes
through a crossing is `[π / 2, 3π / 2]`. -/
theorem eq_of_pairwise_lt_of_mem_iff {par : List ℝ} (hs : par.Pairwise (· < ·))
    (hm : ∀ u, u ∈ par ↔ 0 ≤ u ∧ u < 0 + 2 * π ∧ curlDiagram 0 u ∈ curlDiagram.crossings) :
    par = [π / 2, 3 * π / 2] := by
  have hpi := pi_pos
  have hs' : [π / 2, 3 * π / 2].Pairwise (· < ·) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      false_imp_iff, implies_true, List.Pairwise.nil, and_true]
    linarith
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h1 (lt_asymm h2)) hs hs'
    ((List.perm_ext_iff_of_nodup hs.nodup hs'.nodup).2 fun u => ?_)
  rw [hm, curlDiagram_mem_crossings_iff]
  simp

/-- The points of the diagram of the curl. -/
theorem curlDiagram_apply (i : Fin 1) (t : ℝ) : curlDiagram i t = !₂[cos t, sin (2 * t)] :=
  vertProj_curl i t

/-- On a knot diagram drawn on the figure eight `t ↦ (cos t, sin 2t)` whose branch through the
parameter `π / 2` is the overcrossing, the overcrossing parameters are those of `π / 2`. -/
theorem isOver_iff_of_figureEight (E : PlaneDiagram 1)
    (hE : ∀ t, E 0 t = !₂[cos t, sin (2 * t)]) (ho : E.IsOver 0 (π / 2)) (t : ℝ) :
    E.IsOver 0 t ↔ SameParam (0 : Fin 1) 0 t (π / 2) := by
  have hEc : ∀ (i : Fin 1) (t : ℝ), E i t = vertProj (curl i t) := fun i t => by
    rw [Subsingleton.elim i 0, hE, vertProj_curl]
  constructor
  · intro h
    obtain ⟨j, u, hju, hne⟩ := E.isOver_crossing h
    rw [hEc, hEc] at hju
    obtain ⟨hc, -, -⟩ := curl_double_point hju hne
    have hs : sin t = 1 ∨ sin t = -1 := by
      have h1 := sin_sq_add_cos_sq t
      rw [hc] at h1
      have h2 : (sin t - 1) * (sin t + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hs with hs | hs
    · exact ⟨rfl, exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [hc, cos_pi_div_two])
        (by rw [hs, sin_pi_div_two])⟩
    · exfalso
      have hsp : SameParam (0 : Fin 1) 0 t (-(π / 2)) :=
        ⟨rfl, exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [hc, cos_neg, cos_pi_div_two])
          (by rw [hs, sin_neg, sin_pi_div_two])⟩
      have h' : E.IsOver 0 (-(π / 2)) := (E.over_iff_of_sameParam hsp).1 h
      have heq : E 0 (π / 2) = E 0 (-(π / 2)) := by
        rw [hEc, hEc]
        exact curlDiagram_pi_div_two.trans curlDiagram_neg_pi_div_two.symm
      exact (E.isOver_xor heq (not_sameParam_pi_div_two 0 0)).1 ho h'
  · intro h
    exact (E.over_iff_of_sameParam h).2 ho

/-- A knot diagram drawn on the figure eight `t ↦ (cos t, sin 2t)` whose branch through the
parameter `π / 2` is the overcrossing is the diagram of the curl. -/
theorem eq_curlDiagram (D : PlaneDiagram 1) (hD : ∀ t, D 0 t = !₂[cos t, sin (2 * t)])
    (ho : D.IsOver 0 (π / 2)) : D = curlDiagram := by
  refine PlaneDiagram.ext (fun i t => ?_) fun i t => ?_
  · rw [Subsingleton.elim i 0, hD, curlDiagram_apply]
  · rw [Subsingleton.elim i 0, isOver_iff_of_figureEight D hD ho,
      isOver_iff_of_figureEight curlDiagram (curlDiagram_apply 0) curlDiagram_isOver_pi_div_two]

/-- A knot diagram drawn on the figure eight `t ↦ (cos t, sin 2t)` whose branch through the
parameter `π / 2` is the undercrossing is the mirror image of the diagram of the curl. -/
theorem eq_mirror_curlDiagram (D : PlaneDiagram 1) (hD : ∀ t, D 0 t = !₂[cos t, sin (2 * t)])
    (ho : ¬ D.IsOver 0 (π / 2)) : D = curlDiagram.mirror := by
  have heq : D 0 (π / 2) = D 0 (-(π / 2)) := by
    rw [hD, hD, ← curlDiagram_apply 0, ← curlDiagram_apply 0]
    exact curlDiagram_pi_div_two.trans curlDiagram_neg_pi_div_two.symm
  have h1 : D.mirror = curlDiagram :=
    eq_curlDiagram D.mirror hD ⟨⟨0, -(π / 2), heq, not_sameParam_pi_div_two 0 0⟩, ho⟩
  rw [← h1, PlaneDiagram.mirror_mirror]

end Knot
