/-
The twist flows of the five curves of a genus two surface as analytic flows of tuples of matrices.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.Propagation
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Twist flows in the matrix space

Let `x = (A, B, C, D)` be four elements of a real Banach algebra with involution, the values of the
standard generators of two handles in a unitary representation.  The five curves are `A`, `B`,
`C`, `D` and `y = B⋆ C D C⋆`.  The twist along `y` by `u` is `(A u, u⋆ B u, u⋆ C, D)`, which keeps
`[A, B] [C, D]` and the other handles; it fixes `C⋆ B⋆ C D`, which is conjugate to `y` by `C`.
With analytic fields `F w` of skew elements the twists by `exp (t • f L (F w k) f⋆)`, `k` the value
fixed and `f` the conjugator, are flows, analytic in time and point on the whole space.  Where the
fields give a logarithm of the value the Dehn twist is the move of a word, so it keeps the closure
of an orbit on which an analytic condition singling out such values is somewhere met; then every
product of Dehn twists does.

## Main definitions

* `Goldman.CompactErgodicity.Orbit.curve`, `Goldman.CompactErgodicity.Orbit.frame`,
  `Goldman.CompactErgodicity.Orbit.twistBy`, `Goldman.CompactErgodicity.Orbit.twistFlow`

## Main results

* `Goldman.CompactErgodicity.Orbit.analyticOnNhd_twistFlow`
* `Goldman.CompactErgodicity.Orbit.foldr_dehnTwist_mem_closure`
-/

open Filter Set NormedSpace
open scoped Topology

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {M : Type*} [NormedRing M] [StarRing M]

/-- The values kept by the twists along the five curves. -/
def curve (i : Fin 5) (x : Fin 4 → M) : M :=
  ![x 0, x 1, x 2, x 3, star (x 2) * star (x 1) * x 2 * x 3] i

/-- The elements conjugating the kept values to the values of the curves. -/
def frame (i : Fin 5) (x : Fin 4 → M) : M :=
  ![1, 1, 1, 1, x 2] i

/-- The twist along the `i`-th curve by an element. -/
def twistBy (i : Fin 5) (u : M) (x : Fin 4 → M) : Fin 4 → M :=
  ![![x 0, x 1 * u, x 2, x 3], ![x 0 * u, x 1, x 2, x 3], ![x 0, x 1, x 2, x 3 * u],
    ![x 0, x 1, x 2 * u, x 3], ![x 0 * u, star u * x 1 * u, star u * x 2, x 3]] i

theorem twistBy_one (i : Fin 5) (x : Fin 4 → M) : twistBy i 1 x = x := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [twistBy]

theorem mul_cancel_of_unitary {u : M} (hu : u ∈ unitary M) (a : M) : u * (star u * a) = a := by
  rw [← mul_assoc, Unitary.mul_star_self_of_mem hu, one_mul]

/-- A twist by a unitary keeps the value of its curve. -/
theorem curve_twistBy (i : Fin 5) {u : M} (hu : u ∈ unitary M) (x : Fin 4 → M) :
    curve i (twistBy i u x) = curve i x := by
  fin_cases i <;> simp [twistBy, curve, star_mul, mul_assoc, mul_cancel_of_unitary hu]

/-- A twist by a unitary commuting with a conjugate of a kept element keeps that conjugate. -/
theorem frame_conj_twistBy (i : Fin 5) {u : M} (hu : u ∈ unitary M) {z : M} {x : Fin 4 → M}
    (h : Commute (frame i x * z * star (frame i x)) u) :
    frame i (twistBy i u x) * z * star (frame i (twistBy i u x)) =
      frame i x * z * star (frame i x) := by
  revert h
  fin_cases i <;> simp [frame, twistBy, star_mul]
  intro h
  have h' := congrArg (star u * ·) h.eq
  simpa [mul_assoc, ← mul_assoc (star u) u, Unitary.star_mul_self_of_mem hu] using h'

/-- Twists along one curve compose. -/
theorem twistBy_twistBy (i : Fin 5) (u v : M) (x : Fin 4 → M) :
    twistBy i u (twistBy i v x) = twistBy i (v * u) x := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [twistBy, mul_assoc, star_mul]

theorem twistBy_mem {S : Submonoid M} (hS : ∀ u ∈ S, star u ∈ S) (i : Fin 5) {u : M} (hu : u ∈ S)
    {x : Fin 4 → M} (hx : ∀ k, x k ∈ S) : ∀ k, twistBy i u x k ∈ S := by
  intro k
  fin_cases i <;> fin_cases k <;>
    first
      | exact hx _
      | exact mul_mem (hx _) hu
      | exact mul_mem (hS _ hu) (hx _)
      | exact mul_mem (mul_mem (hS _ hu) (hx _)) hu

theorem curve_mem {S : Submonoid M} (hS : ∀ u ∈ S, star u ∈ S) (i : Fin 5) {x : Fin 4 → M}
    (hx : ∀ k, x k ∈ S) : curve i x ∈ S ∧ frame i x ∈ S := by
  fin_cases i
  · exact ⟨hx 0, one_mem S⟩
  · exact ⟨hx 1, one_mem S⟩
  · exact ⟨hx 2, one_mem S⟩
  · exact ⟨hx 3, one_mem S⟩
  · exact ⟨mul_mem (mul_mem (mul_mem (hS _ (hx 2)) (hS _ (hx 1))) (hx 2)) (hx 3), hx 2⟩

variable [ContinuousStar M]

theorem continuous_curve (i : Fin 5) : Continuous (curve (M := M) i) := by
  fin_cases i <;> unfold curve <;> dsimp <;> fun_prop

omit [StarRing M] [ContinuousStar M] in
theorem continuous_frame (i : Fin 5) : Continuous (frame (M := M) i) := by
  fin_cases i <;> unfold frame <;> dsimp <;> fun_prop

theorem continuous_twistBy (i : Fin 5) :
    Continuous fun q : M × (Fin 4 → M) => twistBy i q.1 q.2 := by
  refine continuous_pi fun k => ?_
  fin_cases i <;> fin_cases k <;> simp [twistBy] <;> fun_prop

variable [NormedAlgebra ℝ M] [StarModule ℝ M]

theorem analyticOnNhd_curve (i : Fin 5) : AnalyticOnNhd ℝ (curve (M := M) i) univ := fun x _ => by
  have hp : ∀ k, AnalyticAt ℝ (fun x : Fin 4 → M => x k) x := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => M) k).analyticAt x
  have hs : ∀ k, AnalyticAt ℝ (fun x : Fin 4 → M => star (x k)) x := fun k =>
    (((starL' ℝ : M ≃L[ℝ] M) : M →L[ℝ] M).analyticAt _).comp (hp k)
  fin_cases i
  · exact hp 0
  · exact hp 1
  · exact hp 2
  · exact hp 3
  · exact (((hs 2).mul (hs 1)).mul (hp 2)).mul (hp 3)

omit [StarRing M] [ContinuousStar M] [StarModule ℝ M] in
theorem analyticOnNhd_frame (i : Fin 5) : AnalyticOnNhd ℝ (frame (M := M) i) univ := fun x _ => by
  fin_cases i <;>
    first
      | exact analyticAt_const
      | exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => M) 2).analyticAt x

theorem analyticOnNhd_twistBy (i : Fin 5) :
    AnalyticOnNhd ℝ (fun q : M × (Fin 4 → M) => twistBy i q.1 q.2) univ := fun q _ => by
  have hp : ∀ k, AnalyticAt ℝ (fun q : M × (Fin 4 → M) => q.2 k) q := fun k =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => M) k).analyticAt _).comp
      analyticAt_snd
  have hs : AnalyticAt ℝ (fun q : M × (Fin 4 → M) => star q.1) q :=
    (((starL' ℝ : M ≃L[ℝ] M) : M →L[ℝ] M).analyticAt _).comp analyticAt_fst
  refine AnalyticAt.pi fun k => ?_
  fin_cases i <;> fin_cases k <;> simp only [twistBy] <;>
    first
      | exact hp _
      | exact (hp _).mul analyticAt_fst
      | exact hs.mul (hp _)
      | exact (hs.mul (hp _)).mul analyticAt_fst

variable [CompleteSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*}

/-- The twist flows: time `t` of the flow `(i, w)` twists along the `i`-th curve by the exponential
of `t` times the field `w` at the kept value, conjugated to the value of the curve. -/
def twistFlow (L : E →L[ℝ] M) (F : κ → M → E) (q : Fin 5 × κ) (t : ℝ) (x : Fin 4 → M) :
    Fin 4 → M :=
  twistBy q.1 (exp (t • (frame q.1 x * L (F q.2 (curve q.1 x)) * star (frame q.1 x)))) x

variable {L : E →L[ℝ] M} {F : κ → M → E}

omit [CompleteSpace M] [ContinuousStar M] [StarModule ℝ M] in
theorem twistFlow_zero (q : Fin 5 × κ) (x : Fin 4 → M) : twistFlow L F q 0 x = x := by
  simp [twistFlow, twistBy_one]

/-- The twist flows are analytic in time and point. -/
theorem analyticOnNhd_twistFlow (hF : ∀ w, AnalyticOnNhd ℝ (F w) univ) (q : Fin 5 × κ) :
    AnalyticOnNhd ℝ (fun r : ℝ × (Fin 4 → M) => twistFlow L F q r.1 r.2) univ := by
  intro r _
  have hfr := (analyticOnNhd_frame (M := M) q.1 _ (mem_univ _)).comp (analyticAt_snd (p := r))
  have hL := (L.analyticAt _).comp ((hF q.2 _ (mem_univ _)).comp
    ((analyticOnNhd_curve (M := M) q.1 _ (mem_univ _)).comp (analyticAt_snd (p := r))))
  have hst := (((starL' ℝ : M ≃L[ℝ] M) : M →L[ℝ] M).analyticAt _).comp hfr
  exact (analyticOnNhd_twistBy q.1 _ (mem_univ _)).comp₂
    ((exp_analytic _).comp (analyticAt_fst.smul ((hfr.mul hL).mul hst))) analyticAt_snd

omit [CompleteSpace M] [ContinuousStar M] [StarModule ℝ M] in
theorem star_frame_conj (hskew : ∀ X, star (L X) = -L X) (f : M) (X : E) :
    star (f * L X * star f) = -(f * L X * star f) := by
  simp [star_mul, hskew, mul_assoc]

theorem exp_mem_unitary {z : M} (hz : star z = -z) (t : ℝ) : exp (t • z) ∈ unitary M := by
  let _ : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
  have h : star (exp (t • z)) = exp (-(t • z)) := by
    rw [star_exp, star_smul, hz, star_trivial, smul_neg]
  have hc : Commute (t • z) (-(t • z)) := (Commute.refl _).neg_right
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> rw [h] <;>
    first
      | rw [← exp_add_of_commute hc, add_neg_cancel, exp_zero]
      | rw [← exp_add_of_commute hc.symm, neg_add_cancel, exp_zero]

/-- Time `-t` undoes time `t`. -/
theorem twistFlow_neg_twistFlow (hskew : ∀ X, star (L X) = -L X) (q : Fin 5 × κ) (t : ℝ)
    (x : Fin 4 → M) : twistFlow L F q (-t) (twistFlow L F q t x) = x := by
  let _ : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
  simp only [twistFlow]
  set z := frame q.1 x * L (F q.2 (curve q.1 x)) * star (frame q.1 x) with hz
  have hu := exp_mem_unitary (star_frame_conj hskew (frame q.1 x) (F q.2 (curve q.1 x))) t
  have hzu : Commute z (exp (t • z)) := ((Commute.refl z).smul_right t).exp_right
  rw [curve_twistBy q.1 hu, frame_conj_twistBy q.1 hu hzu, twistBy_twistBy, ← hz,
    ← exp_add_of_commute (((Commute.refl z).smul_left t).smul_right (-t)), ← add_smul,
    add_neg_cancel, zero_smul, exp_zero, twistBy_one]

omit [ContinuousStar M] [StarModule ℝ M] in
theorem exp_unitary_conj {f : M} (hf : f ∈ unitary M) (z : M) :
    exp (f * z * star f) = f * exp z * star f := by
  let _ : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
  exact exp_units_conj (Unitary.toUnits ⟨f, hf⟩) z

omit [ContinuousStar M] [StarModule ℝ M] in
/-- The moves keep the tuples in a submonoid of unitaries that contains the exponentials. -/
theorem move_mem {S : Submonoid M} (hSu : S ≤ unitary M) (hS : ∀ u ∈ S, star u ∈ S)
    (hexp : ∀ X, ∀ t : ℝ, exp (t • L X) ∈ S) {x : Fin 4 → M} (hx : ∀ k, x k ∈ S) :
    ∀ (w : List ((Fin 5 × κ) × ℝ)) k, w.foldr (fun q y => twistFlow L F q.1 q.2 y) x k ∈ S
  | [] => hx
  | a :: w => by
    obtain ⟨-, hf⟩ := curve_mem hS a.1.1 (move_mem hSu hS hexp hx w)
    refine twistBy_mem hS _ ?_ (move_mem hSu hS hexp hx w)
    rw [← smul_mul_assoc, ← mul_smul_comm, exp_unitary_conj (hSu hf)]
    exact mul_mem (mul_mem hf (hexp _ _)) (hS _ hf)

/-- Twists along one curve by commuting fields compose to the twist by the exponential of their
combination. -/
theorem move_eq_twistBy_exp (hskew : ∀ X, star (L X) = -L X) (i : Fin 5) {x : Fin 4 → M}
    (hf : frame i x ∈ unitary M) :
    ∀ l : List (κ × ℝ), (∀ a ∈ l, ∀ b ∈ l,
        Commute (L (F a.1 (curve i x))) (L (F b.1 (curve i x)))) →
      (l.map fun a => ((i, a.1), a.2)).foldr (fun q y => twistFlow L F q.1 q.2 y) x =
        twistBy i
        (frame i x * exp (l.map fun a => a.2 • L (F a.1 (curve i x))).sum * star (frame i x)) x
  | [], _ => by simp [Unitary.mul_star_self_of_mem hf, twistBy_one]
  | a :: l, h => by
    let _ : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℝ M
    set f := frame i x
    set S' := (l.map fun b => b.2 • L (F b.1 (curve i x))).sum
    set z := L (F a.1 (curve i x))
    have hzS : Commute z S' := by
      refine Commute.list_sum_right _ _ fun c hc => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
      exact (h a List.mem_cons_self b (List.mem_cons_of_mem _ hb)).smul_right _
    have hu : f * exp S' * star f ∈ unitary M := by
      have hS' : star S' = -S' := by
        have hL : S' = L (l.map fun b => b.2 • F b.1 (curve i x)).sum := by
          simp [S', map_list_sum, List.map_map, Function.comp_def]
        rw [hL, hskew]
      exact mul_mem (mul_mem hf (by simpa using exp_mem_unitary hS' 1)) (Unitary.star_mem hf)
    have hcomm : Commute (f * z * star f) (f * exp S' * star f) := by
      have h' := hzS.exp_right.eq
      simp only [Commute, SemiconjBy]
      simp only [mul_assoc, ← mul_assoc (star f) f, Unitary.star_mul_self_of_mem hf, one_mul]
      rw [← mul_assoc z, h', mul_assoc]
    have ih := move_eq_twistBy_exp hskew i hf l fun b hb c hc =>
      h b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons] at ih ⊢
    rw [ih, twistFlow, curve_twistBy i hu, frame_conj_twistBy i hu hcomm, twistBy_twistBy]
    congr 1
    change f * exp S' * star f * exp (a.2 • (f * z * star f)) = f * exp (a.2 • z + S') * star f
    rw [← smul_mul_assoc, ← mul_smul_comm, exp_unitary_conj hf, add_comm,
      exp_add_of_commute (hzS.symm.smul_right _)]
    simp only [mul_assoc, ← mul_assoc (star f) f, Unitary.star_mul_self_of_mem hf, one_mul]

/-- **Products of Dehn twists stay in the closure of an orbit.**  Let the fields give commuting
logarithms of the values with `c ≠ 0`, and let every curve have such a value somewhere on the
orbit of `p`.  Then the image of `p` under every product of Dehn twists and their inverses lies in
the closure of the orbit. -/
theorem foldr_dehnTwist_mem_closure (hF : ∀ w, AnalyticOnNhd ℝ (F w) univ)
    (hskew : ∀ X, star (L X) = -L X) {S : Submonoid M} (hSu : S ≤ unitary M)
    (hS : ∀ u ∈ S, star u ∈ S) (hexp : ∀ X, ∀ t : ℝ, exp (t • L X) ∈ S)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : M → W} (hc : AnalyticOnNhd ℝ c univ)
    (hlog : ∀ k ∈ S, c k ≠ 0 → ∃ l : List (κ × ℝ),
      (∀ a ∈ l, ∀ b ∈ l, Commute (L (F a.1 k)) (L (F b.1 k))) ∧
        exp (l.map fun a => a.2 • L (F a.1 k)).sum = k)
    {p : Fin 4 → M} (hp : ∀ k, p k ∈ S) (hreg : ∀ i, ∃ u : List ((Fin 5 × κ) × ℝ),
      c (curve i (u.foldr (fun q y => twistFlow L F q.1 q.2 y) p)) ≠ 0) :
    ∀ T : List (Fin 5 × Bool), T.foldr (fun a y => twistBy a.1 (frame a.1 y *
        (if a.2 then curve a.1 y else star (curve a.1 y)) * star (frame a.1 y)) y) p ∈
      closure (range fun w : List ((Fin 5 × κ) × ℝ) =>
        w.foldr (fun q y => twistFlow L F q.1 q.2 y) p)
  | [] => subset_closure ⟨[], rfl⟩
  | a :: T => by
    obtain ⟨u, hu⟩ := hreg a.1
    refine mapsTo_closure_orbit (analyticOnNhd_twistFlow hF) twistFlow_zero
      (twistFlow_neg_twistFlow hskew)
      (fun x _ => (hc _ (mem_univ _)).comp (analyticOnNhd_curve a.1 x (mem_univ _)))
      (u := u) hu
      (T := fun y => twistBy a.1 (frame a.1 y *
        (if a.2 then curve a.1 y else star (curve a.1 y)) * star (frame a.1 y)) y) ?_ ?_
      (foldr_dehnTwist_mem_closure hF hskew hSu hS hexp hc hlog hp hreg T)
    · refine (continuous_twistBy a.1).comp (Continuous.prodMk ?_ continuous_id)
      refine ((continuous_frame a.1).mul ?_).mul (continuous_frame a.1).star
      cases a.2
      · exact (continuous_curve a.1).star
      · exact continuous_curve a.1
    · rintro _ ⟨w, rfl⟩ hne
      refine subset_closure ?_
      have hmem := curve_mem hS a.1 (move_mem (F := F) hSu hS hexp hp w)
      obtain ⟨l, hl, hlk⟩ := hlog _ hmem.1 hne
      cases a.2
      · refine ⟨(l.map fun b => (b.1, -b.2)).map (fun b => ((a.1, b.1), b.2)) ++ w, ?_⟩
        have hneg : exp ((l.map fun b => (b.1, -b.2)).map
            fun b => b.2 • L (F b.1 (curve a.1
              (w.foldr (fun q y => twistFlow L F q.1 q.2 y) p)))).sum =
            star (curve a.1 (w.foldr (fun q y => twistFlow L F q.1 q.2 y) p)) := by
          conv_rhs => rw [← hlk, star_exp, ← starAddEquiv_apply, map_list_sum]
          simp [List.map_map, Function.comp_def, hskew, star_smul]
        simp only [List.foldr_append, Bool.false_eq_true, if_false]
        rw [← hneg]
        refine move_eq_twistBy_exp hskew a.1 (hSu hmem.2) _ fun b hb d hd => ?_
        obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
        obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
        exact hl b' hb' d' hd'
      · refine ⟨l.map (fun b => ((a.1, b.1), b.2)) ++ w, ?_⟩
        simp only [List.foldr_append, if_true]
        exact (move_eq_twistBy_exp hskew a.1 (hSu hmem.2) l hl).trans (by rw [hlk])

end Goldman.CompactErgodicity.Orbit
