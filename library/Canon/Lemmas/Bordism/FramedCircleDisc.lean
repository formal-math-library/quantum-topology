import Canon.Lemmas.Bordism.FlatConnection
import Canon.Lemmas.Bordism.FramedGluing
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.TietzeExtension

/-!
# Framed circles that bound a framed disc

A framing of a circle in the inflated tangent plane extends over the disc exactly when it turns
once, counterclockwise if the circle is outgoing boundary and clockwise if it is incoming.

* `Bordism.FramedCircle.exists_disc_iff`: the criterion.
* `Bordism.FramedCircle.exists_disc_leftAdjoint_iff`, `exists_disc_rightAdjoint_iff`: the circles
  `e ∘ e^L` and `e ∘ e^R` of the evaluation and its adjoints bound a disc in one sense only.
* `Bordism.FramedCircle.mul_eq_mul_of_iso`: the iterated adjoints of the evaluation are pairwise
  different.
-/

open FlatFrame Matrix Metric unitInterval Real

noncomputable section

namespace Bordism.FramedCircle

/-- The rotation of the plane through `t` full turns. -/
def turn (t : ℝ) : orthogonalGroup (Fin 2) ℝ := circleRotation (Circle.exp (2 * π * t))

/-- Turns add. -/
theorem turn_add (a b : ℝ) : turn (a + b) = turn a * turn b := by
  rw [turn, mul_add, Circle.exp_add, map_mul]; rfl

/-- The matrix of a turn. -/
theorem coe_turn (t : ℝ) : (turn t : Matrix (Fin 2) (Fin 2) ℝ) = rotationMatrix (2 * π * t) := by
  rw [turn, coe_circleRotation, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  rfl

/-- No turn is the identity. -/
theorem turn_zero : turn 0 = 1 := by simp [turn]

/-- Full turns are the identity. -/
theorem turn_intCast (n : ℤ) : turn n = 1 := by
  rw [turn, mul_comm, Circle.exp_int_mul_two_pi, map_one]

/-- The path of `n` full turns. -/
theorem rotationPath_eq_turn (n : ℤ) (s : I) : rotationPath n s = turn (n * s) := by
  refine Subtype.ext ?_
  rw [coe_turn, ← mul_assoc]; rfl

/-- A turn depends continuously on its number. -/
theorem continuous_turn : Continuous turn :=
  circleRotation.continuous_toFun.comp (Circle.exp.continuous.comp (by fun_prop))

/-- Before a reflection a turn changes its sense. -/
theorem reflectLast_mul_turn (t : ℝ) : reflectLast * turn t = turn (-t) * reflectLast := by
  refine Subtype.ext ?_
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_turn, coe_turn]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, reflectLast, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The angle of a family of frames.** Over a simply connected space orthonormal frames of the
plane arise from one of them by continuously varying turns. -/
theorem exists_angle {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(X, orthogonalGroup (Fin 2) ℝ)) (x₀ : X) :
    ∃ θ : C(X, ℝ), θ x₀ = 0 ∧ ∀ x, f x = f x₀ * turn (θ x) := by
  have hg : Continuous fun x => (f x₀)⁻¹ * f x := continuous_const.mul f.continuous
  have hdet (x : X) : (f x₀)⁻¹ * f x ∈ Set.range circleRotation := by
    rw [mem_range_circleRotation]
    have hc : Continuous fun x => (((f x₀)⁻¹ * f x : orthogonalGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ).det := (continuous_subtype_val.comp hg).matrix_det
    have hs : {x | (((f x₀)⁻¹ * f x : orthogonalGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ).det = 1} = Set.univ := by
      refine IsClopen.eq_univ ⟨isClosed_singleton.preimage hc, ?_⟩ ⟨x₀, by
        rw [Set.mem_ofPred_eq, inv_mul_cancel]; exact Matrix.det_one⟩
      have h : {x | (((f x₀)⁻¹ * f x : orthogonalGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ).det = 1} = {x | 0 < (((f x₀)⁻¹ * f x :
            orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det} := by
        ext y
        have h2 := congrArg Matrix.det ((mem_orthogonalGroup_iff _ _).1 ((f x₀)⁻¹ * f y).2)
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h2
        exact ⟨fun h => h.trans_gt one_pos, fun h => (mul_self_eq_one_iff.1 h2).resolve_right
          fun h' => by rw [Set.mem_ofPred_eq, h'] at h; linarith⟩
      rw [h]
      exact isOpen_Ioi.preimage hc
    exact hs.symm.subset (Set.mem_univ x)
  choose z hz using hdet
  have hzc : Continuous z := by
    refine (circleRotation.continuous_toFun.isClosedEmbedding
      circleRotation_injective).isEmbedding.continuous_iff.2 ?_
    exact hg.congr fun x => (hz x).symm
  have hz0 : z x₀ = 1 := circleRotation_injective (by rw [hz, inv_mul_cancel, map_one])
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨z, hzc⟩ x₀
    0 (by simp [hz0])
  refine ⟨⟨fun x => F x / (2 * π), by fun_prop⟩, by simp [hF0], fun x => ?_⟩
  have h := congrFun hF x
  simp only [Function.comp_apply, ContinuousMap.coe_mk] at h
  change f x = f x₀ * circleRotation (Circle.exp (2 * π * (F x / (2 * π))))
  rw [mul_div_cancel₀ _ two_pi_pos.ne', h, hz, mul_inv_cancel_left]

/-- The angle of a family of frames is unique up to a constant. -/
theorem angle_sub_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {θ θ' : X → ℝ}
    (hθ : Continuous θ) (hθ' : Continuous θ') {M M' : orthogonalGroup (Fin 2) ℝ}
    (h : ∀ x, M * turn (θ x) = M' * turn (θ' x)) (x y : X) : θ x - θ y = θ' x - θ' y := by
  have e (x : X) : turn (θ' x - θ x) = M'⁻¹ * M := by
    rw [eq_inv_mul_iff_mul_eq, sub_eq_add_neg, turn_add, ← mul_assoc, ← h, mul_assoc, ← turn_add,
      add_neg_cancel, turn_zero, mul_one]
  have h1 : (fun x => 2 * π * (θ' x - θ x)) = fun _ => 2 * π * (θ' y - θ y) :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) continuous_const
      (funext fun x => circleRotation_injective ((e x).trans (e y).symm)) y rfl
  have h2 := mul_left_cancel₀ two_pi_pos.ne' (congrFun h1 x)
  linarith

/-- A framed circle bounds a framed disc as outgoing boundary exactly when it turns once
counterclockwise. -/
theorem exists_disc_outgoing_iff {F : I → orthogonalGroup (Fin 2) ℝ}
    {M : orthogonalGroup (Fin 2) ℝ} {θ : C(I, ℝ)} (hF : ∀ s, F s = M * turn (θ s)) :
    (∃ G : C(closedBall (0 : ℂ) 1, orthogonalGroup (Fin 2) ℝ),
      ∀ (s : I) (z : closedBall (0 : ℂ) 1), (z : ℂ) = Circle.exp (2 * π * s) →
        F s = G z * turn s) ↔ θ 1 - θ 0 = 1 := by
  have hb (s : ℝ) : (Circle.exp (2 * π * s) : ℂ) ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
  constructor
  · rintro ⟨G, hG⟩
    have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) :=
      have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
      inferInstance
    have := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
    obtain ⟨g, -, hg⟩ := exists_angle G ⟨0, by simp⟩
    have hc : Continuous fun s : I => g ⟨_, hb s⟩ + s :=
      (g.continuous.comp (by fun_prop)).add continuous_subtype_val
    have h := angle_sub_eq θ.continuous hc (M := M) (M' := G ⟨0, by simp⟩) (fun s => by
      rw [← hF, hG s ⟨_, hb s⟩ rfl, hg, mul_assoc, ← turn_add]) 1 0
    rw [h]
    have h1 : (⟨_, hb (1 : I)⟩ : closedBall (0 : ℂ) 1) = ⟨_, hb (0 : I)⟩ := Subtype.ext (by simp)
    simp only [h1]
    simp
  · intro h
    let q : C(I, Circle) := ⟨fun s => Circle.exp (2 * π * s), by fun_prop⟩
    have hq : Function.Surjective q := fun z => by
      obtain ⟨t, ht⟩ := Circle.exp_surjective z
      refine ⟨⟨Int.fract (t / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      show Circle.exp (2 * π * Int.fract (t / (2 * π))) = z
      rw [← ht, Circle.exp_eq_exp]
      exact ⟨-⌊t / (2 * π)⌋, by rw [Int.fract]; push_cast; field_simp; ring⟩
    let v : C(I, ℝ) := ⟨fun s => θ s - s, by fun_prop⟩
    have hf : Function.FactorsThrough v q := fun s t hst => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hst
      have hm' : (s : ℝ) = t + m := mul_left_cancel₀ two_pi_pos.ne' (hm.trans (by ring))
      have h1 : -1 ≤ m := by exact_mod_cast (show (-1 : ℝ) ≤ m by linarith [nonneg s, le_one t])
      have h2 : m ≤ 1 := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith [nonneg t, le_one s])
      obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
      · push_cast at hm'
        obtain rfl : s = 0 := Subtype.ext (le_antisymm (by
          rw [Set.Icc.coe_zero]; linarith [le_one t]) (nonneg s))
        obtain rfl : t = 1 := Subtype.ext (by
          rw [Set.Icc.coe_zero] at hm'; rw [Set.Icc.coe_one]; linarith)
        show θ 0 - ((0 : I) : ℝ) = θ 1 - ((1 : I) : ℝ)
        rw [Set.Icc.coe_zero, Set.Icc.coe_one]; linarith
      · rw [Subtype.ext (hm'.trans (by simp)) (a1 := s) (a2 := t)]
      · push_cast at hm'
        obtain rfl : t = 0 := Subtype.ext (le_antisymm (by
          rw [Set.Icc.coe_zero]; linarith [le_one s]) (nonneg t))
        obtain rfl : s = 1 := Subtype.ext (by
          rw [Set.Icc.coe_zero] at hm'; rw [Set.Icc.coe_one]; linarith)
        show θ 1 - ((1 : I) : ℝ) = θ 0 - ((0 : I) : ℝ)
        rw [Set.Icc.coe_zero, Set.Icc.coe_one]; linarith
    have hq' := Topology.IsQuotientMap.of_surjective_continuous hq q.continuous
    have hu (s : I) : hq'.lift v hf (Circle.exp (2 * π * s)) = θ s - s :=
      DFunLike.congr_fun (hq'.lift_comp v hf) s
    have he : Topology.IsClosedEmbedding fun z : Circle => (⟨z, mem_closedBall_zero_iff.2
        z.norm_coe.le⟩ : closedBall (0 : ℂ) 1) :=
      Continuous.isClosedEmbedding (by fun_prop) fun z w h => Circle.ext (Subtype.mk.inj h)
    obtain ⟨U, hU⟩ := (hq'.lift v hf).exists_extension' he
    refine ⟨⟨fun z => M * turn (U z), continuous_const.mul (continuous_turn.comp U.continuous)⟩,
      fun s z hz => ?_⟩
    have h1 : U z = θ s - s := by
      rw [← hu, ← congrFun hU]
      exact congrArg U (Subtype.ext hz)
    change F s = M * turn (U z) * turn s
    rw [hF, h1, mul_assoc, ← turn_add, sub_add_cancel]

/-- **Which framed circles bound a framed disc.** Let the frames along a circle be `M` followed by
`θ s` turns. The columns of the last matrix are the normal of the boundary of the unit disc,
outward for `ε = 1` (outgoing boundary) and inward for `ε = -1` (incoming boundary), and the
tangent. A framing of the disc that restricts to the given one exists exactly when the frames turn
`ε` times. -/
theorem exists_disc_iff {F : I → orthogonalGroup (Fin 2) ℝ} {M : orthogonalGroup (Fin 2) ℝ}
    {θ : C(I, ℝ)} (hF : ∀ s, F s = M * turn (θ s)) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (∃ G : C(closedBall (0 : ℂ) 1, orthogonalGroup (Fin 2) ℝ),
      ∀ (s : I) (z : closedBall (0 : ℂ) 1), (z : ℂ) = Circle.exp (2 * π * s) →
        (F s : Matrix (Fin 2) (Fin 2) ℝ) = G z *
          !![ε * cos (2 * π * s), -sin (2 * π * s); ε * sin (2 * π * s), cos (2 * π * s)]) ↔
      θ 1 - θ 0 = ε := by
  obtain rfl | rfl := hε
  · rw [← exists_disc_outgoing_iff hF]
    refine exists_congr fun G => forall_congr' fun s => forall_congr' fun z => imp_congr_right
      fun _ => ?_
    rw [Subtype.ext_iff, Submonoid.coe_mul, coe_turn, rotationMatrix, one_mul, one_mul]
  · have hF' (s : I) : F s * (reflectLast * turn (-(1 / 2))) =
        M * (reflectLast * turn (-(1 / 2))) * turn ((-θ) s) := by
      rw [hF, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (turn _) reflectLast,
        show turn (θ s) * reflectLast = reflectLast * turn (-θ s) by
          rw [reflectLast_mul_turn, neg_neg], mul_assoc, ← turn_add, ← turn_add, add_comm]
      rfl
    have h := exists_disc_outgoing_iff hF'
    rw [show (-θ) 1 - (-θ) 0 = 1 ↔ θ 1 - θ 0 = -1 by
      change -θ 1 - -θ 0 = 1 ↔ _; constructor <;> intro h <;> linarith] at h
    rw [← h]
    refine exists_congr fun G => forall_congr' fun s => forall_congr' fun z => imp_congr_right
      fun _ => ?_
    have e : !![-1 * cos (2 * π * s), -sin (2 * π * s); -1 * sin (2 * π * s), cos (2 * π * s)] =
        ((turn s * (reflectLast * turn (-(1 / 2)))⁻¹ : orthogonalGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [show (reflectLast * turn (-(1 / 2)))⁻¹ = turn (1 / 2) * reflectLast by
        rw [inv_eq_iff_mul_eq_one, mul_assoc, ← mul_assoc (turn _), ← turn_add, neg_add_cancel,
          turn_zero, one_mul, reflectLast_mul_reflectLast],
        ← mul_assoc, ← turn_add, Submonoid.coe_mul, coe_turn,
        show 2 * π * ((s : ℝ) + 1 / 2) = 2 * π * s + π by ring]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rotationMatrix, reflectLast, Matrix.mul_apply, Fin.sum_univ_two]
    rw [e, ← Submonoid.coe_mul, ← Subtype.ext_iff, ← mul_assoc, eq_mul_inv_iff_mul_eq]

open OrthoFramedArcs

/-- The framing of the interval of the evaluation after `k` turns and the reflection. -/
theorem adjointArcs_frame (k : ℤ) (t : I) :
    (evaluation.adjointArcs k).frame () t = turn (k * t) * reflectLast := by
  change rotationPath 0 t * rotationPath (k * 1) t * reflectLast = _
  rw [rotationPath_eq_turn, rotationPath_eq_turn, Int.cast_zero, zero_mul, turn_zero, one_mul,
    mul_one]

/-- **The circle of the evaluation and an adjoint.** However the interval of the evaluation, turned
`k` times and reflected, is glued to the evaluation, the result is one circle, and its frames turn
`-k` times. -/
theorem exists_turn_of_isGluing {k : ℤ}
    {φ : (evaluation.adjointArcs k).targetPoints.Iso evaluation.sourcePoints}
    {C : OrthoFramedCurves (Fin 2)}
    (h : OrthoFramedCurves.IsGluing (evaluation.adjointArcs k).toCurves evaluation.toCurves φ C) :
    IsEmpty C.arcs.ι ∧ ∃ j, (∀ j', j' = j) ∧ ∃ (M : orthogonalGroup (Fin 2) ℝ) (θ : C(I, ℝ)),
      θ 1 - θ 0 = -k ∧ ∀ s, C.loopFrame j s = M * turn (θ s) := by
  obtain ⟨a, p, b, q, hp, hq, hcov, -, -, hm, -, -, hends⟩ := h
  have hC : IsEmpty C.arcs.ι := ⟨fun k => by
    obtain ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ := hends k false <;> exact h rfl⟩
  have hx (x : (evaluation.adjointArcs k).targetPoints.carrier) :=
    (hm _ _ _ _).2 ⟨x, rfl, rfl, rfl, rfl⟩
  have hab : a (.inl ()) = b (.inl ()) := (hx ⟨((), false), rfl⟩).1
  obtain ⟨j, hj⟩ : ∃ j, a (.inl ()) = .inr j := by
    cases h : a (.inl ()) with
    | inl k => exact hC.elim k
    | inr j => exact ⟨j, rfl⟩
  refine ⟨hC, j, fun j' => ?_, ?_⟩
  · obtain ⟨_ | l, _, h, -⟩ | ⟨_ | l, _, h, -⟩ := hcov (.inr j') 0 trivial
    · exact Sum.inr_injective (h.symm.trans hj)
    · exact l.elim
    · exact Sum.inr_injective (h.symm.trans (hab.symm.trans hj))
    · exact l.elim
  -- the frames of the circle turn by `Θ`, which changes by `d` along the circle
  obtain ⟨Θ, -, hΘ⟩ := exists_angle ⟨_, C.continuous_frameAt j⟩ 0
  simp only [ContinuousMap.coe_mk] at hΘ
  set d := Θ 1 - Θ 0 with hd
  have hper (x : ℝ) : Θ (x + 1) = Θ x + d := by
    have h := angle_sub_eq Θ.continuous (θ' := fun x => Θ (x + 1)) (by fun_prop) (M := C.frameAt (.inr j) 0)
      (M' := C.frameAt (.inr j) 0) (fun x => by
        rw [← hΘ, ← hΘ]
        exact congrArg (C.loopFrame j) (Subtype.ext (Int.fract_add_one x).symm)) x 0
    rw [zero_add] at h
    linarith
  have hperZ (n : ℤ) (x : ℝ) : Θ (x + n) = Θ x + n * d := by
    induction n with
    | zero => simp
    | succ n ih => 
      push_cast at ih ⊢
      rw [← add_assoc, hper, ih]; ring
    | pred n ih =>
      have h := hper (x + (-n - 1 : ℤ))
      push_cast at ih h ⊢
      rw [show x + (-n - 1) + 1 = x + -(n : ℝ) by ring, ih] at h
      linarith
  refine ⟨C.frameAt (.inr j) 0, Θ.comp ⟨Subtype.val, continuous_subtype_val⟩, ?_, fun s => ?_⟩
  swap
  · exact (C.frameAt_coe (.inr j) s).symm.trans (hΘ s)
  change Θ ((1 : I) : ℝ) - Θ ((0 : I) : ℝ) = -k
  rw [Set.Icc.coe_one, Set.Icc.coe_zero, ← hd]
  -- the two pieces
  have hP := hp (.inl ())
  have hQ := hq (.inl ())
  have hmeet := fun s t h => (hm (.inl ()) (.inl ()) s t).1 ⟨hab, h⟩
  let x₀ : (evaluation.adjointArcs k).targetPoints.carrier := ⟨((), false), rfl⟩
  let x₁ : (evaluation.adjointArcs k).targetPoints.carrier := ⟨((), true), rfl⟩
  have hx₀ := (hx x₀).2
  have hx₁ := (hx x₁).2
  have hne : (φ.equiv x₀).1.2 ≠ (φ.equiv x₁).1.2 := fun h => by
    have h : x₀ = x₁ := φ.equiv.injective (Subtype.ext (Prod.ext rfl h))
    exact Bool.false_ne_true (congrArg (fun x => x.1.2) h)
  change C.SamePoint (a (.inl ())) (p (.inl ()) 0) (q (.inl ()) _) at hx₀
  change C.SamePoint (a (.inl ())) (p (.inl ()) 1) (q (.inl ()) _) at hx₁
  rw [hj] at hP hx₀ hx₁
  simp only [hj] at hmeet
  rw [← hab, hj] at hQ
  generalize p (.inl ()) = P at *
  generalize q (.inl ()) = Q at *
  -- the frames do not turn along the evaluation
  have hQ' (t : I) : Θ (Q t) = Θ (Q 0) := by
    have h := angle_sub_eq (θ := fun t => Θ (Q t)) (by fun_prop) (θ' := fun _ : I => 0) continuous_const
      (M := C.frameAt (.inr j) 0) (M' := if Q 0 < Q 1 then 1 else reflectLast) (fun t => by
        rw [← hΘ, hQ.frameAt_eq, turn_zero, mul_one, OrthoFramedCurves.frameAt_coe]
        change (if _ then rotationPath 0 t else rotationPath 0 t * reflectLast) = _
        rw [rotationPath_eq_turn, Int.cast_zero, zero_mul, turn_zero, one_mul]) t 0
    simpa [sub_eq_zero] using h
  -- along the other interval they turn `-k` times if it is run forwards, else `k` times
  have hP' : Θ (P 1) - Θ (P 0) = if P 0 < P 1 then -(k : ℝ) else k := by
    split_ifs with hlt
    · have h := angle_sub_eq (θ := fun t => Θ (P t)) (by fun_prop) (θ' := fun t : I => -(k * t))
        (by fun_prop) (M := C.frameAt (.inr j) 0) (M' := reflectLast) (fun t => by
          rw [← hΘ, hP.frameAt_eq, if_pos hlt, OrthoFramedCurves.frameAt_coe, reflectLast_mul_turn,
            neg_neg]
          exact adjointArcs_frame k t) 1 0
      simpa using h
    · have h := angle_sub_eq (θ := fun t => Θ (P t)) (by fun_prop) (θ' := fun t : I => k * t)
        (by fun_prop) (M := C.frameAt (.inr j) 0) (M' := 1) (fun t => by
          rw [← hΘ, hP.frameAt_eq, if_neg hlt, OrthoFramedCurves.frameAt_coe, one_mul]
          change (evaluation.adjointArcs k).frame () t * reflectLast = _
          rw [adjointArcs_frame, mul_assoc, reflectLast_mul_reflectLast, mul_one]) 1 0
      simpa using h
  -- the ends of the intervals agree up to integers, whose difference is `1` or `-1`
  obtain ⟨m, hm₀⟩ := Int.fract_eq_fract.1 hx₀
  obtain ⟨n, hn₁⟩ := Int.fract_eq_fract.1 hx₁
  have hPlt := abs_lt.1 hP.abs_sub_lt_one
  have hQlt := abs_lt.1 hQ.abs_sub_lt_one
  generalize hu : (if (φ.equiv x₀).1.2 then 1 else 0 : I) = u at hm₀
  generalize hv : (if (φ.equiv x₁).1.2 then 1 else 0 : I) = v at hn₁
  have huv : u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0 := by
    revert hne hu hv
    cases (φ.equiv x₀).1.2 <;> cases (φ.equiv x₁).1.2 <;> simp +contextual [eq_comm]
  have hQuv : -1 < Q v - Q u ∧ Q v - Q u < 1 := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := huv <;> constructor <;> linarith
  have hmn : n ≠ m := fun hmn => by
    -- otherwise the middle of one interval would meet the other one
    subst hmn
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := 0) (b := 1) P.continuous.continuousOn
      (show (P 0 + P 1) / 2 ∈ Set.uIcc (P 0) (P 1) by
        rw [Set.mem_uIcc]
        obtain h | h := le_total (P 0) (P 1)
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩)
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := u) (b := v) Q.continuous.continuousOn
      (show (Q u + Q v) / 2 ∈ Set.uIcc (Q u) (Q v) by
        rw [Set.mem_uIcc]
        obtain h | h := le_total (Q u) (Q v)
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩)
    obtain ⟨x, -, hsx, -⟩ := hmeet s t (Int.fract_eq_fract.2 ⟨n, by rw [hs, ht]; linarith⟩)
    refine hP.ne ?_
    cases h : x.1.2 <;> simp only [h, Bool.false_eq_true, if_false, if_true] at hsx <;>
      rw [hsx] at hs <;> linarith
  have hΘn : Θ (P 1) - Θ (P 0) = (n - m) * d := by
    rw [show P 1 = Q v + n by linarith, show P 0 = Q u + m by linarith, hperZ, hperZ, hQ' v, hQ' u]
    ring
  rw [hP'] at hΘn
  split_ifs at hΘn with hlt
  · have h1 : (-1 : ℝ) < n - m := by linarith
    have h2 : (n : ℝ) - m < 2 := by linarith
    have h1' : -1 < n - m := by exact_mod_cast h1
    have h2' : n - m < 2 := by exact_mod_cast h2
    obtain rfl : n = m + 1 := by omega
    push_cast at hΘn
    linarith
  · have hgt := lt_of_le_of_ne (not_lt.1 hlt) hP.ne.symm
    have h1 : (-2 : ℝ) < n - m := by linarith
    have h2 : (n : ℝ) - m < 1 := by linarith
    have h1' : -2 < n - m := by exact_mod_cast h1
    have h2' : n - m < 1 := by exact_mod_cast h2
    obtain rfl : n = m - 1 := by omega
    push_cast at hΘn
    linarith

/-- The circle glued from the evaluation and its interval turned `k` times bounds a framed disc
exactly when `k` is `-1`, then as outgoing boundary, or `1`, then as incoming boundary. The matrix
has the columns of `exists_disc_iff`. -/
theorem exists_disc_iff_of_isGluing {k : ℤ}
    {φ : (evaluation.adjointArcs k).targetPoints.Iso evaluation.sourcePoints}
    {C : OrthoFramedCurves (Fin 2)}
    (h : OrthoFramedCurves.IsGluing (evaluation.adjointArcs k).toCurves evaluation.toCurves φ C)
    (j : C.loops) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (∃ G : C(closedBall (0 : ℂ) 1, orthogonalGroup (Fin 2) ℝ),
      ∀ (s : I) (z : closedBall (0 : ℂ) 1), (z : ℂ) = Circle.exp (2 * π * s) →
        (C.loopFrame j s : Matrix (Fin 2) (Fin 2) ℝ) = G z *
          !![ε * cos (2 * π * s), -sin (2 * π * s); ε * sin (2 * π * s), cos (2 * π * s)]) ↔
      ε = -k := by
  obtain ⟨-, i, hi, M, θ, hθ, hF⟩ := exists_turn_of_isGluing h
  rw [hi j, exists_disc_iff hF hε, hθ, eq_comm]

/-- **The unit of the left adjoint of the evaluation.** The circle `e ∘ e^L` bounds a framed disc
as outgoing boundary, and none as incoming boundary: there is a 2-morphism `1 ⟶ e ∘ e^L` given by a
disc, and none back. -/
theorem exists_disc_leftAdjoint_iff
    {φ : evaluationLeftAdjoint.targetPoints.Iso evaluation.sourcePoints}
    {C : OrthoFramedCurves (Fin 2)}
    (h : OrthoFramedCurves.IsGluing evaluationLeftAdjoint.toCurves evaluation.toCurves φ C)
    (j : C.loops) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (∃ G : C(closedBall (0 : ℂ) 1, orthogonalGroup (Fin 2) ℝ),
      ∀ (s : I) (z : closedBall (0 : ℂ) 1), (z : ℂ) = Circle.exp (2 * π * s) →
        (C.loopFrame j s : Matrix (Fin 2) (Fin 2) ℝ) = G z *
          !![ε * cos (2 * π * s), -sin (2 * π * s); ε * sin (2 * π * s), cos (2 * π * s)]) ↔
      ε = 1 := by
  simpa using exists_disc_iff_of_isGluing (k := -1) h j hε

/-- **The counit of the right adjoint of the evaluation.** The circle `e ∘ e^R` bounds a framed disc
as incoming boundary, and none as outgoing boundary: there is a 2-morphism `e ∘ e^R ⟶ 1` given by a
disc, and none back. -/
theorem exists_disc_rightAdjoint_iff
    {φ : evaluationRightAdjoint.targetPoints.Iso evaluation.sourcePoints}
    {C : OrthoFramedCurves (Fin 2)}
    (h : OrthoFramedCurves.IsGluing evaluationRightAdjoint.toCurves evaluation.toCurves φ C)
    (j : C.loops) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (∃ G : C(closedBall (0 : ℂ) 1, orthogonalGroup (Fin 2) ℝ),
      ∀ (s : I) (z : closedBall (0 : ℂ) 1), (z : ℂ) = Circle.exp (2 * π * s) →
        (C.loopFrame j s : Matrix (Fin 2) (Fin 2) ℝ) = G z *
          !![ε * cos (2 * π * s), -sin (2 * π * s); ε * sin (2 * π * s), cos (2 * π * s)]) ↔
      ε = -1 := by
  simpa using exists_disc_iff_of_isGluing (k := 1) h j hε

/-- The first (`b = 0`) and the second (`b = 1`) half of the interval. -/
def halfPiece (b : I) : C(I, I) :=
  ⟨fun t => ⟨(t + b) / 2, by linarith [nonneg t, nonneg b], by linarith [le_one t, le_one b]⟩,
    by fun_prop⟩

/-- The interval of the evaluation, turned `k` times and reflected, can be glued to the
evaluation. -/
theorem exists_isGluing (k : ℤ) :
    ∃ (φ : (evaluation.adjointArcs k).targetPoints.Iso evaluation.sourcePoints)
      (C : OrthoFramedCurves (Fin 2)),
      OrthoFramedCurves.IsGluing (evaluation.adjointArcs k).toCurves evaluation.toCurves φ C := by
  let φ : (evaluation.adjointArcs k).targetPoints.Iso evaluation.sourcePoints :=
    { equiv :=
        { toFun := fun x => ⟨((), x.1.2), rfl⟩
          invFun := fun y => ⟨((), y.1.2), rfl⟩
          left_inv := by rintro ⟨⟨⟨⟩, _ | _⟩, h⟩ <;> rfl
          right_inv := by rintro ⟨⟨⟨⟩, _ | _⟩, h⟩ <;> rfl }
      frame_equiv := by
        rintro ⟨⟨⟨⟩, _ | _⟩, h⟩
        · change rotationPath 0 0 = (evaluation.adjointArcs k).frame () 0 * reflectLast
          rw [adjointArcs_frame, rotationPath_eq_turn, mul_assoc, reflectLast_mul_reflectLast]
          simp
        · change rotationPath 0 1 * reflectLast = (evaluation.adjointArcs k).frame () 1
          rw [adjointArcs_frame, rotationPath_eq_turn]
          simp [turn_zero, turn_intCast] }
  let F : C(I, orthogonalGroup (Fin 2) ℝ) :=
    ⟨fun s => turn (-k * min (2 * (s : ℝ)) 1), continuous_turn.comp (by fun_prop)⟩
  refine ⟨φ, ⟨⟨Empty, fun i => i.elim, fun i => i.elim⟩, Unit, fun _ => F, fun _ => ?_⟩, ?_⟩
  · change turn (-k * min (2 * ((0 : I) : ℝ)) 1) = turn (-k * min (2 * ((1 : I) : ℝ)) 1)
    have h := turn_intCast (-k)
    push_cast at h
    rw [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one, min_eq_left zero_le_one, mul_zero,
      turn_zero, min_eq_right one_le_two, mul_one, h]
  have e₀ (t : I) : ((halfPiece 0 (σ t) : I) : ℝ) = (1 - t) / 2 := by
    change ((σ t : ℝ) + ((0 : I) : ℝ)) / 2 = _
    rw [coe_symm_eq, Set.Icc.coe_zero, add_zero]
  have e₁ (t : I) : ((halfPiece 1 t : I) : ℝ) = (t + 1) / 2 := rfl
  have hend {s : I} (h : s ∈ ({0, 1} : Set I)) : (s : ℝ) = 0 ∨ (s : ℝ) = 1 :=
    h.imp (congrArg Subtype.val) (congrArg Subtype.val)
  refine OrthoFramedCurves.isGluing_of_unitInterval (fun _ => .inr ())
    (fun _ => (halfPiece 0).comp ⟨σ, continuous_symm⟩) (fun _ => .inr ()) (fun _ => halfPiece 1)
    (fun j => j.elim) (fun j => j.elim) (fun _ t => ?_) (fun _ t => ?_) (fun j => j.elim)
    (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun _ _ h => (h rfl).elim) (fun _ _ h => (h rfl).elim) fun i => i.elim
  · have hn : ¬ halfPiece 0 (σ 0) < halfPiece 0 (σ 1) := by
      rw [← Subtype.coe_lt_coe, e₀, e₀, Set.Icc.coe_zero, Set.Icc.coe_one]; norm_num
    refine Eq.trans ?_ (if_neg hn).symm
    change turn (-k * min (2 * ((halfPiece 0 (σ t) : I) : ℝ)) 1) =
      (evaluation.adjointArcs k).frame () t * reflectLast
    have h := turn_intCast (-k)
    push_cast at h
    rw [adjointArcs_frame, mul_assoc, reflectLast_mul_reflectLast, mul_one, e₀,
      min_eq_left (by linarith [nonneg t]),
      show -(k : ℝ) * (2 * ((1 - t) / 2)) = -k + k * t by ring, turn_add, h, one_mul]
  · have hn : halfPiece 1 0 < halfPiece 1 1 := by
      rw [← Subtype.coe_lt_coe, e₁, e₁, Set.Icc.coe_zero, Set.Icc.coe_one]; norm_num
    refine Eq.trans ?_ (if_pos hn).symm
    change turn (-k * min (2 * ((halfPiece 1 t : I) : ℝ)) 1) = rotationPath 0 t
    have h := turn_intCast (-k)
    push_cast at h
    rw [e₁, min_eq_right (by linarith [nonneg t]), mul_one, h, rotationPath_eq_turn, Int.cast_zero,
      zero_mul, turn_zero]
  · rintro _ _ (⟨j, -⟩ | ⟨j, -⟩) <;> exact j.elim
  · rintro _ _ (⟨j, -⟩ | ⟨j, -⟩) <;> exact j.elim
  · rintro (k | ⟨⟩) s
    · exact k.elim
    by_cases h : (s : ℝ) ≤ 1 / 2
    · exact Or.inl ⟨(), ⟨1 - 2 * s, by linarith, by linarith [nonneg s]⟩, rfl,
        Subtype.ext ((e₀ _).trans (by ring))⟩
    · exact Or.inr (Or.inl ⟨(), ⟨2 * s - 1, by linarith, by linarith [le_one s]⟩, rfl,
        Subtype.ext ((e₁ _).trans (by ring))⟩)
  · rintro ⟨⟩ ⟨⟩ t t' - (h | ⟨h, h'⟩)
    · have h := (e₀ t).symm.trans ((congrArg Subtype.val h).trans (e₀ t'))
      exact ⟨rfl, Subtype.ext (by linarith)⟩
    · have h := (hend h).imp (e₀ t).symm.trans (e₀ t).symm.trans
      have h' := (hend h').imp (e₀ t').symm.trans (e₀ t').symm.trans
      refine ⟨rfl, Subtype.ext ?_⟩
      rcases h with h | h <;> rcases h' with h' | h' <;> linarith [nonneg t, nonneg t']
  · rintro ⟨⟩ ⟨⟩ t t' - (h | ⟨h, h'⟩)
    · have h := (e₁ t).symm.trans ((congrArg Subtype.val h).trans (e₁ t'))
      exact ⟨rfl, Subtype.ext (by linarith)⟩
    · have h := (hend h).imp (e₁ t).symm.trans (e₁ t).symm.trans
      have h' := (hend h').imp (e₁ t').symm.trans (e₁ t').symm.trans
      refine ⟨rfl, Subtype.ext ?_⟩
      rcases h with h | h <;> rcases h' with h' | h' <;> linarith [nonneg t, nonneg t']
  · rintro ⟨⟩ ⟨⟩ t t' - (h | ⟨h, h'⟩)
    · have h := (e₀ t).symm.trans ((congrArg Subtype.val h).trans (e₁ t'))
      exact ⟨⟨((), false), rfl⟩, rfl,
        Subtype.ext (show (t : ℝ) = 0 by linarith [nonneg t, nonneg t']), rfl,
        Subtype.ext (show (t' : ℝ) = 0 by linarith [nonneg t, nonneg t'])⟩
    · have h := (hend h).imp (e₀ t).symm.trans (e₀ t).symm.trans
      have h' := (hend h').imp (e₁ t').symm.trans (e₁ t').symm.trans
      have ht : (t : ℝ) = 1 := by rcases h with h | h <;> linarith [nonneg t]
      have ht' : (t' : ℝ) = 1 := by rcases h' with h' | h' <;> linarith [nonneg t']
      exact ⟨⟨((), true), rfl⟩, rfl, Subtype.ext ht, rfl, Subtype.ext ht'⟩
  · rintro ⟨⟨⟨⟩, _ | _⟩, h⟩
    · exact ⟨rfl, Or.inl (Subtype.ext ((e₀ 0).trans (by simp [e₁])))⟩
    · exact ⟨rfl, Or.inr ⟨Or.inl (Subtype.ext ((e₀ 1).trans (by simp))),
        Or.inr (Subtype.ext ((e₁ 1).trans (by norm_num)))⟩⟩

/-- Two adjoints in one sense keep the intervals and their ends and turn the frames twice as often
as one: `A^RR` for `k = 1` and `A^LL` for `k = -1`. -/
theorem adjointArcs_adjointArcs (A : OrthoFramedArcs (Fin 2)) (k : ℤ) :
    (A.adjointArcs k).adjointArcs k =
      ⟨A.ι, fun i => A.frame i * rotationPath (2 * k * A.adjointTurns i), A.kind⟩ := by
  have hturn (i : A.ι) : (A.adjointArcs k).adjointTurns i = -A.adjointTurns i := by
    cases hf : A.kind i false <;> cases ht : A.kind i true <;>
      simp [adjointTurns, adjointArcs, hf, ht, ArcEnd.swap]
  have hkind (i : A.ι) (b : Bool) : (A.kind i b).swap.swap = A.kind i b := by
    cases A.kind i b <;> rfl
  have hframe (i : A.ι) : (A.adjointArcs k).frame i *
      rotationPath (k * (A.adjointArcs k).adjointTurns i) * ContinuousMap.const I reflectLast =
        A.frame i * rotationPath (2 * k * A.adjointTurns i) := by
    refine ContinuousMap.ext fun s => ?_
    change A.frame i s * rotationPath (k * A.adjointTurns i) s * reflectLast *
      rotationPath (k * (A.adjointArcs k).adjointTurns i) s * reflectLast =
        A.frame i s * rotationPath (2 * k * A.adjointTurns i) s
    rw [hturn, rotationPath_eq_turn, rotationPath_eq_turn, rotationPath_eq_turn,
      mul_assoc _ reflectLast, reflectLast_mul_turn, mul_assoc, mul_assoc, mul_assoc,
      reflectLast_mul_reflectLast, mul_one, ← turn_add]
    congr 2
    push_cast
    ring
  exact congrArg₂ (fun (f : A.ι → C(I, orthogonalGroup (Fin 2) ℝ)) (g : A.ι → Bool → ArcEnd) =>
    (⟨A.ι, f, g⟩ : OrthoFramedArcs (Fin 2))) (funext hframe)
      (funext fun i => funext fun b => hkind i b)

/-- An even number of reflections. -/
theorem reflectLast_pow_two_mul (m : ℕ) : reflectLast ^ (2 * m) = 1 := by
  rw [pow_mul, sq, reflectLast_mul_reflectLast, one_pow]

/-- An even number of reversals of an end. -/
theorem swap_iterate_two_mul (m : ℕ) : ArcEnd.swap^[2 * m] .incoming = .incoming := by
  induction m with
  | zero => rfl
  | succ m ih => rw [mul_add, Function.iterate_add_apply]; exact ih

/-- **The chain of adjoints of the evaluation.** The `n`-th right (`k = 1`) or left (`k = -1`)
adjoint of `e` is the interval of `e` with its frames turned `k * n` times, reflected and with its
ends reversed if `n` is odd. -/
theorem iterate_adjointArcs (k : ℤ) (n : ℕ) :
    (fun A : OrthoFramedArcs (Fin 2) => A.adjointArcs k)^[n] evaluation =
      ⟨Unit, fun _ => rotationPath (k * n) * ContinuousMap.const I (reflectLast ^ n),
        fun _ _ => ArcEnd.swap^[n] .incoming⟩ := by
  induction n with
  | zero =>
    refine congrArg (fun f : Unit → C(I, orthogonalGroup (Fin 2) ℝ) =>
      (⟨Unit, f, fun _ _ => .incoming⟩ : OrthoFramedArcs (Fin 2))) (funext fun _ => ?_)
    refine ContinuousMap.ext fun s => ?_
    change rotationPath 0 s = rotationPath (k * (0 : ℕ)) s * reflectLast ^ 0
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    refine congrArg (fun f : Unit → C(I, orthogonalGroup (Fin 2) ℝ) =>
      (⟨Unit, f, fun _ _ => (ArcEnd.swap^[n] .incoming).swap⟩ : OrthoFramedArcs (Fin 2)))
        (funext fun _ => ContinuousMap.ext fun s => ?_)
    change rotationPath (k * n) s * reflectLast ^ n * rotationPath (k *
      ((if ArcEnd.swap^[n] .incoming = .incoming then 1 else 0) +
        (if ArcEnd.swap^[n] .incoming = .incoming then 1 else 0) - 1)) s * reflectLast =
      rotationPath (k * (n + 1 : ℕ)) s * reflectLast ^ (n + 1)
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · rw [swap_iterate_two_mul, reflectLast_pow_two_mul, pow_succ, reflectLast_pow_two_mul,
        rotationPath_eq_turn, rotationPath_eq_turn, rotationPath_eq_turn, one_mul, mul_one,
        ← turn_add]
      congr 2
      push_cast
      simp only [if_true]
      ring
    · rw [Function.iterate_succ_apply', swap_iterate_two_mul, pow_succ, pow_succ, pow_succ,
        reflectLast_pow_two_mul, rotationPath_eq_turn, rotationPath_eq_turn, rotationPath_eq_turn,
        one_mul, reflectLast_mul_reflectLast, mul_one, mul_assoc (turn _), reflectLast_mul_turn,
        mul_assoc, mul_assoc, reflectLast_mul_reflectLast, mul_one, ← turn_add]
      congr 1
      push_cast
      simp [ArcEnd.swap]
      ring

/-- Frames that turn along an interval and are homotopic relative to the ends turn equally often. -/
theorem eq_of_homotopicRel {a b : ℤ} {N : orthogonalGroup (Fin 2) ℝ}
    (h : (rotationPath a * ContinuousMap.const I N).HomotopicRel
      (rotationPath b * ContinuousMap.const I N) {0, 1}) : a = b := by
  obtain ⟨H⟩ := h
  have h0 (s : I) : H (0, s) = turn (a * s) * N := by
    rw [← rotationPath_eq_turn]; exact H.apply_zero s
  have h1 (s : I) : H (1, s) = turn (b * s) * N := by
    rw [← rotationPath_eq_turn]; exact H.apply_one s
  have hrel (t s : I) (hs : s = 0 ∨ s = 1) : H (t, s) = N := by
    refine (H.eq_fst t (show s ∈ ({0, 1} : Set I) from hs)).trans
      ((H.apply_zero s).symm.trans ((h0 s).trans ?_))
    obtain rfl | rfl := hs <;> simp [turn_zero, turn_intCast]
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨θ, -, hθ⟩ := exists_angle (X := I × I) ⟨fun x => H x * N⁻¹, by fun_prop⟩ 0
  change ∀ x, H x * N⁻¹ = H 0 * N⁻¹ * turn (θ x) at hθ
  have e0 := angle_sub_eq (θ := fun s : I => θ (0, s)) (θ' := fun s : I => a * s) (by fun_prop)
    (by fun_prop) (M' := 1) (fun s => by rw [← hθ, h0, mul_inv_cancel_right, one_mul]) 1 0
  have e1 := angle_sub_eq (θ := fun s : I => θ (1, s)) (θ' := fun s : I => b * s) (by fun_prop)
    (by fun_prop) (M' := 1) (fun s => by rw [← hθ, h1, mul_inv_cancel_right, one_mul]) 1 0
  have e2 (s : I) (hs : s = 0 ∨ s = 1) := angle_sub_eq (θ := fun t : I => θ (t, s))
    (θ' := fun _ : I => 0) (by fun_prop) continuous_const (M' := 1)
    (fun t => by rw [← hθ, hrel t s hs, mul_inv_cancel, turn_zero, mul_one]) 1 0
  have e3 := e2 0 (Or.inl rfl)
  have e4 := e2 1 (Or.inr rfl)
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one, sub_zero] at e0 e1 e3 e4
  exact_mod_cast (show (a : ℝ) = b by linarith)

/-- **The adjoints of the evaluation are pairwise different.** Isomorphic iterated adjoints of `e`
turn equally often, so none of `e`, `e^R`, `e^L`, `e^RR`, `e^LL`, … is isomorphic to another one. -/
theorem mul_eq_mul_of_iso {k l : ℤ} {m n : ℕ}
    (φ : ((fun A : OrthoFramedArcs (Fin 2) => A.adjointArcs k)^[m] evaluation).Iso
      ((fun A : OrthoFramedArcs (Fin 2) => A.adjointArcs l)^[n] evaluation)) : k * m = l * n := by
  rw [iterate_adjointArcs, iterate_adjointArcs] at φ
  have hkind : ArcEnd.swap^[n] .incoming = ArcEnd.swap^[m] .incoming := φ.kind_equiv () false
  have hN : reflectLast ^ n = reflectLast ^ m := by
    obtain ⟨a, rfl | rfl⟩ := m.even_or_odd' <;> obtain ⟨b, rfl | rfl⟩ := n.even_or_odd' <;>
      simp_all [Function.iterate_succ_apply', swap_iterate_two_mul, reflectLast_pow_two_mul,
        pow_succ, ArcEnd.swap]
  have h := φ.frame_homotopic ()
  obtain hr | hr := Bool.eq_false_or_eq_true (φ.reverse ())
  · rw [hr, if_pos rfl] at h
    obtain ⟨H⟩ := h
    have h := (H.eq_fst 0 (show (0 : I) ∈ ({0, 1} : Set I) by simp)).symm.trans
      (H.eq_snd 0 (show (0 : I) ∈ ({0, 1} : Set I) by simp))
    change rotationPath (k * m) (σ 0) * reflectLast ^ m * reflectLast =
      rotationPath (l * n) 0 * reflectLast ^ n at h
    rw [rotationPath_eq_turn, rotationPath_eq_turn, symm_zero, Set.Icc.coe_one, mul_one,
      turn_intCast, one_mul, Set.Icc.coe_zero, mul_zero, turn_zero, one_mul, hN, mul_eq_left] at h
    have h := congrArg (fun M : orthogonalGroup (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1) h
    norm_num [reflectLast] at h
  · rw [hr, if_neg Bool.false_ne_true] at h
    change (rotationPath (k * m) * ContinuousMap.const I (reflectLast ^ m)).HomotopicRel
      (rotationPath (l * n) * ContinuousMap.const I (reflectLast ^ n)) {0, 1} at h
    rw [hN] at h
    exact eq_of_homotopicRel h

end Bordism.FramedCircle
