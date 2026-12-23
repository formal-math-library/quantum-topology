/-
The curves of the colours and the based loops of the standard surfaces.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Presents
import Canon.FiniteTypeFoundations.FiniteType.Realisation
import Canon.Lemmas.ComplementaryLemmas.HQFT.PantsLoops
import Canon.Lemmas.FurtherTheory.HandleSlide.TurnTransport
import Canon.Lemmas.Topology.SquarePath

/-!
# The curves of the colours and the based loops of the standard surfaces

Cheptea, Habiro and Massuyeau fix a basis of the fundamental group of `F_g` by a system of meridians
and parallels, the loops `αᵢ` and `βᵢ`.  The curves which a realised Jacobi diagram follows are the
same loops without their base point: joined to the base point by a path they are homotopic to them.

## Main results

* `FiniteTypeFoundations.exists_homotopic_meridianPoint`, `exists_homotopic_parallelPoint`: the
  meridian and the parallel of a handle.
* `FiniteTypeFoundations.exists_homotopic_colourCurve`: the curves of the colours.
-/

open Set Path ComplementaryLemmas.PantsLoops
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {n : ℕ}

/-- The part of the square in front of the handles is simply connected: it can be pushed to the
front edge of the square. -/
theorem simplyConnectedSpace_front :
    SimplyConnectedSpace {q : standardSurface n | (q : Space) 1 ≤ 0 ∧ (q : Space) 2 = 0} := by
  set R : Set (standardSurface n) := {q | (q : Space) 1 ≤ 0 ∧ (q : Space) 2 = 0}
  have hq : ∀ (q : R) (s : I), (1 - s) * (q : Space) 1 - s ≤ (q : Space) 1 := fun q s => by
    nlinarith [(abs_le.1 q.1.2.2.1).1, s.2.1]
  have hS : ∀ (q : R) (s : I), !₂[(q : Space) 0, (1 - s) * (q : Space) 1 - s, 0] ∈
      standardSurface n := fun q s => by
    refine ⟨q.1.2.1, abs_le.2 ⟨show -1 ≤ (1 - (s : ℝ)) * (q : Space) 1 - s by
      nlinarith [(abs_le.1 q.1.2.2.1).1, s.2.1, s.2.2], ((hq q s).trans q.2.1).trans zero_le_one⟩,
      le_rfl, .inl ⟨rfl, fun i => ?_⟩⟩
    have h := FurtherTheory.HandleTurn.le_coreDistSq q.1.2 i
    rw [coreDistSq, q.2.2] at h
    exact h.trans (add_le_add_right (show (q : Space) 1 ^ 2 ≤
      ((1 - (s : ℝ)) * (q : Space) 1 - s) ^ 2 by nlinarith [hq q s, q.2.1]) _)
  have hT : ∀ (q : R) (s : I), !₂[(1 - s) * (q : Space) 0, -1, 0] ∈ standardSurface n :=
    fun q s => frontPoint_mem (by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 s.2.2)]
      exact mul_le_one₀ (by linarith [s.2.1]) (abs_nonneg _) q.1.2.1) le_rfl (by norm_num)
  have hT' : ∀ (q : R) (s : I), (⟨_, hT q s⟩ : standardSurface n) ∈ R := fun q s =>
    ⟨by norm_num, rfl⟩
  let f : C(R, R) := ⟨fun q => ⟨⟨_, hT q 0⟩, hT' q 0⟩, by fun_prop⟩
  let H₁ : (ContinuousMap.id R).Homotopy f :=
    { toFun p := ⟨⟨_, hS p.2 p.1⟩, (hq p.2 p.1).trans p.2.2.1, rfl⟩
      continuous_toFun := by fun_prop
      map_zero_left q := Subtype.ext (Subtype.ext (PiLp.ext fun k => by
        fin_cases k
        · rfl
        · show (1 - 0 : ℝ) * (q : Space) 1 - 0 = _; simp
        · exact q.2.2.symm))
      map_one_left q := Subtype.ext (Subtype.ext (PiLp.ext fun k => by
        fin_cases k
        · show (q : Space) 0 = (1 - 0 : ℝ) * (q : Space) 0; simp
        · show (1 - 1 : ℝ) * (q : Space) 1 - 1 = -1; simp
        · rfl)) }
  let o : R := ⟨surfaceBasepoint n, by simp [surfaceBasepoint], by simp [surfaceBasepoint]⟩
  let H₂ : f.Homotopy (ContinuousMap.const R o) :=
    { toFun p := ⟨⟨_, hT p.2 p.1⟩, hT' p.2 p.1⟩
      continuous_toFun := by fun_prop
      map_zero_left q := rfl
      map_one_left q := Subtype.ext (Subtype.ext (by simp [o, surfaceBasepoint])) }
  have : ContractibleSpace R := (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨H₁.trans H₂⟩⟩
  infer_instance

/-- The meridian of a handle, joined to the base point by a path, is homotopic to `αᵢ`. -/
theorem exists_homotopic_meridianPoint (i : Fin n) :
    ∃ (x : standardSurface n) (q : Path x x) (c : Path (surfaceBasepoint n) x),
      (∀ t, (q t : Space) = meridianPoint i (2 * Real.pi * t)) ∧
        (alphaLoop i).Homotopic ((c.trans q).trans c.symm) := by
  let T : C(I × ℝ, standardSurface n) := ⟨fun p => ⟨_, handleTubePoint_mem i p.1 p.2⟩,
    ((continuous_handleTubePoint i).comp
      (f := fun p : I × ℝ => ((p.1 : ℝ), p.2)) (by fun_prop)).subtype_mk _⟩
  let u : C(I, I) := ⟨fun s => ⟨1 - s / 2, by linarith [s.2.2], by linarith [s.2.1]⟩, by fun_prop⟩
  let K : C(I × I, standardSurface n) :=
    T.comp ⟨fun p => (u p.1, 2 * Real.pi * p.2 + p.1 * (Real.pi / 2)), by fun_prop⟩
  have hK : ∀ s, K (s, 1) = K (s, 0) := fun s => Subtype.ext <| by
    show handleTubePoint i (1 - s / 2) (2 * Real.pi * 1 + s * (Real.pi / 2)) =
      handleTubePoint i (1 - s / 2) (2 * Real.pi * 0 + s * (Real.pi / 2))
    simp only [mul_one, mul_zero, zero_add, handleTubePoint, add_comm (2 * Real.pi),
      Real.sin_add_two_pi, Real.cos_add_two_pi]
  let q : Path (K (1, 0)) (K (1, 0)) := ⟨⟨fun t => K (1, t), by fun_prop⟩, rfl, hK 1⟩
  have h0 : ∀ t, K (0, t) = footCircle i t := fun t => Subtype.ext <| by
    show handleTubePoint i (1 - 0 / 2) (2 * Real.pi * t + 0 * _) = handleTubePoint i 1 _
    rw [zero_div, sub_zero, zero_mul, add_zero]
  let c : Path (footFront i false) (K (1, 0)) :=
    ⟨⟨fun s => K (s, 0), by fun_prop⟩, (h0 0).trans (footCircle i).source, rfl⟩
  refine ⟨_, q, (footApproach i false).trans c, fun t => ?_, ?_⟩
  · show handleTubePoint i (1 - 1 / 2) (2 * Real.pi * t + 1 * (Real.pi / 2)) = _
    rw [handleTubePoint, meridianPoint, one_mul, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two,
      show Real.pi * (1 - 1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two,
      mul_zero, mul_one, neg_div, neg_neg]
  · have h := Path.Homotopic.conj_of_continuous_family K (c := c) (L₁ := q) h0 (fun _ => rfl)
      (fun _ => rfl) hK
    rw [← Path.Homotopic.Quotient.eq] at h ⊢
    simp only [alphaLoop, Path.Homotopic.Quotient.mk_trans, Path.trans_symm, h,
      Path.Homotopic.Quotient.trans_assoc]

/-- The parallel of a handle, joined to the base point by a path, is homotopic to `βᵢ`. -/
theorem exists_homotopic_parallelPoint (i : Fin n) :
    ∃ (x : standardSurface n) (q : Path x x) (c : Path (surfaceBasepoint n) x),
      (∀ t, (q t : Space) = parallelPoint i (2 * Real.pi * t)) ∧
        (betaLoop i).Homotopic ((c.trans q).trans c.symm) := by
  let T : C(I × ℝ, standardSurface n) := ⟨fun p => ⟨_, handleTubePoint_mem i p.1 p.2⟩,
    ((continuous_handleTubePoint i).comp
      (f := fun p : I × ℝ => ((p.1 : ℝ), p.2)) (by fun_prop)).subtype_mk _⟩
  let K : C(I × I, standardSurface n) :=
    T.comp ⟨fun p => (p.2, p.1 * (Real.pi / 2)), by fun_prop⟩
  have hK : ∀ s t, (K (s, t) : Space) = handlePoint i
      ((1 / 4 + Real.sin (s * (Real.pi / 2)) / 12) * Real.cos (Real.pi * t))
      (-(Real.cos (s * (Real.pi / 2)) / 12))
      ((1 / 4 + Real.sin (s * (Real.pi / 2)) / 12) * Real.sin (Real.pi * t)) := fun _ _ => rfl
  have h0 : ∀ t, K (0, t) = handleParallel i t := fun t => Subtype.ext <| by
    show handleTubePoint i t (0 * _) = handleTubePoint i t 0
    rw [zero_mul]
  let F : C(I, standardSurface n) :=
    ⟨fun t => ⟨_, parallelPoint_mem i (Real.pi + Real.pi * t)⟩,
      ((continuous_parallelPoint i).comp (by fun_prop)).subtype_mk _⟩
  let D : Path (K (1, 1)) (K (1, 0)) := ⟨F, Subtype.ext <| by
    rw [hK]
    show parallelPoint i (Real.pi + Real.pi * 0) = _
    simp [parallelPoint]
    norm_num, Subtype.ext <| by
    rw [hK]
    show parallelPoint i (Real.pi + Real.pi * 1) = _
    simp [parallelPoint, ← two_mul]
    norm_num⟩
  let O : Path (K (1, 0)) (K (1, 1)) := ⟨⟨fun t => K (1, t), by fun_prop⟩, rfl, rfl⟩
  let a : Path (footFront i true) (K (1, 0)) :=
    ⟨⟨fun s => K (s, 0), by fun_prop⟩, (h0 0).trans (handleParallel i).source, rfl⟩
  let b : Path (footFront i false) (K (1, 1)) :=
    ⟨⟨fun s => K (s, 1), by fun_prop⟩, (h0 1).trans (handleParallel i).target, rfl⟩
  refine ⟨_, O.trans D, (footApproach i true).trans a, fun t => ?_, ?_⟩
  · rw [Path.trans_apply]
    split_ifs with ht
    · have hs : 0 ≤ Real.sin (2 * Real.pi * t) := Real.sin_nonneg_of_nonneg_of_le_pi
        (by have := Real.pi_pos; have := t.2.1; positivity) (by nlinarith [Real.pi_pos])
      show (K (1, _) : Space) = _
      rw [hK, parallelPoint, max_eq_right (by linarith), min_eq_left (by linarith)]
      simp only [Set.Icc.coe_one, one_mul, Real.sin_pi_div_two, Real.cos_pi_div_two,
        show Real.pi * (2 * (t : ℝ)) = 2 * Real.pi * t by ring]
      congr 1 <;> ring
    · exact congrArg (parallelPoint i)
        (show Real.pi + Real.pi * (2 * (t : ℝ) - 1) = 2 * Real.pi * t by ring)
  · have h1 := Path.Homotopic.of_square_edges K (left := handleParallel i) (top := b) (bottom := a)
      (right := O) h0 (fun _ => rfl) (fun _ => rfl) fun _ => rfl
    let R : Set (standardSurface n) := {q | (q : Space) 1 ≤ 0 ∧ (q : Space) 2 = 0}
    have : SimplyConnectedSpace R := simplyConnectedSpace_front
    have hR : ∀ {x y z : standardSurface n} (p : Path x y) (q : Path y z), (∀ t, p t ∈ R) →
        (∀ t, q t ∈ R) → ∀ t, (p.trans q) t ∈ R := fun p q hp hq t => by
      rw [Path.trans_apply]
      split_ifs
      exacts [hp _, hq _]
    have hA : ∀ r t, footApproach i r t ∈ R := fun r t =>
      ⟨show -1 + (t : ℝ) * (11 / 12) ≤ 0 by linarith [t.2.2], rfl⟩
    have hy : ∀ s t, (K (s, t) : Space) 1 ≤ 0 := fun s t => by
      have : 0 ≤ Real.cos (s * (Real.pi / 2)) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by nlinarith [Real.pi_pos, s.2.1]) (by nlinarith [Real.pi_pos, s.2.2])
      show -(Real.cos (s * (Real.pi / 2)) / 12) ≤ 0
      linarith
    have h2 : Path.Homotopic.Quotient.mk (D.trans ((footApproach i true).trans a).symm) =
        .mk (b.symm.trans (footApproach i false).symm) := by
      refine homotopic_of_mem (A := R) _ _ (hR _ _ (fun t => ⟨min_le_left _ _, max_eq_left ?_⟩)
        fun t => hR _ _ (hA true) (fun s => ⟨hy s 0, ?_⟩) _)
        (hR _ _ (fun t => ⟨hy _ 1, ?_⟩) fun t => hA false _)
      · rw [add_comm, Real.sin_add_pi]
        have := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
          (mul_le_of_le_one_right Real.pi_pos.le t.2.2)
        linarith
      · show _ * Real.sin (Real.pi * 0) = 0
        simp
      · show _ * Real.sin (Real.pi * 1) = 0
        simp
    rw [← Path.Homotopic.Quotient.eq] at h1 ⊢
    simp only [Path.Homotopic.Quotient.mk_trans] at h1 h2
    simp only [betaLoop, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc, h2]
    rw [← Path.Homotopic.Quotient.trans_assoc (.mk a), ← h1, Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc (.mk b), Path.Homotopic.Quotient.mk_symm b,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- **The curves of the colours are the loops `αᵢ` and `βᵢ` without their base point.**  The curve
of the colour `j⁺` is a closed curve in the top surface which, joined to the base point by a path,
is homotopic to `βⱼ`; that of `j⁻` one in the bottom surface, homotopic to `αⱼ`. -/
theorem exists_homotopic_colourCurve (g f : ℕ) :
    (∀ j : Fin g, ∃ (x : standardSurface g) (q : Path x x) (c : Path (surfaceBasepoint g) x),
      (∀ t, modelTop g f (q t) = colourCurve (.inl j) (2 * Real.pi * t)) ∧
        (betaLoop j).Homotopic ((c.trans q).trans c.symm)) ∧
    ∀ j : Fin f, ∃ (x : standardSurface f) (q : Path x x) (c : Path (surfaceBasepoint f) x),
      (∀ t, modelBottom g f (q t) = colourCurve (.inr j) (2 * Real.pi * t)) ∧
        (alphaLoop j).Homotopic ((c.trans q).trans c.symm) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · obtain ⟨x, q, c, hq, h⟩ := exists_homotopic_parallelPoint j
    exact ⟨x, q, c, fun t => congrArg (modelTop g f) (Subtype.ext (hq t)), h⟩
  · obtain ⟨x, q, c, hq, h⟩ := exists_homotopic_meridianPoint j
    exact ⟨x, q, c, fun t => congrArg (modelBottom g f) (Subtype.ext (hq t)), h⟩

end FiniteTypeFoundations

end
