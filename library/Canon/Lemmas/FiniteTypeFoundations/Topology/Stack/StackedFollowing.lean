/-
Curves which follow a tangle, for stacking tangles in the cube.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Stack.StackedSeam
import Canon.Tangle.Category

/-!
# Tubes following a framed tangle

A tube in the cube follows, at a parameter, a framed tangle moved by a vector when its core, read
in the box of twice the height, runs there along the moved tangle in its sense and its framing
is that of the tangle.  The pieces of a stack follow the two tangles, and so do the circles formed
at the seam.

## Main results

* `FiniteTypeFoundations.FollowsAt`, `FiniteTypeFoundations.TubeFollowsAt`.
* `FiniteTypeFoundations.tubeFollowsAt_arc`, `FiniteTypeFoundations.tubeFollowsAt_circle`.
* `FiniteTypeFoundations.TubeFollowsAt.glue_left`, `.glue_right`: the circles at the seam.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FiniteTypeFoundations

variable {n m : ℕ}

/-- The framed curve `γ`, `ν` is at the parameter `t` a component of `T`. -/
def IsComponentAt (T : FramedTangleB n m) (γ ν : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : Prop :=
  (∃ i, t ∈ Icc (0 : ℝ) 1 ∧ γ = T.arc i ∧ ν = T.arcFrame i) ∨
    ∃ j, γ = T.circle j ∧ ν = T.circleFrame j

/-- The point `p` with the velocity `d` and the framing vector `v` is on `T` moved by `u`. -/
def FollowsAt (T : FramedTangleB n m) (u p d v : ℝ × ℝ × ℝ) : Prop :=
  ∃ γ ν t, IsComponentAt T γ ν t ∧ p = γ t + u ∧ v = ν t ∧ ∃ r : ℝ, 0 < r ∧ d = r • deriv γ t

variable {T : FramedTangleB n m} {u p d v : ℝ × ℝ × ℝ}

theorem FollowsAt.ne_zero (h : FollowsAt T u p d v) : d ≠ 0 := by
  obtain ⟨γ, ν, t, hc, -, -, r, hr, rfl⟩ := h
  refine smul_ne_zero hr.ne' ?_
  rcases hc with ⟨i, ht, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
  exacts [T.arc_deriv_ne_zero i t ht, T.circle_deriv_ne_zero j t]

theorem FollowsAt.not_tangent (h : FollowsAt T u p d v) (c : ℝ) : v ≠ c • d := by
  obtain ⟨γ, ν, t, hc, -, rfl, r, hr, rfl⟩ := h
  rw [smul_smul]
  rcases hc with ⟨i, ht, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
  exacts [T.arcFrame_not_tangent i t ht _, T.circleFrame_not_tangent j t _]

theorem FollowsAt.mem_orientedCarrier (h : FollowsAt T u p d v) {k : ℝ} (hk : 0 < k) :
    ((p, k • d) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) ∈
      (fun q => (q.1 + u, q.2)) '' T.toTangleB.orientedCarrier := by
  obtain ⟨γ, ν, t, hc, rfl, -, r, hr, rfl⟩ := h
  refine ⟨(γ t, (k * r) • deriv γ t), ?_, by rw [smul_smul]⟩
  rcases hc with ⟨i, ht, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
  exacts [.inl ⟨i, t, ht, _, mul_pos hk hr, rfl⟩, .inr ⟨j, t, _, mul_pos hk hr, rfl⟩]

theorem FollowsAt.mem_framing (h : FollowsAt T u p d v) :
    ((p, v) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) ∈ (fun q => (q.1 + u, q.2)) '' T.framing := by
  obtain ⟨γ, ν, t, hc, rfl, rfl, -⟩ := h
  refine ⟨(γ t, ν t), ?_, rfl⟩
  rcases hc with ⟨i, ht, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
  exacts [.inl ⟨i, t, ht, rfl⟩, .inr ⟨j, t, rfl⟩]

/-- At the parameter `s` the tube `P` with the framing `ν` follows `T` moved by `u`. -/
def TubeFollowsAt (H : ℝ) (T : FramedTangleB n m) (u : ℝ × ℝ × ℝ) (P : ℝ × ℂ → Space)
    (ν : ℝ → ℝ × ℝ × ℝ) (s : ℝ) : Prop :=
  FollowsAt T u (stackCurve H P s) (deriv (stackCurve H P) s) (ν s) ∧
    ∃ c d : ℝ, 0 < c ∧ fderiv ℝ P (s, 0) (0, 1) =
      c • stackVec H (ν s) + d • stackVec H (deriv (stackCurve H P) s)

variable {a b c : ℕ}

/-- A tube around an arc in a half follows it. -/
theorem tubeFollowsAt_arc {T : FramedTangleB (a + b) c} (hw : T.width = 2) {K}
    {J : Fin c → ℝ × ℂ → Space} (hT : AreTubesOf T K J) (e : ℝ) (i : ArcIndex a b) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    TubeFollowsAt T.height T (0, 0, T.height * (e + 1) / 2) (halfMap e ∘ K i)
      (T.arcFrame (finSumFinEquiv i)) t := by
  obtain ⟨hp, hd, c', d, hc, hf⟩ := stackPiece_spec (T := T.toTangleB) hw e
    (T.arc_contDiff (finSumFinEquiv i)) (uniqueDiffOn_Icc zero_lt_one) (hT.1 i) ht
  refine ⟨⟨_, _, t, .inl ⟨_, ht, rfl, rfl⟩, hp, rfl, 1, one_pos, ?_⟩, c', d, hc, ?_⟩
  · rw [one_smul, hd]
  · rw [hf, hd]

/-- A tube around a closed component in a half follows it. -/
theorem tubeFollowsAt_circle {T : FramedTangleB (a + b) c} (hw : T.width = 2) {K}
    {J : Fin c → ℝ × ℂ → Space} (hT : AreTubesOf T K J) (e : ℝ) (j : Fin c) (t : ℝ) :
    TubeFollowsAt T.height T (0, 0, T.height * (e + 1) / 2) (halfMap e ∘ J j)
      (T.circleFrame j) t := by
  obtain ⟨hp, hd, c', d, hc, hf⟩ := stackPiece_spec (T := T.toTangleB) hw e
    (T.circle_contDiff j) uniqueDiffOn_univ (hT.2.1 j) (mem_univ t)
  refine ⟨⟨_, _, t, .inr ⟨_, rfl, rfl⟩, hp, rfl, 1, one_pos, ?_⟩, c', d, hc, ?_⟩
  · rw [one_smul, hd]
  · rw [hf, hd]

variable {H : ℝ} {A B : ℝ × ℂ → Space} {νA νB : ℝ → ℝ × ℝ × ℝ} {δ δ' : ℝ} {t : ℝ}

/-- The glued curve in the first half, and its velocity. -/
theorem stackCurve_glue_left (H : ℝ) (h : Continues A B δ) (hA : ContDiff ℝ ∞ A)
    (ht : t ∈ Icc (0 : ℝ) 1) (j : ℤ) :
    stackCurve H (periodicGlue A B) (t / 2 + j) = stackCurve H A t ∧
      deriv (stackCurve H (periodicGlue A B)) (t / 2 + j) =
        (2 : ℝ) • deriv (stackCurve H A) t := by
  have he : stackCurve H (periodicGlue A B) =ᶠ[𝓝 (t / 2 + j)]
      fun s => stackCurve H A (2 * (s - j)) :=
    ((continuous_id.prodMk continuous_const).tendsto _).eventually
      (h.eventuallyEq_left ht j (0 : ℂ)) |>.mono fun s hs => congrArg (stackPoint H) hs
  have hs : (2 : ℝ) * (t / 2 + j - j) = t := by ring
  have hg := ((contDiff_stackCurve H hA).differentiable (by norm_num) t).hasDerivAt
  refine ⟨by rw [he.eq_of_nhds, hs], ?_⟩
  rw [he.deriv_eq]
  have h2 : HasDerivAt (fun s : ℝ => 2 * (s - (j : ℝ))) 2 (t / 2 + j) := by
    simpa using ((hasDerivAt_id _).sub_const (j : ℝ)).const_mul (2 : ℝ)
  exact (HasDerivAt.scomp (t / 2 + (j : ℝ)) (g₁ := stackCurve H A) (by rw [hs]; exact hg) h2).deriv

/-- The glued curve in the second half, and its velocity. -/
theorem stackCurve_glue_right (H : ℝ) (h : Continues A B δ) (hB : ContDiff ℝ ∞ B)
    (ht : t ∈ Icc (0 : ℝ) 1) (j : ℤ) :
    stackCurve H (periodicGlue A B) ((t + 1) / 2 + j) = stackCurve H B t ∧
      deriv (stackCurve H (periodicGlue A B)) ((t + 1) / 2 + j) =
        (2 : ℝ) • deriv (stackCurve H B) t := by
  have he : stackCurve H (periodicGlue A B) =ᶠ[𝓝 ((t + 1) / 2 + j)]
      fun s => stackCurve H B (2 * (s - j) - 1) :=
    ((continuous_id.prodMk continuous_const).tendsto _).eventually
      (h.eventuallyEq_right ht j (0 : ℂ)) |>.mono fun s hs => congrArg (stackPoint H) hs
  have hs : (2 : ℝ) * ((t + 1) / 2 + j - j) - 1 = t := by ring
  have hg := ((contDiff_stackCurve H hB).differentiable (by norm_num) t).hasDerivAt
  refine ⟨by rw [he.eq_of_nhds, hs], ?_⟩
  rw [he.deriv_eq]
  have h2 : HasDerivAt (fun s : ℝ => 2 * (s - (j : ℝ)) - 1) 2 ((t + 1) / 2 + j) := by
    simpa using (((hasDerivAt_id _).sub_const (j : ℝ)).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  exact (HasDerivAt.scomp ((t + 1) / 2 + (j : ℝ)) (g₁ := stackCurve H B) (by rw [hs]; exact hg)
    h2).deriv

/-- In the first half a circle at the seam follows what its first arc follows. -/
theorem TubeFollowsAt.glue_left (hF : TubeFollowsAt H T u A νA t) (h : Continues A B δ)
    (h' : Continues (endClamp νA) (endClamp νB) δ') (hA : ContDiff ℝ ∞ A)
    (ht : t ∈ Icc (0 : ℝ) 1) (j : ℤ) :
    TubeFollowsAt H T u (periodicGlue A B)
      (fun s => periodicGlue (endClamp νA) (endClamp νB) (s, 0)) (t / 2 + j) := by
  obtain ⟨⟨γ, ν, t', hc, hp, hν, r, hr, hd⟩, c, d, hc', hf⟩ := hF
  obtain ⟨e₁, e₂⟩ := stackCurve_glue_left H h hA ht j
  have e₃ : periodicGlue (endClamp νA) (endClamp νB) (t / 2 + j, 0) = νA t := by
    rw [(h'.eventuallyEq_left ht j (0 : ℂ)).eq_of_nhds]
    exact (congrArg (endClamp νA) (by ring_nf)).trans (endClamp_of_mem νA ht 0)
  refine ⟨⟨γ, ν, t', hc, e₁.trans hp, e₃.trans hν, 2 * r, by positivity, ?_⟩, c, d / 2, hc', ?_⟩
  · rw [e₂, hd, smul_smul]
  · have e₄ : stackVec H ((2 : ℝ) • deriv (stackCurve H A) t) =
        (2 : ℝ) • stackVec H (deriv (stackCurve H A) t) := by
      ext i
      fin_cases i <;> simp [stackVec, mul_div_assoc]
    simp only [e₃]
    rw [h.fderiv_left hA ht, mul_zero, hf, e₂, e₄, smul_smul,
      div_mul_cancel₀ _ two_ne_zero]

/-- In the second half a circle at the seam follows what its second arc follows. -/
theorem TubeFollowsAt.glue_right (hF : TubeFollowsAt H T u B νB t) (h : Continues A B δ)
    (h' : Continues (endClamp νA) (endClamp νB) δ') (hB : ContDiff ℝ ∞ B)
    (ht : t ∈ Icc (0 : ℝ) 1) (j : ℤ) :
    TubeFollowsAt H T u (periodicGlue A B)
      (fun s => periodicGlue (endClamp νA) (endClamp νB) (s, 0)) ((t + 1) / 2 + j) := by
  obtain ⟨⟨γ, ν, t', hc, hp, hν, r, hr, hd⟩, c, d, hc', hf⟩ := hF
  obtain ⟨e₁, e₂⟩ := stackCurve_glue_right H h hB ht j
  have e₃ : periodicGlue (endClamp νA) (endClamp νB) ((t + 1) / 2 + j, 0) = νB t := by
    rw [(h'.eventuallyEq_right ht j (0 : ℂ)).eq_of_nhds]
    exact (congrArg (endClamp νB) (by ring_nf)).trans (endClamp_of_mem νB ht 0)
  refine ⟨⟨γ, ν, t', hc, e₁.trans hp, e₃.trans hν, 2 * r, by positivity, ?_⟩, c, d / 2, hc', ?_⟩
  · rw [e₂, hd, smul_smul]
  · have e₄ : stackVec H ((2 : ℝ) • deriv (stackCurve H B) t) =
        (2 : ℝ) • stackVec H (deriv (stackCurve H B) t) := by
      ext i
      fin_cases i <;> simp [stackVec, mul_div_assoc]
    simp only [e₃]
    rw [h.fderiv_right hB ht, mul_zero, hf, e₂, e₄, smul_smul,
      div_mul_cancel₀ _ two_ne_zero]

end FiniteTypeFoundations

end
