/-
The turning of bases that come from a projection to the plane.
-/
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Schemes

/-!
# Blackboard framings

The bases of a blackboard framed tangle contain the unit vectors of the depths up to tangent
vectors.  So along an arc they turn as the last vector of the basis does, projected to the plane of
the row and the height.

## Main results

* `FieldTheoryResults.FramedCurves.HasTurning.of_frames`: homotopies of bases along straight lines.
* `FieldTheoryResults.FramedCurves.IsScheme.eq_one_of_monotone`: along rising arcs the bases do not turn.
-/

open Matrix hiding row
open Set Topology Function InnerProductSpace FurtherNotions.SpinReduction
open FurtherTheorems FurtherTheorems.FramedCurves
open scoped RealInnerProductSpace

noncomputable section

namespace FieldTheoryResults.FramedCurves

namespace HasTurning

variable {m : ℕ}

/-- The turning depends on the parameters in the unit interval only. -/
theorem comp_projIcc {γ : ℝ → Matrix (Fin m) (Fin m) ℝ} {r : spin (EuclideanSpace ℝ (Fin m))}
    (h : HasTurning γ r) : HasTurning (fun t => γ (projIcc (0 : ℝ) 1 zero_le_one t)) r := by
  obtain ⟨δ, hδ, hγ, h1⟩ := h
  exact ⟨fun t => δ (projIcc (0 : ℝ) 1 zero_le_one t),
    hδ.comp (continuous_subtype_val.comp continuous_projIcc), fun t => hγ _, by simpa using h1⟩

/-- Two families of bases turn in the same way if straight lines join them through bases and keep
the ends. -/
theorem of_frames {V W : ℝ → Fin m → EuclideanSpace ℝ (Fin (m + 1))} (hV : Continuous V)
    (hW : Continuous W) (h : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ fun j => V t j + s • (W t j - V t j)) (h0 : V 0 = W 0) (h1 : V 1 = W 1)
    {r : spin (EuclideanSpace ℝ (Fin (m + 1)))} (hr : HasTurning (fun t => completion (V t)) r) :
    HasTurning (fun t => completion (W t)) r := by
  let c : ℝ → ℝ := fun s => projIcc (0 : ℝ) 1 zero_le_one s
  have hc : ∀ s, c s ∈ Icc (0 : ℝ) 1 := fun s => (projIcc (0 : ℝ) 1 zero_le_one s).2
  let G : ℝ × ℝ → Fin m → EuclideanSpace ℝ (Fin (m + 1)) := fun x j =>
    V x.2 j + c x.1 • (W x.2 j - V x.2 j)
  have hG : Continuous G := by
    have hc' : Continuous c := continuous_subtype_val.comp continuous_projIcc
    refine continuous_pi fun j => ?_
    have hVj := (continuous_apply j).comp hV
    have hWj := (continuous_apply j).comp hW
    exact (hVj.comp continuous_snd).add ((hc'.comp continuous_fst).smul
      ((hWj.comp continuous_snd).sub (hVj.comp continuous_snd)))
  have hG' : ∀ x, LinearIndependent ℝ (G x) := fun x => h x.2 _ (hc x.1)
  have hG0 : ∀ t, G (0, t) = V t := fun t => funext fun j => by simp [G, c]
  have hG1 : ∀ t, G (1, t) = W t := fun t => funext fun j => by simp [G, c]
  have he : ∀ {t}, V t = W t → ∀ s, G (s, t) = V t := fun {t} ht s => funext fun j => by
    simp [G, ht]
  have key := of_homotopy_of_ends (H := fun x => completion (G x)) (s := 0) (r := r)
    (continuousOn_completion.comp_continuous hG hG') (fun x => completion_mem (hG' x))
    (.inl fun s => by rw [he h1, he h1, he h0, he h0]; exact ⟨rfl, rfl⟩)
    (by simpa only [hG0] using hr) 1
  simpa only [hG1] using key

end HasTurning

section Vectors

variable {k : ℕ} {F : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
  {u v : EuclideanSpace ℝ (Fin (k + 2))}

/-- The vectors that are orthogonal to a hyperplane are multiples of each other. -/
theorem exists_smul_eq_of_inner (hF : LinearIndependent ℝ F) (hu : u ≠ 0) (hFu : ∀ j, ⟪u, F j⟫ = 0)
    (hFv : ∀ j, ⟪v, F j⟫ = 0) : ∃ c : ℝ, v = c • u := by
  have h := inner_cross_ne_zero hF hu hFu
  refine ⟨⟪cross F, v⟫ / ⟪cross F, u⟫, ?_⟩
  by_contra hne
  refine inner_cross_ne_zero hF (sub_ne_zero.2 hne) (fun j => ?_) ?_
  · rw [inner_sub_left, real_inner_smul_left, hFu, hFv, mul_zero, sub_zero]
  · rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ h, sub_self]

/-- Multiples of a normal vector may be added to independent vectors of a hyperplane. -/
theorem linearIndependent_add_smul (hF : LinearIndependent ℝ F) (hu : u ≠ 0)
    (hFu : ∀ j, ⟪u, F j⟫ = 0) (d : Fin (k + 1) → ℝ) :
    LinearIndependent ℝ fun j => F j + d j • u := by
  rw [Fintype.linearIndependent_iff] at hF ⊢
  intro g hg
  simp only [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul] at hg
  have h1 := congrArg (fun x => ⟪u, x⟫) hg
  simp only [inner_add_right, inner_sum, inner_smul_right, hFu, mul_zero, Finset.sum_const_zero,
    zero_add, inner_zero_right, mul_eq_zero, inner_self_eq_zero, hu, or_false] at h1
  rw [h1, zero_smul, add_zero] at hg
  exact hF g hg

/-- The unit vectors of the depths and a vector that is not in their span. -/
theorem linearIndependent_snoc (hv : v row ≠ 0 ∨ v height ≠ 0) : LinearIndependent ℝ
    (Fin.snoc (fun j : Fin k => EuclideanSpace.single (depth j) (1 : ℝ)) v :
      Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) := by
  refine linearIndependent_finSnoc.2 ⟨?_, fun h => ?_⟩
  · have h1 := (EuclideanSpace.basisFun (Fin (k + 2)) ℝ).toBasis.linearIndependent.comp depth
      fun i j h => Fin.castSucc_injective _ (Fin.castSucc_injective _ h)
    simpa [Function.comp_def] using h1
  · have h1 : v row = 0 ∧ v height = 0 := by
      refine Submodule.span_induction (p := fun v _ => v row = 0 ∧ v height = 0) ?_ (by simp)
        (fun x y _ _ hx hy => by simp [hx.1, hx.2, hy.1, hy.2]) (fun c x _ hx => by
          simp [hx.1, hx.2]) h
      rintro _ ⟨j, rfl⟩
      have h2 : (row : Fin (k + 2)) ≠ depth j := fun h =>
        (Fin.castSucc_lt_last j).ne' (Fin.castSucc_injective _ h)
      have h3 : (height : Fin (k + 2)) ≠ depth j := (Fin.castSucc_lt_last _).ne'
      simp [h2, h3]
    exact hv.elim (· h1.1) (· h1.2)

/-- The projections of a tangent vector and of the last vector of a blackboard framing are
independent. -/
theorem eq_zero_of_blackboard (hF : LinearIndependent ℝ F) (hu : u ≠ 0) (hFu : ∀ j, ⟪u, F j⟫ = 0)
    {c : Fin k → ℝ} (hc : ∀ j : Fin k, EuclideanSpace.single (depth j) 1 = F j.castSucc + c j • u)
    {α β : ℝ} (h0 : α * u row + β * F (Fin.last k) row = 0)
    (h1 : α * u height + β * F (Fin.last k) height = 0) : α = 0 ∧ β = 0 := by
  let x : EuclideanSpace ℝ (Fin (k + 2)) := α • u + β • F (Fin.last k)
  have hx : x = ∑ j : Fin k, x (depth j) • F j.castSucc + (∑ j : Fin k, x (depth j) * c j) • u := by
    have h2 : x = ∑ j : Fin k, x (depth j) • EuclideanSpace.single (depth j) 1 := by
      have hr : ∀ j : Fin k, (row : Fin (k + 2)) ≠ depth j := fun j h =>
        (Fin.castSucc_lt_last j).ne' (Fin.castSucc_injective _ h)
      have hh : ∀ j : Fin k, (height : Fin (k + 2)) ≠ depth j := fun j =>
        (Fin.castSucc_lt_last _).ne'
      refine ext_coords ((show x height = 0 from h1).trans ?_) ((show x row = 0 from h0).trans ?_)
        fun i => ?_
      · simp [hh]
      · simp [hr]
      · simp [depth, Pi.single_apply]
    simp only [hc, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul] at h2
    exact h2
  have h2 := congrArg (fun x => ⟪u, x⟫) hx
  simp only [x, inner_add_right, real_inner_smul_right, inner_sum, hFu, mul_zero, add_zero,
    Finset.sum_const_zero, zero_add] at h2
  have h3 := mul_right_cancel₀ (inner_self_ne_zero.2 hu) h2
  have h4 := Fintype.linearIndependent_iff.1 hF (Fin.snoc (fun j => x (depth j)) (-β)) (by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have h5 : α • u + β • F (Fin.last k) = _ := hx
    rw [h3] at h5
    linear_combination (norm := module) -h5)
  have h5 : ∀ j, x (depth j) = 0 := fun j => by simpa using h4 j.castSucc
  have h6 : β = 0 := by simpa using h4 (Fin.last k)
  exact ⟨by rw [h3]; exact Finset.sum_eq_zero fun j _ => by rw [h5 j, zero_mul], h6⟩

end Vectors

variable {k : ℕ} {a b : List Bool} {m n : ℕ} {M : FramedCurves k a b} {p : Fin a.length → ℝ}
  {q : Fin b.length → ℝ} {T : Set (EuclideanSpace ℝ (Fin (k + 2)))}
  {arc : Fin m → ℝ → EuclideanSpace ℝ (Fin (k + 2))}
  {circle : Fin n → ℝ → EuclideanSpace ℝ (Fin (k + 2))}
  {e : Fin m × Bool ≃ Fin a.length ⊕ Fin b.length} {ω : Fin m ⊕ Fin n → ℤˣ}

/-- **Rising arcs.**  Along an arc of a blackboard framed tangle that only rises or only falls, the
bases do not turn. -/
theorem IsScheme.eq_one_of_monotone (h : IsScheme M p q T arc circle e ω) (hM : M.IsBlackboard)
    {i : Fin m} (hi : Monotone (fun t => arc i t height) ∨ Antitone fun t => arc i t height) :
    ω (.inl i) = 1 := by
  let τ : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hτ : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hτc : Continuous τ := continuous_subtype_val.comp continuous_projIcc
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ1 : τ 1 = 1 := by simp [τ]
  have hd := (h.isParam.arc_contDiff i).differentiable (by simp)
  have hm : ∀ t, arc i t ∈ M.carrier := fun t => h.subset (h.isParam.arc_mem i t)
  let F : ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) := fun t => M.frameAt (arc i (τ t))
  let v : ℝ → EuclideanSpace ℝ (Fin (k + 2)) := fun t => deriv (arc i) (τ t)
  have hF : ∀ t, LinearIndependent ℝ (F t) := fun t => linearIndependent_frameAt (hm _)
  have hFc : Continuous F := (continuousOn_frameAt.comp_continuous
    (h.isParam.arc_contDiff i).continuous hm).comp hτc
  have hvc : Continuous v := ((h.isParam.arc_contDiff i).continuous_deriv (by simp)).comp hτc
  have hv : ∀ t, v t ≠ 0 := fun t h0 => by
    have h1 := h.isParam.arc_forward i _ (hτ t)
    rw [show deriv (arc i) (τ t) = 0 from h0, inner_zero_left] at h1
    exact h1.false
  have hvF : ∀ t j, ⟪v t, F t j⟫ = 0 := fun t j => inner_deriv_frameAt hd hm _ j
  have hcv : ∀ t (j : Fin k), ∃ c : ℝ,
      EuclideanSpace.single (depth j) 1 = F t j.castSucc + c • v t := fun t j => by
    have h1 := hM ⟨_, hm (τ t)⟩ j
    obtain ⟨c, hc⟩ := exists_smul_eq_of_inner (hF t) (hv t) (hvF t) fun l =>
      inner_frameAt (hm _) h1 l
    exact ⟨c, by rw [← hc, ← M.frameAt_eq (hm _), add_sub_cancel]⟩
  choose c hc using hcv
  -- the projections of the velocity and of the last vector keep their orientation
  let D : ℝ → ℝ := fun t => v t row * F t (Fin.last k) height - v t height * F t (Fin.last k) row
  have hD : Continuous D := by
    have h1 : ∀ l, Continuous fun t => F t (Fin.last k) l := fun l =>
      (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp ((continuous_apply _).comp hFc)
    have h2 : ∀ l, Continuous fun t => v t l := fun l =>
      (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp hvc
    exact ((h2 _).mul (h1 _)).sub ((h2 _).mul (h1 _))
  have hD0 : ∀ t, D t ≠ 0 := fun t h0 => by
    have key := fun α β => eq_zero_of_blackboard (α := α) (β := β) (hF t) (hv t) (hvF t) (hc t)
    obtain ⟨h1, h2⟩ := key (F t (Fin.last k) height) (-v t height) (by linear_combination h0)
      (by ring)
    obtain ⟨h3, h4⟩ := key (F t (Fin.last k) row) (-v t row) (by ring) (by linear_combination -h0)
    exact one_ne_zero (key 1 0 (by linarith) (by linarith)).1
  have hDD : ∀ t, 0 < D 0 * D t := fun t => by
    by_contra hle
    have h0 := mul_self_pos.2 (hD0 0)
    obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge (f := fun t => D 0 * D t)
      (continuous_const.mul hD) ⟨t, not_lt.1 hle⟩ ⟨0, h0.le⟩
    exact mul_ne_zero (hD0 0) (hD0 r) hr
  have hvv : ∀ t t', 0 ≤ v t height * v t' height := fun t t' => by
    have hdh : ∀ t, deriv (fun t => arc i t height) (τ t) = v t height := fun t =>
      ((EuclideanSpace.proj (𝕜 := ℝ) height).hasFDerivAt.comp_hasDerivAt _
        (hd (τ t)).hasDerivAt).deriv
    rw [← hdh, ← hdh]
    rcases hi with hi | hi
    · exact mul_nonneg hi.deriv_nonneg hi.deriv_nonneg
    · exact mul_nonneg_of_nonpos_of_nonpos hi.deriv_nonpos hi.deriv_nonpos
  -- the ends
  have hend : ∀ ε t, τ t = beyond ε 0 → F t = signFrame (endSign (e (i, ε))) := fun ε t ht => by
    show M.frameAt (arc i (τ t)) = _
    rw [ht, h.arc_eq, (h.hasPositions.endPoint_mem _).2]
    rfl
  have hF0 := hend false 0 (by simpa using hτ0)
  have hF1 := hend true 1 (by simpa using hτ1)
  have hDe : ∀ t s, F t = signFrame s → D t = -v t height * bif s then 1 else -1 := fun t s hs => by
    simp only [D, hs, signFrame_row]
    simp
  have hs : endSign (e (i, true)) = endSign (e (i, false)) := by
    have h1 := hDD 1
    have h2 := hvv 0 1
    rw [hDe _ _ hF0, hDe _ _ hF1] at h1
    revert h1
    cases endSign (e (i, true)) <;> cases endSign (e (i, false)) <;> simp <;> nlinarith
  rw [hs] at hF1
  have h1 := (h.hasTurning_arc i).comp_projIcc
  rw [hs, mul_inv_cancel_right] at h1
  generalize endSign (e (i, false)) = s₀ at hF0 hF1
  -- the unit vectors of the depths
  let W : ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) := fun t =>
    Fin.snoc (fun j => EuclideanSpace.single (depth j) 1) (F t (Fin.last k))
  have hW : Continuous W := continuous_pi fun j => by
    induction j using Fin.lastCases with
    | last => simpa [W, comp_def] using (continuous_apply (Fin.last k)).comp hFc
    | cast j => simpa [W] using continuous_const
  have hWs : ∀ t, F t = signFrame s₀ → F t = W t := fun t ht => funext fun j => by
    induction j using Fin.lastCases with
    | last => simp [W]
    | cast j => simp [W, ht, signFrame_depth]
  have h2 := HasTurning.of_frames hFc hW (fun t s _ => by
    convert linearIndependent_add_smul (hF t) (hv t) (hvF t)
      (Fin.snoc (fun j => s * c t j) 0) using 2 with j
    induction j using Fin.lastCases with
    | last => simp [W]
    | cast j =>
      simp only [W, Fin.snoc_castSucc]
      rw [hc t j, add_sub_cancel_left, smul_smul]) (hWs _ hF0) (hWs _ hF1) h1
  have hWi : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ fun j => W t j + s • (signFrame s₀ j - W t j) := fun t s hst => by
    have h3 := hDD t
    have h4 := hvv 0 t
    rw [hDe _ _ hF0] at h3
    have h5 : (F t (Fin.last k) + s • (signFrame s₀ (Fin.last k) - F t (Fin.last k))) row ≠ 0 ∨
        (F t (Fin.last k) + s • (signFrame s₀ (Fin.last k) - F t (Fin.last k))) height ≠ 0 := by
      by_contra! h6
      obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ (bif s₀ then 1 else -1) = σ :=
        ⟨_, by cases s₀ <;> simp, rfl⟩
      have h7 : F t (Fin.last k) row + s * (σ - F t (Fin.last k) row) = 0 := by
        simpa [signFrame_row, hσ'] using h6.1
      have h8 : F t (Fin.last k) height + s * (0 - F t (Fin.last k) height) = 0 := by
        simpa [signFrame_height] using h6.2
      rw [hσ'] at h3
      have h9 : (1 - s) * (-v 0 height * σ * D t) = -(s * (v 0 height * v t height)) := by
        simp only [D]
        linear_combination (-v 0 height * σ) * (v t row * h8 - v t height * h7) -
          s * (v 0 height * v t height) * hσ
      have h10 : s = 1 := by nlinarith [hst.1, hst.2, mul_nonneg hst.1 h4]
      rw [h10] at h7
      exact one_ne_zero (hσ.symm.trans (by rw [show σ = 0 by linarith, mul_zero]))
    convert linearIndependent_snoc h5 using 2 with j
    induction j using Fin.lastCases with
    | last => simp [W]
    | cast j => simp [W, signFrame_depth]
  have h3 := HasTurning.of_frames hW continuous_const hWi ((hWs _ hF0).symm.trans hF0)
    ((hWs _ hF1).symm.trans hF1) h2
  have h4 : HasTurning (fun _ => completion (signFrame s₀))
      (1 : spin (EuclideanSpace ℝ (Fin (k + 2)))) :=
    ⟨fun _ => endLift s₀, continuous_const, fun _ => rotation_endLift s₀, (one_mul _).symm⟩
  exact spinSign_injective _ ((h3.unique h4).trans (map_one _).symm)

end FieldTheoryResults.FramedCurves
