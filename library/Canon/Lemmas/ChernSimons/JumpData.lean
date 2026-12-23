/-
Universal data of the trivial group whose phase is discontinuous along a smooth family.
-/
import Canon.Lemmas.ChernSimons.TrivialSphereBundle

/-!
# A discontinuous phase

The edge cochain of a function of the line, `σ ↦ f (σ v₁) - f (σ v₀)`, is a cocycle for every `f`,
so it may replace the cochain of the universal data of the trivial group. For a function with a
jump the phase of a segment times a cycle of the sphere jumps with the end of the segment.

## Main definitions

* `ChernSimons.TrivialGroup.jumpData`: the data with the edge cochain of a function.

## Main results

* `ChernSimons.SphereBundle.exists_phase_jump`: the phase is `1` over the segment of length zero
  and `i` over every other segment from zero to the right.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.TrivialGroup

attribute [local instance] charts lieGroup

/-- The edge cochain of a function of the line. -/
def jumpCochain (f : ℝ → ℝ) : (Manifold.SmoothSimplex 𝓘(ℝ, ℝ) ℝ 3 →₀ ℤ) →+ ℝ :=
  (Finsupp.linearCombination ℤ fun σ : Manifold.SmoothSimplex 𝓘(ℝ, ℝ) ℝ 3 =>
    f (σ.1 (stdSimplex.vertex 1)) - f (σ.1 (stdSimplex.vertex 0))).toAddMonoidHom

/-- It is a cocycle. -/
theorem jumpCochain_chainBoundary (f : ℝ → ℝ) (C : Manifold.SmoothSimplex 𝓘(ℝ, ℝ) ℝ 4 →₀ ℤ) :
    jumpCochain f (Manifold.chainBoundary 3 C) = 0 := by
  induction C using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, add_zero]
  | single σ n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_zsmul,
      Manifold.chainBoundary_single]
    have hv : ∀ (i : Fin 5) (v : Fin 4), (σ.comap i.succAbove).1 (stdSimplex.vertex v) =
        σ.1 (stdSimplex.vertex (i.succAbove v)) := fun i v =>
      congrArg σ.1 (stdSimplex.map_vertex _ _)
    simp only [jumpCochain, map_sum, map_zsmul, LinearMap.toAddMonoidHom_coe,
      Finsupp.linearCombination_single, one_smul, hv]
    simp [Fin.succAbove, Fin.sum_univ_succ]
    ring

/-- The universal data of the trivial group with the edge cochain of a function. -/
@[reducible] def jumpData (f : ℝ → ℝ) [MulAction Unit Unit] :
    UniversalData (𝓡 0) Unit (id : Unit → Unit) 0 :=
  { data 0 with
    cochain := jumpCochain f
    cochain_boundary := fun C => by
      simp [jumpCochain_chainBoundary, Manifold.chainIntegral_zero] }

/-- On a segment times a chain the cochain is the difference of the two ends. -/
theorem jumpCochain_crossOne {EM HM M : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    (f : ℝ → ℝ) {k : ℝ × M → ℝ} (hk : ContMDiff (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, ℝ) ∞ k)
    (s : Manifold.SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1) (y : Manifold.SmoothSimplex IM M 2 →₀ ℤ) :
    jumpCochain f (Manifold.pushChain hk 3 (Manifold.crossOne 2 (Finsupp.single s 1) y)) =
      vertexSum (fun q => f (k (s.1 (stdSimplex.vertex 1), q))) y -
        vertexSum (fun q => f (k (s.1 (stdSimplex.vertex 0), q))) y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp only [map_add, hc, hd]
    ring
  | single τ n =>
    have hv : ∀ (j : Fin 3) (v : Fin 4),
        (((s.comap (Manifold.edgeMap j)).prod (τ.comap j.predAbove)).map hk).1
            (stdSimplex.vertex v) =
          k (s.1 (stdSimplex.vertex (if v ≤ j.castSucc then 0 else 1)),
            τ.1 (stdSimplex.vertex (j.predAbove v))) := by
      intro j v
      show k (s.1 (stdSimplex.map (Manifold.edgeMap j) (stdSimplex.vertex v)),
        τ.1 (stdSimplex.map j.predAbove (stdSimplex.vertex v))) = _
      rw [stdSimplex.map_vertex, stdSimplex.map_vertex, Manifold.edgeMap]
    simp only [jumpCochain, LinearMap.toAddMonoidHom_coe, Manifold.crossOne_single, map_sum,
      map_smul, Manifold.pushChain_single, Finsupp.linearCombination_single, one_smul,
      one_mul, hv]
    simp [Fin.sum_univ_three, Fin.predAbove]
    ring

end ChernSimons.TrivialGroup

namespace ChernSimons.SphereBundle

open ChernSimons.TrivialGroup

attribute [local instance] charts lieGroup Manifold.connectedSpace_sphere

variable [MulAction Unit Unit]

/-- For suitable data a smooth family of classifying maps over the sphere has phase `1` over a
segment from `0` to `0` and phase `i` over every segment from `0` to a positive end. -/
theorem exists_phase_jump :
    ∃ (f : ℝ → ℝ) (K : ℝ × sphereBundle.bundle.E → ℝ)
      (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ K)
      (y : Manifold.SmoothFundamentalCycle sphereBundle.surface.orientation 2),
      PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) (jumpData f).connection sphereConnection.1 K ∧
        ∀ s : Manifold.SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1, s.1 (stdSimplex.vertex 0) = 0 →
          (s.1 (stdSimplex.vertex 1) = 0 →
            (jumpData f).productPhase (k := K) hk (Finsupp.single s 1) y.chain = 1) ∧
          (0 < s.1 (stdSimplex.vertex 1) →
            (jumpData f).productPhase (k := K) hk (Finsupp.single s 1) y.chain = Complex.I) := by
  classical
  obtain ⟨c, hc⟩ := Manifold.exists_smooth_fundamentalCycle_sphere_two
  obtain ⟨τ, h0, h1⟩ := Manifold.exists_smoothSimplex_antipodal
  have : IsManifold (𝓡 2) 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    IsManifold.of_le (n := ∞) (by decide)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun q => q.1 0
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g :=
    ((EuclideanSpace.proj (0 : Fin 3)).contDiff.contMDiff).comp contMDiff_coe_sphere
  let χ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun q => if 0 < g q then 1 else 0
  have hd : vertexSum χ (Manifold.chainBoundary 2 (Finsupp.single τ 1)) ≠ 0 := by
    have hv : ∀ i : Fin 4, (τ.comap i.succAbove).1 (stdSimplex.vertex 0) =
        τ.1 (stdSimplex.vertex (i.succAbove 0)) := fun i =>
      congrArg τ.1 (stdSimplex.map_vertex _ _)
    rw [Manifold.chainBoundary_single]
    simp only [map_sum, map_smul, Finsupp.linearCombination_single, one_smul, hv]
    simp [Fin.succAbove, Fin.sum_univ_succ, χ, g, h0, h1]
    norm_num
  obtain ⟨y, hy⟩ : ∃ y : Manifold.SmoothFundamentalCycle (Manifold.sphereOrientation 2) 2,
      vertexSum χ y.chain ≠ 0 := by
    by_cases hz : vertexSum χ c = 0
    · refine ⟨⟨_, Manifold.isFundamentalCycle_add_chainBoundary (n := 1) hc
        (Finsupp.single τ 1)⟩, ?_⟩
      rwa [map_add, hz, zero_add]
    · exact ⟨⟨c, hc⟩, hz⟩
  let a : ℝ := 1 / 4 / vertexSum χ y.chain
  let f : ℝ → ℝ := fun x => if 0 < x then a else 0
  have hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      fun z : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => z.1 * g z.2 :=
    contMDiff_fst.mul (hg.comp contMDiff_snd)
  refine ⟨f, fun z => z.1 * g z.2, hk, y, ⟨hk, fun _ _ _ => rfl,
    fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0))
      _ _⟩, fun s hs0 => ?_⟩
  have hval : ∀ t, 0 < t → vertexSum (fun q => f (t * g q)) y.chain = 1 / 4 := fun t ht => by
    have e : (fun q => f (t * g q)) = fun q => a • χ q := funext fun q => by
      by_cases hq : 0 < g q <;> simp [f, χ, hq, mul_pos_iff_of_pos_left ht]
    rw [e, show vertexSum (fun q => a • χ q) y.chain = a * vertexSum χ y.chain by
      simp [Finsupp.linearCombination_apply, Finsupp.mul_sum, mul_left_comm]]
    exact div_mul_cancel₀ _ hy
  have hzero : vertexSum (fun q => f (0 * g q)) y.chain = 0 := by
    simp [f, Finsupp.linearCombination_apply]
  refine ⟨fun hs1 => ?_, fun hs1 => ?_⟩ <;>
    show ((AddCircle.toCircle ((jumpCochain f _ : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) = _ <;>
    erw [jumpCochain_crossOne f hk s y.chain] <;>
    simp only [hs0, hzero, sub_zero]
  · simp only [hs1, hzero]
    simp
  · rw [hval _ hs1, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
      show (((2 * Real.pi * (1 / 4) : ℝ) : ℂ) * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I by
        push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I

end ChernSimons.SphereBundle

end
