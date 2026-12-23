import Canon.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

open Bundle Manifold Set Metric
open scoped Manifold ContDiff

namespace ParallelizableExamples

/-- The closed half-space `ℍⁿ` (`EuclideanHalfSpace n`), a manifold with boundary modelled on
itself, is parallelizable, with model fibre `ℝⁿ`.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; this example is the
library's own.
Catalogue: ht-def-parallelizable-manifold. -/
theorem isParallelizable_euclideanHalfSpace (n : ℕ) [NeZero n] :
    IsParallelizable (𝓡∂ n) (EuclideanHalfSpace n) :=
  ⟨trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡∂ n)) 0,
    by simp [chartAt_self_eq], inferInstance⟩

/-- The half-plane `ℍ²` is parallelizable by a trivialization;
at the boundary point `0` it sends the outward vector `-e₀` to itself, so the fibre there is all
of `ℝ²`, not a half-plane.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; this example is the
library's own.
Catalogue: ht-def-parallelizable-manifold. -/
theorem halfPlane_trivialization_outward :
    ∃ e : Trivialization (EuclideanSpace ℝ (Fin 2))
        (π (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2) : EuclideanHalfSpace 2 → Type _)),
      e.baseSet = univ ∧ e.IsLinear ℝ ∧
        e ⟨0, -EuclideanSpace.single 0 1⟩ = (0, -EuclideanSpace.single 0 1) ∧
        -EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∉ range (𝓡∂ 2) := by
  refine ⟨trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) 0,
    by simp [chartAt_self_eq], inferInstance, ?_, ?_⟩
  · exact trivializationAt_model_space_apply _ _
  · rw [range_modelWithCornersEuclideanHalfSpace]
    simp

/-- Over `ℝ²` there is a trivialization of `τ` whose base set is all of `ℝ²` but which is not
linear on the fibres: it sends the zero vector at `0` to `e₀`. So the fibrewise linearity clause
(`e.IsLinear ℝ`) in parallelizability is not implied by the other clauses.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; this example is the
library's own.
Catalogue: ht-def-parallelizable-manifold. -/
theorem exists_trivialization_univ_not_isLinear :
    ∃ e : Trivialization (EuclideanSpace ℝ (Fin 2))
        (π (EuclideanSpace ℝ (Fin 2)) (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) → Type _)),
      e.baseSet = univ ∧ ¬ e.IsLinear ℝ := by
  set e₀ := trivializationAt (EuclideanSpace ℝ (Fin 2))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) → Type _) 0
  have hb : e₀.baseSet = univ := by simp [e₀, chartAt_self_eq]
  refine ⟨e₀.transFiberHomeomorph (Homeomorph.addRight (EuclideanSpace.single 0 1)), hb, ?_⟩
  intro h
  have h0 := (h.linear 0 (hb ▸ mem_univ _)).map_zero
  simp [Trivialization.transFiberHomeomorph_apply] at h0
  have hz : (e₀ ⟨0, 0⟩).2 = 0 := by
    simp only [e₀, trivializationAt_model_space_apply]
    rfl
  have h1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := by
    rw [← h0, hz]
    exact (zero_add (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).symm
  simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h1

/-- On the sphere `S²` the trivialization of `τ` at a point `v`, built from the stereographic
chart, is linear on the fibres, but its base set is `S² ∖ {-v}`: it is not a parallelization.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; this example is the
library's own.
Catalogue: ht-def-parallelizable-manifold. -/
theorem trivializationAt_sphere_baseSet (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (trivializationAt (EuclideanSpace ℝ (Fin 2))
        (TangentSpace (𝓡 2) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Type _) v).IsLinear ℝ ∧
      (trivializationAt (EuclideanSpace ℝ (Fin 2))
        (TangentSpace (𝓡 2) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Type _) v).baseSet =
        {-v}ᶜ ∧
      (trivializationAt (EuclideanSpace ℝ (Fin 2))
        (TangentSpace (𝓡 2) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Type _) v).baseSet ≠
        univ := by
  have hb : (trivializationAt (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡 2) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Type _) v).baseSet =
      {-v}ᶜ := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    rw [TangentBundle.trivializationAt_baseSet]
    exact stereographic'_source (-v)
  refine ⟨inferInstance, hb, ?_⟩
  rw [hb]
  intro h
  exact (h ▸ mem_univ (-v) : -v ∈ ({-v}ᶜ : Set _)) rfl

/-- The closed interval `[0, 1]`, a compact manifold with boundary with two charts, is
parallelizable. Neither chart trivialization of `τ` does it alone: the one at `0` misses `1`, the
one at `1` misses `0`. The parallelization is the first on `[0, 1/2]` and the second, followed by
its linear change of coordinates to the first at `1/2`, on `(1/2, 1]`.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; this example is the
library's own.
Catalogue: ht-def-parallelizable-manifold. -/
theorem isParallelizable_unitInterval :
    IsParallelizable (𝓡∂ 1) (Icc (0 : ℝ) 1) ∧
      (trivializationAt (EuclideanSpace ℝ (Fin 1))
        (TangentSpace (𝓡∂ 1) : Icc (0 : ℝ) 1 → Type _) ⟨0, le_rfl, zero_le_one⟩).baseSet ≠
        univ ∧
      (trivializationAt (EuclideanSpace ℝ (Fin 1))
        (TangentSpace (𝓡∂ 1) : Icc (0 : ℝ) 1 → Type _) ⟨1, zero_le_one, le_rfl⟩).baseSet ≠
        univ := by
  set e := trivializationAt (EuclideanSpace ℝ (Fin 1))
    (TangentSpace (𝓡∂ 1) : Icc (0 : ℝ) 1 → Type _) ⟨0, le_rfl, zero_le_one⟩
  set e' := trivializationAt (EuclideanSpace ℝ (Fin 1))
    (TangentSpace (𝓡∂ 1) : Icc (0 : ℝ) 1 → Type _) ⟨1, zero_le_one, le_rfl⟩
  have he : e.baseSet = {z | z.val < 1} := by
    simp only [e, TangentBundle.trivializationAt_baseSet]
    rw [Icc_chartedSpaceChartAt_of_le_top (by norm_num)]
    rfl
  have he' : e'.baseSet = {z | 0 < z.val} := by
    simp only [e', TangentBundle.trivializationAt_baseSet]
    rw [Icc_chartedSpaceChartAt_of_top_le (by norm_num)]
    rfl
  let a : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have ha : a ∈ e.baseSet := by
    rw [he]
    show (1 / 2 : ℝ) < 1
    norm_num
  have ha' : a ∈ e'.baseSet := by
    rw [he']
    show (0 : ℝ) < 1 / 2
    norm_num
  refine ⟨⟨e.piecewiseLe e' a ha ha', ?_, ⟨fun b _ => ?_⟩⟩, ?_, ?_⟩
  · show (Iic a).ite e.baseSet e'.baseSet = univ
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ≤ a
    · refine Or.inl ⟨?_, hz⟩
      rw [he]
      show z.val < 1
      have : z.val ≤ 1 / 2 := hz
      linarith
    · refine Or.inr ⟨?_, hz⟩
      rw [he']
      show 0 < z.val
      have : 1 / 2 < z.val := lt_of_not_ge hz
      linarith
  · by_cases hba : b ≤ a
    · have hbe : b ∈ e.baseSet := by
        rw [he]
        show b.val < 1
        have : b.val ≤ 1 / 2 := hba
        linarith
      have hfun : (fun v : TangentSpace (𝓡∂ 1) b => ((e.piecewiseLe e' a ha ha') ⟨b, v⟩).2) =
          fun v => (e ⟨b, v⟩).2 := by
        funext v
        have hT : (e.piecewiseLe e' a ha ha') ⟨b, v⟩ = e ⟨b, v⟩ :=
          ite_cond_eq_true _ _ (eq_true hba)
        exact congrArg Prod.snd hT
      rw [hfun]
      exact Trivialization.IsLinear.linear (R := ℝ) (e := e) b hbe
    · have hbe' : b ∈ e'.baseSet := by
        rw [he']
        show 0 < b.val
        have : 1 / 2 < b.val := lt_of_not_ge hba
        linarith
      have hc : e'.coordChange e a = ⇑(e'.coordChangeL ℝ e a) := by
        funext y
        rw [Trivialization.coordChangeL_apply e' e ⟨ha', ha⟩, Trivialization.coordChange,
          ← e'.mk_symm ha']
      have hfun : (fun v : TangentSpace (𝓡∂ 1) b => ((e.piecewiseLe e' a ha ha') ⟨b, v⟩).2) =
          fun v => e'.coordChangeL ℝ e a (e' ⟨b, v⟩).2 := by
        funext v
        have hT : (e.piecewiseLe e' a ha ha') ⟨b, v⟩ =
            ((e' ⟨b, v⟩).1, e'.coordChange e a (e' ⟨b, v⟩).2) :=
          ite_cond_eq_false _ _ (eq_false hba)
        rw [hT, hc]
      rw [hfun]
      have hl := Trivialization.IsLinear.linear (R := ℝ) (e := e') b hbe'
      exact ⟨fun x y => by simp only [hl.map_add, map_add],
        fun c x => by simp only [hl.map_smul, map_smul]⟩
  · intro h
    have h1 : (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1) ∈ e.baseSet := h ▸ mem_univ _
    rw [he] at h1
    exact lt_irrefl (1 : ℝ) h1
  · intro h
    have h0 : (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ e'.baseSet := h ▸ mem_univ _
    rw [he'] at h0
    exact lt_irrefl (0 : ℝ) h0

end ParallelizableExamples
