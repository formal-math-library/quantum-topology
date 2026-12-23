/-
Disjoint unions of piecewise-linear manifolds in a normed space.
-/
import Canon.FurtherTheorems.TuraevShadow.Proofs.TraceOrientation

/-!
# Disjoint unions of piecewise-linear manifolds

Finitely many disjoint closed manifolds form one, with the union of the boundaries as boundary.

## Main results

* `FurtherTheorems.ShadowExistence.isLocallyCube_iUnion`, `boundarySet_iUnion`
* `FurtherTheorems.ShadowExistence.exists_disjoint_embeddings`: finitely many spaces embed disjointly
  in one.
-/

open Set Metric PLBlob PLTopology Geometry Geometry.SimplicialComplex HandleCalculus Canon

noncomputable section

namespace FurtherTheorems.ShadowExistence

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Finite ι]
  {P : ι → Set F} {k : ℕ}

/-- Near a point of one of finitely many disjoint closed sets the union is that set. -/
theorem sameGerm_iUnion (hc : ∀ i, IsClosed (P i)) (hd : Pairwise (Function.onFun Disjoint P))
    {i : ι} {x : F} (hx : x ∈ P i) : SameGerm (⋃ i, P i) x (P i) x := by
  refine sameGerm_of_eventually (mem_iUnion.2 ⟨i, hx⟩) ?_
  have : IsClosed (⋃ j : {j // j ≠ i}, P j) := isClosed_iUnion_of_finite fun j => hc j
  filter_upwards [this.isOpen_compl.mem_nhds fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact (hd j.2).notMem_of_mem_left hj hx] with y hy
  refine ⟨fun h => mem_iUnion.2 ⟨i, h⟩, fun h => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  by_cases hji : j = i
  · exact hji ▸ hj
  · exact absurd (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩) hy

/-- Finitely many disjoint closed manifolds form a manifold. -/
theorem isLocallyCube_iUnion (hc : ∀ i, IsClosed (P i)) (hd : Pairwise (Function.onFun Disjoint P))
    (h : ∀ i, ∀ x ∈ P i, IsLocallyCube k (P i) x) :
    ∀ x ∈ ⋃ i, P i, IsLocallyCube k (⋃ i, P i) x := fun x hx => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact isLocallyCube_of_sameGerm (sameGerm_iUnion hc hd hi) (h i x hi)

/-- The boundary of a disjoint union is the union of the boundaries. -/
theorem boundarySet_iUnion [NeZero k] (hc : ∀ i, IsClosed (P i))
    (hd : Pairwise (Function.onFun Disjoint P)) :
    boundarySet k (⋃ i, P i) = ⋃ i, boundarySet k (P i) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (boundarySet_subset _ hx)
    exact ⟨i, (mem_boundarySet_iff_of_sameGerm (sameGerm_iUnion hc hd hi)).1 hx⟩
  · rintro ⟨i, hi⟩
    exact (mem_boundarySet_iff_of_sameGerm (sameGerm_iUnion hc hd (boundarySet_subset _ hi))).2 hi

/-- Finitely many finite-dimensional spaces have disjoint affine embeddings in one `ℝⁿ`. -/
theorem exists_disjoint_embeddings {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] :
    ∃ (n : ℕ) (f : ∀ i, E i →ᴬ[ℝ] (Fin n → ℝ)) (g : ∀ i, (Fin n → ℝ) →ᴬ[ℝ] E i),
      (∀ i x, g i (f i x) = x) ∧ ∀ i j, i ≠ j → ∀ x y, f i x ≠ f j y := by
  classical
  have := Fintype.ofFinite ι
  let n := Module.finrank ℝ ((ι → ℝ) × ∀ i, E i)
  let φ : ((ι → ℝ) × ∀ i, E i) ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let f : ∀ i, E i →L[ℝ] (Fin n → ℝ) := fun i => φ.toContinuousLinearMap.comp
    ((ContinuousLinearMap.inr ℝ (ι → ℝ) (∀ i, E i)).comp (ContinuousLinearMap.single ℝ E i))
  let g : ∀ i, (Fin n → ℝ) →L[ℝ] E i := fun i => ((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ (ι → ℝ) (∀ i, E i))).comp φ.symm.toContinuousLinearMap
  refine ⟨n, fun i => (f i).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (E i) (φ (Pi.single i 1, 0)), fun i => (g i).toContinuousAffineMap,
    fun i x => ?_, fun i j hij x y h => ?_⟩
  · simp [f, g]
  · have := congrArg (fun z => (φ.symm z).1 i) h
    simp [f, hij] at this

end FurtherTheorems.ShadowExistence
