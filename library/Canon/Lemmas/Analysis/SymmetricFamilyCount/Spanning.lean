/-
Finitely many fields of perturbation which span the cokernels along a compact set of zeros.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Perturbation
import Canon.Lemmas.FloerAnalysis.TR.RegularOpen
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Artinian.Module

/-!
# Spanning fields

The derivative in `D`, the direction of the phases and the values of finitely many fields span
`H` on an open set of points; if the fields detect the kernels on a compact set, finitely many of
them span there.

## Main definitions and results

* `SymmetricFamilyCount.fieldRow`: the vectors which border the derivative.
* `SymmetricFamilyCount.IsSpanning`: they span together with the range.
* `SymmetricFamilyCount.exists_finset_isSpanning`: finitely many fields suffice.
-/

open Set Filter Topology Module
open scoped RealInnerProductSpace ContDiff

namespace SymmetricFamilyCount

variable {D H G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [Group G] [MulAction G D] {ι κ : Type*} [Fintype ι]

/-- The map `(c, r) ↦ c v + ∑ i, r i V i`. -/
noncomputable def fieldRow (v : H) (V : ι → H) : ℝ × (ι → ℝ) →L[ℝ] H :=
  (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).smulRight v +
    ∑ i, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) ∘L
      ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).smulRight (V i)

@[simp]
theorem fieldRow_apply (v : H) (V : ι → H) (q : ℝ × (ι → ℝ)) :
    fieldRow v V q = q.1 • v + ∑ i, q.2 i • V i := by
  simp [fieldRow]

/-- The range of `A`, the vector `v` and the vectors `V i` span `H`. -/
def IsSpanning (A : D →L[ℝ] H) (v : H) (V : ι → H) : Prop :=
  Function.Surjective
    (A ∘L .fst ℝ D (ℝ × (ι → ℝ)) + fieldRow v V ∘L .snd ℝ D (ℝ × (ι → ℝ)))

theorem isSpanning_iff {A : D →L[ℝ] H} {v : H} {V : ι → H} :
    IsSpanning A v V ↔ ∀ y, ∃ w : D, ∃ c : ℝ, ∃ r : ι → ℝ, A w + c • v + ∑ i, r i • V i = y := by
  simp only [IsSpanning, Function.Surjective, Prod.exists, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    fieldRow_apply, add_assoc]

/-- Spanning is carried by linear isometries. -/
theorem IsSpanning.map {A A' : D →L[ℝ] H} {v v' : H} {V V' : ι → H} (h : IsSpanning A v V)
    (e : D ≃L[ℝ] D) (f : H ≃ₗᵢ[ℝ] H) (hA : ∀ w, A' (e w) = f (A w)) (hv : v' = f v)
    (hV : ∀ i, V' i = f (V i)) : IsSpanning A' v' V' := by
  rw [isSpanning_iff] at h ⊢
  intro y
  obtain ⟨w, c, r, hw⟩ := h (f.symm y)
  refine ⟨e w, c, r, ?_⟩
  rw [hA, hv]
  simp only [hV, ← map_smul, ← map_sum, ← map_add, hw, LinearIsometryEquiv.apply_symm_apply]

variable [CompleteSpace D] [CompleteSpace H] {j : D →L[ℝ] H}

theorem eventually_isSpanning {X : Type*} [TopologicalSpace X] {x₀ : X} {A : X → D →L[ℝ] H}
    {v : X → H} {V : ι → X → H} (hA : ContinuousAt A x₀) (hv : ContinuousAt v x₀)
    (hV : ∀ i, ContinuousAt (V i) x₀) (hcr : SpectralFlow.CompactResolvent j (A x₀))
    (h : IsSpanning (A x₀) (v x₀) fun i => V i x₀) :
    ∀ᶠ x in 𝓝 x₀, IsSpanning (A x) (v x) fun i => V i x := by
  have hc : ContinuousAt (fun x => A x ∘L .fst ℝ D (ℝ × (ι → ℝ))
      + fieldRow (v x) (fun i => V i x) ∘L .snd ℝ D (ℝ × (ι → ℝ))) x₀ := by
    have hR : ContinuousAt (fun x => fieldRow (v x) fun i => V i x) x₀ := by
      have hsr : ∀ (f : ℝ × (ι → ℝ) →L[ℝ] ℝ) (y : H),
          f.smulRight y = ContinuousLinearMap.smulRightL ℝ (ℝ × (ι → ℝ)) H f y := fun f y => rfl
      simp only [fieldRow, hsr]
      fun_prop
    fun_prop
  exact hc.eventually (FloerAnalysis.eventually_surjective_of_closedComplemented h
    (isFredholm_coprod hcr _).closedComplemented_ker)

/-- Finitely many fields which detect the finite dimensional kernel make the operator spanning. -/
theorem exists_finset_isSpanning_of_detect {A : D →L[ℝ] H} {v : H}
    (hA : SpectralFlow.CompactResolvent j A) {V : κ → H}
    (hdet : ∀ w, A w = 0 → ⟪v, j w⟫ = 0 → w ≠ 0 → ∃ k, ⟪V k, j w⟫ ≠ 0) :
    ∃ F : Finset κ, IsSpanning A v fun i : F => V i := by
  classical
  have : FiniteDimensional ℝ (LinearMap.ker (A : D →ₗ[ℝ] H)) := by
    have hK := (isFredholm_coprod hA (0 : (Fin 0 → ℝ) →L[ℝ] H)).finite_ker
    refine Module.Finite.of_injective (LinearMap.codRestrict
      (A ∘L .fst ℝ D (Fin 0 → ℝ) + (0 : (Fin 0 → ℝ) →L[ℝ] H) ∘L .snd ℝ D (Fin 0 → ℝ)).ker
      ((LinearMap.inl ℝ D (Fin 0 → ℝ)).comp (LinearMap.ker (A : D →ₗ[ℝ] H)).subtype)
      fun w => ?_) (fun w w' hw => Subtype.ext (congrArg Prod.fst (congrArg Subtype.val hw) :))
    simp
  -- the vectors of the kernel missed by a finite set of fields
  let M : Finset κ → Submodule ℝ (LinearMap.ker (A : D →ₗ[ℝ] H)) := fun F =>
    LinearMap.ker ((((innerSL ℝ v) ∘L j).toLinearMap.prod
      (LinearMap.pi fun i : F => ((innerSL ℝ (V i)) ∘L j).toLinearMap)).comp
        (LinearMap.ker (A : D →ₗ[ℝ] H)).subtype)
  obtain ⟨N, ⟨F, rfl⟩, hmin⟩ :=
    (IsWellFounded.wf : WellFounded
      ((· < ·) : Submodule ℝ (LinearMap.ker (A : D →ₗ[ℝ] H)) → _ → Prop)).has_min (range M)
      ⟨M ∅, mem_range_self _⟩
  have hM : ∀ (F : Finset κ) (x : LinearMap.ker (A : D →ₗ[ℝ] H)),
      x ∈ M F ↔ ⟪v, j (x : D)⟫ = 0 ∧ ∀ i ∈ F, ⟪V i, j (x : D)⟫ = 0 := fun F x => by
    simp [M, funext_iff]
  refine ⟨F, surjective_coprod_of_detect hA _ fun w hw hr => by_contra fun hne => ?_⟩
  have h1 : ⟪v, j w⟫ = 0 := by simpa using hr (1, 0)
  have h2 : ∀ i ∈ F, ⟪V i, j w⟫ = 0 := fun i hi => by
    simpa [Pi.single_apply] using hr (0, Pi.single (⟨i, hi⟩ : F) 1)
  obtain ⟨k, hk⟩ := hdet w hw h1 hne
  refine hmin (M (insert k F)) (mem_range_self _) (lt_of_le_of_ne (fun x hx => ?_) fun he => ?_)
  · exact (hM _ _).2 ⟨((hM _ _).1 hx).1, fun i hi =>
      ((hM _ _).1 hx).2 i (Finset.mem_insert_of_mem hi)⟩
  · have hx : (⟨w, hw⟩ : LinearMap.ker (A : D →ₗ[ℝ] H)) ∈ M (insert k F) := by
      rw [he]
      exact (hM _ _).2 ⟨h1, h2⟩
    exact hk (((hM _ _).1 hx).2 k (Finset.mem_insert_self k F))

omit [CompleteSpace D] [CompleteSpace H] in
/-- More fields keep spanning. -/
theorem IsSpanning.mono {A : D →L[ℝ] H} {v : H} {V : κ → H} {F F' : Finset κ} (hF : F ⊆ F')
    (h : IsSpanning A v fun i : F => V i) : IsSpanning A v fun i : F' => V i := by
  classical
  rw [isSpanning_iff] at h ⊢
  intro y
  obtain ⟨w, c, r, hw⟩ := h y
  refine ⟨w, c, fun i => if hi : (i : κ) ∈ F then r ⟨i, hi⟩ else 0, ?_⟩
  rw [← hw]
  congr 1
  refine (Finset.sum_of_injOn (fun i : F => (⟨i, hF i.2⟩ : F')) (fun i _ i' _ hii => ?_)
    (fun i _ => Finset.mem_univ _) (fun i _ hi => ?_) (fun i _ => ?_)).symm
  · exact Subtype.ext (congrArg (fun z : F' => (z : κ)) hii)
  · simp only
    rw [dif_neg, zero_smul]
    exact fun hiF => hi ⟨⟨i, hiF⟩, Finset.mem_univ _, rfl⟩
  · simp

/-- **Finitely many fields span along a compact set**, if the fields detect the kernels there. -/
theorem exists_finset_isSpanning {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {A : X → D →L[ℝ] H} {v : X → H} {V : κ → X → H} (hA : ∀ x ∈ K, ContinuousAt A x)
    (hv : ∀ x ∈ K, ContinuousAt v x) (hV : ∀ k, ∀ x ∈ K, ContinuousAt (V k) x)
    (hcr : ∀ x ∈ K, SpectralFlow.CompactResolvent j (A x))
    (hdet : ∀ x ∈ K, ∀ w, A x w = 0 → ⟪v x, j w⟫ = 0 → w ≠ 0 → ∃ k, ⟪V k x, j w⟫ ≠ 0) :
    ∃ F : Finset κ, ∀ x ∈ K, IsSpanning (A x) (v x) fun i : F => V i x := by
  classical
  choose! F hF using fun x hx => exists_finset_isSpanning_of_detect (hcr x hx) (hdet x hx)
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover
    (fun x => {y | IsSpanning (A y) (v y) fun i : F x => V i y})
    fun x hx => eventually_isSpanning (hA x hx) (hv x hx) (fun i => hV i x hx) (hcr x hx) (hF x hx)
  refine ⟨t.biUnion F, fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hcov hy)
  exact IsSpanning.mono (V := fun k => V k y) (Finset.subset_biUnion_of_mem F hx) hxy

end SymmetricFamilyCount
