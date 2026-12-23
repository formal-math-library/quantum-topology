import Canon.Geometry.Manifold.Analytic.GeometricCategory
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.Compact

universe u

open scoped Manifold ContDiff Topology
open TopologicalSpace Set Filter

noncomputable section

/-- `x ↦ x²` is a proper map `ℝ → ℝ`. Catalogue: rt-def-analytic-geometric-category. -/
theorem isProperMap_real_sq : IsProperMap (fun x : ℝ => x ^ 2) := by
  have e : (fun x : ℝ => x ^ 2) = fun x => ‖x‖ ^ 2 := funext fun x => by
    rw [Real.norm_eq_abs, sq_abs]
  refine isProperMap_iff_tendsto_cocompact.2 ⟨by fun_prop, ?_⟩
  have h₁ : Tendsto (fun x : ℝ => ‖x‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  have h₂ : Tendsto (fun x : ℝ => ‖x‖ ^ 2) (cocompact ℝ) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp h₁
  rw [e]
  exact h₂.mono_right atTop_le_cocompact

namespace AnalyticGeometricCategory

/-- Every analytic-geometric category contains the closed half-line `[0, ∞) ⊆ ℝ`, the image of
`ℝ` under the proper analytic map `x ↦ x²`. Catches axiom (3) stated with preimages (then the
clopen sets form an example). Catalogue: rt-def-analytic-geometric-category. -/
theorem Ici_zero_mem (C : AnalyticGeometricCategory.{0}) :
    Ici (0 : ℝ) ∈ C.sets 𝓘(ℝ, ℝ) ℝ := by
  have h := C.image_mem 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 2)
    (contMDiff_iff_contDiff.2 (contDiff_id.pow 2)) isProperMap_real_sq univ (C.univ_mem _ _)
  convert h using 1
  ext y
  refine ⟨fun hy => ⟨√y, trivial, Real.sq_sqrt hy⟩, ?_⟩
  rintro ⟨x, -, rfl⟩
  exact sq_nonneg x

/-- No analytic-geometric category contains the bounded set `{1/(n+1) : n ∈ ℕ} ⊆ ℝ`: it is
countable, so has empty interior, so its frontier contains it and is infinite. Catches a
definition without axiom (5) (then the power sets form an example).
Catalogue: rt-def-analytic-geometric-category. -/
theorem range_inv_succ_not_mem (C : AnalyticGeometricCategory.{u}) :
    range (fun n : ℕ => (ULift.up ((n : ℝ) + 1)⁻¹ : ULift.{u} ℝ)) ∉
      C.sets 𝓘(ℝ, ULift.{u} ℝ) (ULift.{u} ℝ) := by
  intro hA
  set A := range (fun n : ℕ => (ULift.up ((n : ℝ) + 1)⁻¹ : ULift.{u} ℝ))
  have hb : Bornology.IsBounded A := by
    refine (Metric.isBounded_closedBall (x := (0 : ULift.{u} ℝ)) (r := 1)).subset ?_
    rintro _ ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff, ULift.norm_up, norm_inv, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by simp)
  have hint : interior A = ∅ :=
    interior_eq_empty_iff_dense_compl.2 ((countable_range _).dense_compl ℝ)
  have hsub : A ⊆ frontier A := fun x hx => ⟨subset_closure hx, by rw [hint]; exact id⟩
  have hinf : A.Infinite := infinite_range_of_injective fun m n h => by
    simpa using ULift.up.inj h
  exact hinf ((C.finite_frontier A hA hb).subset hsub)

/-- An analytic-geometric category is stable under restriction to an open submanifold `U`
(axiom (4) for the cover `{U, M}`). Catches axiom (4) with only the gluing direction.
Catalogue: rt-def-analytic-geometric-category. -/
theorem preimage_val_mem (C : AnalyticGeometricCategory.{u})
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ω M]
    (U : Opens M) {A : Set M} (hA : A ∈ C.sets I M) :
    ((↑) : U → M) ⁻¹' A ∈ C.sets I U := by
  let V : ULift.{u} Bool → Opens M := fun b => cond b.down U ⊤
  have hV : iSup V = ⊤ := eq_top_iff.2 (le_iSup_of_le (⟨false⟩ : ULift.{u} Bool) le_rfl)
  exact (C.mem_iff_forall_opens I A V hV).1 hA ⟨true⟩

end AnalyticGeometricCategory

section Subanalytic

/-- A proper map stays proper when its codomain is replaced by `univ`.
Catalogue: rt-def-subanalytic-category. -/
theorem isProperMap_codRestrict_univ' {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsProperMap f) (h : ∀ x, f x ∈ (univ : Set Y)) :
    IsProperMap (univ.codRestrict f h) :=
  (Homeomorph.Set.univ Y).symm.isProperMap.comp hf

/-- `x ↦ -x²` is a proper map `ℝ → ℝ`. Catalogue: rt-def-subanalytic-category. -/
theorem isProperMap_real_neg_sq : IsProperMap (fun x : ℝ => -x ^ 2) :=
  (Homeomorph.neg ℝ).isProperMap.comp isProperMap_real_sq

/-- A map `ℝ → ℝ × ℝ` whose first coordinate is proper is proper.
Catalogue: rt-def-subanalytic-category. -/
theorem isProperMap_of_fst {f : ℝ → ℝ × ℝ} (hf : Continuous f) (h : IsProperMap (Prod.fst ∘ f)) :
    IsProperMap f :=
  isProperMap_of_comp_of_t2 hf continuous_fst h

/-- `ℝ` with its standard chart as a proper analytic image of itself (identity) and
`(-∞, 0]` as the proper analytic image of `x ↦ -x²`. Catalogue: rt-def-subanalytic-category. -/
theorem isProperAnalyticImageIn_univ_Iic :
    IsProperAnalyticImageIn 𝓘(ℝ, ℝ) univ (univ : Set ℝ) ∧
      IsProperAnalyticImageIn 𝓘(ℝ, ℝ) univ (Iic (0 : ℝ)) := by
  refine ⟨⟨ℝ, ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, 𝓘(ℝ, ℝ),
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, id,
      fun _ => trivial, contMDiff_id, isProperMap_codRestrict_univ' isProperMap_id _, range_id⟩,
    ⟨ℝ, ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, 𝓘(ℝ, ℝ),
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      fun x => -x ^ 2, fun _ => trivial, contMDiff_iff_contDiff.2 ((contDiff_id.pow 2).neg),
      isProperMap_codRestrict_univ' isProperMap_real_neg_sq _, ?_⟩⟩
  ext y
  refine ⟨?_, fun hy => ⟨√(-y), ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact neg_nonpos.2 (sq_nonneg x)
  · change -√(-y) ^ 2 = y
    rw [Real.sq_sqrt (neg_nonneg.2 hy), neg_neg]

/-- Degenerate case: `∅` and `M` are objects of the subanalytic category `Can(M)` for every
manifold `M` (for the empty manifold, `C(M) = {∅}`). `M ∩ M = M ∖ ∅`, with `M` the image of the
identity and `∅` the image of the inclusion of the empty open submanifold; `∅ ∩ M = ∅ ∖ ∅`.
Catches a `Can(M)` missing `∅` or `M` (e.g. built from non-empty or from bounded images only).
Catalogue: rt-def-subanalytic-category. -/
theorem empty_mem_and_univ_mem_subanalyticSetSystem
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ω M] :
    (∅ : Set M) ∈ subanalyticSetSystem I M ∧ (univ : Set M) ∈ subanalyticSetSystem I M := by
  have hU : IsProperAnalyticImageIn I univ (univ : Set M) :=
    ⟨E, H, M, inferInstance, inferInstance, inferInstance, inferInstance, I, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, id, fun _ => trivial,
      contMDiff_id, (Homeomorph.Set.univ M).symm.isProperMap, range_id⟩
  have h0 : IsProperAnalyticImageIn I univ (∅ : Set M) := by
    have hE : IsEmpty (⊥ : Opens M) := ⟨fun x => x.2⟩
    refine ⟨E, H, (⊥ : Opens M), inferInstance, inferInstance, inferInstance, inferInstance, I,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Subtype.val,
      fun _ => trivial, contMDiff_subtype_val, ?_, ?_⟩
    · exact isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_of_discreteTopology,
        fun s _ => by rw [image_eq_empty.2 (eq_empty_of_isEmpty s)]; exact isClosed_empty,
        fun y => by rw [eq_empty_of_isEmpty (_ ⁻¹' {y})]; exact isCompact_empty⟩
    · exact range_eq_empty _
  refine ⟨fun p => ⟨univ, isOpen_univ, trivial, 1, fun _ => ∅, fun _ => ∅, fun _ => h0,
    fun _ => h0, ?_⟩, fun p => ⟨univ, isOpen_univ, trivial, 1, fun _ => univ, fun _ => ∅,
    fun _ => hU, fun _ => h0, ?_⟩⟩
  · simp only [empty_inter, sdiff_self, iUnion_empty]
  · simp only [inter_univ, sdiff_empty, iUnion_const]

/-- The open half-line `(0, ∞) = ℝ ∖ (-∞, 0]` is an object of the subanalytic category `Can(ℝ)`.
It is not closed, so not a proper analytic image: catches `Can` built from proper images only.
Catalogue: rt-def-subanalytic-category. -/
theorem Ioi_mem_subanalyticSetSystem : Ioi (0 : ℝ) ∈ subanalyticSetSystem 𝓘(ℝ, ℝ) ℝ := by
  intro p
  refine ⟨univ, isOpen_univ, trivial, 1, fun _ => univ, fun _ => Iic 0,
    fun _ => isProperAnalyticImageIn_univ_Iic.1, fun _ => isProperAnalyticImageIn_univ_Iic.2, ?_⟩
  ext x
  simp

/-- The identity of `(0, ∞)` is a morphism of the subanalytic category: its graph
`{(x, x) : x > 0}` is the diagonal of `ℝ²` minus the image of `x ↦ (-x², -x²)`. The graph is not
closed in `ℝ²`: catches a graph condition asking for a (closed) proper image.
Catalogue: rt-def-subanalytic-category. -/
theorem isSubanalyticMap_id_Ioi :
    IsSubanalyticMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : Ioi (0 : ℝ) → Ioi (0 : ℝ)) := by
  have hsq : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ω (fun x : ℝ => -x ^ 2) :=
    contMDiff_iff_contDiff.2 ((contDiff_id.pow 2).neg)
  refine ⟨Ioi_mem_subanalyticSetSystem, Ioi_mem_subanalyticSetSystem, continuous_id, fun p => ?_⟩
  refine ⟨univ, isOpen_univ, trivial, 1, fun _ => range (fun x : ℝ => (x, x)),
    fun _ => range (fun x : ℝ => (-x ^ 2, -x ^ 2)), fun _ => ?_, fun _ => ?_, ?_⟩
  · exact ⟨ℝ, ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, 𝓘(ℝ, ℝ),
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      fun x => (x, x), fun _ => trivial, contMDiff_id.prodMk contMDiff_id,
      isProperMap_codRestrict_univ'
        (isProperMap_of_fst (f := fun x : ℝ => (x, x)) (by fun_prop) isProperMap_id) _, rfl⟩
  · exact ⟨ℝ, ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, 𝓘(ℝ, ℝ),
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      fun x => (-x ^ 2, -x ^ 2), fun _ => trivial, hsq.prodMk hsq,
      isProperMap_codRestrict_univ' (isProperMap_of_fst (f := fun x : ℝ => (-x ^ 2, -x ^ 2))
        (by fun_prop) isProperMap_real_neg_sq) _,
      rfl⟩
  · ext q
    rw [inter_univ, iUnion_const]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      have hx' : (0 : ℝ) < x := hx
      refine ⟨⟨x, rfl⟩, ?_⟩
      rintro ⟨w, hw⟩
      have h1 : -w ^ 2 = x := congrArg Prod.fst hw
      linarith [sq_nonneg w]
    · rintro ⟨⟨x, rfl⟩, hx⟩
      have hpos : (0 : ℝ) < x := by
        by_contra hlt
        have hle : x ≤ 0 := not_lt.1 hlt
        refine hx ⟨√(-x), ?_⟩
        have h := Real.sq_sqrt (neg_nonneg.2 hle)
        simp only [h, neg_neg]
      exact ⟨⟨x, hpos⟩, rfl⟩

/-- The step function `ℝ → ℝ`, `0` on `(-∞, 0]` and `1` on `(0, ∞)`, is not a morphism of the
subanalytic category: it is discontinuous, although its graph is subanalytic. Catches a definition
of morphisms by the graph condition alone. Catalogue: rt-def-subanalytic-category. -/
theorem not_isSubanalyticMap_step :
    ¬ IsSubanalyticMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun x : (univ : Set ℝ) => (⟨if 0 < (x : ℝ) then 1 else 0, trivial⟩ : (univ : Set ℝ))) := by
  rintro ⟨-, -, hc, -⟩
  set g : ℝ → ℝ := fun x => if 0 < x then 1 else 0
  have hg : Continuous g :=
    continuous_subtype_val.comp (hc.comp (continuous_id.subtype_mk fun _ => trivial))
  have hset : g ⁻¹' {1} = Ioi 0 := by
    ext x
    by_cases hx : 0 < x <;> simp [g, hx]
  have hcl : IsClosed (Ioi (0 : ℝ)) := hset ▸ isClosed_singleton.preimage hg
  have h0 : (0 : ℝ) ∈ Ioi 0 := by
    rw [← hcl.closure_eq, closure_Ioi]
    exact le_refl (0 : ℝ)
  exact lt_irrefl (0 : ℝ) h0

end Subanalytic

