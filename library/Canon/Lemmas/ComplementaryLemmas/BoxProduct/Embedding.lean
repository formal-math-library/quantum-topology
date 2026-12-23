/-
The topology of the morphism spaces of orthogonal spectra.
-/
import Canon.AlgebraicTopology.Spectrum.Orthogonal.CoordinateFree
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.KProduct

/-!
# The morphism spaces of orthogonal spectra

The space `O(A, B)` is the one-point compactification of the space `ξ(A, B)` of pairs of an
isometric embedding `φ : A → B` and a vector `w` orthogonal to its image.  It is compact and
Hausdorff, composition is continuous, and so is the action `(v, (φ, w)) ↦ φ v + w` on spheres.

## Main statements

* `isClosed_orthogonalComplementBundle`: `ξ(A, B)` is closed in a vector space.
* `continuous_orthogonalEmbeddingSpace_comp`: composition is continuous.
* `continuous_onePoint_apply_add`: the action on spheres is continuous.
* `isGeneratedBy_orthogonalEmbeddingSpace_prod`: the product of `O(A, B)` with a compactly generated
  space is compactly generated.
-/

universe u

open KTop Topology
open scoped OnePoint

namespace ComplementaryLemmas.BoxProduct

/-- A map `OnePoint A × OnePoint B → OnePoint C` that extends a proper map of two variables and
sends all pairs with a point at infinity to infinity is continuous. -/
theorem continuous_onePoint_prod_of_proper {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {F : OnePoint A × OnePoint B → OnePoint C}
    {f : A × B → C} (hf : Continuous f)
    (hF : ∀ (x : A) (y : B), F ((x : OnePoint A), (y : OnePoint B)) = f (x, y))
    (hF₁ : ∀ y, F (∞, y) = ∞) (hF₂ : ∀ x, F (x, ∞) = ∞)
    (hK : ∀ K : Set C, IsCompact K → ∃ K₁ : Set A, ∃ K₂ : Set B, IsClosed K₁ ∧ IsCompact K₁ ∧
      IsClosed K₂ ∧ IsCompact K₂ ∧ ∀ x y, f (x, y) ∈ K → x ∈ K₁ ∧ y ∈ K₂) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, b⟩
  induction a using OnePoint.rec with
  | infty =>
    rw [ContinuousAt, hF₁, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    obtain ⟨K₁, K₂, hK₁c, hK₁k, -, -, hK⟩ := hK s hs
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hK₁c, hK₁k⟩)]
    rintro ⟨a', b'⟩ ha
    induction a' using OnePoint.rec with
    | infty => exact Or.inr (hF₁ b')
    | coe x =>
      induction b' using OnePoint.rec with
      | infty => exact Or.inr (hF₂ _)
      | coe y =>
        refine Or.inl ⟨f (x, y), fun h => ?_, (hF x y).symm⟩
        rcases ha with ⟨x', hx', hxx⟩ | ha
        · exact hx' (by rw [OnePoint.coe_injective hxx]; exact (hK x y h).1)
        · exact OnePoint.coe_ne_infty x ha
  | coe x =>
    induction b using OnePoint.rec with
    | infty =>
      rw [ContinuousAt, hF₂, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
      rintro s ⟨-, hs⟩
      obtain ⟨K₁, K₂, -, -, hK₂c, hK₂k, hK⟩ := hK s hs
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hK₂c, hK₂k⟩)]
      rintro ⟨a', b'⟩ hb
      induction a' using OnePoint.rec with
      | infty => exact Or.inr (hF₁ b')
      | coe x' =>
        induction b' using OnePoint.rec with
        | infty => exact Or.inr (hF₂ _)
        | coe y =>
          refine Or.inl ⟨f (x', y), fun h => ?_, (hF x' y).symm⟩
          rcases hb with ⟨y', hy', hyy⟩ | hb
          · exact hy' (by rw [OnePoint.coe_injective hyy]; exact (hK x' y h).2)
          · exact OnePoint.coe_ne_infty y hb
    | coe y =>
      have hc : ContinuousAt (F ∘ Prod.map ((↑) : A → OnePoint A) ((↑) : B → OnePoint B))
          (x, y) := by
        have : F ∘ Prod.map ((↑) : A → OnePoint A) ((↑) : B → OnePoint B) = (↑) ∘ f :=
          funext fun p => hF p.1 p.2
        rw [this]
        exact (OnePoint.continuous_coe.comp hf).continuousAt
      exact ((OnePoint.isOpenEmbedding_coe.prodMap
        OnePoint.isOpenEmbedding_coe).continuousAt_iff).mp hc

/-- The pairs of an isometric embedding and a vector orthogonal to its image form a closed set. -/
theorem isClosed_orthogonalComplementBundle (A B : Type u) [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] :
    IsClosed {p : (A →L[ℝ] B) × B | (∀ v, ‖p.1 v‖ = ‖v‖) ∧ ∀ v, inner ℝ (p.1 v) p.2 = 0} := by
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun v => isClosed_eq ?_ continuous_const).inter
    (isClosed_iInter fun v => isClosed_eq ?_ continuous_const)
  · exact ((ContinuousLinearMap.apply ℝ B v).continuous.comp continuous_fst).norm
  · exact ((ContinuousLinearMap.apply ℝ B v).continuous.comp continuous_fst).inner continuous_snd

/-- The space `ξ(A, B)` is locally compact. -/
theorem locallyCompactSpace_orthogonalComplementBundle (A B : Type u) [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] : LocallyCompactSpace (OrthogonalComplementBundle A B) :=
  (isClosed_orthogonalComplementBundle A B).locallyCompactSpace

/-- The pairs in `ξ(A, B)` with a vector of norm at most `R` form a closed and compact set. -/
theorem isClosed_isCompact_orthogonalComplementBundle (A B : Type u)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] [FiniteDimensional ℝ B] (R : ℝ) :
    IsClosed {p : OrthogonalComplementBundle A B | ‖p.1.2‖ ≤ R} ∧
      IsCompact {p : OrthogonalComplementBundle A B | ‖p.1.2‖ ≤ R} := by
  have hc : IsClosed {p : OrthogonalComplementBundle A B | ‖p.1.2‖ ≤ R} :=
    isClosed_le (continuous_snd.comp continuous_subtype_val).norm continuous_const
  refine ⟨hc, ?_⟩
  rw [Subtype.isCompact_iff]
  refine (isCompact_closedBall (0 : (A →L[ℝ] B) × B) (max 1 R)).of_isClosed_subset
    (((isClosed_orthogonalComplementBundle A B).isClosedEmbedding_subtypeVal).isClosedMap _ hc) ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_closedBall_zero_iff, norm_prod_le_iff]
  exact ⟨(ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [p.2.1 v, one_mul]).trans (le_max_left _ _), hp.trans (le_max_right _ _)⟩

/-- If `w` is orthogonal to the image of the isometric embedding `φ`, then `φ x + w` is at least as
long as `x` and as `w`. -/
theorem norm_le_norm_apply_add {A B : Type u}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (p : OrthogonalComplementBundle A B) (x : A) :
    ‖x‖ ≤ ‖p.1.1 x + p.1.2‖ ∧ ‖p.1.2‖ ≤ ‖p.1.1 x + p.1.2‖ := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real (p.2.2 x)
  rw [p.2.1 x] at h
  have h1 := norm_nonneg x
  have h2 := norm_nonneg p.1.2
  have h3 := norm_nonneg (p.1.1 x + p.1.2)
  constructor <;> nlinarith

/-- Composition `O(A, B) × O(B, C) → O(A, C)` is continuous. -/
theorem continuous_orthogonalEmbeddingSpace_comp (A B C : Type u)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [FiniteDimensional ℝ C] :
    Continuous fun p : OrthogonalEmbeddingSpace A B × OrthogonalEmbeddingSpace B C =>
      p.1.comp p.2 := by
  have hi (q : OrthogonalComplementBundle B C) (a b : B) :
      inner ℝ (q.1.1 a) (q.1.1 b) = inner ℝ a b :=
    (⟨q.1.1.toLinearMap, q.2.1⟩ : B →ₗᵢ[ℝ] C).inner_map_map a b
  have h₁ := continuous_subtype_val.comp (continuous_fst : Continuous
    fun r : OrthogonalComplementBundle A B × OrthogonalComplementBundle B C => r.1)
  have h₂ := continuous_subtype_val.comp (continuous_snd : Continuous
    fun r : OrthogonalComplementBundle A B × OrthogonalComplementBundle B C => r.2)
  refine continuous_onePoint_prod_of_proper (f := fun r : OrthogonalComplementBundle A B ×
      OrthogonalComplementBundle B C =>
    (⟨(r.2.1.1.comp r.1.1.1, r.2.1.1 r.1.1.2 + r.2.1.2), fun u => (r.2.2.1 _).trans (r.1.2.1 u),
      fun u => by simp only [ContinuousLinearMap.comp_apply, inner_add_right, hi, r.2.2.2,
        r.1.2.2, add_zero]⟩ : OrthogonalComplementBundle A C))
    ((((continuous_fst.comp h₂).clm_comp (continuous_fst.comp h₁)).prodMk
      (((continuous_fst.comp h₂).clm_apply (continuous_snd.comp h₁)).add
        (continuous_snd.comp h₂))).subtype_mk _) (fun _ _ => rfl)
    (fun y => by cases y <;> rfl) (fun x => by cases x <;> rfl) fun K hK => ?_
  obtain ⟨R, hR⟩ :=
    (hK.image (continuous_snd.comp continuous_subtype_val)).isBounded.subset_closedBall 0
  refine ⟨_, _, (isClosed_isCompact_orthogonalComplementBundle A B R).1,
    (isClosed_isCompact_orthogonalComplementBundle A B R).2,
    (isClosed_isCompact_orthogonalComplementBundle B C R).1,
    (isClosed_isCompact_orthogonalComplementBundle B C R).2, fun p q h => ?_⟩
  have hR' : ‖q.1.1 p.1.2 + q.1.2‖ ≤ R := mem_closedBall_zero_iff.1 (hR ⟨_, h, rfl⟩)
  exact ⟨(norm_le_norm_apply_add q p.1.2).1.trans hR', (norm_le_norm_apply_add q p.1.2).2.trans hR'⟩

/-- The action of `O(A, B)` on spheres, where `(φ, w)` takes `v` to `φ v + w`, is continuous. -/
theorem continuous_onePoint_apply_add {A B : Type u} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] {F : OnePoint A × OrthogonalEmbeddingSpace A B → OnePoint B}
    (hF : ∀ (v : A) (p : OrthogonalComplementBundle A B),
      F ((v : OnePoint A), (p : OrthogonalEmbeddingSpace A B)) = ↑(p.1.1 v + p.1.2))
    (hF₁ : ∀ p, F (∞, p) = ∞) (hF₂ : ∀ v, F (v, ∞) = ∞) : Continuous F := by
  refine continuous_onePoint_prod_of_proper (f := fun r : A × OrthogonalComplementBundle A B =>
    r.2.1.1 r.1 + r.2.1.2) ?_ hF hF₁ hF₂ fun K hK => ?_
  · exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).clm_apply
      continuous_fst).add (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨Metric.closedBall 0 R, _, Metric.isClosed_closedBall, isCompact_closedBall 0 R,
      (isClosed_isCompact_orthogonalComplementBundle A B R).1,
      (isClosed_isCompact_orthogonalComplementBundle A B R).2, fun v p h => ?_⟩
    have hR' : ‖p.1.1 v + p.1.2‖ ≤ R := mem_closedBall_zero_iff.1 (hR h)
    exact ⟨mem_closedBall_zero_iff.2 ((norm_le_norm_apply_add p v).1.trans hR'),
      (norm_le_norm_apply_add p v).2.trans hR'⟩

/-- The space `O(A, B)` is Hausdorff. -/
theorem t2Space_orthogonalEmbeddingSpace (A B : Type u)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] [FiniteDimensional ℝ B] : T2Space (OrthogonalEmbeddingSpace A B) :=
  have := locallyCompactSpace_orthogonalComplementBundle A B
  inferInstance

/-- The space `O(A, B)` is locally compact. -/
theorem locallyCompactSpace_orthogonalEmbeddingSpace (A B : Type u)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] [FiniteDimensional ℝ B] :
    LocallyCompactSpace (OrthogonalEmbeddingSpace A B) :=
  have := t2Space_orthogonalEmbeddingSpace A B
  inferInstance

/-- The product of `O(A, B)` with a compactly generated space is compactly generated. -/
theorem isGeneratedBy_orthogonalEmbeddingSpace_prod (A B T : Type) [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [TopologicalSpace T] [IsGeneratedBy KTest.{0} T] :
    IsGeneratedBy KTest.{0} (OrthogonalEmbeddingSpace A B × T) := by
  have := t2Space_orthogonalEmbeddingSpace A B
  have := OrthogonalSmash.isGeneratedBy_prod_compact T (OrthogonalEmbeddingSpace A B)
  exact (Homeomorph.prodComm _ _).isQuotientMap.isGeneratedBy

/-- A map of a disjoint union times a space to a disjoint union is continuous if it is so on the
parts. -/
theorem continuous_sigma_prod_map {ι Z : Type*} {S T : ι → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, TopologicalSpace (T i)] [TopologicalSpace Z]
    {g : ∀ i, S i × Z → T i} (hg : ∀ i, Continuous (g i)) :
    Continuous fun p : (Σ i, S i) × Z => (⟨p.1.1, g p.1.1 (p.1.2, p.2)⟩ : Σ i, T i) :=
  Continuous.comp (g := fun q : Σ i, S i × Z => (⟨q.1, g q.1 q.2⟩ : Σ i, T i))
    (continuous_sigma fun i => (continuous_sigmaMk (σ := T) (i := i)).comp (hg i))
    (Homeomorph.sigmaProdDistrib (X := S) (Y := Z)).continuous

end ComplementaryLemmas.BoxProduct
