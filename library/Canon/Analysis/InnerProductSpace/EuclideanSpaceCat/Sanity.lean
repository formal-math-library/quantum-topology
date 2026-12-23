import Canon.Analysis.InnerProductSpace.EuclideanSpaceCat
import Canon.Lemmas.Analysis.LinearIsometrySpace
import Mathlib.CategoryTheory.Iso
import Mathlib.Topology.Maps.Basic

/-!
# Tests for the topological category `L` of linear isometric embeddings

* Objects: every real inner product space of finite dimension is an object; whatever is
  isometric to an object has finite dimension.
* Morphisms: a linear map between two objects is a morphism exactly when it preserves the inner
  products; morphisms are injective; there is a morphism from `V` to `W` exactly when
  `dim V ≤ dim W`; every endomorphism is an isomorphism.
* Topology: the sets of morphisms are compact Hausdorff spaces, and composition and evaluation
  are continuous; these spaces, the identity maps and composition are those of the enriched
  category; for a morphism `φ : V ⟶ W` the map `A ↦ A ∘ φ` from the endomorphisms of `W`,
  the orthogonal group `O(W)`, onto `L(V, W)` is a quotient map whose fibres are the cosets of
  the subgroup fixing `φ(V)`; an orthonormal basis of `V` identifies `L(V, W)` with the space of
  orthonormal frames of `W`; the morphisms from the line to `W` are the unit sphere of `W`.
-/

namespace EuclideanSpaceCat

universe u

open CategoryTheory
open scoped InnerProductSpace

/-! ### Objects -/

/-- Every real inner product space of finite dimension is, up to an isometric isomorphism, an
object. -/
theorem exists_linearIsometryEquiv (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ V : EuclideanSpaceCat.{u}, Nonempty (V ≃ₗᵢ[ℝ] E) :=
  ⟨⟨E⟩, ⟨LinearIsometryEquiv.refl ℝ E⟩⟩

/-- A real inner product space that is isometrically isomorphic to an object has finite
dimension. -/
theorem finiteDimensional_of_linearIsometryEquiv {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (V : EuclideanSpaceCat.{u}) (e : V ≃ₗᵢ[ℝ] E) :
    FiniteDimensional ℝ E :=
  e.toLinearEquiv.finiteDimensional

/-- The real sequence space `ℓ²(ℕ)` is not an object, even up to an isometric isomorphism. -/
theorem not_exists_linearIsometryEquiv_lp :
    ¬ ∃ V : EuclideanSpaceCat.{0}, Nonempty (V ≃ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2) := by
  rintro ⟨V, ⟨e⟩⟩
  exact LinearIsometry.not_finiteDimensional_lp (finiteDimensional_of_linearIsometryEquiv V e)

/-- The space `ℝⁿ` with its standard inner product, an object. -/
noncomputable def euclid (n : ℕ) : EuclideanSpaceCat.{0} := ⟨EuclideanSpace ℝ (Fin n)⟩

/-- The object `ℝⁿ` has dimension `n`. -/
theorem finrank_euclid (n : ℕ) : Module.finrank ℝ (euclid n) = n := by
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
  rw [finrank_euclideanSpace, Fintype.card_fin]

/-! ### Morphisms -/

/-- Two morphisms with the same values are equal. -/
theorem hom_ext_apply {V W : EuclideanSpaceCat.{u}} {f g : V ⟶ W} (h : ∀ x, f x = g x) :
    f = g :=
  LinearIsometry.ext h

/-- The composite of two morphisms is the composite of the maps. -/
theorem comp_apply_eq {V W X : EuclideanSpaceCat.{u}} (f : V ⟶ W) (g : W ⟶ X) (x : V) :
    (f ≫ g) x = g (f x) :=
  rfl

/-- The identity morphism is the identity map. -/
theorem id_apply_eq (V : EuclideanSpaceCat.{u}) (x : V) : (𝟙 V : V ⟶ V) x = x :=
  rfl

/-- A linear map between two objects is (the map of) a morphism exactly when it preserves the
inner products. -/
theorem exists_hom_iff_inner {V W : EuclideanSpaceCat.{u}} (φ : V →ₗ[ℝ] W) :
    (∃ f : V ⟶ W, ∀ x, f x = φ x) ↔ ∀ x y, ⟪φ x, φ y⟫_ℝ = ⟪x, y⟫_ℝ := by
  constructor
  · rintro ⟨f, hf⟩ x y
    rw [← hf x, ← hf y]
    exact LinearIsometry.inner_map_map (f : V →ₗᵢ[ℝ] W) x y
  · intro h
    exact ⟨φ.isometryOfInner h, fun x => rfl⟩

/-- A morphism is a linear map. -/
theorem map_add_smul {V W : EuclideanSpaceCat.{u}} (f : V ⟶ W) (c : ℝ) (x y : V) :
    f (c • x + y) = c • f x + f y := by
  have h := (toContinuousLinearMap f).map_add (c • x) y
  rw [(toContinuousLinearMap f).map_smul] at h
  exact h

/-- A morphism preserves the norm. -/
theorem norm_apply {V W : EuclideanSpaceCat.{u}} (f : V ⟶ W) (x : V) : ‖f x‖ = ‖x‖ :=
  LinearIsometry.norm_map (f : V →ₗᵢ[ℝ] W) x

/-- A morphism is injective: it is an embedding. -/
theorem injective {V W : EuclideanSpaceCat.{u}} (f : V ⟶ W) : Function.Injective f :=
  LinearIsometry.injective (f : V →ₗᵢ[ℝ] W)

/-- There is a morphism from `V` to `W` exactly when the dimension of `V` is at most that of
`W`. -/
theorem nonempty_hom_iff (V W : EuclideanSpaceCat.{u}) :
    Nonempty (V ⟶ W) ↔ Module.finrank ℝ V ≤ Module.finrank ℝ W :=
  LinearIsometry.nonempty_iff_finrank_le

/-- There is a morphism from the line to the plane. -/
theorem nonempty_hom_euclid : Nonempty (euclid 1 ⟶ euclid 2) := by
  refine (nonempty_hom_iff (euclid 1) (euclid 2)).mpr ?_
  rw [finrank_euclid, finrank_euclid]
  omega

/-- There is no morphism from the plane to the line. -/
theorem isEmpty_hom_euclid : IsEmpty (euclid 2 ⟶ euclid 1) := by
  refine not_nonempty_iff.mp fun h => ?_
  have h1 := (nonempty_hom_iff (euclid 2) (euclid 1)).mp h
  rw [finrank_euclid, finrank_euclid] at h1
  omega

/-- Multiplication by `2` on the line is linear and is not a morphism. -/
theorem not_exists_hom_two_smul :
    ¬ ∃ f : (⟨ℝ⟩ : EuclideanSpaceCat.{0}) ⟶ ⟨ℝ⟩, ∀ x : ℝ, f x = 2 * x := by
  rintro ⟨f, hf⟩
  have h := norm_apply f (1 : ℝ)
  rw [hf 1, mul_one, norm_one] at h
  norm_num at h

/-- Every endomorphism is an isomorphism: the endomorphisms of `V` are the orthogonal
transformations of `V`. -/
theorem isIso_of_endo {V : EuclideanSpaceCat.{u}} (f : V ⟶ V) : IsIso f := by
  let e : V ≃ₗᵢ[ℝ] V := LinearIsometry.toLinearIsometryEquiv (f : V →ₗᵢ[ℝ] V) rfl
  refine ⟨⟨e.symm.toLinearIsometry, hom_ext_apply fun x => ?_, hom_ext_apply fun x => ?_⟩⟩
  · exact e.symm_apply_apply x
  · exact e.apply_symm_apply x

/-- A morphism between objects of different dimensions is not an isomorphism. -/
theorem not_isIso_of_finrank_ne {V W : EuclideanSpaceCat.{u}} (f : V ⟶ W)
    (h : Module.finrank ℝ V ≠ Module.finrank ℝ W) : ¬ IsIso f := by
  intro hf
  have h1 := (nonempty_hom_iff V W).mp ⟨f⟩
  have h2 := (nonempty_hom_iff W V).mp ⟨inv f⟩
  exact h (le_antisymm h1 h2)

/-! ### The topology of the sets of morphisms -/

theorem isInducing_toContinuousLinearMap (V W : EuclideanSpaceCat.{u}) :
    Topology.IsInducing (toContinuousLinearMap : (V ⟶ W) → V →L[ℝ] W) :=
  ⟨rfl⟩

theorem isEmbedding_toContinuousLinearMap (V W : EuclideanSpaceCat.{u}) :
    Topology.IsEmbedding (toContinuousLinearMap : (V ⟶ W) → V →L[ℝ] W) :=
  ⟨isInducing_toContinuousLinearMap V W, LinearIsometry.toContinuousLinearMap_injective⟩

/-- The sets of morphisms are Hausdorff spaces. -/
theorem t2Space_hom (V W : EuclideanSpaceCat.{u}) : T2Space (V ⟶ W) :=
  (isEmbedding_toContinuousLinearMap V W).t2Space

/-- The sets of morphisms are compact spaces. -/
theorem compactSpace_hom (V W : EuclideanSpaceCat.{u}) : CompactSpace (V ⟶ W) := by
  refine isCompact_univ_iff.mp ?_
  rw [(isInducing_toContinuousLinearMap V W).isCompact_iff, Set.image_univ]
  exact LinearIsometry.isCompact_range_toContinuousLinearMap

/-- Composition is continuous: `L` is a topological category. -/
theorem continuous_comp (V W X : EuclideanSpaceCat.{u}) :
    Continuous fun p : (V ⟶ W) × (W ⟶ X) => p.1 ≫ p.2 := by
  refine (isInducing_toContinuousLinearMap V X).continuous_iff.mpr ?_
  have h1 : Continuous fun p : (V ⟶ W) × (W ⟶ X) => toContinuousLinearMap p.1 :=
    (isInducing_toContinuousLinearMap V W).continuous.comp continuous_fst
  have h2 : Continuous fun p : (V ⟶ W) × (W ⟶ X) => toContinuousLinearMap p.2 :=
    (isInducing_toContinuousLinearMap W X).continuous.comp continuous_snd
  exact h2.clm_comp h1

/-- Evaluation is continuous. -/
theorem continuous_eval (V W : EuclideanSpaceCat.{u}) :
    Continuous fun p : (V ⟶ W) × V => p.1 p.2 := by
  have h1 : Continuous fun p : (V ⟶ W) × V => toContinuousLinearMap p.1 :=
    (isInducing_toContinuousLinearMap V W).continuous.comp continuous_fst
  exact h1.clm_apply continuous_snd

/-- For a morphism `φ : V ⟶ W`, every morphism from `V` to `W` is `A ∘ φ` for an orthogonal
transformation `A` of `W`. -/
theorem exists_comp_eq {V W : EuclideanSpaceCat.{u}} (φ ψ : V ⟶ W) :
    ∃ A : W ⟶ W, φ ≫ A = ψ := by
  obtain ⟨A, hA⟩ := LinearIsometry.exists_linearIsometryEquiv_comp_eq
    (φ : V →ₗᵢ[ℝ] W) (ψ : V →ₗᵢ[ℝ] W)
  exact ⟨A.toLinearIsometry, hom_ext_apply hA⟩

/-- The topology of `L(V, W)` is the quotient topology of the orthogonal group `O(W)`, the
endomorphisms of `W`, along `A ↦ A ∘ φ`, for every morphism `φ : V ⟶ W`. -/
theorem isQuotientMap_comp {V W : EuclideanSpaceCat.{u}} (φ : V ⟶ W) :
    Topology.IsQuotientMap fun A : W ⟶ W => φ ≫ A := by
  have hc : Continuous fun A : W ⟶ W => φ ≫ A :=
    (continuous_comp V W W).comp (continuous_const.prodMk continuous_id)
  have : CompactSpace (W ⟶ W) := compactSpace_hom W W
  have : T2Space (V ⟶ W) := t2Space_hom V W
  exact hc.isClosedMap.isQuotientMap hc fun ψ => exists_comp_eq φ ψ

/-- The fibres of `A ↦ A ∘ φ` are the cosets `A · O(φ⊥)` of the group of the orthogonal
transformations of `W` that fix the image of `φ`. -/
theorem comp_eq_comp_iff {V W : EuclideanSpaceCat.{u}} (φ : V ⟶ W) (A B : W ⟶ W) :
    φ ≫ A = φ ≫ B ↔ ∃ C : W ⟶ W, (∀ v, C (φ v) = φ v) ∧ B = C ≫ A := by
  constructor
  · intro h
    have hA : IsIso A := isIso_of_endo A
    refine ⟨B ≫ inv A, fun v => ?_, ?_⟩
    · have h1 : (φ ≫ B ≫ inv A) v = φ v := by
        rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      exact h1
    · rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · rintro ⟨C, hC, rfl⟩
    have h1 : φ ≫ C = φ := hom_ext_apply hC
    rw [← Category.assoc, h1]

/-- An orthonormal basis `v₁, …, v_k` of `V` identifies `L(V, W)` with a closed subspace of
`Wᵏ`, by `φ ↦ (φ(v₁), …, φ(v_k))`. -/
theorem isClosedEmbedding_frame {V W : EuclideanSpaceCat.{u}} {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) :
    Topology.IsClosedEmbedding fun (φ : V ⟶ W) (i : ι) => φ (b i) := by
  have : CompactSpace (V ⟶ W) := compactSpace_hom V W
  refine Continuous.isClosedEmbedding (continuous_pi fun i => ?_) ?_
  · exact (continuous_eval V W).comp (continuous_id.prodMk continuous_const)
  · exact LinearIsometry.frame_injective b

/-- The image of `L(V, W)` in `Wᵏ` is the Stiefel manifold of the orthonormal `k`-frames
of `W`. -/
theorem range_frame {V W : EuclideanSpaceCat.{u}} {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) :
    Set.range (fun (φ : V ⟶ W) (i : ι) => φ (b i)) = {w : ι → W | Orthonormal ℝ w} :=
  LinearIsometry.range_frame b

/-- The morphisms from the line to `W` are the unit vectors of `W`. -/
theorem range_eval_one (W : EuclideanSpaceCat.{0}) :
    Set.range (fun φ : (⟨ℝ⟩ : EuclideanSpaceCat.{0}) ⟶ W => φ (1 : ℝ)) =
      Metric.sphere (0 : W) 1 := by
  ext w
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨φ, rfl⟩
    exact (norm_apply φ (1 : ℝ)).trans norm_one
  · intro hw
    refine ⟨LinearIsometry.ofUnitVector w hw, ?_⟩
    exact one_smul ℝ w

/-- There are infinitely many morphisms from the line to the plane `ℂ`, so that the topology of
a set of morphisms is not discrete. -/
theorem not_discreteTopology_hom :
    ¬ DiscreteTopology ((⟨ℝ⟩ : EuclideanSpaceCat.{0}) ⟶ (⟨ℂ⟩ : EuclideanSpaceCat.{0})) := by
  intro h
  have : CompactSpace ((⟨ℝ⟩ : EuclideanSpaceCat.{0}) ⟶ (⟨ℂ⟩ : EuclideanSpaceCat.{0})) :=
    compactSpace_hom _ _
  have hfin : Finite ((⟨ℝ⟩ : EuclideanSpaceCat.{0}) ⟶ (⟨ℂ⟩ : EuclideanSpaceCat.{0})) :=
    finite_of_compact_of_discrete
  have hinf : Infinite (ℝ →ₗᵢ[ℝ] ℂ) := LinearIsometry.infinite_real_complex
  exact not_finite (ℝ →ₗᵢ[ℝ] ℂ)

/-! ### The enriched category -/

open MonoidalCategory

/-- The unit of the enriched category at `V` is the identity map of `V`. -/
theorem eId_apply (V : EuclideanSpaceCat.{u}) (x : V) :
    toContinuousLinearMap (show V ⟶ V from eId TopCat.{u} V PUnit.unit) x = x :=
  rfl

/-- The composition of the enriched category is the composition of maps. -/
theorem eComp_apply (V W X : EuclideanSpaceCat.{u}) (f : V ⟶ W) (g : W ⟶ X) (x : V) :
    toContinuousLinearMap (show V ⟶ X from eComp TopCat.{u} V W X (f, g)) x = g (f x) :=
  rfl

/-- An orthonormal basis of `V` identifies the space of morphisms of the enriched category from
`V` to `W` with the Stiefel manifold of orthonormal frames of `W`. -/
theorem nonempty_homeomorph_eHom_frames {V W : EuclideanSpaceCat.{u}} {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) :
    Nonempty ((V ⟶[TopCat.{u}] W : TopCat.{u}) ≃ₜ {w : ι → W | Orthonormal ℝ w}) :=
  ⟨(isClosedEmbedding_frame b).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_frame b))⟩

/-- The space of morphisms of the enriched category from the line to the plane is not discrete. -/
theorem not_discreteTopology_eHom :
    ¬ DiscreteTopology ((⟨ℝ⟩ : EuclideanSpaceCat.{0}) ⟶[TopCat.{0}]
      (⟨ℂ⟩ : EuclideanSpaceCat.{0}) : TopCat.{0}) :=
  not_discreteTopology_hom

end EuclideanSpaceCat
