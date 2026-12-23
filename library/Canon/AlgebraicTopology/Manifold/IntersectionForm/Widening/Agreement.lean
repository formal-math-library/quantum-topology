import Canon.AlgebraicTopology.Manifold.IntersectionForm


open CategoryTheory Opposite

universe u

namespace AlgebraicTopology.IntersectionFormAgreement

open Simplicial

theorem mem_range_pushSimplex_iff (X : TopCat.{u}) (A : Set X) (k : ℕ)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    σ ∈ Set.range ((TopCat.toSSet.map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ X)).app
          (op (SimplexCategory.mk k))) ↔
      Set.range (X.toSSetObjEquiv (op (SimplexCategory.mk k)) σ) ⊆ A := by
  have key : ∀ τ, X.toSSetObjEquiv (op (SimplexCategory.mk k))
      ((TopCat.toSSet.map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ X)).app
          (op (SimplexCategory.mk k)) τ) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)).comp
        ((TopCat.of A).toSSetObjEquiv (op (SimplexCategory.mk k)) τ) := fun τ => rfl
  constructor
  · rintro ⟨τ, rfl⟩
    rw [key]
    rintro _ ⟨p, rfl⟩
    exact ((TopCat.of A).toSSetObjEquiv (op (SimplexCategory.mk k)) τ p).2
  · intro h
    refine ⟨((TopCat.of A).toSSetObjEquiv (op (SimplexCategory.mk k))).symm
      ⟨Set.codRestrict (X.toSSetObjEquiv (op (SimplexCategory.mk k)) σ) A
        fun p => h ⟨p, rfl⟩,
        (X.toSSetObjEquiv (op (SimplexCategory.mk k)) σ).continuous.codRestrict
          fun p => h ⟨p, rfl⟩⟩, ?_⟩
    apply (X.toSSetObjEquiv (op (SimplexCategory.mk k))).injective
    rw [key, Equiv.apply_symm_apply]
    rfl

theorem isRelativeCycle_succ_iff_mem_range (X : TopCat.{u}) (A : Set X) (k : ℕ)
    (c : X.SingularChain (k + 1)) :
    IsRelativeCycle X A c ↔ X.singularBoundary k c ∈ LinearMap.range (TopCat.pushChain
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ X) k) := by
  rw [LinearMap.range_eq_map, ← Finsupp.supported_univ, TopCat.pushChain,
    Finsupp.lmapDomain_supported, Set.image_univ, Finsupp.mem_supported]
  exact ⟨fun h σ hσ => (mem_range_pushSimplex_iff X A k σ).2 (h σ hσ),
    fun h σ hσ => (mem_range_pushSimplex_iff X A k σ).1 (h hσ)⟩

theorem isRelativeCycle_succ_iff_mkQ_eq_zero (X : TopCat.{u}) (A : Set X) (k : ℕ)
    (c : X.SingularChain (k + 1)) :
    IsRelativeCycle X A c ↔ (LinearMap.range (TopCat.pushChain
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ X) k)).mkQ
        (X.singularBoundary k c) = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact isRelativeCycle_succ_iff_mem_range X A k c

end AlgebraicTopology.IntersectionFormAgreement
