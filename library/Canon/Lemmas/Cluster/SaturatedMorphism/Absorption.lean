/-
Isomorphisms and mutations in the saturated groupoid, and maps out of the saturated group.
-/
import Canon.Cluster.SaturatedMorphism

/-!
# Absorption of feed isomorphisms and maps out of the saturated modular group

A feed isomorphism is absorbed by a mutation on either side, so `σ ∘ μ_k = μ_{σ k} ∘ σ`. A
multiplicative invariant of the transformations from a feed to itself that does not see the
identifications factors uniquely through the saturated modular group, with the same image; in
this way that group maps onto each of its quotients given on transformations, such as the cluster
modular group.

## Main results

* `Cluster.isSameMorphism_mutation_iso`: absorption.
* `Cluster.existsUnique_monoidHom_of_isSameMorphism`: maps out of the group.
-/

universe u

open CategoryTheory

namespace Cluster

/-- A mutation followed by a feed isomorphism is the mutation of the composite bijection. -/
theorem isSameMorphism_mutationPath_comp_isoPath {f g l : IndexedFeed.{u}} {k : f.1}
    {μ : f.1 ≃ g.1} {σ : g.1 ≃ l.1} (hμ : f.2.IsMutation g.2 k μ)
    (hσ : g.2.IsIsomorphism l.2 σ) (h : f.2.IsMutation l.2 k (μ.trans σ)) :
    IsSameMorphism ((mutationPath k μ hμ : Quiver.Path f g).comp (isoPath σ hσ))
      (mutationPath k (μ.trans σ) h) :=
  CategoryTheory.Quotient.sound SaturatedRel.{u}
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, k, μ, σ, hμ, hσ, h, rfl, rfl⟩))))

/-- A feed isomorphism followed by a mutation is the mutation of the composite bijection. -/
theorem isSameMorphism_isoPath_comp_mutationPath {f g l : IndexedFeed.{u}} {k : g.1}
    {σ : f.1 ≃ g.1} {μ : g.1 ≃ l.1} (hσ : f.2.IsIsomorphism g.2 σ)
    (hμ : g.2.IsMutation l.2 k μ) (h : f.2.IsMutation l.2 (σ.symm k) (σ.trans μ)) :
    IsSameMorphism ((isoPath σ hσ : Quiver.Path f g).comp (mutationPath k μ hμ))
      (mutationPath (σ.symm k) (σ.trans μ) h) :=
  CategoryTheory.Quotient.sound SaturatedRel.{u}
    (Or.inr (Or.inr (Or.inl ⟨g, σ, k, μ, hσ, hμ, h, rfl, rfl⟩)))

/-- Absorption: `σ ∘ μ_k = μ_{σ k} ∘ σ`. A mutation in the direction `k` followed by the feed
isomorphism `σ` is the feed isomorphism followed by the mutation in the direction of the image of
`k`, whenever the bijections agree. -/
theorem isSameMorphism_mutation_iso {f g f' g' : IndexedFeed.{u}} {k : f.1} {μ : f.1 ≃ g.1}
    {σ : g.1 ≃ g'.1} {τ : f.1 ≃ f'.1} {μ' : f'.1 ≃ g'.1} (hμ : f.2.IsMutation g.2 k μ)
    (hσ : g.2.IsIsomorphism g'.2 σ) (hτ : f.2.IsIsomorphism f'.2 τ)
    (hμ' : f'.2.IsMutation g'.2 (τ k) μ') (h : τ.trans μ' = μ.trans σ)
    (hμσ : f.2.IsMutation g'.2 k (μ.trans σ)) :
    IsSameMorphism ((mutationPath k μ hμ : Quiver.Path f g).comp (isoPath σ hσ))
      ((isoPath τ hτ : Quiver.Path f f').comp (mutationPath (τ k) μ' hμ')) := by
  refine (isSameMorphism_mutationPath_comp_isoPath hμ hσ hμσ).trans
    (Eq.trans ?_ (isSameMorphism_isoPath_comp_mutationPath hτ hμ'
      (by rw [τ.symm_apply_apply, h]; exact hμσ)).symm)
  simp only [τ.symm_apply_apply, h]

/-- A multiplicative invariant of the transformations from a feed to itself that takes equal
values on equal morphisms factors uniquely through the saturated modular group; the image contains
the value at every transformation whose morphism is invertible, as all are. -/
theorem existsUnique_monoidHom_of_isSameMorphism {i : IndexedFeed.{u}} {G : Type*} [Group G]
    (F : Quiver.Path i i → G) (hF : ∀ c d, F (c.comp d) = F c * F d)
    (hsame : ∀ c d, IsSameMorphism c d → F c = F d) :
    (∃! φ : saturatedModularGroup i →* G, ∀ x c, RepresentsInverse c x → φ x = F c) ∧
      ∀ φ : saturatedModularGroup i →* G, (∀ x c, RepresentsInverse c x → φ x = F c) →
        ∀ d, IsIso ((Quotient.functor SaturatedRel.{u}).map d) → F d ∈ Set.range φ := by
  obtain ⟨c, hc⟩ : ∃ c : saturatedModularGroup i → Quiver.Path i i,
      ∀ x, RepresentsInverse (c x) x :=
    Classical.skolem.1 fun x : saturatedModularGroup i =>
      (Quotient.functor SaturatedRel.{u}).map_surjective
        (X := (Paths.of IndexedFeed.{u}).obj i) (Y := (Paths.of IndexedFeed.{u}).obj i) x.inv.hom
  have hval : ∀ x d, RepresentsInverse d x → F (c x) = F d := fun x d hd =>
    hsame _ _ ((hc x).trans hd.symm)
  refine ⟨⟨MonoidHom.mk' (fun x => F (c x)) fun x y => ?_, fun x d hd => hval x d hd,
    fun ψ hψ => MonoidHom.ext fun x => hψ x _ (hc x)⟩, fun φ hφ => ?_⟩
  · refine (hsame _ _ (Eq.trans (hc (x * y)) ?_)).trans (hF (c x) (c y))
    exact ((Eq.trans (by rfl) (congrArg₂ (· ≫ ·) (hc x).symm (hc y).symm)).trans
      ((Quotient.functor SaturatedRel.{u}).map_comp (c x) (c y)).symm)
  · intro d hd
    obtain ⟨ψ, h1, h2⟩ := hd.out
    exact ⟨⟨⟨ψ⟩, ⟨(Quotient.functor SaturatedRel.{u}).map d⟩,
      InducedCategory.hom_ext h2, InducedCategory.hom_ext h1⟩, hφ _ d rfl⟩

end Cluster
