/-
The canonical map from the saturated cluster modular group to the cluster modular group.
-/
import Canon.Lemmas.Checks.FockGoncharov.TrivialPolygons

/-!
# The saturated cluster modular group maps onto the cluster modular group

The cluster modular groupoid has the feeds as objects and the feed cluster transformations as
morphisms, two of them being equal when they give the same maps of the feed `X`-tori and of the feed
`A`-tori; the cluster modular group of a feed is its automorphism group there. The identity on feeds
and transformations is a functor from the saturated groupoid, and on the automorphisms of a feed it
is surjective.

## Main results

* `Checks.FeedTori.toModularGroup`: the canonical homomorphism.
* `Checks.FeedTori.surjective_toModularGroup`: it is surjective.
-/

open CategoryTheory Cluster ClusterAlgebra RationalFeed RationalFeed.ensemblePoints

namespace Checks.FeedTori

universe u v

variable {P : Type v} [CoefficientSemifield P] {f g : IndexedFeed.{u}}

/-- Equality up to trivial cluster transformations: the same maps of the feed `X`-tori and of the
feed `A`-tori. -/
def trivialRel (P : Type v) [CoefficientSemifield P] : HomRel (Paths IndexedFeed.{u}) :=
  fun _ _ c c' => (torusX P).map c = (torusX P).map c' ∧ (torusA P).map c = (torusA P).map c'

/-- The canonical functor from the saturated groupoid to the cluster modular groupoid, the
transformations modulo the trivial ones. -/
noncomputable def toModular (P : Type v) [CoefficientSemifield P] :
    SaturatedModularGroupoid.{u} ⥤ CategoryTheory.Quotient (trivialRel.{u} P) :=
  CategoryTheory.Quotient.lift SaturatedRel.{u} (CategoryTheory.Quotient.functor (trivialRel P))
    fun _ _ _ _ h => CategoryTheory.Quotient.sound (trivialRel P)
      ⟨ConcreteCategory.hom_ext _ _ (map_eq_of_saturatedRel h).1,
        ConcreteCategory.hom_ext _ _ (map_eq_of_saturatedRel h).2⟩

/-- A mutation is undone by the mutation of the inverse bijection. -/
theorem isMutation_inverse {k : f.1} {μ : f.1 ≃ g.1} (h : f.2.IsMutation g.2 k μ) :
    g.2.IsMutation f.2 (μ k) μ.symm := by
  classical
  have key : ∀ a b, (ClusterTransformation.mutation g.2 (μ k)).ε a b =
      f.2.ε (μ.symm a) (μ.symm b) := fun a b => by
    obtain ⟨a, rfl⟩ := μ.surjective a
    obtain ⟨b, rfl⟩ := μ.surjective b
    have h1 := congrArg (fun f' : RationalFeed f.1 => f'.ε a b) (mutation_mutation_eq f.2 k)
    rw [μ.symm_apply_apply, μ.symm_apply_apply]
    refine Eq.trans ?_ h1
    rw [mutation_ε, mutation_ε (ClusterTransformation.mutation f.2 k)]
    simp [matrixMutation, h.exchange_eq]
  obtain ⟨-, h2, h3, h4⟩ := g.2.isMutation_mutation (μ k)
  exact ⟨fun a => by rw [← h.1, μ.apply_symm_apply],
    fun a b hab => (key a b).symm.trans (h2 a b hab),
    fun a b ha hb hab => (key a b).symm.trans (h3 a b ha hb hab),
    fun a b ha hb hab => (key a b).symm.trans (h4 a b ha hb hab)⟩

/-- Every transformation has a right inverse in the saturated groupoid. -/
theorem exists_map_comp_eq_id
    (w : (Paths.of IndexedFeed.{u}).obj f ⟶ (Paths.of IndexedFeed.{u}).obj g) :
    ∃ v : (Paths.of IndexedFeed.{u}).obj g ⟶ (Paths.of IndexedFeed.{u}).obj f,
      (CategoryTheory.Quotient.functor SaturatedRel.{u}).map w ≫
        (CategoryTheory.Quotient.functor SaturatedRel.{u}).map v = 𝟙 _ := by
  refine transformation_induction
    (M := fun f g w => ∃ v : (Paths.of IndexedFeed.{u}).obj g ⟶ (Paths.of IndexedFeed.{u}).obj f,
      (CategoryTheory.Quotient.functor SaturatedRel.{u}).map w ≫
        (CategoryTheory.Quotient.functor SaturatedRel.{u}).map v = 𝟙 _)
    (fun f => ⟨𝟙 _, by simp⟩) (fun {f g l} w σ hσ ⟨v, hv⟩ => ?_)
    (fun {f g l} w k μ hμ ⟨v, hv⟩ => ?_) w
  · have hσ' : l.2.IsIsomorphism g.2 σ.symm :=
      ⟨fun a b => by rw [← hσ.1, σ.apply_symm_apply, σ.apply_symm_apply],
        fun a => by rw [← hσ.2, σ.apply_symm_apply]⟩
    have h0 : g.2.IsIsomorphism g.2 (Equiv.refl _) := ⟨fun _ _ => rfl, fun _ => rfl⟩
    have h1 : g.2.IsIsomorphism g.2 (σ.trans σ.symm) := σ.self_trans_symm ▸ h0
    have e : (CategoryTheory.Quotient.functor SaturatedRel.{u}).map (isoPath σ hσ) ≫
        (CategoryTheory.Quotient.functor SaturatedRel.{u}).map (isoPath σ.symm hσ') = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp]
      refine (CategoryTheory.Quotient.sound SaturatedRel.{u} (f₂ := isoPath (σ.trans σ.symm) h1)
        (Or.inl ⟨l, σ, σ.symm, hσ, hσ', h1, rfl, rfl⟩)).trans ?_
      have e0 := CategoryTheory.Quotient.sound SaturatedRel.{u}
        (f₁ := isoPath (Equiv.refl _) h0 ≫ 𝟙 _) (f₂ := 𝟙 _) (Or.inr (Or.inl ⟨rfl, h0, rfl, rfl⟩))
      rw [Category.comp_id, CategoryTheory.Functor.map_id] at e0
      refine Eq.trans ?_ e0
      simp only [σ.self_trans_symm]
    refine ⟨isoPath σ.symm hσ' ≫ v, ?_⟩
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
      reassoc_of% e, hv]
  · have hμ' := isMutation_inverse hμ
    have e : (CategoryTheory.Quotient.functor SaturatedRel.{u}).map (mutationPath k μ hμ) ≫
        (CategoryTheory.Quotient.functor SaturatedRel.{u}).map (mutationPath (μ k) μ.symm hμ') =
          𝟙 _ := by
      have e0 := CategoryTheory.Quotient.sound SaturatedRel.{u}
        (f₁ := mutationPath k μ hμ ≫ mutationPath (μ k) μ.symm hμ' ≫ 𝟙 _) (f₂ := 𝟙 _)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, l, k, μ, hμ, hμ', rfl, rfl⟩)))))
      rw [Category.comp_id, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at e0
      exact e0
    refine ⟨mutationPath (μ k) μ.symm hμ' ≫ v, ?_⟩
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
      reassoc_of% e, hv]

/-- The canonical homomorphism from the saturated cluster modular group of a feed to its cluster
modular group, the automorphism group of the feed in the groupoid of the transformations modulo
the trivial ones. -/
noncomputable def toModularGroup (P : Type v) [CoefficientSemifield P] (i : IndexedFeed.{u}) :
    saturatedModularGroup i →* Aut ((CategoryTheory.Quotient.functor (trivialRel.{u} P)).obj
      ((Paths.of IndexedFeed.{u}).obj i)) :=
  (ObjectProperty.ι _ ⋙ toModular P).mapAut _

/-- It carries the class of a transformation to the class of the transformation. -/
theorem toModularGroup_inv {i : IndexedFeed.{u}} {c : Quiver.Path i i}
    {x : saturatedModularGroup i} (h : RepresentsInverse c x) :
    (toModularGroup P i x).inv = (CategoryTheory.Quotient.functor (trivialRel.{u} P)).map
      (c : (Paths.of IndexedFeed.{u}).obj i ⟶ (Paths.of IndexedFeed.{u}).obj i) :=
  congrArg (toModular P).map h.symm

/-- **There is a canonical surjective map from the saturated cluster modular group to the cluster
modular group.** -/
theorem surjective_toModularGroup (i : IndexedFeed.{u}) :
    Function.Surjective (toModularGroup P i) := by
  intro y
  obtain ⟨c, hc⟩ := (CategoryTheory.Quotient.functor (trivialRel.{u} P)).map_surjective y.hom
  obtain ⟨v, hv⟩ := exists_map_comp_eq_id c
  obtain ⟨v', hv'⟩ := exists_map_comp_eq_id v
  have h : (CategoryTheory.Quotient.functor SaturatedRel.{u}).map v' =
      (CategoryTheory.Quotient.functor SaturatedRel.{u}).map c := by
    rw [← Category.id_comp ((CategoryTheory.Quotient.functor SaturatedRel.{u}).map v'), ← hv,
      Category.assoc, hv', Category.comp_id]
  rw [h] at hv'
  exact ⟨⟨⟨(CategoryTheory.Quotient.functor SaturatedRel.{u}).map c⟩,
    ⟨(CategoryTheory.Quotient.functor SaturatedRel.{u}).map v⟩, InducedCategory.hom_ext hv,
      InducedCategory.hom_ext hv'⟩, Iso.ext hc⟩

end Checks.FeedTori
