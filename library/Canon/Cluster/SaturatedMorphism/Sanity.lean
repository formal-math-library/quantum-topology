/-
Tests for feed cluster transformations as morphisms of the saturated groupoid.
-/
import Canon.Cluster.SaturatedMorphism
import Canon.Cluster.SaturatedModularGroup.Sanity
import Canon.Lemmas.Checks.FockGoncharov.ModularSurjection
import Canon.Lemmas.Cluster.QuantumIntertwiner.Groupoid
import Canon.Lemmas.Cluster.SaturatedMorphism.Absorption
import Canon.Lemmas.Cluster.SaturatedMorphism.PolygonInverse

/-!
# Tests for the morphism of a transformation

* a mutation followed by its inverse has the morphism of the empty transformation, and the
  mutation of the one-point feed has not;
* the empty transformation represents the inverse of `1`, composites those of products, and the
  loop of the feed of type `A₂` that of an element of order five;
* every element of the group has a transformation that represents its inverse, and two
  transformations represent the inverse of one element exactly when they have one morphism;
* a feed isomorphism passes a mutation, `σ ∘ μ_k = μ_{σ k} ∘ σ`, and every loop represents the
  inverse of an element, so the group maps onto the quotients of the loops by coarser relations,
  the cluster modular group among them;
* every pair with `ε_ij = -p ε_ji = ± p` has a polygon transformation, each ends at the feed at
  which it starts, whatever end is allowed, with `2 (h + 2)` letters, a phase as its operator, and
  with the morphism of the empty one; the square, the pentagon, the hexagon and the octagon of the
  feeds of types `A₁ × A₁`, `A₂`, `B₂` and `G₂` are such, and four rounds of the feed of type `A₂`
  are neither.
-/

namespace Cluster.SaturatedMorphismSanity

universe u

open CategoryTheory SaturatedTests

/-- A polygon walk of `n` rounds has `2 n` letters. -/
theorem length_of_isPolygonWalk {I : FintypeCat.{u}} [DecidableEq I] {i j : I} {n : ℕ}
    {f g : RationalFeed I}
    {w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩}
    (hw : IsPolygonWalk i j n f g w) : Quiver.Path.length w = 2 * n := by
  induction n generalizing f with
  | zero =>
    obtain ⟨rfl, rfl⟩ := hw
    rfl
  | succ n ih =>
    obtain ⟨f', f'', hμ, hσ, r, hr, rfl⟩ := hw
    exact (Quiver.Path.length_comp _ _).trans (by
      rw [show Quiver.Path.length (mutationPath (f := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ) = 1
        from rfl]
      exact (congrArg (1 + ·) ((Quiver.Path.length_comp _ _).trans
        (congrArg (1 + ·) (ih hr)))).trans (by ring))

/-- A mutation and then its inverse give the morphism of the empty transformation. -/
theorem isSameMorphism_mutation_twice {f g : IndexedFeed.{u}} (k : f.1) (μ : f.1 ≃ g.1)
    (hμ : f.2.IsMutation g.2 k μ) (hμ' : g.2.IsMutation f.2 (μ k) μ.symm) :
    IsSameMorphism ((mutationPath k μ hμ : Quiver.Path f g).comp (mutationPath (μ k) μ.symm hμ'))
      Quiver.Path.nil :=
  (((Quotient.functor SaturatedRel).map_comp (mutationPath k μ hμ)
    (mutationPath (μ k) μ.symm hμ')).trans
      (mutationHom_comp_mutationHom_symm k μ hμ hμ')).trans
        (CategoryTheory.Functor.map_id _ _).symm

/-- The mutation of the one-point feed has another morphism than the empty transformation. -/
theorem not_isSameMorphism_pointFeed :
    ¬ IsSameMorphism
      (mutationPath (f := pointFeed 0) (g := pointFeed 0) PUnit.unit (Equiv.refl _)
        (isMutation_pointFeed 0) : Quiver.Path (pointFeed 0) (pointFeed 0))
      Quiver.Path.nil := fun h =>
  mutationHom_pointFeed_ne_id 0 (isMutation_pointFeed 0)
    (h.trans (CategoryTheory.Functor.map_id _ _))

/-- The empty transformation represents the inverse of the unit. -/
theorem representsInverse_nil (i : IndexedFeed.{u}) :
    RepresentsInverse (Quiver.Path.nil : Quiver.Path i i) (1 : saturatedModularGroup i) :=
  CategoryTheory.Functor.map_id _ _

/-- A composite represents the inverse of the product. -/
theorem representsInverse_comp {i : IndexedFeed.{u}} {c d : Quiver.Path i i}
    {x y : saturatedModularGroup i} (hc : RepresentsInverse c x) (hd : RepresentsInverse d y) :
    RepresentsInverse (c.comp d) (x * y) :=
  ((Quotient.functor SaturatedRel).map_comp (X := i) (Y := i) (Z := i) c d).trans
    (by rw [hc, hd]; rfl)

/-- The mutation of the one-point feed does not represent the inverse of the unit. -/
theorem not_representsInverse_pointFeed :
    ¬ RepresentsInverse
      (mutationPath (f := pointFeed 0) (g := pointFeed 0) PUnit.unit (Equiv.refl _)
        (isMutation_pointFeed 0) : Quiver.Path (pointFeed 0) (pointFeed 0))
      (1 : saturatedModularGroup (pointFeed 0)) := fun h =>
  mutationHom_pointFeed_ne_id 0 (isMutation_pointFeed 0) h

/-- The mutation of a feed with one index does not represent the inverse of the unit. -/
theorem not_representsInverse_of_one_index (f : IndexedFeed.{0}) (k : f.1)
    (h : f.2.IsMutation f.2 k (Equiv.refl f.1)) (h1 : Nat.card f.1 = 1) :
    ¬ RepresentsInverse (mutationPath k (Equiv.refl f.1) h : Quiver.Path f f)
      (1 : saturatedModularGroup f) := fun e =>
  absurd ((parity_mutationHom k (Equiv.refl f.1) h h1).symm.trans
    ((congrArg parity e).trans (parity_id _))) (by decide)

/-- The loop of the feed of type `A₂`, the mutation in the direction `0` and then the relabelling
by the transposition, represents the inverse of an element of order five. -/
theorem representsInverse_pentagon :
    ∃ (hμ : feedA2.2.IsMutation feedA2'.2 (0 : Fin 2) (Equiv.refl (Fin 2)))
      (hσ : feedA2'.2.IsIsomorphism feedA2.2 swap01) (x : saturatedModularGroup feedA2),
      RepresentsInverse
        ((mutationPath (f := feedA2) (g := feedA2') (0 : Fin 2) (Equiv.refl (Fin 2)) hμ :
            Quiver.Path feedA2 feedA2').comp
          (isoPath (f := feedA2') (g := feedA2) swap01 hσ)) x ∧
        x ^ 5 = 1 ∧ x ≠ 1 ∧ orderOf x = 5 := by
  obtain ⟨hμ, hσ, h⟩ := orderOf_pentagon_feedA2
  obtain ⟨y, hy, hord⟩ := exists_orderOf_eq feedA2 (mutationHom (f := feedA2) (g := feedA2')
    (0 : Fin 2) (Equiv.refl (Fin 2)) hμ ≫ isoHom (f := feedA2') (g := feedA2) swap01 hσ)
  have h5 : orderOf y⁻¹ = 5 := (orderOf_inv y).trans (hord.trans h)
  refine ⟨hμ, hσ, y⁻¹, ?_, h5 ▸ pow_orderOf_eq_one y⁻¹, fun e => ?_, h5⟩
  · exact ((Quotient.functor SaturatedRel).map_comp
      (mutationPath (f := feedA2) (g := feedA2') (0 : Fin 2) (Equiv.refl (Fin 2)) hμ)
      (isoPath (f := feedA2') (g := feedA2) swap01 hσ)).trans hy.symm
  · rw [e, orderOf_one] at h5
    exact absurd h5 (by decide)

/-- Every element of the group has its inverse represented by a transformation. -/
theorem exists_representsInverse {i : IndexedFeed.{u}} (x : saturatedModularGroup i) :
    ∃ c : Quiver.Path i i, RepresentsInverse c x :=
  (Quotient.functor SaturatedRel).map_surjective x.inv.hom

/-- A transformation represents the inverse of one element only. -/
theorem representsInverse_unique {i : IndexedFeed.{u}} {c : Quiver.Path i i}
    {x y : saturatedModularGroup i} (hx : RepresentsInverse c x) (hy : RepresentsInverse c y) :
    x = y :=
  inv_injective (a₁ := x) (a₂ := y)
    (Iso.ext (InducedCategory.hom_ext (hx.symm.trans hy)))

/-- The transformations that represent the inverse of one element are those of one morphism. -/
theorem representsInverse_iff_isSameMorphism {i : IndexedFeed.{u}} {c d : Quiver.Path i i}
    {x : saturatedModularGroup i} (hc : RepresentsInverse c x) :
    RepresentsInverse d x ↔ IsSameMorphism c d :=
  ⟨fun hd => hc.trans hd.symm, fun h => h.symm.trans hc⟩

/-- Two feed isomorphisms in a row have the morphism of the composite bijection. -/
theorem isSameMorphism_isoPath_comp {f g l : IndexedFeed.{u}} (σ : f.1 ≃ g.1) (τ : g.1 ≃ l.1)
    (hσ : f.2.IsIsomorphism g.2 σ) (hτ : g.2.IsIsomorphism l.2 τ)
    (hστ : f.2.IsIsomorphism l.2 (σ.trans τ)) :
    IsSameMorphism ((isoPath σ hσ : Quiver.Path f g).comp (isoPath τ hτ))
      (isoPath (σ.trans τ) hστ) :=
  ((Quotient.functor SaturatedRel).map_comp (isoPath σ hσ) (isoPath τ hτ)).trans
    (isoHom_comp_isoHom σ τ hσ hτ hστ)

/-- A feed isomorphism passes a mutation: `σ ∘ μ_k = μ_{σ k} ∘ σ`. -/
theorem isSameMorphism_absorption {f f' g g' : IndexedFeed.{u}} (σ : f.1 ≃ g.1) (k : f.1)
    (μ : f.1 ≃ f'.1) (μ' : g.1 ≃ g'.1) (τ : f'.1 ≃ g'.1) (hμσ : μ.trans τ = σ.trans μ')
    (hσ : f.2.IsIsomorphism g.2 σ) (hμ : f.2.IsMutation f'.2 k μ)
    (hμ' : g.2.IsMutation g'.2 (σ k) μ') (hτ : f'.2.IsIsomorphism g'.2 τ) :
    IsSameMorphism ((isoPath σ hσ : Quiver.Path f g).comp (mutationPath (σ k) μ' hμ'))
      ((mutationPath k μ hμ : Quiver.Path f f').comp (isoPath τ hτ)) := by
  have h1 : f.2.IsMutation g'.2 (σ.symm (σ k)) (σ.trans μ') :=
    isMutation_of_isIsomorphism_of_isMutation hσ hμ'
  have h2 : f.2.IsMutation g'.2 k (μ.trans τ) := isMutation_of_isMutation_of_isIsomorphism hμ hτ
  refine (CategoryTheory.Quotient.sound SaturatedRel (f₂ := mutationPath _ _ h1)
    (Or.inr (Or.inr (Or.inl ⟨g, σ, σ k, μ', hσ, hμ', h1, rfl, rfl⟩)))).trans
      (Eq.trans ?_ (CategoryTheory.Quotient.sound SaturatedRel (f₂ := mutationPath _ _ h2)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨f', k, μ, τ, hμ, hτ, h2, rfl, rfl⟩))))).symm)
  congr 1
  exact congrArg (Paths.of IndexedFeed.{u}).map (congrArg Sum.inr (Subtype.ext
    (Prod.ext (σ.symm_apply_apply k) hμσ.symm)))

/-- Every loop represents the inverse of an element, so the group is all of the loops up to the
relations. -/
theorem exists_element_representsInverse {i : IndexedFeed.{u}} (c : Quiver.Path i i) :
    ∃ x : saturatedModularGroup i, RepresentsInverse c x := by
  obtain ⟨y, hy, -⟩ := exists_orderOf_eq i ((Quotient.functor SaturatedRel).map c)
  exact ⟨y⁻¹, hy.symm⟩

/-- Every value of an invariant of loops that is multiplicative and does not see the
identifications is that of a unique homomorphism of the group, which maps onto those values: so
the group maps onto every such quotient of the loops, the cluster modular group among them. -/
theorem existsUnique_monoidHom {i : IndexedFeed.{u}} {G : Type*} [Group G]
    (F : Quiver.Path i i → G) (hF : ∀ c d, F (c.comp d) = F c * F d)
    (hsame : ∀ c d, IsSameMorphism c d → F c = F d) :
    (∃! φ : saturatedModularGroup i →* G, ∀ x c, RepresentsInverse c x → φ x = F c) ∧
      ∀ φ : saturatedModularGroup i →* G, (∀ x c, RepresentsInverse c x → φ x = F c) →
        Set.range φ = Set.range F := by
  refine ⟨(existsUnique_monoidHom_of_isSameMorphism F hF hsame).1, fun φ hφ => ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := exists_representsInverse x
    exact ⟨c, (hφ x c hc).symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨x, hx⟩ := exists_element_representsInverse c
    exact ⟨x, hφ x c hx⟩

/-- There is a canonical surjective homomorphism from the saturated cluster modular group of a feed
to its cluster modular group, the automorphisms of the feed by transformations modulo those which
give the identity maps of the feed tori: it carries the element whose inverse a transformation
represents to the element whose inverse is the class of the transformation. -/
theorem exists_surjective_monoidHom (P : Type*) [ClusterAlgebra.CoefficientSemifield P]
    (i : IndexedFeed.{u}) :
    ∃ φ : saturatedModularGroup i →*
        Aut ((CategoryTheory.Quotient.functor (Checks.FeedTori.trivialRel.{u} P)).obj
          ((Paths.of IndexedFeed.{u}).obj i)),
      Function.Surjective φ ∧ ∀ (x : saturatedModularGroup i) (c : Quiver.Path i i),
        RepresentsInverse c x →
          (φ x).inv = (CategoryTheory.Quotient.functor (Checks.FeedTori.trivialRel.{u} P)).map c :=
  ⟨Checks.FeedTori.toModularGroup P i, Checks.FeedTori.surjective_toModularGroup i,
    fun _ _ h => Checks.FeedTori.toModularGroup_inv h⟩

/-- The transformation has `2 (h + 2)` letters. -/
theorem length_of_isPolygonTransformation {I : FintypeCat.{u}} [DecidableEq I] {i j : I}
    {p : Fin 4} {f g : RationalFeed I} {w : Quiver.Path (⟨I, f⟩ : IndexedFeed.{u}) ⟨I, g⟩}
    (hw : IsPolygonTransformation i j p f g w) : w.length = 2 * (![2, 3, 4, 6] p + 2) :=
  length_of_isPolygonWalk hw.2.2.2

/-- In `(σ_ij ∘ μ_i) ^ (h + 2)` the mutation in the direction `i` is applied first. -/
theorem mutation_first_of_isPolygonTransformation {I : FintypeCat.{u}} [DecidableEq I] {i j : I}
    {p : Fin 4} {f g : RationalFeed I} {w : Quiver.Path (⟨I, f⟩ : IndexedFeed.{u}) ⟨I, g⟩}
    (hw : IsPolygonTransformation i j p f g w) :
    ∃ (f' : RationalFeed I) (hμ : f.IsMutation f' i (Equiv.refl I))
      (r : Quiver.Path (⟨I, f'⟩ : IndexedFeed.{u}) ⟨I, g⟩),
      w = Quiver.Path.comp (mutationPath (f := ⟨I, f⟩) (g := ⟨I, f'⟩) i (Equiv.refl I) hμ) r := by
  obtain ⟨n, hn⟩ : ∃ n, ![2, 3, 4, 6] p + 2 = n + 1 := ⟨_, rfl⟩
  have h := hw.2.2.2
  rw [hn] at h
  obtain ⟨f', f'', hμ, hσ, r, -, rfl⟩ := h
  exact ⟨f', hμ, _, rfl⟩

/-- The relation (20): it has the morphism of the empty transformation, for either sign. -/
theorem isSameMorphism_of_isPolygonTransformation {I : FintypeCat.{u}} [DecidableEq I] {i j : I}
    {p : Fin 4} {f : RationalFeed I} {w : Quiver.Path (⟨I, f⟩ : IndexedFeed.{u}) ⟨I, f⟩}
    (hw : IsPolygonTransformation i j p f f w) : IsSameMorphism w Quiver.Path.nil :=
  (hw.2.2.2.map_eq_id_of_abs p hw.2.1 hw.2.2.1).trans (CategoryTheory.Functor.map_id _ _).symm

attribute [local instance] FintypeCat.fintype in
/-- Every such pair has one: `h + 2` rounds come back to the feed. -/
theorem exists_isPolygonTransformation {I : FintypeCat.{u}} [DecidableEq I] {i j : I}
    (hij : i ≠ j) (p : Fin 4) (f : RationalFeed I) (h1 : f.ε i j = -(((p : ℕ) : ℤ) * f.ε j i))
    (h2 : |f.ε i j| = ((p : ℕ) : ℤ)) :
    ∃ w : Quiver.Path (⟨I, f⟩ : IndexedFeed.{u}) ⟨I, f⟩, IsPolygonTransformation i j p f f w := by
  obtain ⟨g, w, hw⟩ := Cluster.exists_isPolygonWalk i j (QuantumTeichmuller.gonLength p) f
  obtain ⟨s, hs, hsp⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ f.ε i j = s * ((p : ℕ) : ℤ) := by
    rcases eq_or_eq_neg_of_abs_eq h2 with h | h
    · exact ⟨1, .inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [h, neg_one_mul]⟩
  obtain ⟨rfl, -⟩ := hw.exists_phase one_pos (isGonPair_of_saturated f hij p h1 hs hsp)
  rw [gonLength_eq p] at hw
  exact ⟨w, hij, h1, h2, hw⟩

attribute [local instance] FintypeCat.fintype in
/-- The identity on feeds: `h + 2` rounds end at the feed at which they start. -/
theorem end_eq_of_isPolygonTransformation {I : FintypeCat.{u}} [DecidableEq I] {i j : I}
    {p : Fin 4} {f g : RationalFeed I} {w : Quiver.Path (⟨I, f⟩ : IndexedFeed.{u}) ⟨I, g⟩}
    (hw : IsPolygonTransformation i j p f g w) : g = f := by
  obtain ⟨hij, h1, h2, hwalk⟩ := hw
  obtain ⟨s, hs, hsp⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ f.ε i j = s * ((p : ℕ) : ℤ) := by
    rcases eq_or_eq_neg_of_abs_eq h2 with h | h
    · exact ⟨1, .inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [h, neg_one_mul]⟩
  rw [← gonLength_eq p] at hwalk
  obtain ⟨e, -⟩ := hwalk.exists_phase one_pos (isGonPair_of_saturated f hij p h1 hs hsp)
  exact e

/-- It is trivial on the quantum spaces too: its operator is a phase. -/
theorem exists_phase_of_isPolygonTransformation {ħ : ℝ} (hħ : 0 < ħ) {I : FintypeCat.{u}}
    [DecidableEq I] {i j : I} {p : Fin 4} {f : RationalFeed I}
    {w : Quiver.Path (⟨I, f⟩ : IndexedFeed.{u}) ⟨I, f⟩}
    (hw : IsPolygonTransformation i j p f f w) :
    ∃ c : Circle, quantumIntertwiner ħ w = (c : ℂ) • ContinuousLinearMap.id ℂ _ :=
  exists_phase_of_map_eq hħ (c' := Quiver.Path.nil) (isSameMorphism_of_isPolygonTransformation hw)

/-- An entry that is not `± p` has no such transformation. -/
theorem not_isPolygonTransformation_of_abs_ne {I : FintypeCat.{u}} [DecidableEq I] (i j : I)
    {p : Fin 4} {f : RationalFeed I} (h : |f.ε i j| ≠ ((p : ℕ) : ℤ))
    (w : Quiver.Path (⟨I, f⟩ : IndexedFeed.{u}) ⟨I, f⟩) : ¬ IsPolygonTransformation i j p f f w :=
  fun hw => h hw.2.2.1

/-- The pentagon of the feed of type `A₂` exists and has the morphism of the empty
transformation. -/
theorem pentagon :
    ∃ w : Quiver.Path feedA2 feedA2,
      @IsPolygonTransformation (FintypeCat.of (Fin 2)) (instDecidableEqFin 2) (0 : Fin 2)
        (1 : Fin 2) 1 feedA2.2 feedA2.2 w ∧ IsSameMorphism w Quiver.Path.nil := by
  obtain ⟨hμ, hσ, h⟩ := pentagon_feedA2
  obtain ⟨w, hw, e⟩ := @SaturatedTests.exists_isPolygonWalk (FintypeCat.of (Fin 2)) (instDecidableEqFin 2)
    feedA2.2 feedA2'.2 (0 : Fin 2) (1 : Fin 2) hμ hσ 5
  exact ⟨w, ⟨(by decide : (0 : Fin 2) ≠ 1), rfl, rfl, hw⟩, (e.trans h).trans (CategoryTheory.Functor.map_id _ _).symm⟩

/-- For `ε i j = -p * ε j i = p`, the other sign of the hypothesis, the polygon closes too: the
pentagon of the feed of type `A₂` with `ε 0 1 = 1`, in the direction `0`, has the morphism of the
empty transformation. -/
theorem pentagon_opposite :
    ∃ w : Quiver.Path feedA2' feedA2',
      @IsPolygonTransformation (FintypeCat.of (Fin 2)) (instDecidableEqFin 2) (0 : Fin 2)
        (1 : Fin 2) 1 feedA2'.2 feedA2'.2 w ∧ IsSameMorphism w Quiver.Path.nil := by
  obtain ⟨hμ, hσ, h⟩ := pentagon_feedA2
  have hμ' : feedA2'.2.IsMutation feedA2.2 (0 : Fin 2) (Equiv.refl (Fin 2)) := isMutation_symm hμ
  have hσ' : feedA2.2.IsIsomorphism feedA2'.2 swap01 := isIsomorphism_symm hσ
  obtain ⟨w, hw, e⟩ := @SaturatedTests.exists_isPolygonWalk (FintypeCat.of (Fin 2)) (instDecidableEqFin 2)
    feedA2'.2 feedA2.2 (0 : Fin 2) (1 : Fin 2) hμ' hσ' 5
  refine ⟨w, ⟨(by decide : (0 : Fin 2) ≠ 1), rfl, rfl, hw⟩, (e.trans ?_).trans (CategoryTheory.Functor.map_id _ _).symm⟩
  -- the new loop is the inverse of the old one, conjugated by the mutation
  let a := mutationHom (f := feedA2) (g := feedA2') (0 : Fin 2) (Equiv.refl (Fin 2)) hμ
  let b := mutationHom (f := feedA2') (g := feedA2) (0 : Fin 2) (Equiv.refl (Fin 2)) hμ'
  let s := isoHom (f := feedA2') (g := feedA2) swap01 hσ
  let t := isoHom (f := feedA2) (g := feedA2') swap01 hσ'
  have hab : a ≫ b = 𝟙 _ := mutationHom_comp_mutationHom_symm _ _ hμ hμ'
  have hba : b ≫ a = 𝟙 _ := mutationHom_comp_mutationHom_symm _ _ hμ' hμ
  have hst : s ≫ t = 𝟙 _ := isoHom_comp_isoHom_symm _ hσ hσ'
  have hinv : toEnd (a ≫ s) * toEnd (t ≫ b) = 1 := by
    show (t ≫ b) ≫ a ≫ s = 𝟙 _
    rw [Category.assoc, ← Category.assoc b a s, hba, Category.id_comp]
    exact isoHom_comp_isoHom_symm _ hσ' hσ
  have hpow : toEnd (t ≫ b) ^ 5 = 1 := by
    have hc : Commute (toEnd (a ≫ s)) (toEnd (t ≫ b)) := hinv.trans (Eq.symm (by
      show (a ≫ s) ≫ t ≫ b = 𝟙 _
      rw [Category.assoc, ← Category.assoc s t b, hst, Category.id_comp, hab]))
    have h5 := hc.mul_pow 5
    rw [hinv, one_pow, show toEnd (a ≫ s) ^ 5 = 1 from h, one_mul] at h5
    exact h5.symm
  have hconj : ∀ n : ℕ, toEnd (b ≫ t) ^ n = b ≫ (toEnd (t ≫ b) ^ n : End _) ≫ a := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      show 𝟙 _ = b ≫ 𝟙 _ ≫ a
      rw [Category.id_comp, hba]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      show (b ≫ t) ≫ b ≫ (toEnd (t ≫ b) ^ n : End _) ≫ a =
        b ≫ ((t ≫ b) ≫ (toEnd (t ≫ b) ^ n : End _)) ≫ a
      simp only [Category.assoc]
  refine (hconj 5).trans ((congrArg (fun φ : End _ => b ≫ φ ≫ a) hpow).trans ?_)
  show b ≫ 𝟙 _ ≫ a = 𝟙 _
  rw [Category.id_comp, hba]

/-- The square: for two unlinked indices, `ε 0 1 = 0`, four rounds have the morphism of the empty
transformation. -/
theorem square :
    ∃ w : Quiver.Path (twoFeed 0 0 1 1 one_pos one_pos (by norm_num))
        (twoFeed 0 0 1 1 one_pos one_pos (by norm_num)),
      @IsPolygonTransformation (FintypeCat.of (Fin 2)) (instDecidableEqFin 2) (0 : Fin 2)
        (1 : Fin 2) 0 (twoFeed 0 0 1 1 one_pos one_pos (by norm_num)).2 (twoFeed 0 0 1 1 one_pos one_pos (by norm_num)).2 w ∧
      IsSameMorphism w Quiver.Path.nil := by
  have μ := isMutation_twoFeed (a := 0) (b := 0) (a' := 0) (b' := 0) (d₀ := 1) (d₁ := 1)
    one_pos one_pos (by norm_num) (by norm_num) (by norm_num) rfl
  have σ := isIsomorphism_twoFeed (a := 0) (b := 0) (d₀ := 1) (d₁ := 1) one_pos one_pos
    (by norm_num) (by norm_num)
  obtain ⟨w, hw, -⟩ := @SaturatedTests.exists_isPolygonWalk (FintypeCat.of (Fin 2)) (instDecidableEqFin 2) _ _
    (0 : Fin 2) (1 : Fin 2) μ σ 4
  exact ⟨w, ⟨(by decide : (0 : Fin 2) ≠ 1), rfl, rfl, hw⟩, (@map_eq_id_of_isPolygonWalk (FintypeCat.of (Fin 2)) (instDecidableEqFin 2) _
    (0 : Fin 2) (1 : Fin 2) 0 ⟨rfl, rfl⟩ w hw).trans (CategoryTheory.Functor.map_id _ _).symm⟩

/-- The hexagon of the feed of type `B₂`, where `ε 0 1 = -2`, has the morphism of the empty
transformation. -/
theorem hexagon :
    ∃ w : Quiver.Path feedB2 feedB2,
      @IsPolygonTransformation (FintypeCat.of (Fin 2)) (instDecidableEqFin 2) (0 : Fin 2)
        (1 : Fin 2) 2 feedB2.2 feedB2.2 w ∧ IsSameMorphism w Quiver.Path.nil := by
  obtain ⟨_, _, μ, σ, μ', σ', -⟩ := hexagon_feedB2
  obtain ⟨w, hw, -⟩ := @exists_isPolygonWalk_two (FintypeCat.of (Fin 2)) (instDecidableEqFin 2)
    (0 : Fin 2) (1 : Fin 2) _ _ _ _ μ σ μ' σ' 3
  exact ⟨w, ⟨(by decide : (0 : Fin 2) ≠ 1), rfl, rfl, hw⟩, (@map_eq_id_of_isPolygonWalk (FintypeCat.of (Fin 2)) (instDecidableEqFin 2) _
    (0 : Fin 2) (1 : Fin 2) 2 ⟨rfl, rfl⟩ w hw).trans (CategoryTheory.Functor.map_id _ _).symm⟩

/-- The octagon of the feed of type `G₂`, where `ε 0 1 = -3`, has the morphism of the empty
transformation. -/
theorem octagon :
    ∃ w : Quiver.Path feedG2 feedG2,
      @IsPolygonTransformation (FintypeCat.of (Fin 2)) (instDecidableEqFin 2) (0 : Fin 2)
        (1 : Fin 2) 3 feedG2.2 feedG2.2 w ∧ IsSameMorphism w Quiver.Path.nil := by
  obtain ⟨_, _, μ, σ, μ', σ', -⟩ := octagon_feedG2
  obtain ⟨w, hw, -⟩ := @exists_isPolygonWalk_two (FintypeCat.of (Fin 2)) (instDecidableEqFin 2)
    (0 : Fin 2) (1 : Fin 2) _ _ _ _ μ σ μ' σ' 4
  exact ⟨w, ⟨(by decide : (0 : Fin 2) ≠ 1), rfl, rfl, hw⟩, (@map_eq_id_of_isPolygonWalk (FintypeCat.of (Fin 2)) (instDecidableEqFin 2) _
    (0 : Fin 2) (1 : Fin 2) 3 ⟨rfl, rfl⟩ w hw).trans (CategoryTheory.Functor.map_id _ _).symm⟩

/-- Four rounds of the feed of type `A₂` do not close: they have another morphism than the empty
transformation. -/
theorem not_isSameMorphism_four_rounds :
    ∃ w : Quiver.Path feedA2 feedA2,
      @IsPolygonWalk (FintypeCat.of (Fin 2)) (instDecidableEqFin 2) (0 : Fin 2)
        (1 : Fin 2) 4 feedA2.2 feedA2.2 w ∧ ¬ IsSameMorphism w Quiver.Path.nil ∧
      ¬ @IsPolygonTransformation (FintypeCat.of (Fin 2)) (instDecidableEqFin 2) (0 : Fin 2)
        (1 : Fin 2) 1 feedA2.2 feedA2.2 w := by
  obtain ⟨hμ, hσ, h⟩ := orderOf_pentagon_feedA2
  obtain ⟨w, hw, e⟩ := @SaturatedTests.exists_isPolygonWalk (FintypeCat.of (Fin 2)) (instDecidableEqFin 2)
    feedA2.2 feedA2'.2 (0 : Fin 2) (1 : Fin 2) hμ hσ 4
  refine ⟨w, hw, fun h' => ?_, fun hp => ?_⟩
  rotate_left
  · have e := (length_of_isPolygonTransformation hp).symm.trans (length_of_isPolygonWalk hw)
    simp at e
  have h1 : toEnd (mutationHom (f := feedA2) (g := feedA2') (0 : Fin 2) (Equiv.refl (Fin 2)) hμ ≫
      isoHom (f := feedA2') (g := feedA2) swap01 hσ) ^ 4 = 1 :=
    e.symm.trans (h'.trans (CategoryTheory.Functor.map_id _ _))
  have := orderOf_dvd_of_pow_eq_one h1
  rw [h] at this
  exact absurd this (by decide)

/-- The empty transformation is none. -/
theorem not_isPolygonTransformation_nil {I : FintypeCat.{u}} [DecidableEq I] (i j : I)
    (p : Fin 4) (f : RationalFeed I) :
    ¬ IsPolygonTransformation i j p f f
      (Quiver.Path.nil : Quiver.Path (⟨I, f⟩ : IndexedFeed.{u}) ⟨I, f⟩) := fun h => by
  have e := length_of_isPolygonTransformation h
  simp at e

end Cluster.SaturatedMorphismSanity
