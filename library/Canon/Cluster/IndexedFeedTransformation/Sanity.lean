/-
Tests for the transformations between indexed feeds.
-/
import Canon.Cluster.FeedEquivalence.Sanity
import Canon.Cluster.IndexedFeedTransformation
import Canon.Cluster.SaturatedMorphism.Sanity

/-!
# Tests for the transformations between indexed feeds

* some transformation joins two feeds exactly when they are cluster equivalent in the sense of
  `Cluster.RationalFeed.ClusterTransformation`, so a sequence on fixed index sets and
  relabellings gives one and conversely;
* the empty string, strings put end to end and reversed strings are there, every bijection that
  carries a feed to another gives one, and so does every mutation formula;
* the linear feed of type `A₃` reaches the oriented triangle by one letter, none joins the one
  point feeds with multipliers `1` and `2`, nor the Kronecker feed and the feed of type `A₂`;
* two mutations in one direction return to the feed, and so do the `h + 2` rounds of the
  `(h + 2)`-gon at any two labels of type `A₁ × A₁`, `A₂`, `B₂` or `G₂` in any feed; both are the
  empty string as morphisms of the groupoid, while four rounds at two labels of type `A₂` are not,
  and the `(h + 2)`-gon is the identity on the feed tori;
* a transformation gives a unitary operator, in the reversed order for composites;
* strings are formal: every feed has strings of every length to itself, infinitely many, also
  where its group is finite;
* on a non-empty index set every string is the same morphism as a string of mutations alone, and
  integral multipliers stay integral.
-/

namespace Cluster.IndexedFeedTransformationSanity

open SaturatedTests CategoryTheory

universe u

/-- Two feeds are joined exactly when they are cluster equivalent. -/
theorem nonempty_iff_isClusterEquivalent (f g : IndexedFeed.{u}) :
    Nonempty (IndexedFeed.Transformation f g) ↔ f.2.IsClusterEquivalent g.2 :=
  RationalFeed.FeedEquivalenceSanity.isEquivalent_iff f g

/-- Two feeds are joined exactly when they are joined by a sequence of mutations on fixed index
sets and of relabellings. -/
theorem nonempty_iff_clusterTransformation (f g : IndexedFeed.{u}) :
    Nonempty (IndexedFeed.Transformation f g) ↔
      Nonempty (RationalFeed.ClusterTransformation f.2 g.2) :=
  nonempty_iff_isClusterEquivalent f g

/-- Every feed has a transformation to itself. -/
theorem nonempty_self (f : IndexedFeed.{u}) : Nonempty (IndexedFeed.Transformation f f) :=
  ⟨Quiver.Path.nil⟩

/-- Transformations can be composed. -/
theorem nonempty_trans {f g h : IndexedFeed.{u}} (a : Nonempty (IndexedFeed.Transformation f g))
    (b : Nonempty (IndexedFeed.Transformation g h)) :
    Nonempty (IndexedFeed.Transformation f h) :=
  a.elim fun c => b.elim fun d => ⟨c.comp d⟩

/-- A transformation can be reversed. -/
theorem nonempty_symm {f g : IndexedFeed.{u}} (a : Nonempty (IndexedFeed.Transformation f g)) :
    Nonempty (IndexedFeed.Transformation g f) :=
  (nonempty_iff_isClusterEquivalent g f).2
    (RationalFeed.FeedEquivalenceSanity.isClusterEquivalent_symm
      ((nonempty_iff_isClusterEquivalent f g).1 a))

/-- A bijection carrying the matrix and the multipliers of one feed to those of another gives a
transformation. -/
theorem nonempty_of_bijection {f g : IndexedFeed.{u}} (σ : f.1 ≃ g.1)
    (hε : ∀ a b, g.2.ε (σ a) (σ b) = f.2.ε a b) (hd : ∀ a, g.2.d (σ a) = f.2.d a) :
    Nonempty (IndexedFeed.Transformation f g) :=
  ⟨isoPath σ ⟨hε, hd⟩⟩

/-- The mutated feed `ε' = -ε` at `k`, `ε + (|ε a k| ε k b + ε a k |ε k b|) / 2` elsewhere, is
reached by one letter. -/
theorem exists_length_one_mutation (f : IndexedFeed.{u}) (k : f.1) :
    ∃ c : IndexedFeed.Transformation f
        ⟨f.1, RationalFeed.ClusterTransformation.mutation f.2 k⟩,
      Quiver.Path.length c = 1 :=
  ⟨mutationPath k (Equiv.refl _) (RationalFeed.FeedEquivalenceSanity.isMutation_mutation f.2 k),
    rfl⟩

/-- The linear feed `0 → 1 → 2` of type `A₃` reaches the oriented triangle by one letter. -/
theorem exists_linearA3_cyclicA3 :
    ∃ c : IndexedFeed.Transformation linearA3 cyclicA3, Quiver.Path.length c = 1 :=
  ⟨mutationPath (f := linearA3) (g := cyclicA3) (1 : Fin 3) (Equiv.refl (Fin 3))
    mutationHom_linearA3_cyclicA3.1, rfl⟩

/-- Every mutated feed is joined to the feed, in the linear `A₃` case by the correction term. -/
theorem nonempty_mutation (f : IndexedFeed.{u}) (k : f.1) :
    Nonempty (IndexedFeed.Transformation f
      ⟨f.1, RationalFeed.ClusterTransformation.mutation f.2 k⟩) :=
  (exists_length_one_mutation f k).nonempty

/-- The one point feeds with multipliers `1` and `2` are not joined. -/
theorem isEmpty_pointFeed : IsEmpty (IndexedFeed.Transformation (pointFeed 0) (pointFeed 1)) :=
  ⟨fun c => isEmpty_hom_pointFeed.false
    ((CategoryTheory.Quotient.functor SaturatedRel).map c)⟩

/-- The feed of the Kronecker quiver and that of type `A₂` are not joined. -/
theorem isEmpty_kronecker_typeA2 :
    IsEmpty (IndexedFeed.Transformation
      (⟨FintypeCat.of (Fin 2), RationalFeed.FeedEquivalenceSanity.kronecker⟩ : IndexedFeed.{0})
      ⟨FintypeCat.of (Fin 2), RationalFeed.FeedEquivalenceSanity.typeA2⟩) :=
  ⟨fun c => RationalFeed.FeedEquivalenceSanity.not_isClusterEquivalent_kronecker_typeA2
    ((nonempty_iff_isClusterEquivalent _ _).1 ⟨c⟩)⟩

/-- A feed with a multiplier that another does not have is not joined to it. -/
theorem isEmpty_of_forall_d_ne {f g : IndexedFeed.{u}} (a : f.1)
    (h : ∀ b, g.2.d b ≠ f.2.d a) : IsEmpty (IndexedFeed.Transformation f g) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨σ, hσ⟩ := RationalFeed.FeedEquivalenceSanity.exists_equiv_d_of_isClusterEquivalent
    ((nonempty_iff_isClusterEquivalent f g).1 ⟨c⟩)
  exact h (σ a) (hσ a)

/-- Every feed has transformations of every length to itself. -/
theorem exists_length_self (f : IndexedFeed.{u}) (n : ℕ) :
    ∃ c : IndexedFeed.Transformation f f, Quiver.Path.length c = n := by
  induction n with
  | zero => exact ⟨Quiver.Path.nil, rfl⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c.cons (Sum.inl ⟨Equiv.refl _, isIsomorphism_refl f.2⟩), congrArg (· + 1) hc⟩

/-- Transformations are formal: every feed has infinitely many to itself, the one point feed
among them, whose group has two elements. -/
theorem infinite_self (f : IndexedFeed.{u}) : Infinite (IndexedFeed.Transformation f f) :=
  Infinite.of_surjective Quiver.Path.length (exists_length_self f)

/-- All letters of the string are mutations. -/
def OnlyMutations {f : IndexedFeed.{u}} :
    ∀ {g : IndexedFeed.{u}}, IndexedFeed.Transformation f g → Prop
  | _, .nil => True
  | _, .cons _ (Sum.inl _) => False
  | _, .cons c (Sum.inr _) => OnlyMutations c

/-- `μ_k μ_k` returns: a mutation `μ` in the direction `k` and the mutation back, in the direction
`μ k`, lead from a feed to itself, and are the empty string as a morphism of the groupoid. -/
theorem mutation_twice {f g : IndexedFeed.{u}} (k : f.1) (μ : f.1 ≃ g.1)
    (h : f.2.IsMutation g.2 k μ) : ∃ h' : g.2.IsMutation f.2 (μ k) μ.symm,
      IsSameMorphism (Quiver.Path.comp (mutationPath k μ h) (mutationPath (μ k) μ.symm h') :
        IndexedFeed.Transformation f f) Quiver.Path.nil :=
  ⟨isMutation_symm h, SaturatedMorphismSanity.isSameMorphism_mutation_twice k μ h _⟩

/-- Two mutations in the direction `k` lead from every feed back to it. -/
theorem exists_mutation_twice (f : IndexedFeed.{u}) (k : f.1) :
    ∃ c : IndexedFeed.Transformation f f, Quiver.Path.length c = 2 ∧ OnlyMutations c ∧
      IsSameMorphism c Quiver.Path.nil := by
  obtain ⟨h', h⟩ := mutation_twice (f := f)
    (g := ⟨f.1, RationalFeed.ClusterTransformation.mutation f.2 k⟩) k (Equiv.refl f.1)
    (RationalFeed.FeedEquivalenceSanity.isMutation_mutation f.2 k)
  exact ⟨_, by rfl, by trivial, h⟩

/-- The `(h + 2)`-gon returns: at labels `i ≠ j` of any feed with `ε i j = -p ε j i = ± p`, where
`p = 0, 1, 2, 3` and `h = 2, 3, 4, 6`, the string of `h + 2` rounds, each a mutation in the
direction `i` and then the transposition of `i` and `j`, leads back to the feed, and is the empty
string as a morphism of the groupoid. -/
theorem exists_polygon {I : FintypeCat.{u}} [DecidableEq I] {i j : I} (hij : i ≠ j) (p : Fin 4)
    (f : RationalFeed I) (h1 : f.ε i j = -(((p : ℕ) : ℤ) * f.ε j i))
    (h2 : |f.ε i j| = ((p : ℕ) : ℤ)) :
    ∃ c : IndexedFeed.Transformation ⟨I, f⟩ ⟨I, f⟩,
      IsPolygonWalk i j (![2, 3, 4, 6] p + 2) f f c ∧ IsSameMorphism c Quiver.Path.nil :=
  let ⟨c, hc⟩ := SaturatedMorphismSanity.exists_isPolygonTransformation hij p f h1 h2
  ⟨c, hc.2.2.2, SaturatedMorphismSanity.isSameMorphism_of_isPolygonTransformation hc⟩

/-- No string of these `h + 2` rounds ends at another feed. -/
theorem polygon_end_eq {I : FintypeCat.{u}} [DecidableEq I] {i j : I} (hij : i ≠ j) (p : Fin 4)
    {f g : RationalFeed I} (h1 : f.ε i j = -(((p : ℕ) : ℤ) * f.ε j i))
    (h2 : |f.ε i j| = ((p : ℕ) : ℤ)) (c : IndexedFeed.Transformation ⟨I, f⟩ ⟨I, g⟩)
    (hc : IsPolygonWalk i j (![2, 3, 4, 6] p + 2) f g c) : g = f :=
  SaturatedMorphismSanity.end_eq_of_isPolygonTransformation ⟨hij, h1, h2, hc⟩

/-- The relation (20): these `h + 2` rounds are a trivial cluster transformation, the identity of the
feed `X`-torus and of the feed `A`-torus, here of their points in any semifield. -/
theorem polygon_trivial (P : Type*) [ClusterAlgebra.CoefficientSemifield P] {I : FintypeCat.{u}}
    [DecidableEq I] {i j : I} (hij : i ≠ j) (p : Fin 4) {f : RationalFeed I}
    (h1 : f.ε i j = -(((p : ℕ) : ℤ) * f.ε j i)) (h2 : |f.ε i j| = ((p : ℕ) : ℤ))
    (c : IndexedFeed.Transformation ⟨I, f⟩ ⟨I, f⟩)
    (hc : IsPolygonWalk i j (![2, 3, 4, 6] p + 2) f f c) :
    (∀ x : I → P, Checks.FeedTori.mapX P c x = x) ∧
      ∀ a : I → P, Checks.FeedTori.mapA P c a = a :=
  Checks.FeedTori.map_eq_of_isSameMorphism
    (SaturatedMorphismSanity.isSameMorphism_of_isPolygonTransformation ⟨hij, h1, h2, hc⟩)

/-- Fewer rounds need not do: four rounds lead from the feed of type `A₂` back to it, but are not
the empty string as a morphism. -/
theorem exists_four_rounds : ∃ c : IndexedFeed.Transformation feedA2 feedA2,
    @IsPolygonWalk (FintypeCat.of (Fin 2)) (instDecidableEqFin 2) (0 : Fin 2) (1 : Fin 2) 4
      feedA2.2 feedA2.2 c ∧ ¬ IsSameMorphism c Quiver.Path.nil :=
  let ⟨c, hc, h, _⟩ := SaturatedMorphismSanity.not_isSameMorphism_four_rounds
  ⟨c, hc, h⟩

/-- A transformation from `f` to `g` gives a unitary operator from the space of `g` to that of `f`,
and two transformations put end to end give the operators in the reversed order. -/
theorem quantumIntertwiner_unitary {ħ : ℝ} (hħ : 0 < ħ) {f g h : IndexedFeed.{u}}
    (c : IndexedFeed.Transformation f g) (c' : IndexedFeed.Transformation g h) :
    (Function.Bijective (quantumIntertwiner ħ c) ∧
      ∀ v, ‖quantumIntertwiner ħ c v‖ = ‖v‖) ∧
    quantumIntertwiner ħ (Quiver.Path.comp c c') =
      quantumIntertwiner ħ c ∘L quantumIntertwiner ħ c' :=
  ⟨⟨bijective_quantumIntertwiner hħ c, norm_quantumIntertwiner_apply hħ c⟩,
    quantumIntertwiner_comp ħ c c'⟩

/-- A feed isomorphism `σ` is, in the groupoid, any mutation `μ` of its source followed by the
mutation that undoes `μ` along `σ`. -/
theorem isoHom_eq_mutationHom_comp {f l g : IndexedFeed.{u}} (σ : f.1 ≃ g.1)
    (h : f.2.IsIsomorphism g.2 σ) (k : f.1) (μ : f.1 ≃ l.1) (hμ : f.2.IsMutation l.2 k μ) :
    isoHom σ h = mutationHom k μ hμ ≫ mutationHom (μ k) (μ.symm.trans σ)
      (isMutation_of_isMutation_of_isIsomorphism (isMutation_symm hμ) h) := by
  rw [← mutationHom_comp_isoHom (μ k) μ.symm σ (isMutation_symm hμ) h, ← Category.assoc,
    mutationHom_comp_mutationHom_symm, Category.id_comp]

/-- Link. The feed isomorphisms add nothing to the mutations: on a non-empty index set every
string is the same morphism of the groupoid as a string of mutations alone. -/
theorem exists_onlyMutations {f g : IndexedFeed.{u}} [hf : Nonempty f.1]
    (c : IndexedFeed.Transformation f g) :
    ∃ c' : IndexedFeed.Transformation f g, OnlyMutations c' ∧ IsSameMorphism c' c := by
  suffices h : Nonempty g.1 ∧
      ∃ c' : IndexedFeed.Transformation f g, OnlyMutations c' ∧ IsSameMorphism c' c from h.2
  let Q := Quotient.functor SaturatedRel.{u}
  induction c with
  | nil => exact ⟨hf, .nil, trivial, rfl⟩
  | @cons b g c e ih =>
    obtain ⟨⟨k⟩, c', hc', h⟩ := ih
    rcases e with ⟨σ, hσ⟩ | ⟨⟨l, μ⟩, hμ⟩
    · let b' : IndexedFeed.{u} := ⟨b.1, RationalFeed.ClusterTransformation.mutation b.2 k⟩
      have hk : b.2.IsMutation b'.2 k (Equiv.refl _) :=
        RationalFeed.FeedEquivalenceSanity.isMutation_mutation b.2 k
      have hk' := isMutation_of_isMutation_of_isIsomorphism (isMutation_symm hk) hσ
      refine ⟨⟨σ k⟩, (c'.cons (b := b) (c := b') (Sum.inr ⟨(k, Equiv.refl _), hk⟩)).cons
        (Sum.inr ⟨(k, σ), hk'⟩), hc', ?_⟩
      exact (Q.map_comp (c'.cons (b := b) (c := b') (Sum.inr ⟨(k, Equiv.refl _), hk⟩))
          (mutationPath (f := b') k σ hk')).trans
        ((congrArg (· ≫ Q.map (mutationPath (f := b') k σ hk'))
          (Q.map_comp c' (mutationPath (g := b') k (Equiv.refl _) hk))).trans
        ((Category.assoc _ _ _).trans
        ((congrArg (Q.map c' ≫ ·)
          (isoHom_eq_mutationHom_comp (l := b') σ hσ k (Equiv.refl _) hk).symm).trans
        ((congrArg (· ≫ isoHom σ hσ) h).trans (Q.map_comp c (isoPath σ hσ)).symm))))
    · exact ⟨⟨μ l⟩, c'.cons (Sum.inr ⟨(l, μ), hμ⟩), hc',
        (Q.map_comp c' (mutationPath l μ hμ)).trans ((congrArg (· ≫ mutationHom l μ hμ) h).trans
          (Q.map_comp c (mutationPath l μ hμ)).symm)⟩

/-- Integral multipliers stay integral: the feeds of p.12 only reach each other. -/
theorem exists_nat_d {f g : IndexedFeed.{u}} (c : IndexedFeed.Transformation f g)
    (hf : ∀ a, ∃ m : ℕ, f.2.d a = m) (b : g.1) : ∃ m : ℕ, g.2.d b = m :=
  RationalFeed.FeedEquivalenceSanity.exists_nat_of_isClusterEquivalent
    ((nonempty_iff_isClusterEquivalent f g).1 ⟨c⟩) hf b

end Cluster.IndexedFeedTransformationSanity
