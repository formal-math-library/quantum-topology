/-
Polygon relations of either sign in the saturated groupoid.
-/
import Canon.Lemmas.Cluster.QuantumIntertwiner.Elementary
import Canon.Cluster.SaturatedModularGroup

/-!
# Polygon relations of either sign

The relations of the saturated groupoid are written for `ε_ij = -p ε_ji = -p`. The inverse of a
polygon walk of a feed is a polygon walk of the mutated feed, conjugated by the mutation, so the
relations hold for `ε_ij = -p ε_ji = p` too.

## Main results

* `Cluster.IsPolygonWalk.exists_reverse`: the reversed walk.
* `Cluster.IsPolygonWalk.map_eq_id_of_abs`: the relation for either sign.
-/

open CategoryTheory

universe u

namespace Cluster

attribute [local instance] FintypeCat.fintype

variable {I : FintypeCat.{u}} [DecidableEq I] {i j : I}

/-- A round may be put after a walk. -/
theorem IsPolygonWalk.snoc {n : ℕ} {f g g' g'' : RationalFeed I}
    {r : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩}
    (hr : IsPolygonWalk i j n f g r) (hμ : g.IsMutation g' i (Equiv.refl I))
    (hσ : g'.IsIsomorphism g'' (Equiv.swap i j)) :
    IsPolygonWalk i j (n + 1) f g''
      (r ≫ mutationPath (f := ⟨I, g⟩) (g := ⟨I, g'⟩) i (Equiv.refl I) hμ ≫
        isoPath (f := ⟨I, g'⟩) (g := ⟨I, g''⟩) (Equiv.swap i j) hσ) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨g', g'', hμ, hσ, 𝟙 _, ⟨rfl, rfl⟩, by simp⟩
  | succ n ih =>
    obtain ⟨f', f'', hμ', hσ', r', hr', rfl⟩ := hr
    exact ⟨f', f'', hμ', hσ', _, ih hr', by simp⟩

/-- A mutation and then the inverse mutation is the identity. -/
theorem map_mutationPath_mutationPath {f g : RationalFeed I}
    (h : f.IsMutation g i (Equiv.refl I)) (h' : g.IsMutation f i (Equiv.refl I)) :
    (Quotient.functor SaturatedRel.{u}).map
      (mutationPath (f := ⟨I, f⟩) (g := ⟨I, g⟩) i (Equiv.refl I) h ≫
        mutationPath (f := ⟨I, g⟩) (g := ⟨I, f⟩) i (Equiv.refl I) h') = 𝟙 _ := by
  have e := CategoryTheory.Quotient.sound SaturatedRel.{u}
    (f₁ := mutationPath (f := ⟨I, f⟩) (g := ⟨I, g⟩) i (Equiv.refl I) h ≫
      mutationPath (f := ⟨I, g⟩) (g := ⟨I, f⟩) i (Equiv.refl I) h' ≫ 𝟙 _) (f₂ := 𝟙 _)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, ⟨I, g⟩, i, Equiv.refl I, h, h', rfl, rfl⟩)))))
  rw [Category.comp_id, CategoryTheory.Functor.map_id] at e
  exact e

/-- A transposition and then the same transposition is the identity. -/
theorem map_isoPath_isoPath {f g : RationalFeed I} (h : f.IsIsomorphism g (Equiv.swap i j))
    (h' : g.IsIsomorphism f (Equiv.swap i j)) :
    (Quotient.functor SaturatedRel.{u}).map
      (isoPath (f := ⟨I, f⟩) (g := ⟨I, g⟩) (Equiv.swap i j) h ≫
        isoPath (f := ⟨I, g⟩) (g := ⟨I, f⟩) (Equiv.swap i j) h') = 𝟙 _ := by
  have hss : (Equiv.swap i j).trans (Equiv.swap i j) = Equiv.refl I :=
    Equiv.ext fun a => Equiv.swap_apply_self i j a
  have h1 : f.IsIsomorphism f ((Equiv.swap i j).trans (Equiv.swap i j)) :=
    hss ▸ ⟨fun _ _ => rfl, fun _ => rfl⟩
  have h0 : f.IsIsomorphism f (Equiv.refl I) := ⟨fun _ _ => rfl, fun _ => rfl⟩
  refine (CategoryTheory.Quotient.sound SaturatedRel.{u}
    (f₂ := isoPath (f := ⟨I, f⟩) (g := ⟨I, f⟩) _ h1)
    (Or.inl ⟨⟨I, g⟩, _, _, h, h', h1, rfl, rfl⟩)).trans ?_
  have e := CategoryTheory.Quotient.sound SaturatedRel.{u}
    (f₁ := isoPath (f := ⟨I, f⟩) (g := ⟨I, f⟩) (Equiv.refl I) h0 ≫ 𝟙 _) (f₂ := 𝟙 _)
    (Or.inr (Or.inl ⟨rfl, h0, rfl, rfl⟩))
  rw [Category.comp_id, CategoryTheory.Functor.map_id] at e
  refine Eq.trans ?_ e
  congr 1
  exact congrArg (Paths.of IndexedFeed.{u}).map (congrArg Sum.inl (Subtype.ext
    hss))

/-- The mutated feed mutates back. -/
theorem isMutation_mutation_back (f : RationalFeed I) (k : I) :
    (RationalFeed.ClusterTransformation.mutation f k).IsMutation f k (Equiv.refl I) := by
  have h := (RationalFeed.ClusterTransformation.mutation f k).isMutation_mutation k
  rwa [f.mutation_mutation] at h

/-- **The reversed walk**: a walk from `f` to `g` has a walk from the mutation of `g` to that of
`f` which, followed by the mutation back to `f` and the walk, is the mutation back to `g`. -/
theorem IsPolygonWalk.exists_reverse {n : ℕ} {f g : RationalFeed I}
    {w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, g⟩}
    (hw : IsPolygonWalk i j n f g w) :
    ∃ v, IsPolygonWalk i j n (RationalFeed.ClusterTransformation.mutation g i)
        (RationalFeed.ClusterTransformation.mutation f i) v ∧
      (Quotient.functor SaturatedRel.{u}).map (v ≫ mutationPath (f := ⟨I, _⟩) (g := ⟨I, f⟩) i
          (Equiv.refl I) (isMutation_mutation_back f i) ≫ w) =
        (Quotient.functor SaturatedRel.{u}).map (mutationPath (f := ⟨I, _⟩) (g := ⟨I, g⟩) i
          (Equiv.refl I) (isMutation_mutation_back g i)) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨𝟙 _, ⟨rfl, rfl⟩, by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl⟩
  | succ n ih =>
    obtain ⟨f', f'', hμ, hσ, r, hr, rfl⟩ := hw
    obtain rfl := RationalFeed.eq_of_isMutation hμ
    obtain ⟨v, hv, e⟩ := ih hr
    have hσ' : f''.IsIsomorphism (RationalFeed.ClusterTransformation.mutation f i)
        (Equiv.swap i j) :=
      ⟨fun a b => by rw [← hσ.1, Equiv.swap_apply_self, Equiv.swap_apply_self],
        fun a => by rw [← hσ.2, Equiv.swap_apply_self]⟩
    refine ⟨_, hv.snoc (isMutation_mutation_back f'' i) hσ', ?_⟩
    simp only [Category.assoc, CategoryTheory.Functor.map_comp] at e ⊢
    have c1 := map_mutationPath_mutationPath (isMutation_mutation_back f i) hμ
    have c2 := map_isoPath_isoPath hσ' hσ
    rw [CategoryTheory.Functor.map_comp] at c1 c2
    rw [reassoc_of% c1, reassoc_of% c2]
    exact e

/-- **The polygon relation for either sign**: if `ε_ij = -p ε_ji = ± p`, a closed walk of
`h + 2` rounds is the identity of the saturated groupoid. -/
theorem IsPolygonWalk.map_eq_id_of_abs {f : RationalFeed I} (p : Fin 4)
    (h1 : f.ε i j = -(((p : ℕ) : ℤ) * f.ε j i)) (h2 : |f.ε i j| = ((p : ℕ) : ℤ))
    {w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶ (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩}
    (hw : IsPolygonWalk i j (![2, 3, 4, 6] p + 2) f f w) :
    (Quotient.functor SaturatedRel.{u}).map w = 𝟙 _ := by
  have key : ∀ (f : RationalFeed I) (w : (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩ ⟶
      (Paths.of IndexedFeed.{u}).obj ⟨I, f⟩),
      f.ε i j = -(((p : ℕ) : ℤ) * f.ε j i) → f.ε i j = -((p : ℕ) : ℤ) →
      IsPolygonWalk i j (![2, 3, 4, 6] p + 2) f f w →
        (Quotient.functor SaturatedRel.{u}).map w = 𝟙 _ := fun f w h1 h2 hw => by
    have e := CategoryTheory.Quotient.sound SaturatedRel.{u} (f₁ := w ≫ 𝟙 _) (f₂ := 𝟙 _)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, inferInstanceAs (DecidableEq I), i, j, p, w, ⟨h1, h2⟩, hw, rfl, rfl⟩)))))
    rwa [Category.comp_id, CategoryTheory.Functor.map_id] at e
  rcases eq_or_eq_neg_of_abs_eq h2 with h | h
  · obtain ⟨v, hv, e⟩ := hw.exists_reverse
    have hε : ∀ a b, a = i ∨ b = i →
        (RationalFeed.ClusterTransformation.mutation f i).ε a b = -f.ε a b :=
      (f.isMutation_mutation i).2.1
    have hv' := key _ v (by rw [hε i j (.inl rfl), hε j i (.inr rfl), h1]; ring)
      (by rw [hε i j (.inl rfl), h]) hv
    rw [CategoryTheory.Functor.map_comp, hv', Category.id_comp,
      CategoryTheory.Functor.map_comp] at e
    have hb := map_mutationPath_mutationPath (f.isMutation_mutation i)
        (isMutation_mutation_back f i)
    rw [CategoryTheory.Functor.map_comp] at hb
    rw [← Category.id_comp ((Quotient.functor SaturatedRel.{u}).map w), ← hb, Category.assoc, e]
    rfl
  · exact key f w h1 h hw

end Cluster
