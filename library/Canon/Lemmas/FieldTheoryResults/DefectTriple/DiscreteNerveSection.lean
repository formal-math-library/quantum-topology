/-
The map from a coherent nerve to the nerve of a category of classes.
-/
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete

/-!
# Trivial fibrations onto nerves of discrete classes

Let a functor from a simplicial category to an ordinary category with the same objects have, on
every mapping object, a bijection on components with all higher spheres filled.  Then the map of
the coherent nerve to the nerve is a trivial fibration.

## Main results

* `FieldTheoryResults.DefectTriple.rlp_monomorphisms_toNerveApp`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory SSet MorphismProperty InfinityCat CoherentNerve

namespace FieldTheoryResults.DefectTriple

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {D : Type u} [Category.{v} D]
  {G : C ⥤ D}

/-- The map of the coherent nerve to the nerve of a category with the same objects and the
components of the mapping objects as morphisms is a trivial fibration. -/
theorem rlp_monomorphisms_toNerveApp (hG : IsConstantOnEdges G)
    (L : D ⥤ DiscreteHoms (InducedCategory D G.obj))
    (hL : L ⋙ DiscreteHoms.forget ⋙ inducedFunctor G.obj = 𝟭 D)
    (hL' : (DiscreteHoms.forget ⋙ inducedFunctor G.obj) ⋙ L = 𝟭 _)
    (hsurj : ∀ X Y : C, Function.Surjective (G.map : (X ⟶ Y) → _))
    (hedge : ∀ (X Y : C) (f g : X ⟶ Y), G.map f = G.map g →
      ∃ e : (sHom X Y) _⦋1⦌, (sHom X Y).δ 1 e = homEquiv' X Y f ∧
        (sHom X Y).δ 0 e = homEquiv' X Y g)
    (hfill : ∀ (X Y : C) (n : ℕ) (β : (∂Δ[n + 2] : SSet.{v}) ⟶ sHom X Y),
      ∃ σ : Δ[n + 2] ⟶ sHom X Y, ∂Δ[n + 2].ι ≫ σ = β)
    {H : SimplicialNerve C ⟶ nerve D}
    (hH : ∀ d S, H.app d S = toNerveApp hG d.unop.len S) :
    (monomorphisms SSet).rlp H := by
  have := DiscreteHoms.isIso_toNerve (InducedCategory D G.obj)
  let K := DiscreteHoms.forget ⋙ inducedFunctor G.obj
  have : IsIso (nerveMap K) := ⟨nerveMap L, by
    constructor <;> ext d x
    · exact (congrArg (fun F => (x : ComposableArrows _ d.unop.len) ⋙ F) hL').trans
        (Functor.comp_id _)
    · exact (congrArg (fun F => (x : ComposableArrows _ d.unop.len) ⋙ F) hL).trans
        (Functor.comp_id _)⟩
  have hH' : H = (mapOfEnriched (discretize hG) ≫ DiscreteHoms.toNerve _) ≫ nerveMap K := by
    ext d S
    exact (hH d S).trans (toNerveApp_eq_discretize hG _ S)
  rw [hH']
  refine (monomorphisms SSet).rlp.comp_mem _ _ ((monomorphisms SSet).rlp.comp_mem _ _ ?_ ?_) ?_
  · exact rlp_monomorphisms_mapOfEnriched (discretize hG) (fun X => ⟨X.obj, rfl⟩)
      (rlp_monomorphisms_discretize hG hsurj hedge hfill)
  · exact MorphismProperty.of_isIso _ _
  · exact MorphismProperty.of_isIso _ _

end FieldTheoryResults.DefectTriple
