import Canon.Lemmas.InfinityCat.CoherentJointLift

/-!
# Maps to a coherent nerve and faithful simplicial functors

Along a simplicial functor that is injective on the simplices of all mapping objects, maps to the
coherent nerve are determined by their images and their values at vertices.

## Main results

* `ComplementaryLemmas.hom_ext_of_mapOfEnriched`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet CoherentNerve

namespace ComplementaryLemmas

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] (G : EnrichedFunctor SSet.{v} C D)

/-- Two maps to a coherent nerve agree if they agree at vertices and after a simplicial functor that
is injective on the simplices of mapping objects. -/
theorem hom_ext_of_mapOfEnriched
    (hG : ∀ (X Y : C) (d : SimplexCategoryᵒᵖ), Function.Injective ((G.map X Y).app d))
    {S : SSet.{max u v}} {f f' : S ⟶ SimplicialNerve C}
    (h : f ≫ mapOfEnriched G = f' ≫ mapOfEnriched G)
    (hv : ∀ s : S _⦋0⦌, f.app _ s = f'.app _ s) : f = f' := by
  have key : ∀ {X Y X' Y' : C} {d : SimplexCategoryᵒᵖ} (p : (sHom X Y).obj d)
      (p' : (sHom X' Y').obj d), X = X' → Y = Y' →
      (⟨G.obj X, G.obj Y, (G.map X Y).app d p⟩ : Σ X Y : D, (sHom X Y).obj d) =
        ⟨G.obj X', G.obj Y', (G.map X' Y').app d p'⟩ →
      (⟨X, Y, p⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨X', Y', p'⟩ := by
    rintro X Y _ _ d p p' rfl rfl h
    rw [hG X Y d (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)]
  ext n s
  induction n using Opposite.rec with | _ n => ?_
  induction n using SimplexCategory.rec with | _ m => ?_
  have hobj (i : ULift.{v} (Fin (m + 1))) :
      (f.app (op ⦋m⦌) s).obj ⟨i⟩ = (f'.app (op ⦋m⦌) s).obj ⟨i⟩ := by
    let v := (SimplexCategory.const ⦋0⦌ ⦋m⦌ i.down).op
    exact congrArg (fun x : (SimplicialNerve C) _⦋0⦌ => x.obj ⟨⟨0⟩⟩)
      ((NatTrans.naturality_apply f v s).symm.trans
        ((hv (S.map v s)).trans (NatTrans.naturality_apply f' v s)))
  refine enrichedFunctor_ext_of_sigma fun i j d s' => key _ _ (hobj _) (hobj _) ?_
  exact congrArg (fun T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (m + 1))))
    D => (⟨T.obj i, T.obj j, (T.map i j).app d s'⟩ : Σ X Y : D, (sHom X Y).obj d))
    (congrArg (fun φ : S ⟶ SimplicialNerve D => φ.app (op ⦋m⦌) s) h)

end ComplementaryLemmas
