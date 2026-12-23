/-
Surfaces coloured by one colour.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Vectors

/-!
# One colour on all bordisms

Giving all points one colour is a map of `Γ`-objects which forgetting the colours undoes.

## Main definitions and results

* `HigherBord.PBordStrGamma.oneColour`: the map.
* `HigherBord.PBordStrGamma.oneColour_comp_forgetColour`: it is a section.
* `HigherBord.PBordStrGamma.forgetColour_comp_oneColour_zero`: over no labels it is inverse to
  forgetting.
-/

open CategoryTheory Opposite Bundle FusionFieldTheory

noncomputable section

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {B : Type} [TopologicalSpace B] (b : B) (F : Type)
  (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- All points of the bordisms with one colour. -/
def PBordStrGamma.oneColour (n d : ℕ) :
    PBordStrGamma F E n d ⟶ PBordStrGamma F (colourBundle B E) n d where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun p =>
            StableStrTuple.colour p (fun _ => b) fun _ => continuousOn_const
          naturality := fun L L' f => by
            refine ConcreteCategory.hom_ext _ _ fun p => ?_
            exact (StableStrTuple.spatial_colour f.unop.toOrderHom p (fun _ => b)
              (fun _ => continuousOn_const) fun _ => continuousOn_const).symm }
      naturality := fun K K' g => by
        refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_)
        exact (Subtype.ext (Prod.ext rfl (funext fun β => Set.image_inter_preimage
          (GraphInf.colour fun _ => b) _
          {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g.unop i).toOrderHom}))) }
  naturality m m' f := by
    refine NatTrans.ext (funext fun K => NatTrans.ext (funext fun L =>
      ConcreteCategory.hom_ext _ _ fun p => ?_))
    exact (Subtype.ext (Prod.ext rfl (funext fun _ => Set.image_iUnion₂ _ _)))

/-- **One colour is a section of forgetting the colours.** -/
theorem PBordStrGamma.oneColour_comp_forgetColour (n d : ℕ) :
    PBordStrGamma.oneColour b F E n d ≫ PBordStrGamma.forgetColour B F E n d = 𝟙 _ := by
  refine NatTrans.ext (funext fun m => NatTrans.ext (funext fun K => NatTrans.ext (funext fun L =>
    ConcreteCategory.hom_ext _ _ fun p => ?_)))
  exact StableStrTuple.forgetColour_colour p (fun _ => b) fun _ => continuousOn_const

/-- **Over no labels there are no points, so one colour is inverse to forgetting.** -/
theorem PBordStrGamma.forgetColour_comp_oneColour_zero (n d : ℕ) :
    (PBordStrGamma.forgetColour B F E n d).app ((0 : ℕ) : HigherCat.SegalGamma) ≫
      (PBordStrGamma.oneColour b F E n d).app ((0 : ℕ) : HigherCat.SegalGamma) = 𝟙 _ := by
  refine NatTrans.ext (funext fun K => NatTrans.ext (funext fun L =>
    ConcreteCategory.hom_ext _ _ fun p => ?_))
  exact Subtype.ext (Prod.ext rfl (funext fun β => β.elim0))

end HigherBord
