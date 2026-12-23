/-
The pentagon of the pants at the head of a nested product.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PentagonLeft
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PentagonRight

/-!
# The pentagon at the head

When cells of paths of pants match the associator of data satisfying the pentagon, their two
composites between the paths of three pants agree: the pentagon read in front of a list.

## Main results

* `Push.pants_pentagon_paths`: the pentagon as an equation of cells of paths.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorHom tensorHom₂ tensorObj
  associatorNat pentagonator compTensorLeft compTensorRight)
open Canon.SymmetricMonoidalComputad (Word Sentence LayerReading)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (h : D.RigidityLaw)

variable (T : ∀ L : List PUnit.{u + 1},
    pathValue D (.cons (.of (.pants (letter :: L))) (.cons (.of (.pants L)) (.nil _))) ≅
      pathValue D (.cons (.cons letter (.of (.pants L))) (.cons (.of (.pants L)) (.nil _))))
  (hT : ∀ L, (ribbonReading D h).Matches (f := mulLeft) (g := mulRight) D.assoc.hom L (T L).hom)
  (hp : Pseudomonoid.PentagonLaw N.monoidal.pentagonator D.mul D.assoc)

include hT hp in
/-- The pentagon as an equation between cells of paths of three pants. -/
theorem pants_pentagon_paths (L : List PUnit.{u + 1}) :
    𝟙 (pathValue D (.cons (.of (.pants (letter :: letter :: L)))
        (.cons (.of (.pants (letter :: L))) (.cons (.of (.pants L)) (.nil _))))) ⊗≫
      (T (letter :: L)).hom ▷ pathValue D (.cons (.of (.pants L)) (.nil _)) ⊗≫
      Layer.eval (letterValue D) (fun f => layerValue D f) (.cons letter
          (.of (.pants (letter :: L)))) ◁
        (T L).hom ⊗≫
      (circle.liftCell (T L).hom) ▷ pathValue D (.cons (.of (.pants L)) (.nil _)) ⊗≫
      𝟙 (pathValue D (.cons (.cons letter (.cons letter (.of (.pants L))))
        (.cons (.cons letter (.of (.pants L))) (.cons (.of (.pants L)) (.nil _))))) =
    𝟙 (pathValue D (.cons (.of (.pants (letter :: letter :: L)))
        (.cons (.of (.pants (letter :: L))) (.cons (.of (.pants L)) (.nil _))))) ⊗≫
      Layer.eval (letterValue D) (fun f => layerValue D f) (.of (.pants (letter :: letter :: L))) ◁
        (T L).hom ⊗≫
      (show pathValue D (.cons (.of (.pants (letter :: letter :: L))) (.nil _)) ≫
            pathValue D (.cons (.cons letter (.of (.pants L))) (.nil _)) ≅
          pathValue D (.cons (.cons letter (.cons letter (.of (.pants L)))) (.nil _)) ≫
            pathValue D (.cons (.of (.pants (letter :: L))) (.nil _))
        from LayerReading.exchange ((pantsReading D).square (letter :: letter :: L))
          ((pantsReading D).square (letter :: L)) (.cons (.of (.pants L)) (.nil _))).hom ▷
        pathValue D (.cons (.of (.pants L)) (.nil _)) ⊗≫
      Layer.eval (letterValue D) (fun f => layerValue D f)
          (.cons letter (.cons letter (.of (.pants L)))) ◁ (T L).hom ⊗≫
      𝟙 (pathValue D (.cons (.cons letter (.cons letter (.of (.pants L))))
        (.cons (.cons letter (.of (.pants L))) (.cons (.of (.pants L)) (.nil _))))) := by
  obtain ⟨η, hη, he⟩ := exists_matches_pentagon_left h T hT L
  obtain ⟨η', hη', he'⟩ := exists_matches_pentagon_right h T hT L
  exact hη.move_eq ((he.trans (hp.trans he'.symm)) ▸ hη')

end BordismPresentation.Push
