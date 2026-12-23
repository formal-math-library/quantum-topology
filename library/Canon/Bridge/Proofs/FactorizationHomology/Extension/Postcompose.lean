/-
A cocone with an action, composed with functors out of the vertex, functorially.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.PathCocone

/-!
# Composition out of the vertex as a functor

* `DiskFunctor.PathCocone.postcompose`: a natural transformation of functors out of the vertex
  gives a map of the composed cocones.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.PathCocone

universe vE uE vE' uE' v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {M : C}
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E'] (G : F.PathCocone M E)

/-- The map of composed cocones of a natural transformation of the functors out of the vertex. -/
@[simps! hom_app]
def postcompNat {Φ Ψ : E ⥤ E'} (θ : Φ ⟶ Ψ) : G.postcomp Φ ⟶ G.postcomp Ψ where
  hom :=
    { app := fun D f => Functor.whiskerLeft (G.cocone.leg D f) θ
      comm := fun {D D'} a f' f w => by
        ext x
        simp [postcomp, postcompCocone] }
  move_comm D f g γ := by
    ext x
    simp [postcomp, postcompCocone]

/-- Composition of a cocone with functors out of the vertex, as a functor. -/
@[simps]
def postcompose : (E ⥤ E') ⥤ F.PathCocone M E' where
  obj Φ := G.postcomp Φ
  map θ := G.postcompNat θ
  map_id _ := hom_ext fun D f => Functor.whiskerLeft_id' (G.cocone.leg D f)
  map_comp θ θ' := hom_ext fun D f => Functor.whiskerLeft_comp (G.cocone.leg D f) θ θ'

end FactorizationHomology.Bridge.DiskFunctor.PathCocone

end
