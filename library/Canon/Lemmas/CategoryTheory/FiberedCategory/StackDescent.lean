import Canon.Lemmas.CategoryTheory.FiberedCategory.StackCriterion
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts

/-!
# Maps and objects of a stack glue

The converse of the criterion for stacks: in a stack in groupoids compatible maps on the members of
a covering sieve come from exactly one map, and compatible objects over them from an object over the
base.

## Main results

* `CategoryTheory.Functor.IsStackInGroupoids.gluesHom`.
* `CategoryTheory.Functor.IsStackInGroupoids.gluesObj`.
-/

noncomputable section

universe w v w' v'

open CategoryTheory

namespace CategoryTheory.Functor.IsStackInGroupoids

variable {𝒮 : Type w'} [Category.{v'} 𝒮] {𝒳 : Type w} [Category.{v} 𝒳] {p : 𝒳 ⥤ 𝒮}
  {J : GrothendieckTopology 𝒮}

/-- In a stack maps glue uniquely along covering sieves. -/
theorem gluesHom (hp : p.IsStackInGroupoids J) : p.GluesHom J := fun a b g R hR m hm hmm => by
  obtain ⟨n, ⟨h₁, h₂⟩, h₃⟩ := existsUnique_hom_over (J := J) g R hR (fun c φ h => m c φ h)
    (fun c φ h => hm c φ h) fun c' c ψ φ h _ => (hmm c c' ψ φ h).symm
  exact ⟨n, ⟨h₁, fun c φ h => h₂ φ h⟩, fun n' ⟨h₁', h₂'⟩ => h₃ n' ⟨h₁', fun c φ h => h₂' c φ h⟩⟩

/-- In a stack objects glue along covering sieves. -/
theorem gluesObj (hp : p.IsStackInGroupoids J) : p.GluesObj J := fun S R hR D hD _ => by
  have := hp.toIsFiberedInGroupoids
  have := isEquivalence_restriction (p := p) R hR
  let E : BasedFunctor (sieveBasedCategory R) (BasedCategory.ofFunctor p) :=
    { toFunctor := D, w := hD }
  let G := (p.restrictionFunctor R).objPreimage E
  let α : (p.restrictionFunctor R).obj G ≅ E := (p.restrictionFunctor R).objObjPreimageIso E
  let g : Over S ⥤ 𝒳 := G.toFunctor
  have hg : g ⋙ p = Over.forget S := G.w
  let β (j : R.arrows.category) : D.obj j ⟶ g.obj j.obj := α.inv.toNatTrans.app j
  have hβ (j : R.arrows.category) :
      p.map (β j) = eqToHom ((congr_obj hD j).trans (obj_over hg j.obj).symm) :=
    map_eq_eqToHom_of_isHomLift (α.inv.isHomLift' j)
  let t (f : Over S) : f ⟶ Over.mk (𝟙 S) := Over.homMk f.hom (Category.comp_id _)
  refine ⟨g.obj (Over.mk (𝟙 S)), obj_over hg _, fun j => β j ≫ g.map (t j.obj), fun j => ?_,
    fun j => IsFiberedInGroupoids.isStronglyCartesian _, fun {i j} u => ?_⟩
  · rw [p.map_comp, hβ, map_over hg]
    simp [t]
  · have h : D.map u ≫ β j = β i ≫ g.map u.hom := α.inv.toNatTrans.naturality u
    rw [reassoc_of% h, ← g.map_comp]
    exact congrArg (β i ≫ g.map ·) (Over.OverMorphism.ext (Over.w u.hom))

end CategoryTheory.Functor.IsStackInGroupoids
