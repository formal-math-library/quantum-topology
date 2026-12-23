import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.Acyclic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SheafOfModules

/-!
# Presheaves with natural retractions are sheaves

A presheaf of modules satisfies the sheaf condition for a cover if its sections on the members of
the cover have natural retractions to the sections on the object.
-/

universe v u u'

open CategoryTheory Opposite

namespace StatementNotions.EtaleCohomology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type u'} [Ring R]

/-- A presheaf with natural retractions for enough covers is a sheaf. -/
theorem isSheaf_of_retractions {𝒯 : ∀ X : C, Set (CoverFunctor X)} {F : Cᵒᵖ ⥤ ModuleCat.{v} R}
    (h𝒯 : ∀ X, ∀ S ∈ J X, ∃ T ∈ 𝒯 X, ∀ a, S (T.π a (Over.mk (𝟙 X))))
    (hF : ∀ X, ∀ T ∈ 𝒯 X, Nonempty (T.Retraction F)) : Presheaf.IsSheaf J F := by
  refine WebsterWilliamson.isSheaf_of_isSheaf_forget fun X S hS x hx ↦ ?_
  obtain ⟨T, hT, hTS⟩ := h𝒯 X S hS
  obtain ⟨r⟩ := hF X T hT
  let x' {Y : C} (f : Y ⟶ X) (hf : S f) : F.obj (op Y) := x f hf
  have hx' {Y Y' : C} (g : Y' ⟶ Y) (f : Y ⟶ X) (hf : S f) (f' : Y' ⟶ X) (h : g ≫ f = f') :
      F.map g.op (x' f hf) = x' f' (h ▸ S.downward_closed hf g) := by
    subst h
    exact ((Presieve.compatible_iff_sieveCompatible _).1 hx f g hf).symm
  refine ⟨r.toLinearMap (Over.mk (𝟙 X)) fun a ↦ x' _ (hTS a), fun Y g hg ↦ ?_, fun t ht ↦ ?_⟩
  · let g' : Over.mk g ⟶ Over.mk (𝟙 X) := Over.homMk g
    refine (r.map g' _).symm.trans
      ((congrArg _ (funext fun a ↦ ?_)).trans (r.restrict (Over.mk g) (x' g hg)))
    rw [hx' _ g hg _ rfl]
    exact hx' _ _ _ _ (T.map_π a g')
  · exact (r.restrict (Over.mk (𝟙 X)) t).symm.trans (congrArg _ (funext fun a ↦ ht _ (hTS a)))

end StatementNotions.EtaleCohomology
