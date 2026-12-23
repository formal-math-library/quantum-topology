/-
The vertices of the levels of an injectively fibrant functor out of Segal's category.
-/
import Canon.Bridge.Proofs.HigherCat.Completion.Extension
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringCats

/-!
# The vertices of the levels of an injectively fibrant functor form fibrations

A level of a diagram is the space of maps out of a corepresented diagram. The vertices of a level
are the restriction to a disjoint union of corepresented diagrams in it, and restriction along a
monomorphism is a Kan fibration.

## Main results

* `FurtherProofs.CatC.fibration_lift_map`: the case of a diagram.
* `FurtherProofs.CatC.hasVertexFibrations`: the case of functors out of Segal's category.
-/

open CategoryTheory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
  HomotopicalAlgebra SSet.modelCategoryQuillen MonoidalCategory
open Canon (mapSpace)
open Canon.mapSpace (uliftCorep uliftCorepMap evalUliftCorep precomp cotensorEquiv
  cotensorEquiv_precomp)

universe u

noncomputable section

namespace FurtherProofs.CatC

section Diagram

variable {J : Type} [SmallCategory J] {ι : Type} {F W Z : J ⥤ SSet.{u}}

/-- The disjoint union of copies of a diagram. -/
abbrev copies (ι : Type) (F : J ⥤ SSet.{u}) : J ⥤ SSet.{u} :=
  F ⋙ tensorLeft (discrete.obj (ULift.{u} ι))

/-- One of the copies. -/
def copiesι (F : J ⥤ SSet.{u}) (v : ι) : F ⟶ copies ι F where
  app j := { app := fun _ => ↾fun x => (ULift.up v, x) }

/-- The map out of a disjoint union of copies given by maps out of the copies. -/
def copiesDesc (g : ι → (F ⟶ W)) : copies ι F ⟶ W where
  app j := { app := fun l => ↾fun x => ((g x.1.down).app j).app l x.2
             naturality := fun l l' θ => by
              ext x
              exact NatTrans.naturality_apply ((g x.1.down).app j) θ x.2 }
  naturality j j' θ := by
    ext l x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((g x.1.down).naturality θ) l) x.2

theorem copies_hom_ext {g g' : copies ι F ⟶ W} (h : ∀ v, copiesι F v ≫ g = copiesι F v ≫ g') :
    g = g' := by
  ext j l x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (h x.1.down) j) l) x.2

/-- Maps out of a disjoint union of copies are families of maps. -/
theorem isIso_lift_precomp_copiesι (F Z : J ⥤ SSet.{u}) (a : SimplexCategoryᵒᵖ) {B : SSet.{u}}
    (e : mapSpace F Z ≅ B) :
    IsIso (vertexPower.lift a fun v => precomp (copiesι F v) Z ≫ e.hom) := by
  let t : (vertexPower.obj a).obj B ⟶ mapSpace (copies (Fin (a.unop.len + 1)) F) Z :=
    (cotensorEquiv _).symm (copiesDesc fun v => cotensorEquiv _ (vertexPower.π a B v ≫ e.inv))
  have ht (v) : t ≫ precomp (copiesι F v) Z = vertexPower.π a B v ≫ e.inv :=
    (cotensorEquiv _).injective (by
      rw [cotensorEquiv_precomp, Equiv.apply_symm_apply]
      rfl)
  refine ⟨t, (cotensorEquiv _).injective (copies_hom_ext fun v => ?_),
    vertexPower.hom_ext fun v => ?_⟩
  · rw [← cotensorEquiv_precomp, ← cotensorEquiv_precomp, Category.assoc, ht, ← Category.assoc,
      vertexPower.lift_π, Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, vertexPower.lift_π, ← Category.assoc, ht, Category.assoc, e.inv_hom_id,
      Category.comp_id, Category.id_comp]

/-- The values of an injectively fibrant diagram at jointly injective maps form a Kan fibration. -/
theorem fibration_lift_map (hZ : Canon.IsInjectivelyFibrant Z) {d d₀ : J} (a : SimplexCategoryᵒᵖ)
    (f : Fin (a.unop.len + 1) → (d ⟶ d₀))
    (hf : ∀ {e : J} (g g' : d₀ ⟶ e) v v', f v ≫ g = f v' ≫ g' → v = v' ∧ g = g') :
    Fibration (vertexPower.lift a fun v => Z.map (f v)) := by
  let s : copies (Fin (a.unop.len + 1)) (uliftCorep.{u} d₀) ⟶ uliftCorep d :=
    copiesDesc fun v => uliftCorepMap (f v)
  have : Mono s := (NatTrans.mono_iff_mono_app _).2 fun e =>
    (NatTrans.mono_iff_mono_app _).2 fun l => (mono_iff_injective _).2 (by
      rintro ⟨⟨v⟩, ⟨g⟩⟩ ⟨⟨v'⟩, ⟨g'⟩⟩ h
      have h' : f v ≫ g = f v' ≫ g' := congrArg ULift.down h
      obtain ⟨rfl, rfl⟩ := hf g g' v v' h'
      rfl)
  have := Canon.mapSpace.fibration_precomp s hZ
  have := isIso_lift_precomp_copiesι (uliftCorep d₀) Z a (evalUliftCorep d₀ Z)
  have h : Fibration ((evalUliftCorep d Z).inv ≫ precomp s Z ≫
    vertexPower.lift a fun v => precomp (copiesι _ v) Z ≫ (evalUliftCorep d₀ Z).hom) :=
      inferInstance
  have key : vertexPower.lift a (fun v => Z.map (f v)) = (evalUliftCorep d Z).inv ≫
      precomp s Z ≫ vertexPower.lift a fun v =>
        precomp (copiesι _ v) Z ≫ (evalUliftCorep d₀ Z).hom :=
    vertexPower.hom_ext fun v => by
      rw [vertexPower.lift_π, Category.assoc, Category.assoc, vertexPower.lift_π, Iso.eq_inv_comp,
        ← Canon.mapSpace.precomp_uliftCorepMap, ← Category.assoc, ← Canon.mapSpace.precomp_comp]
      rfl
  exact key ▸ h

end Diagram

/-- **The ends of the simplices of the values of an injectively fibrant functor out of Segal's
category form Kan fibrations.** -/
theorem hasVertexFibrations {n : ℕ} {L : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (hL : Canon.IsInjectivelyFibrant (Bridge.toGammaSpace L)) (m : SegalGamma) :
    HasVertexFibrations (L.obj m) := fun K => by
  let c := Bridge.toCanonGamma.obj m
  have hc {K' : (Fin (n + 1) → SimplexCategory)ᵒᵖ} (g : K ⟶ K') :
      (Bridge.toGammaSpace L).map ((𝟙 c, g) : (c, K) ⟶ (c, K')) = (L.obj m).map g :=
    (congrArg (fun z => NatTrans.app z K ≫ (L.obj m).map g)
      ((Bridge.fromCanonGamma ⋙ L).map_id c)).trans (Category.id_comp _)
  have h := fibration_lift_map hL (op (K.unop 0)) (fun v => ((𝟙 c, (vertexIncl K.unop v).op) :
    (c, K) ⟶ (c, op ((consFunctor n).obj (⦋0⦌, fun j => K.unop j.succ)))))
    fun {e} g g' v v' h' => ?_
  · simp only [hc] at h
    exact h
  · have h₂ (j) : g.2.unop j ≫ vertexIncl K.unop v j = g'.2.unop j ≫ vertexIncl K.unop v' j :=
      congrFun (congrArg (fun z => z.2.unop) h') j
    refine ⟨congrArg (fun z => z.toOrderHom 0) (h₂ 0), Prod.ext ((Category.id_comp _).symm.trans
      ((congrArg Prod.fst h').trans (Category.id_comp _))) (Quiver.Hom.unop_inj (funext fun j =>
        Fin.cases (Subsingleton.elim (α := (e.2.unop 0 ⟶ ⦋0⦌)) _ _) (fun j => ?_) j))⟩
    exact (Category.comp_id _).symm.trans ((h₂ j.succ).trans (Category.comp_id _))

end FurtherProofs.CatC
