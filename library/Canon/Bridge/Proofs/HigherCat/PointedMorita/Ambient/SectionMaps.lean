import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.PointwiseCones
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.SectionQuasicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RelativeNerve

/-!
# Maps into spaces of sections

A map from `B` into the space of sections over `X` is a section over `X × B`; its values at a
vertex of `X` are those of that section there.

## Main definitions

* `Canon.NerveSection.sectionOfMap`, `Canon.NerveSection.mapOfSection`
* `Canon.NerveSection.ofConst`

## Main results

* `Canon.NerveSection.mapOfSection_sectionOfMap`
* `Canon.NerveSection.constPush_sectionOfMap`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {F : I ⥤ SSet.{u}} {X B B' : SSet.{0}} {p : X ⟶ nerve I}

/-- A map into the value at an object, as a section over a base constant at that object. -/
def ofConst {r : B ⟶ nerve I} {c : I} (hr : r = SSet.const (ComposableArrows.mk₀ c))
    (f : SSet.uliftFunctor.{u, 0}.obj B ⟶ F.obj c) : NerveSection r F where
  app {m} b := (F.map (eqToHom (show c = (chain r b).right by subst hr; rfl))).app m (f.app m ⟨b⟩)
  compat {m m'} g b := by
    rw [lastHom_eq_of_const hr g b]
    refine (RelativeNerve.map_eqToHom_map_eqToHom _ _ _).trans ?_
    exact (congrArg _ (NatTrans.naturality_apply f g ⟨b⟩)).trans
      (NatTrans.naturality_apply (F.map _) g _)

/-- The map of the section of a map is that map. -/
theorem constPush_ofConst {r : B ⟶ nerve I} {c : I}
    (hr : r = SSet.const (ComposableArrows.mk₀ c)) (f : SSet.uliftFunctor.{u, 0}.obj B ⟶ F.obj c) :
    constPush (ofConst hr f) hr = f := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨b⟩ ↦ ?_
  refine (RelativeNerve.map_eqToHom_map_eqToHom _ _ _).trans ?_
  simp

/-- The section of a map into the space of sections. -/
def sectionOfMap (d : SSet.uliftFunctor.{u, 0}.obj B ⟶ sectionSpace p F) :
    NerveSection (fst X B ≫ p) F where
  app {k} x := (d.app k ⟨x.2⟩).app
    ((x.1, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) :
      (X ⊗ SSet.stdSimplex.obj k.unop).obj k)
  compat {k k'} g x := by
    let y : (X ⊗ SSet.stdSimplex.obj k.unop).obj k :=
      (x.1, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop))
    refine Eq.trans (congrArg ((F.map _).app k') (eq_of_heq ?_))
      ((d.app k ⟨x.2⟩).compat g y)
    show HEq ((d.app k' ((SSet.uliftFunctor.{u, 0}.obj B).map g ⟨x.2⟩)).app _) _
    rw [NatTrans.naturality_apply d g (⟨x.2⟩ : (SSet.uliftFunctor.{u, 0}.obj B).obj k)]
    exact app_congr_heq (d.app k ⟨x.2⟩) (Prod.ext rfl
      (SSet.stdSimplex.objEquiv.injective ((Category.id_comp g.unop).trans
        (Category.comp_id g.unop).symm)))

/-- The map into the space of sections of a section. -/
def mapOfSection (t : NerveSection (fst X B ≫ p) F) :
    SSet.uliftFunctor.{u, 0}.obj B ⟶ sectionSpace p F where
  app k := ↾fun b ↦ t.along (SSet.yonedaEquiv.symm b.down)
  naturality k k' g := ConcreteCategory.hom_ext _ _ fun ⟨b⟩ ↦ by
    refine NerveSection.ext (funext fun l ↦ funext fun x ↦ eq_of_heq (app_congr_heq t
      (Prod.ext rfl ?_)))
    exact (B.map_comp_apply g (SSet.stdSimplex.objEquiv x.2).op b).symm

/-- Restricting the map restricts the section. -/
theorem sectionOfMap_comp (φ : B' ⟶ B) (d : SSet.uliftFunctor.{u, 0}.obj B ⟶ sectionSpace p F) :
    sectionOfMap (SSet.uliftFunctor.{u, 0}.map φ ≫ d) = (sectionOfMap d).pullback (X ◁ φ) :=
  rfl

/-- A map into the space of sections is the map of its section. -/
theorem mapOfSection_sectionOfMap (d : SSet.uliftFunctor.{u, 0}.obj B ⟶ sectionSpace p F) :
    mapOfSection (sectionOfMap d) = d := by
  refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun ⟨b⟩ ↦ ?_
  refine NerveSection.ext (funext fun l ↦ funext fun ⟨x, θ⟩ ↦ eq_of_heq ?_)
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective θ
  show HEq ((d.app l ((SSet.uliftFunctor.{u, 0}.obj B).map θ.op ⟨b⟩)).app _) _
  rw [NatTrans.naturality_apply d θ.op (⟨b⟩ : (SSet.uliftFunctor.{u, 0}.obj B).obj k)]
  exact app_congr_heq (d.app k ⟨b⟩) (Prod.ext rfl
    (SSet.stdSimplex.objEquiv.injective
      ((Category.id_comp θ).trans (Equiv.apply_symm_apply _ θ).symm)))

/-- The section of the map of a section is that section. -/
theorem sectionOfMap_mapOfSection (t : NerveSection (fst X B ≫ p) F) :
    sectionOfMap (mapOfSection t) = t :=
  NerveSection.ext (funext fun k ↦ funext fun x ↦
    eq_of_heq (app_congr_heq t (Prod.ext rfl
      ((SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).trans (B.map_id_apply k x.2)))))

/-- The section of a map at a vertex of `X` is the map followed by evaluation there. -/
theorem constPush_sectionOfMap (d : SSet.uliftFunctor.{u, 0}.obj B ⟶ sectionSpace p F)
    (v : X _⦋0⦌) :
    constPush ((sectionOfMap d).pullback (vertexIncl B v)) (vertexIncl_comp v) =
      d ≫ evalSpace v := by
  refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun ⟨b⟩ ↦ ?_
  let z : (X ⊗ SSet.stdSimplex.obj k.unop).obj k :=
    (X.map (SimplexCategory.const k.unop ⦋0⦌ 0).op v, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop))
  refine map_app_congr (d.app k ⟨b⟩) (x := z) (y := z) rfl _ _ ?_
  have key : ∀ {a : I} (i : Fin 1) (h : a = (chain p v).obj i) (h' : a = (chain p v).right),
      eqToHom h ≫ (chain p v).map (homOfLE (Fin.le_last i)) = eqToHom h' := fun i h h' ↦ by
    obtain rfl := Subsingleton.elim i (Fin.last 0)
    exact (congrArg (_ ≫ ·) ((chain p v).map_id _)).trans (Category.comp_id _)
  refine Eq.trans ?_ (Category.id_comp _).symm
  exact (key _ _ _).symm

end Canon.NerveSection
