import Canon.CobordismGeneral.Values.Proofs.Targets.Extrude

/-!
# Spaces of maps out of an extrusion

The space of maps out of the extrusion of `W` along `q` is that of maps of `W` into the diagram
with first index fixed at `q`, naturally in `W`, in the diagram and in `q`.

## Main definitions

* `CobordismGeneral.Values.extrudeMaps q W A`: the isomorphism of spaces of maps.
* `CobordismGeneral.Values.headMap g W`, `fixIndexMap g`: the naturality in the simplex.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} (q : SimplexCategory) {W W' : Local.Diagram n} {A B : Local.Diagram (n + 1)}

/-- The map of diagrams corresponding to one out of an extrusion, with parameters. -/
def toFixed {K : SSet.{0}} (φ : (extrude q n).obj W ⋙ tensorRight K ⟶ A) :
    W ⋙ tensorRight K ⟶ fixIndex q n ⋙ A where
  app x := ((extrudeAdjunction q n).unit.app W).app x ▷ K ≫ φ.app ((fixIndex q n).obj x)
  naturality x y f := by
    have h := congrArg (· ▷ K) (((extrudeAdjunction q n).unit.app W).naturality f)
    simp only [comp_whiskerRight] at h
    change W.map f ▷ K ≫ _ ≫ _ = (_ ≫ _) ≫ A.map ((fixIndex q n).map f)
    rw [← Category.assoc]
    erw [h]
    rw [Category.assoc, Category.assoc]
    exact congrArg (((extrudeAdjunction q n).unit.app W).app x ▷ K ≫ ·) (φ.naturality _)

/-- The map out of an extrusion corresponding to one of diagrams, with parameters. -/
def ofFixed {K : SSet.{0}} (ψ : W ⋙ tensorRight K ⟶ fixIndex q n ⋙ A) :
    (extrude q n).obj W ⋙ tensorRight K ⟶ A where
  app d :=
    { app := fun l ↦ ↾fun z ↦
        (A.map (frontHom d z.1.1)).app l ((ψ.app ((tailIndex n).obj d)).app l
          ((z.1.2, z.2) : (W.obj ((tailIndex n).obj d)).obj l × K.obj l))
      naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        (congrArg ((A.map (frontHom d z.1.1)).app l')
          (NatTrans.naturality_apply (ψ.app ((tailIndex n).obj d)) g
            ((z.1.2, z.2) : (W.obj ((tailIndex n).obj d)).obj l × K.obj l))).trans
            (NatTrans.naturality_apply (A.map (frontHom d z.1.1)) g _) }
  naturality d d' a := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    change (A.map (frontHom d' (a.2.unop 0 ≫ z.1.1))).app l
        ((ψ.app _).app l (((W.map ((tailIndex n).map a)).app l z.1.2, z.2) :
          (W.obj ((tailIndex n).obj d')).obj l × K.obj l)) =
      (A.map a).app l ((A.map (frontHom d z.1.1)).app l ((ψ.app _).app l
        ((z.1.2, z.2) : (W.obj ((tailIndex n).obj d)).obj l × K.obj l)))
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (ψ.naturality ((tailIndex n).map a)) l)
      ((z.1.2, z.2) : (W.obj ((tailIndex n).obj d)).obj l × K.obj l)
    refine (congrArg _ h).trans ?_
    change (A.map (frontHom d' _)).app l ((A.map ((fixIndex q n).map _)).app l _) = _
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← A.map_comp, ← A.map_comp]
    exact congrArg (fun t ↦ (A.map t).app l _) (frontHom_naturality a z.1.1)

/-- **Maps out of an extrusion are maps into the fixed diagram.** -/
def extrudeMaps (W : Local.Diagram n) (A : Local.Diagram (n + 1)) :
    mapSpace ((extrude q n).obj W) A ≅ mapSpace W (fixIndex q n ⋙ A) :=
  NatIso.ofComponents (fun l ↦ Equiv.toIso
    { toFun := fun φ ↦ toFixed q φ
      invFun := fun ψ ↦ ofFixed q ψ
      left_inv := fun φ ↦ by
        refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun m ↦
          ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (φ.naturality (frontHom d z.1.1)) m)
          (((show ((headHom q n).obj ((fixIndex q n).obj ((tailIndex n).obj d))).obj m from 𝟙 q,
              z.1.2), z.2) :
            (((extrude q n).obj W).obj ((fixIndex q n).obj ((tailIndex n).obj d))).obj m × _)
        refine h.symm.trans (congrArg ((φ.app d).app m) (Prod.ext (Prod.ext ?_ ?_) rfl))
        · exact Category.comp_id z.1.1
        · exact (congrArg (fun t ↦ (W.map t).app m z.1.2)
            (tailIndex_map_frontHom d z.1.1)).trans
              (ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_id _) m) z.1.2)
      right_inv := fun ψ ↦ by
        refine NatTrans.ext (funext fun x ↦ SSet.hom_ext fun m ↦
          ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
        exact (congrArg (fun t ↦ (A.map t).app m ((ψ.app x).app m z)) (frontHom_self q x)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_id _) m) _) })
    fun _ ↦ rfl

/-- The identification is natural in the diagram mapped out of. -/
theorem extrudeMaps_precomp (α : W ⟶ W') (A : Local.Diagram (n + 1)) :
    (extrudeMaps q W' A).hom ≫ mapSpace.precomp α (fixIndex q n ⋙ A) =
      mapSpace.precomp ((extrude q n).map α) A ≫ (extrudeMaps q W A).hom :=
  rfl

/-- The identification is natural in the diagram mapped into. -/
theorem extrudeMaps_postcomp (W : Local.Diagram n) (p : A ⟶ B) :
    mapSpace.postcomp ((extrude q n).obj W) p ≫ (extrudeMaps q W B).hom =
      (extrudeMaps q W A).hom ≫ mapSpace.postcomp W (Functor.whiskerLeft (fixIndex q n) p) :=
  rfl

variable {q} {q' : SimplexCategory}

/-- A map of simplices, on extrusions. -/
abbrev headMap (g : q' ⟶ q) (W : Local.Diagram n) :
    (extrude q' n).obj W ⟶ (extrude q n).obj W :=
  Functor.whiskerLeft (CategoryTheory.Prod.snd _ _ ⋙
    (Pi.eval (fun _ : Fin (n + 1) ↦ SimplexCategory) 0).op)
      (Functor.whiskerRight (yoneda.map g) discrete) ▷ (tailIndex n ⋙ W)

/-- A map of simplices, on the indices beginning with them. -/
def fixIndexMap (g : q' ⟶ q) (n : ℕ) : fixIndex q n ⟶ fixIndex q' n where
  app x := (𝟙 x.1, Quiver.Hom.op (Fin.cases g fun j ↦ 𝟙 (x.2.unop j) :
    (consIndex q' n).obj x.2.unop ⟶ (consIndex q n).obj x.2.unop))
  naturality x y f := Prod.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)
    (Quiver.Hom.unop_inj (funext fun j ↦ by
      induction j using Fin.cases with
      | zero =>
        change g ≫ 𝟙 q = 𝟙 q' ≫ g
        rw [Category.comp_id, Category.id_comp]
      | succ j =>
        change 𝟙 _ ≫ f.2.unop j = f.2.unop j ≫ 𝟙 _
        rw [Category.comp_id, Category.id_comp]))

/-- The identification is natural in the simplex. -/
theorem extrudeMaps_headMap (g : q' ⟶ q) (W : Local.Diagram n) (A : Local.Diagram (n + 1)) :
    mapSpace.precomp (headMap g W) A ≫ (extrudeMaps q' W A).hom =
      (extrudeMaps q W A).hom ≫
        mapSpace.postcomp W (Functor.whiskerRight (fixIndexMap g n) A) := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
  refine NatTrans.ext (funext fun x ↦ SSet.hom_ext fun m ↦
    ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (φ.naturality ((fixIndexMap g n).app x)) m)
    (((show ((headHom q n).obj ((fixIndex q n).obj x)).obj m from 𝟙 q, z.1), z.2) :
      (((extrude q n).obj W).obj ((fixIndex q n).obj x)).obj m × _)
  refine Eq.trans ?_ h
  refine congrArg ((φ.app _).app m) (Prod.ext (Prod.ext ?_ ?_) rfl)
  · change (𝟙 q' : q' ⟶ q') ≫ g = g ≫ 𝟙 q
    rw [Category.comp_id, Category.id_comp]
  · exact (congrArg (fun t ↦ (W.map t).app m z.1) (show
        (tailIndex n).map ((fixIndexMap g n).app x) = 𝟙 x from rfl)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_id _) m) z.1) |>.symm

end CobordismGeneral.Values
