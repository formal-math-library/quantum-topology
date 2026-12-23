import Canon.HigherFusion.Ribbon.Proofs.LoopLiftFamily
import Canon.HigherFusion.Ribbon.Proofs.PicturePairs

/-!
# Actions of loops of frames on a section

An action of the loops of frames on a section on framed pictures has for every loop a morphism to
the restriction along it, composing along products and agreeing along homotopies with the
homotopies.  It acts at every picture along families of loops over its parameters, naturally in
operators and compatibly with products.

## Main definitions

* `HigherFusion.LoopAction σ`: the actions.
* `HigherFusion.LoopAction.actHom`: the morphisms along families of loops at the pictures.

## Main results

* `HigherFusion.LoopAction.actHom_app`, `HigherFusion.LoopAction.actHom_comp`
-/

universe v u

open CategoryTheory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

/-- A family of loops over the parameters of a cell and a framed picture out of it. -/
def loopPairs (X : FramedPictureCell) : BoxCellᵒᵖ ⥤ Type where
  obj d := {x : (picturePairs X).obj d // x.1.rot = 1}
  map f := ↾fun x => ⟨(picturePairs X).map f x.1, FramePath.comap_rot x.2 f.unop.1.1⟩
  map_id d := ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext ((picturePairs X).map_id_apply d x.1)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext ((picturePairs X).map_comp_apply f g x.1)

/-- The picture of a family of loops and a picture. -/
def loopPairsSource (X : FramedPictureCell) : loopPairs X ⟶ framedSet X where
  app _ := ↾fun x => x.1.2

/-- The picture after the family of loops. -/
def loopPairsTarget (X : FramedPictureCell) : loopPairs X ⟶ framedSet X where
  app d := ↾fun x => ULift.up (FramePath.loopPicture (J := FramedPictureCell.mk d.unop.cell)
    x.1.1 x.2 ≫ x.1.2.down.unop).op
  naturality d d' f := by
    ext x
    refine (ULift.ext _ _ (congrArg Quiver.Hom.op (Subtype.ext ?_))).symm
    exact congrArg (fun t => t.down.unop)
      (NatTrans.naturality_apply (pairPicture X) f x.1).symm

/-- Over a point a constant family is the loop. -/
theorem FramePath.constFamily_zero (η : FramePath 0) : η.constFamily 0 = η :=
  (congrArg η.comap (OrderHom.ext _ OrderHom.id
    (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))).trans (FramePath.comap_id η)

/-- At a pair over a point the target is the action of the loop. -/
theorem loopPairsTarget_vertex {X : FramedPictureCell} {e : BoxCell} {k : Fin (e.cell.dim + 1)}
    (x : (loopPairs X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    (framedLoopMap x.1.1 x.2 X).app _ x.1.2 = (loopPairsTarget X).app _ x := by
  have key : ∀ (η' : FramePath 0) (h' : η'.rot = 1), η' = x.1.1 →
      (ULift.up (FramePath.loopPicture
        (J := FramedPictureCell.mk (e.param (OrderHom.const (Fin 1) k)).cell) η' h' ≫
          x.1.2.down.unop).op : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) =
        (loopPairsTarget X).app _ x := by
    rintro _ _ rfl
    rfl
  exact key _ _ (FramePath.constFamily_zero x.1.1)

open ParamElement PseudoSection

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} {X : FramedPictureCell}
  {e : BoxCell}

/-- Morphisms to the restrictions along all loops of frames, composing along products and agreeing
along homotopies with the morphisms of the homotopies. -/
structure LoopAction (σ : PseudoSection (framedSet X) (indexed M)) where
  /-- The morphism along a loop. -/
  app : ∀ (η : FramePath 0) (hη : η.rot = 1), σ ⟶ (precomp (framedLoopMap η hη X)).obj σ
  /-- They compose along products. -/
  mul : ∀ (p q : FramePath 0) (hp : p.rot = 1) (hq : q.rot = 1) (hpq : (p * q).rot = 1)
    {e : BoxCell} (k : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))),
    Conjugate (Hom.app (app p hp) x ≫ Hom.app (app q hq) ((framedLoopMap p hp X).app _ x))
      (Hom.app (app (p * q) hpq) x)
  /-- Along a homotopy they differ by its morphism. -/
  family : ∀ (H : FramePath 1) (hH : H.rot = 1) {e : BoxCell} (k : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))),
    Conjugate (Hom.app (app (H.comap (OrderHom.const (Fin 1) (0 : Fin 2)))
        (FramePath.comap_rot hH _)) x ≫ σ.homotopyApp H hH k x)
      (Hom.app (app (H.comap (OrderHom.const (Fin 1) (1 : Fin 2))) (FramePath.comap_rot hH _)) x)

/-- The target of a restriction is the restriction of the target. -/
theorem map_loopPairsTarget {d d' : BoxCellᵒᵖ} (f : d ⟶ d') (x : (loopPairs X).obj d) :
    ULift.up (FramePath.loopPicture (J := FramedPictureCell.mk d'.unop.cell)
        (x.1.1.comap f.unop.1.1) (FramePath.comap_rot x.2 _) ≫
          ((framedSet X).map f x.1.2).down.unop).op =
      (framedSet X).map f ((loopPairsTarget X).app d x) := by
  refine ULift.ext _ _ (congrArg Quiver.Hom.op (Subtype.ext ?_))
  change FramePath.picture (J := d'.unop.cell) (x.1.1.comap f.unop.1.1) ≫
      (BoxCell.toPicture.map f.unop ≫ FramedPictureCell.incl.map x.1.2.down.unop) =
    BoxCell.toPicture.map f.unop ≫
      (FramePath.picture (J := d.unop.cell) x.1.1 ≫ FramedPictureCell.incl.map x.1.2.down.unop)
  exact ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ FramedPictureCell.incl.map x.1.2.down.unop)
      (FramePath.toPicture_comp_picture f.unop x.1.1)).trans (Category.assoc _ _ _))).symm

/-- A family of loops and a picture over an edge, as stages of the family. -/
theorem staged_loopPairs (a : ParamElement e (loopPairs X)) {i j : Fin (a.dim + 1)} (h : i ≤ j) :
    (a.mapAlong (loopPairsSource X)).staged (a.element.1.1.comap (pairHom h))
        (FramePath.comap_rot a.element.2 _) (pairHom h)
        (pairHom (show (0 : Fin 2) ≤ 1 by decide)) =
      (a.mapAlong (loopPairsTarget X)).restrict (pairHom h) := by
  refine (rotateLoop_congr ((a.mapAlong (loopPairsSource X)).restrict (pairHom h))
    ((congrArg (a.element.1.1.comap (pairHom h)).comap (OrderHom.ext _ OrderHom.id
      (funext fun t => by fin_cases t <;> rfl))).trans (FramePath.comap_id _)) _
    (FramePath.comap_rot a.element.2 _)).trans ?_
  exact congrArg (ParamElement.mk (e := e) (P := framedSet X) 1 (a.param.comp (pairHom h)))
    (map_loopPairsTarget (paramOp a.param (a.param.comp (pairHom h)) (pairHom h) rfl).op a.element)

/-- The isomorphism along an operator of a restriction is that at the image. -/
theorem PseudoSection.liftTo_precomp_conjugate {P Q : BoxCellᵒᵖ ⥤ Type} (α : Q ⟶ P)
    (φ : PseudoSection P (indexed M)) {e e' : BoxCell} (u : e' ⟶ e) {m : ℕ}
    (α' : Fin (m + 1) →o Fin (e'.cell.dim + 1)) (g : Q.obj (op (e.param (u.1.1.comp α')))) :
    Conjugate (((precomp α).obj φ).liftTo u α' g).hom (φ.liftTo u α' (α.app _ g)).hom :=
  ⟨rfl, congrArg φ.obj (NatTrans.naturality_apply α _ g).symm, (Category.id_comp _).symm⟩

/-- The lift to a vertex of a restriction is that at the image. -/
theorem PseudoSection.vertexLift_precomp_conjugate {P Q : BoxCellᵒᵖ ⥤ Type} (α : Q ⟶ P)
    (φ : PseudoSection P (indexed M)) {e : BoxCell} (h : Q.obj (op e))
    (k : Fin (e.cell.dim + 1)) :
    Conjugate (((precomp α).obj φ).vertexLift h k).hom (φ.vertexLift (α.app _ h) k).hom :=
  (Conjugate.refl (eqToHom (paramMap_obj (φ.val (α.app _ h))).symm)).comp
    (Conjugate.comp_eqToHom (φ.iso (restrictOperator e.cell (OrderHom.const (Fin 1) k)).op
      (α.app _ h)).hom (congrArg φ.obj (NatTrans.naturality_apply α _ h).symm))

/-- A morphism to a restriction commutes with moves along vertices. -/
theorem PseudoSection.edge_comp_app {P : BoxCellᵒᵖ ⥤ Type} {σ : PseudoSection P (indexed M)}
    {L : P ⟶ P} (F : σ ⟶ (precomp L).obj σ) (b : ParamElement e P) (i j : Fin (b.dim + 1)) :
    (σ.edge b i j).hom ≫ Hom.app F (b.vertex j).element =
      Hom.app F (b.vertex i).element ≫ (((precomp L).obj σ).edge b i j).hom :=
  edge_naturality F b i j

/-- A map commutes with restrictions to vertices. -/
theorem app_vertexOf {P Q : BoxCellᵒᵖ ⥤ Type} (α : P ⟶ Q) {e : BoxCell} (h : P.obj (op e))
    (k : Fin (e.cell.dim + 1)) :
    α.app _ (vertexOf h k) = vertexOf (α.app (op e) h) k :=
  NatTrans.naturality_apply α _ h

/-- A family of morphisms takes equal indices to conjugates. -/
theorem Conjugate.of_eq_congr {ι : Type*} {C : Type*} [Category C] {A B : ι → C}
    (f : ∀ i, A i ⟶ B i) {i j : ι} (h : i = j) : Conjugate (f i) (f j) := by
  subst h
  exact Conjugate.refl _

/-- Conjugate isomorphisms cancel at the end. -/
theorem Conjugate.cancel_right {C : Type*} [Category C] {a b c a' b' c' : C} {f : a ⟶ b}
    {f' : a' ⟶ b'} (L : b ≅ c) (L' : b' ≅ c') (hL : Conjugate L.hom L'.hom)
    (h : Conjugate (f ≫ L.hom) (f' ≫ L'.hom)) : Conjugate f f' := by
  obtain ⟨rfl, rfl, hL⟩ := hL
  obtain ⟨rfl, _, h⟩ := h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hL h
  rw [← hL, cancel_mono] at h
  exact Conjugate.of_eq h

/-- Morphisms that are quotients of compatible lifts compose as the lifts do. -/
theorem Conjugate.comp_of_lifts {C : Type*} [Category C]
    {a b b' c a' c' : C} {A : a ⟶ b} {B : b' ⟶ c} {D : a' ⟶ c'}
    {b₀ c₀ c₀' a₀ a₁ b₁ b₂ a₂ a₃ u v w v₁ : C}
    {LxT : b ⟶ b₀} (LyT : c ≅ c₀) (LzT : c' ≅ c₀') (q : b = b')
    {LxS : a ⟶ a₀} {LyS : b' ⟶ b₁} {LzS : a' ⟶ a₂} {px : a₀ = a₁} {py : b₁ = b₂} {pz : a₂ = a₃}
    {Fx : a₁ ⟶ u} {Fy : b₂ ⟶ v} {Fz : a₃ ⟶ w} {Fy' : u ⟶ v₁}
    (hx : Conjugate (A ≫ LxT) (LxS ≫ eqToHom px ≫ Fx))
    (hy : Conjugate (B ≫ LyT.hom) (LyS ≫ eqToHom py ≫ Fy))
    (hz : Conjugate (D ≫ LzT.hom) (LzS ≫ eqToHom pz ≫ Fz))
    (hM : Conjugate LxT LyS) (hT : Conjugate LyT.hom LzT.hom) (hS : Conjugate LxS LzS)
    (hFy : Conjugate Fy' Fy) (hF : Conjugate (Fx ≫ Fy') Fz) :
    Conjugate (A ≫ eqToHom q ≫ B) D := by
  subst q px py pz
  simp only [eqToHom_refl, Category.id_comp] at hx hy hz ⊢
  refine Conjugate.cancel_right LyT LzT hT ?_
  obtain ⟨_, rfl, hM⟩ := hM
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hM
  subst hM
  refine ((Conjugate.of_eq (Category.assoc _ _ _)).trans ((Conjugate.refl A).comp hy)).trans ?_
  refine (Conjugate.of_eq (Category.assoc _ _ _).symm).trans ((hx.comp hFy.symm).trans ?_)
  exact (Conjugate.of_eq (Category.assoc _ _ _)).trans ((hS.comp hF).trans hz.symm)

namespace LoopAction

variable {σ : PseudoSection (framedSet X) (indexed M)} (S : LoopAction σ)

/-- The morphisms along equal loops are conjugate. -/
theorem app_congr {η η' : FramePath 0} (h : η = η') (hη : η.rot = 1) (hη' : η'.rot = 1)
    {d : BoxCellᵒᵖ} {x x' : (framedSet X).obj d} (hx : x = x') :
    Conjugate (Hom.app (S.app η hη) x) (Hom.app (S.app η' hη') x') := by
  subst h hx
  exact Conjugate.refl _

/-- The morphism at a pair over a point. -/
def vertexApp (k : Fin (e.cell.dim + 1))
    (x : (loopPairs X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    ((precomp (loopPairsSource X)).obj σ).paramVal (OrderHom.const (Fin 1) k) x ⟶
      ((precomp (loopPairsTarget X)).obj σ).paramVal (OrderHom.const (Fin 1) k) x :=
  Hom.app (S.app x.1.1 x.2) x.1.2 ≫ eqToHom (congrArg σ.obj (loopPairsTarget_vertex x))

/-- It is the morphism along the loop. -/
theorem vertexApp_conjugate (k : Fin (e.cell.dim + 1))
    (x : (loopPairs X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    Conjugate (S.vertexApp k x) (Hom.app (S.app x.1.1 x.2) x.1.2) :=
  Conjugate.comp_eqToHom _ _

/-- The morphisms at the vertices commute with moves along vertices, for an increasing pair. -/
theorem edge_vertexApp_of_le (a : ParamElement e (loopPairs X)) {i j : Fin (a.dim + 1)}
    (h : i ≤ j) :
    (((precomp (loopPairsSource X)).obj σ).edge a i j).hom ≫
        S.vertexApp (a.param j) (a.vertex j).element =
      S.vertexApp (a.param i) (a.vertex i).element ≫
        (((precomp (loopPairsTarget X)).obj σ).edge a i j).hom := by
  let H : FramePath 1 := a.element.1.1.comap (pairHom h)
  have hH : H.rot = 1 := FramePath.comap_rot a.element.2 _
  let b : FramedElement e X := a.mapAlong (loopPairsSource X)
  have hb : ∀ v, (b.vertex v).element = (a.vertex v).element.1.2 := fun v =>
    eq_of_heq (congr_arg_heq ParamElement.element (mapAlong_vertex (loopPairsSource X) a v))
  have hv : ∀ (v : Fin 2) (l : Fin (a.dim + 1)), pairHom h v = l →
      (a.vertex l).element.1.1 = H.comap (OrderHom.const (Fin 1) v) := by
    rintro v _ rfl
    exact (FramePath.comap_comap (OrderHom.const (Fin 1) v) (pairHom h) a.element.1.1).symm
  have hA₁ := (S.vertexApp_conjugate _ (a.vertex j).element).trans
    (S.app_congr (hv 1 j rfl) (a.vertex j).element.2 (FramePath.comap_rot hH _) (hb j).symm)
  have hA₀ := (S.vertexApp_conjugate _ (a.vertex i).element).trans
    (S.app_congr (hv 0 i rfl) (a.vertex i).element.2 (FramePath.comap_rot hH _) (hb i).symm)
  have hF := (S.family H hH (b.param j) (b.vertex j).element).symm
  have hL := (σ.edge_precomp (loopPairsSource X) a i j)
  have hR := ((σ.edge_comp_homotopyApp H hH b h).trans
    ((σ.edge_conjugate_congr (staged_loopPairs a h) rfl rfl).trans
      (σ.edge_conjugate_of_hom
        ((a.mapAlong (loopPairsTarget X)).restrictHom (pairHom h)) 0 1))).trans
    (σ.edge_precomp (loopPairsTarget X) a i j).symm
  have hn := edge_comp_app (S.app (H.comap (OrderHom.const (Fin 1) (0 : Fin 2)))
    (FramePath.comap_rot hH _)) b i j
  refine Conjugate.eq ((hL.comp (hA₁.trans hF)).trans ?_)
  refine (Conjugate.of_eq (Category.assoc _ _ _).symm).trans ?_
  refine Conjugate.trans ?_ (hA₀.symm.comp hR)
  exact Conjugate.of_eq ((congrArg (· ≫ σ.homotopyApp H hH (b.param j) (b.vertex j).element)
    hn).trans (Category.assoc _ _ _))

/-- The morphisms at the vertices are natural in operators. -/
theorem vertexApp_map {e' : BoxCell} (u : e' ⟶ e) (k : Fin (e'.cell.dim + 1))
    (x : (loopPairs X).obj (op (e.param (OrderHom.const (Fin 1) (u.1.1 k))))) :
    ((indexed M).map u.op).toFunctor.map (S.vertexApp (u.1.1 k) x) ≫
        (((precomp (loopPairsTarget X)).obj σ).liftTo u (OrderHom.const (Fin 1) k) x).hom =
      (((precomp (loopPairsSource X)).obj σ).liftTo u (OrderHom.const (Fin 1) k) x).hom ≫
        S.vertexApp k ((loopPairs X).map (restrictMap u (OrderHom.const (Fin 1) (u.1.1 k))
          (OrderHom.const (Fin 1) k) OrderHom.id rfl).op x) := by
  let ρ : Fin (0 + 1) →o Fin (e'.cell.dim + 1) := OrderHom.const (Fin 1) k
  let v : e'.param ρ ⟶ e.param (u.1.1.comp ρ) := restrictMap u (u.1.1.comp ρ) ρ OrderHom.id rfl
  let L := framedLoopMap x.1.1 x.2 X
  let F := S.app x.1.1 x.2
  have hF : (σ.liftTo u ρ x.1.2).hom ≫ Hom.app F ((framedSet X).map v.op x.1.2) =
      ((indexed M).map u.op).toFunctor.map (Hom.app F x.1.2) ≫
        (((precomp L).obj σ).liftTo u ρ x.1.2).hom :=
    F.naturality v.op x.1.2
  have hy : (L.app _ x.1.2) = (loopPairsTarget X).app _ x := loopPairsTarget_vertex x
  have hT : Conjugate (((precomp (loopPairsTarget X)).obj σ).liftTo u ρ x).hom
      (((precomp L).obj σ).liftTo u ρ x.1.2).hom := by
    refine (liftTo_precomp_conjugate (loopPairsTarget X) σ u ρ x).trans ?_
    refine Conjugate.trans ?_ (liftTo_precomp_conjugate L σ u ρ x.1.2).symm
    exact Conjugate.of_eq_congr (fun y => (σ.liftTo u ρ y).hom) hy.symm
  have hS : Conjugate (((precomp (loopPairsSource X)).obj σ).liftTo u ρ x).hom
      (σ.liftTo u ρ x.1.2).hom :=
    liftTo_precomp_conjugate (loopPairsSource X) σ u ρ x
  have hx : Conjugate (Hom.app F ((framedSet X).map v.op x.1.2))
      (S.vertexApp k ((loopPairs X).map v.op x)) :=
    (S.app_congr (η := x.1.1) (η' := ((loopPairs X).map v.op x).1.1)
      (FramePath.comap_id x.1.1).symm x.2 ((loopPairs X).map v.op x).2
      (x' := ((loopPairs X).map v.op x).1.2) rfl).trans
      (S.vertexApp_conjugate k ((loopPairs X).map v.op x)).symm
  have hU : Conjugate (((indexed M).map u.op).toFunctor.map (S.vertexApp (u.1.1 k) x))
      (((indexed M).map u.op).toFunctor.map (Hom.app F x.1.2)) :=
    (S.vertexApp_conjugate _ x).map _
  exact Conjugate.eq (((hU.comp hT).trans (Conjugate.of_eq hF.symm)).trans (hS.symm.comp hx))

/-- The morphisms at the vertices. -/
def vertexHom :
    VertexHom ((precomp (loopPairsSource X)).obj σ) ((precomp (loopPairsTarget X)).obj σ) where
  app k x := S.vertexApp k x
  edge a i j := by
    rcases le_total i j with h | h
    · exact S.edge_vertexApp_of_le a h
    · exact Conjugate.square_symm (S.edge_vertexApp_of_le a h)
        ((edge_trans _ a i j i).trans (edge_self _ a i))
        ((edge_trans _ a j i j).trans (edge_self _ a j))
  map u k x := S.vertexApp_map u k x

/-- **The morphism along families of loops at all pictures.** -/
def actHom : (precomp (loopPairsSource X)).obj σ ⟶ (precomp (loopPairsTarget X)).obj σ :=
  S.vertexHom.toHom

/-- The morphism along a family of loops, then the lift to the first vertex, is the lift followed
by the morphism along the first loop. -/
theorem actHom_app {d : BoxCellᵒᵖ} (x : (loopPairs X).obj d) :
    Conjugate (Hom.app S.actHom x ≫
        (σ.vertexLift (e := d.unop) ((loopPairsTarget X).app d x) 0).hom)
      ((σ.vertexLift (e := d.unop) ((loopPairsSource X).app d x) 0).hom ≫
        eqToHom (congrArg σ.obj (NatTrans.naturality_apply (loopPairsSource X)
          (restrictOperator d.unop.cell (OrderHom.const (Fin 1) 0)).op x).symm) ≫
        Hom.app (S.app (vertexOf (e := d.unop) x 0).1.1 (vertexOf (e := d.unop) x 0).2)
          (vertexOf (e := d.unop) x 0).1.2) := by
  have hL := fun α : loopPairs X ⟶ framedSet X =>
    vertexLift_precomp_conjugate α σ (e := d.unop) x 0
  refine ((Conjugate.refl _).comp (hL (loopPairsTarget X)).symm).trans
    ((Conjugate.of_eq (S.vertexHom.homApp_comp_vertexLift (e := d.unop) x 0)).trans ?_)
  exact (hL (loopPairsSource X)).comp
    ((S.vertexApp_conjugate 0 (vertexOf (e := d.unop) x 0)).trans
      (Conjugate.eqToHom_comp _ _).symm)

/-- The loop of a pair at a vertex takes its picture to that of the next pair. -/
theorem vertexOf_loop_picture {e : BoxCell} {x y : (loopPairs X).obj (op e)}
    (hy : (loopPairsTarget X).app (op e) x = (loopPairsSource X).app (op e) y)
    (k : Fin (e.cell.dim + 1)) :
    (framedLoopMap (vertexOf x k).1.1 (vertexOf x k).2 X).app _ (vertexOf x k).1.2 =
      (vertexOf y k).1.2 :=
  (loopPairsTarget_vertex (vertexOf x k)).trans
    ((app_vertexOf (loopPairsTarget X) x k).trans
      ((congrArg (fun w => vertexOf w k) hy).trans (app_vertexOf (loopPairsSource X) y k).symm))

/-- The loops at a vertex multiply as the families do. -/
theorem vertexOf_mul {e : BoxCell} {x y z : (loopPairs X).obj (op e)}
    (hp : x.1.1 * y.1.1 = z.1.1) (k : Fin (e.cell.dim + 1)) :
    (vertexOf x k).1.1 * (vertexOf y k).1.1 = (vertexOf z k).1.1 :=
  congrArg (FramePath.comap (OrderHom.const (Fin 1) k)) hp

/-- **The morphisms along families of loops compose along products.** -/
theorem actHom_comp {e : BoxCell} (x y z : (loopPairs X).obj (op e))
    (hy : (loopPairsTarget X).app (op e) x = (loopPairsSource X).app (op e) y)
    (hz : (loopPairsSource X).app (op e) x = (loopPairsSource X).app (op e) z)
    (hp : x.1.1 * y.1.1 = z.1.1)
    (hzy : (loopPairsTarget X).app (op e) y = (loopPairsTarget X).app (op e) z) :
    Conjugate (Hom.app S.actHom x ≫ eqToHom (congrArg σ.obj hy) ≫ Hom.app S.actHom y)
      (Hom.app S.actHom z) := by
  have hsx : (vertexOf x 0).1.2 = (vertexOf z 0).1.2 :=
    (app_vertexOf (loopPairsSource X) x 0).trans ((congrArg (fun w => vertexOf w 0) hz).trans
      (app_vertexOf (loopPairsSource X) z 0).symm)
  have hsy := vertexOf_loop_picture hy 0
  have hq := vertexOf_mul hp 0
  have hr : ((vertexOf x 0).1.1 * (vertexOf y 0).1.1).rot = 1 := by
    rw [hq]; exact (vertexOf z 0).2
  have hL := fun {h h' : (framedSet X).obj (op e)} (p : h = h') =>
    Conjugate.of_eq_congr (fun w => (σ.vertexLift w 0).hom) p
  refine Conjugate.comp_of_lifts (σ.vertexLift ((loopPairsTarget X).app (op e) y) 0)
    (σ.vertexLift ((loopPairsTarget X).app (op e) z) 0) (congrArg σ.obj hy) (S.actHom_app x)
    (S.actHom_app y) (S.actHom_app z) (hL hy) (hL hzy) (hL hz)
    (S.app_congr rfl (vertexOf y 0).2 (vertexOf y 0).2 hsy) ?_
  exact (S.mul _ _ (vertexOf x 0).2 (vertexOf y 0).2 hr 0 _).trans
    (S.app_congr hq hr (vertexOf z 0).2 hsx)

end LoopAction

end HigherFusion

end
