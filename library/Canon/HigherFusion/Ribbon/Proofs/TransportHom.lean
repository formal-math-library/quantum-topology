import Canon.HigherFusion.Ribbon.Proofs.MappedElements
import Canon.HigherFusion.Ribbon.Proofs.TransportCocycle
import Canon.HigherFusion.Ribbon.Proofs.VertexSections

/-!
# Transport along one path of frames as a morphism of pseudosections

A path of frames over a point, constant in the parameters, acts on the pictures into a cell.  The
transports along it form a morphism from a pseudosection on pictures to its restriction along this
action.  They compose along products and are natural in morphisms of pseudosections.

## Main definitions

* `HigherFusion.rotateMap η X`: the action.
* `HigherFusion.PseudoSection.transportHom`: the morphism.

## Main results

* `HigherFusion.PseudoSection.transportHom_mul`, `HigherFusion.PseudoSection.transportHom_comm`
-/

universe v u

open CategoryTheory Opposite HigherBord

noncomputable section

namespace HigherFusion

/-- The family over a simplex that is constantly a given path of frames. -/
abbrev FramePath.constFamily (η : FramePath 0) (n : ℕ) : FramePath n :=
  η.comap (OrderHom.const (Fin (n + 1)) (0 : Fin 1))

/-- Operators carry constant families to constant families. -/
theorem FramePath.toPicture_comp_constFamily (η : FramePath 0) {J K : BoxCell} (u : J ⟶ K)
    {X : PictureCell} (q : BoxCell.toPicture.obj K ⟶ X) :
    BoxCell.toPicture.map u ≫ FramePath.picture (J := K.cell) (η.constFamily _) ≫ q =
      FramePath.picture (J := J.cell) (η.constFamily _) ≫ BoxCell.toPicture.map u ≫ q := by
  have h : (η.constFamily K.cell.dim).comap u.1.1 = η.constFamily J.cell.dim :=
    FramePath.comap_comap _ _ η
  have h' := FramePath.toPicture_comp_picture u (η.constFamily K.cell.dim)
  rw [h] at h'
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) h').trans (Category.assoc _ _ _))

/-- A path of frames put in front of all pictures into a cell. -/
def rotateMap (η : FramePath 0) (X : PictureCell) : pictureSet X ⟶ pictureSet X where
  app d := ↾fun x =>
    ULift.up (FramePath.picture (J := d.unop.cell) (η.constFamily _) ≫ x.down.unop).op
  naturality d d' f := by
    ext x
    exact (ULift.ext _ _ (congrArg Quiver.Hom.op
      (η.toPicture_comp_constFamily f.unop x.down.unop))).symm

/-- A prism pulled back along an operator is the prism of the picture pulled back. -/
theorem ParamElement.pull_prism {e e' : BoxCell} {X : PictureCell} (u : e' ⟶ e) {n m : ℕ}
    (γ : Fin (n + 1) →o Fin (e'.cell.dim + 1))
    (q : BoxCell.toPicture.obj (e.param (u.1.1.comp γ)) ⟶ X) (H : FramePath n)
    (ρ : Fin (m + 1) →o Fin (n + 1)) (ε : Fin (m + 1) →o Fin 2) :
    ParamElement.pull u (γ.comp ρ)
        ((ParamElement.ofPicture n (u.1.1.comp γ) q : ParamPicture e X).prism H ρ ε).element =
      (ParamElement.pull u γ (ULift.up q.op) : ParamPicture e' X).prism H ρ ε := by
  refine congrArg (fun t => (ParamElement.ofPicture m (γ.comp ρ) t : ParamPicture e' X)) ?_
  let r := H.contract (FramePath.simplexMap ρ) (FramePath.stage ε)
  let v : e'.param (γ.comp ρ) ⟶ e.param (u.1.1.comp (γ.comp ρ)) :=
    restrictMap u (u.1.1.comp (γ.comp ρ)) (γ.comp ρ) OrderHom.id rfl
  have h := FramePath.toPicture_comp_picture v r
  rw [show r.comap v.1.1 = r from FramePath.comap_id r] at h
  have hm : BoxCell.toPicture.map v ≫ BoxCell.toPicture.map
        (paramOp (e := e) (u.1.1.comp γ) ((u.1.1.comp γ).comp ρ) ρ rfl) =
      BoxCell.toPicture.map (paramOp (e := e') γ (γ.comp ρ) ρ rfl) ≫
        BoxCell.toPicture.map (restrictMap u (u.1.1.comp γ) γ OrderHom.id rfl) :=
    (BoxCell.toPicture.map_comp _ _).symm.trans ((congrArg BoxCell.toPicture.map
      (paramOp_restrictMap u (α' := γ) (β := ρ) (γ' := γ.comp ρ) rfl rfl).symm).trans
        (BoxCell.toPicture.map_comp _ _))
  exact (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ _) h).trans
    (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ q) hm).trans (Category.assoc _ _ _)))))

namespace Conjugate

variable {C : Type*} [Category C] {x y x' y' : C}

/-- Conjugate morphisms with the same ends are equal. -/
theorem eq {f g : x ⟶ y} (h : Conjugate f g) : f = g := by
  obtain ⟨p, q, rfl⟩ := h
  simp

/-- An equality at the end is absorbed. -/
theorem comp_eqToHom (f : x ⟶ y) (q : y = y') : Conjugate (f ≫ eqToHom q) f :=
  ⟨rfl, q, (Category.id_comp _).symm⟩

/-- A functor keeps conjugacy. -/
theorem map {D : Type*} [Category D] (F : C ⥤ D) {f : x ⟶ y} {g : x' ⟶ y'} (h : Conjugate f g) :
    Conjugate (F.map f) (F.map g) := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp [refl]

end Conjugate

namespace PseudoSection

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}}

/-- A morphism over points that is an edge of an element is natural in operators as the edge. -/
theorem map_conjugate_edge {P : BoxCellᵒᵖ ⥤ Type} (φ : PseudoSection P (indexed M))
    {e e' : BoxCell} (u : e' ⟶ e) (α' : Fin (1 + 1) →o Fin (e'.cell.dim + 1))
    (g : P.obj (op (e.param (u.1.1.comp α')))) {k₀ k₁ : Fin (e'.cell.dim + 1)}
    (h₀ : α' 0 = k₀) (h₁ : α' 1 = k₁)
    {x : P.obj (op (e.param (OrderHom.const (Fin 1) (u.1.1 k₀))))}
    {y : P.obj (op (e.param (OrderHom.const (Fin 1) (u.1.1 k₁))))}
    (e₀ : (⟨1, u.1.1.comp α', g⟩ : ParamElement e P).vertex (0 : Fin 2) =
      ⟨0, OrderHom.const (Fin 1) (u.1.1 k₀), x⟩)
    (e₁ : (⟨1, u.1.1.comp α', g⟩ : ParamElement e P).vertex (1 : Fin 2) =
      ⟨0, OrderHom.const (Fin 1) (u.1.1 k₁), y⟩)
    (T : φ.paramVal (OrderHom.const (Fin 1) (u.1.1 k₀)) x ⟶
      φ.paramVal (OrderHom.const (Fin 1) (u.1.1 k₁)) y)
    (hT : Conjugate T (φ.edge (⟨1, u.1.1.comp α', g⟩ : ParamElement e P) 0 1).hom)
    {w : P.obj (op (e'.param (OrderHom.const (Fin 1) k₁)))}
    (T' : φ.paramVal (OrderHom.const (Fin 1) k₀) (P.map (restrictMap u
        (OrderHom.const (Fin 1) (u.1.1 k₀)) (OrderHom.const (Fin 1) k₀) OrderHom.id rfl).op x) ⟶
      φ.paramVal (OrderHom.const (Fin 1) k₁) w)
    (hT' : Conjugate T' (φ.edge (ParamElement.pull u α' g) 0 1).hom) :
    Conjugate (((indexed M).map u.op).toFunctor.map T ≫
        (φ.liftTo u (OrderHom.const (Fin 1) k₁) y).hom)
      ((φ.liftTo u (OrderHom.const (Fin 1) k₀) x).hom ≫ T') := by
  subst h₀ h₁
  have hx : ((⟨1, u.1.1.comp α', g⟩ : ParamElement e P).vertex (0 : Fin 2)).element = x :=
    eq_of_heq (congr_arg_heq ParamElement.element e₀)
  have hy : ((⟨1, u.1.1.comp α', g⟩ : ParamElement e P).vertex (1 : Fin 2)).element = y :=
    eq_of_heq (congr_arg_heq ParamElement.element e₁)
  subst hx hy
  refine ((hT.map _).comp (Conjugate.refl _)).trans
    ((Conjugate.of_eq (φ.map_edge u α' g 0 1)).trans ?_)
  exact (Conjugate.refl _).comp ((Conjugate.sandwich _ _).trans hT'.symm)

/-- A morphism followed by the isomorphism along an operator of a restriction. -/
theorem comp_liftTo_precomp_conjugate {P Q : BoxCellᵒᵖ ⥤ Type} (α : Q ⟶ P)
    (φ : PseudoSection P (indexed M)) {e e' : BoxCell} (u : e' ⟶ e) {m : ℕ}
    (α' : Fin (m + 1) →o Fin (e'.cell.dim + 1)) (g : Q.obj (op (e.param (u.1.1.comp α'))))
    {y : (indexed M).obj (op e')}
    (T : y ⟶ ((indexed M).map u.op).toFunctor.obj (φ.paramVal (u.1.1.comp α') (α.app _ g))) :
    Conjugate (T ≫ (((precomp α).obj φ).liftTo u α' g).hom)
      (T ≫ (φ.liftTo u α' (α.app _ g)).hom) :=
  ⟨rfl, congrArg φ.obj (NatTrans.naturality_apply α _ g).symm,
    (Category.assoc T _ _).symm.trans (Category.id_comp _).symm⟩

variable {X : PictureCell} (φ ψ : PseudoSection (pictureSet X) (indexed M)) {e : BoxCell}
  (η : FramePath 0)

/-- The transport at a picture over a point. -/
def transportApp (k : Fin (e.cell.dim + 1))
    (x : (pictureSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    φ.paramVal (OrderHom.const (Fin 1) k) x ⟶
      ((precomp (rotateMap η X)).obj φ).paramVal (OrderHom.const (Fin 1) k) x :=
  eqToHom (congrArg φ.read.obj (ParamElement.vertex_self x).symm) ≫
    (φ.transport (⟨0, OrderHom.const (Fin 1) k, x⟩ : ParamPicture e X) (η.constFamily 0) 0).hom ≫
      eqToHom (congrArg φ.read.obj
        (ParamElement.vertex_self ((rotateMap η X).app _ x)))

/-- It is the transport at the element. -/
theorem transportApp_conjugate (k : Fin (e.cell.dim + 1))
    (x : (pictureSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    Conjugate (φ.transportApp η k x) (φ.transport (⟨0, OrderHom.const (Fin 1) k, x⟩ :
      ParamPicture e X) (η.constFamily 0) 0).hom :=
  Conjugate.sandwich _ _

/-- At a vertex of an element it is the transport along the constant family. -/
theorem transportApp_vertex (a : ParamPicture e X) (i : Fin (a.dim + 1)) :
    Conjugate (φ.transportApp η (a.param i) (a.vertex i).element)
      (φ.transport a (η.constFamily a.dim) i).hom :=
  (φ.transportApp_conjugate η _ _).trans
    (φ.transport_vertex a (η.constFamily a.dim) i (FramePath.comap_comap _ _ η))

/-- The transports at the vertices are natural in operators. -/
theorem transportApp_map {e' : BoxCell} (u : e' ⟶ e) (k : Fin (e'.cell.dim + 1))
    (x : (pictureSet X).obj (op (e.param (OrderHom.const (Fin 1) (u.1.1 k))))) :
    ((indexed M).map u.op).toFunctor.map (φ.transportApp η (u.1.1 k) x) ≫
        (((precomp (rotateMap η X)).obj φ).liftTo u (OrderHom.const (Fin 1) k) x).hom =
      (φ.liftTo u (OrderHom.const (Fin 1) k) x).hom ≫ φ.transportApp η k
        ((pictureSet X).map (restrictMap u (OrderHom.const (Fin 1) (u.1.1 k))
          (OrderHom.const (Fin 1) k) OrderHom.id rfl).op x) := by
  let a : ParamPicture e X := ⟨0, OrderHom.const (Fin 1) (u.1.1 k), x⟩
  let a' : ParamPicture e' X :=
    ⟨0, OrderHom.const (Fin 1) k, (pictureSet X).map (restrictMap u
      (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) k) OrderHom.id rfl).op x⟩
  let ρ : Fin (1 + 1) →o Fin 1 := pairHom (le_refl (0 : Fin 1))
  let ε : Fin (1 + 1) →o Fin 2 := pairHom (show (0 : Fin 2) ≤ 1 by decide)
  let c := a.prism (η.constFamily 0) ρ ε
  let α' : Fin (1 + 1) →o Fin (e'.cell.dim + 1) := (OrderHom.const (Fin 1) k).comp ρ
  have hc : ParamElement.pull u α' c.element = a'.prism (η.constFamily 0) ρ ε :=
    ParamElement.pull_prism u (OrderHom.const (Fin 1) k) x.down.unop (η.constFamily 0) ρ ε
  have v0 : c.vertex (0 : Fin 2) = a :=
    ((a.prism_vertex _ ρ ε 0).trans (stagePoint_zero a _ 0)).trans (ParamElement.vertex_self x)
  have v1 : c.vertex (1 : Fin 2) =
      ⟨0, OrderHom.const (Fin 1) (u.1.1 k), (rotateMap η X).app _ x⟩ :=
    ((a.prism_vertex _ ρ ε 1).trans (stagePoint_one a _ 0)).trans
      (ParamElement.vertex_self ((rotateMap η X).app _ x))
  have hT : Conjugate (φ.transportApp η (u.1.1 k) x) (φ.edge c 0 1).hom :=
    (φ.transportApp_conjugate η _ _).trans (φ.transport_conjugate_edge a (η.constFamily 0) 0)
  have hT' : Conjugate (φ.transportApp η k a'.element)
      (φ.edge (ParamElement.pull u α' c.element) 0 1).hom :=
    ((φ.transportApp_conjugate η _ _).trans
      (φ.transport_conjugate_edge a' (η.constFamily 0) 0)).trans
        (φ.edge_conjugate_congr hc.symm rfl rfl)
  exact Conjugate.eq ((comp_liftTo_precomp_conjugate (rotateMap η X) φ u
      (OrderHom.const (Fin 1) k) x
      (((indexed M).map u.op).toFunctor.map (φ.transportApp η (u.1.1 k) x))).trans
    (φ.map_conjugate_edge u α' c.element (k₀ := k) (k₁ := k) rfl rfl v0 v1 _ hT _ hT'))

/-- The transports at the vertices. -/
def transportVertexHom : VertexHom φ ((precomp (rotateMap η X)).obj φ) where
  app k x := φ.transportApp η k x
  edge a i j := Conjugate.eq <|
    ((Conjugate.refl _).comp (φ.transportApp_vertex η a j)).trans <|
      (Conjugate.of_eq (φ.edge_rotate a (η.constFamily a.dim) i j).symm).trans
        ((φ.transportApp_vertex η a i).comp (φ.edge_precomp (rotateMap η X) a i j)).symm
  map u k x := φ.transportApp_map η u k x

/-- **The transports along a path form a morphism.** -/
def transportHom : φ ⟶ (precomp (rotateMap η X)).obj φ :=
  (φ.transportVertexHom η).toHom

/-- At a picture over a point the morphism is the transport. -/
theorem transportHom_app (k : Fin (e.cell.dim + 1))
    (x : (pictureSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    Conjugate (Hom.app (φ.transportHom η) (d := op (e.param (OrderHom.const (Fin 1) k))) x)
      (φ.transport (⟨0, OrderHom.const (Fin 1) k, x⟩ : ParamPicture e X) (η.constFamily 0) 0).hom :=
  (Conjugate.of_eq ((φ.transportVertexHom η).readHom_toHom x)).trans
    (φ.transportApp_conjugate η k x)

variable {φ ψ} in
/-- **The transports commute with morphisms.** -/
theorem transportHom_comm (f : φ ⟶ ψ) :
    φ.transportHom η ≫ (precomp (rotateMap η X)).map f = f ≫ ψ.transportHom η := by
  refine hom_ext_vertices fun {e} k x => ?_
  have h := fun χ : PseudoSection (pictureSet X) (indexed M) =>
    (χ.transportVertexHom η).readHom_toHom x
  let a : ParamPicture e X := ⟨0, OrderHom.const (Fin 1) k, x⟩
  have hf : ∀ b : ParamPicture e X, ∀ (y : (pictureSet X).obj
      (op (e.param (OrderHom.const (Fin 1) k)))), b = ⟨0, OrderHom.const (Fin 1) k, y⟩ →
      Conjugate ((readHom f).app b) (f.app (d := op (e.param (OrderHom.const (Fin 1) k))) y) := by
    rintro _ y rfl
    exact Conjugate.refl _
  change (φ.transportHom η).app (d := op (e.param (OrderHom.const (Fin 1) k))) x ≫
      f.app ((rotateMap η X).app _ x) =
    f.app x ≫ (ψ.transportHom η).app (d := op (e.param (OrderHom.const (Fin 1) k))) x
  exact Conjugate.eq (((φ.transportHom_app η k x).comp
      (hf ((a.rotate (η.constFamily 0)).vertex 0) ((rotateMap η X).app _ x)
        (ParamElement.vertex_self ((rotateMap η X).app _ x))).symm).trans
    ((Conjugate.of_eq (transport_naturality f a (η.constFamily 0) 0)).trans
      ((hf (a.vertex 0) x (ParamElement.vertex_self x)).comp (ψ.transportHom_app η k x).symm)))

/-- **The transports along two paths compose to that along their product.** -/
theorem transportHom_mul (p q : FramePath 0) (k : Fin (e.cell.dim + 1))
    (x : (pictureSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    Conjugate (Hom.app (φ.transportHom q) (d := op (e.param (OrderHom.const (Fin 1) k))) x ≫
        Hom.app (φ.transportHom p) ((rotateMap q X).app _ x))
      (Hom.app (φ.transportHom (q * p)) (d := op (e.param (OrderHom.const (Fin 1) k))) x) :=
  (((φ.transportHom_app q k x).comp (φ.transportHom_app p k ((rotateMap q X).app _ x))).trans
    (φ.transport_mul (⟨0, OrderHom.const (Fin 1) k, x⟩ : ParamPicture e X) (p.constFamily 0)
      (q.constFamily 0) 0)).trans (φ.transportHom_app (q * p) k x).symm

/-- **The transport along the constant path is trivial.** -/
theorem transportHom_one (k : Fin (e.cell.dim + 1))
    (x : (pictureSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    Conjugate (Hom.app (φ.transportHom 1) (d := op (e.param (OrderHom.const (Fin 1) k))) x)
      (𝟙 (φ.paramVal (OrderHom.const (Fin 1) k) x)) :=
  ((φ.transportHom_app 1 k x).trans
    (φ.transport_one (⟨0, OrderHom.const (Fin 1) k, x⟩ : ParamPicture e X) 0)).trans
      (Conjugate.id (congrArg φ.read.obj (ParamElement.vertex_self x)))

end PseudoSection

end HigherFusion

end
