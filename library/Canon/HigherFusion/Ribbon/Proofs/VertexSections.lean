import Canon.HigherFusion.Ribbon.Proofs.ParamElements

/-!
# Morphisms of pseudosections from the vertices

A morphism of pseudosections is determined by its components at pictures over a point of the
parameters, as operators that only move parameters act by isomorphisms.  Conversely, components
there that commute with the isomorphisms between vertices and with operators extend.

## Main definitions

* `HigherFusion.PseudoSection.vertexLift`: the value at a picture as the value at a vertex.
* `HigherFusion.PseudoSection.VertexHom`: morphisms at the vertices.
* `HigherFusion.PseudoSection.VertexHom.toHom`: their extension.

## Main results

* `HigherFusion.PseudoSection.hom_ext_vertices`
-/

universe v u

open CategoryTheory Opposite HigherBord

noncomputable section

namespace HigherFusion

variable {P : BoxCellᵒᵖ ⥤ Type} {e e' : BoxCell}

/-- The restriction of a picture on a cell to a vertex of its parameters. -/
abbrev vertexOf (h : P.obj (op e)) (k : Fin (e.cell.dim + 1)) :
    P.obj (op (e.param (OrderHom.const (Fin 1) k))) :=
  P.map (restrictOperator e.cell (OrderHom.const (Fin 1) k)).op h

/-- A picture on a cell as an element over its parameters. -/
abbrev ParamElement.full (h : P.obj (op e)) : ParamElement e P :=
  ⟨e.cell.dim, OrderHom.id, P.map (restrictOperator e.cell OrderHom.id).op h⟩

/-- The vertices of a picture as an element are its restrictions. -/
theorem ParamElement.full_vertex (h : P.obj (op e)) (k : Fin (e.cell.dim + 1)) :
    (ParamElement.full h).vertex k = ⟨0, OrderHom.const (Fin 1) k, vertexOf h k⟩ :=
  congrArg (fun q => (⟨0, OrderHom.const (Fin 1) k, q⟩ : ParamElement e P))
    ((P.map_comp_apply _ _ h).symm.trans rfl)

/-- An element over a point is its own vertex. -/
theorem ParamElement.vertex_self {α : Fin (0 + 1) →o Fin (e.cell.dim + 1)}
    (x : P.obj (op (e.param α))) :
    (⟨0, α, x⟩ : ParamElement e P).vertex (0 : Fin 1) = ⟨0, α, x⟩ := by
  have hc : OrderHom.const (Fin 1) (0 : Fin 1) = OrderHom.id :=
    OrderHom.ext _ _ (funext fun t => (Subsingleton.elim _ _))
  have key : ∀ (β : Fin 1 →o Fin 1) (γ : Fin 1 →o Fin (e.cell.dim + 1)) (hγ : α.comp β = γ),
      β = OrderHom.id →
      (⟨0, γ, P.map (paramOp α γ β hγ).op x⟩ : ParamElement e P) = ⟨0, α, x⟩ := by
    rintro _ _ rfl rfl
    exact congrArg (fun q => (⟨0, α, q⟩ : ParamElement e P)) (P.map_id_apply _ x)
  exact key _ _ rfl hc

namespace PseudoSection

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} (φ ψ : PseudoSection P (indexed M))

/-- The value at a picture as the value at a vertex. -/
def vertexLift (h : P.obj (op e)) (k : Fin (e.cell.dim + 1)) :
    φ.val h ≅ φ.paramVal (OrderHom.const (Fin 1) k) (vertexOf h k) :=
  eqToIso (paramMap_obj _).symm ≪≫
    φ.iso (restrictOperator e.cell (OrderHom.const (Fin 1) k)).op h

/-- The value at a picture as the value at it over its parameters. -/
def fullLift (h : P.obj (op e)) : φ.val h ⟶ φ.read.obj (ParamElement.full h) :=
  eqToHom (paramMap_obj _).symm ≫ (φ.iso (restrictOperator e.cell OrderHom.id).op h).hom

/-- It is invertible. -/
instance isIso_fullLift (h : P.obj (op e)) : IsIso (φ.fullLift h) :=
  (eqToIso (paramMap_obj _).symm ≪≫
    φ.iso (restrictOperator e.cell OrderHom.id).op h).isIso_hom

/-- A square with ends named up to equalities. -/
theorem comp_inv_comp_of_square {C : Type*} [Category C] {x x' a₀ a₁ b₀ b₁ a₀' a₁' b₀' b₁' : C}
    {s : x ⟶ a₀} {t : x' ⟶ b₀} {E : a₀ ⟶ a₁} {E' : b₀ ⟶ b₁} {f₀ : a₀ ⟶ b₀} {f₁ : a₁ ⟶ b₁}
    {L₀ : x ⟶ a₀'} {L₁ : x ⟶ a₁'} (R₀ : x' ≅ b₀') {R₁ : x' ⟶ b₁'} {g₀ : a₀' ⟶ b₀'}
    {g₁ : a₁' ⟶ b₁'} (p₀ : a₀ = a₀') (p₁ : a₁ = a₁') (q₀ : b₀ = b₀') (q₁ : b₁ = b₁')
    (hL₀ : L₀ = s ≫ eqToHom p₀) (hL₁ : L₁ = (s ≫ E) ≫ eqToHom p₁)
    (hR₀ : R₀.hom = t ≫ eqToHom q₀) (hR₁ : R₁ = (t ≫ E') ≫ eqToHom q₁)
    (h₀ : eqToHom p₀ ≫ g₀ = f₀ ≫ eqToHom q₀) (h₁ : eqToHom p₁ ≫ g₁ = f₁ ≫ eqToHom q₁)
    (h : E ≫ f₁ = f₀ ≫ E') : (L₀ ≫ g₀ ≫ R₀.inv) ≫ R₁ = L₁ ≫ g₁ := by
  subst p₀ p₁ q₀ q₁
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hL₀ hL₁ hR₀ hR₁ h₀ h₁
  rw [hL₀, hL₁, hR₁, h₀, h₁, ← hR₀]
  simp [h]

/-- Squares with an end named up to equality compose. -/
theorem comp_square_conjugate {C : Type*} [Category C] {A B A' B' a b c d z w : C}
    {Uf : A ⟶ B} {UL : A ⟶ a} {UR : B ⟶ b} {Ug : a ⟶ b} {T : a ⟶ c} {T' : b ⟶ d}
    {i : A ⟶ A'} {i' : B ⟶ B'} {L : A' ⟶ z} {R : B' ⟶ w} {g : z ⟶ w} {g' : c ⟶ d}
    {p : z = c} (q : w = d) (hφ : UL ≫ T = i ≫ L ≫ eqToHom p)
    (hψ : UR ≫ T' = i' ≫ R ≫ eqToHom q) (hT : Uf ≫ UR = UL ≫ Ug) (hF : Ug ≫ T' = T ≫ g')
    (hx : eqToHom p ≫ g' = g ≫ eqToHom q) : i ≫ L ≫ g = Uf ≫ i' ≫ R := by
  subst p q
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hφ hψ hx
  rw [← hψ, reassoc_of% hT, hF, hx, reassoc_of% hφ]

/-- Restrictions to vertices are natural in operators. -/
theorem vertexOf_map (u : e' ⟶ e) (h : P.obj (op e)) (k : Fin (e'.cell.dim + 1)) :
    P.map (restrictMap u (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) k)
        OrderHom.id rfl).op (vertexOf h (u.1.1 k)) = vertexOf (P.map u.op h) k := by
  let c₀ : Fin 1 →o Fin (e'.cell.dim + 1) := OrderHom.const (Fin 1) k
  let a : e'.param c₀ ⟶ e.param (OrderHom.const (Fin 1) (u.1.1 k)) :=
    restrictMap u (OrderHom.const (Fin 1) (u.1.1 k)) c₀ OrderHom.id rfl
  have hc : (restrictOperator e.cell (OrderHom.const (Fin 1) (u.1.1 k))).op ≫ a.op =
      u.op ≫ (restrictOperator e'.cell c₀).op :=
    congrArg Quiver.Hom.op (restrictMap_restrictOperator u rfl)
  exact ((P.map_comp_apply _ a.op h).symm.trans (congrArg (fun f => P.map f h) hc)).trans
    (P.map_comp_apply u.op (restrictOperator e'.cell c₀).op h)

/-- The lift to a vertex through the element over the parameters, as an equation. -/
theorem fullLift_comp_vertex (h : P.obj (op e)) (k : Fin (e.cell.dim + 1)) :
    (φ.fullLift h ≫ φ.read.map ((ParamElement.full h).vertexHom k)) ≫
        eqToHom (congrArg φ.read.obj (ParamElement.full_vertex h k)) =
      (φ.vertexLift h k).hom := by
  have hc := φ.iso_comp (restrictOperator e.cell OrderHom.id).op
    (paramOp (OrderHom.id (α := Fin (e.cell.dim + 1))) (OrderHom.const (Fin 1) k)
      (OrderHom.const (Fin 1) k) rfl).op h
  have hm : φ.read.map ((ParamElement.full h).vertexHom k) =
      φ.paramHom (OrderHom.const (Fin 1) k) rfl (ParamElement.full h).element := Category.comp_id _
  rw [hm]
  refine (congrArg (· ≫ _) (comp_through (M.map_id _) (paramMap_obj _).symm _
    (paramMap_obj _).symm _ (paramMap_obj (φ.val h)).symm
    (φ.iso (restrictOperator e.cell (OrderHom.const (Fin 1) k)).op h).hom
    (congrArg (φ.paramVal (OrderHom.const (Fin 1) k)) ((P.map_comp_apply
      (restrictOperator e.cell OrderHom.id).op (paramOp (OrderHom.id (α := Fin (e.cell.dim + 1)))
        (OrderHom.const (Fin 1) k) (OrderHom.const (Fin 1) k) rfl).op h))) hc)).trans ?_
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))).trans (Category.comp_id _))

/-- Components at the vertices that commute with the isomorphisms between vertices and with
operators. -/
structure VertexHom where
  /-- The component at a picture over a point. -/
  app : ∀ {e : BoxCell} (k : Fin (e.cell.dim + 1))
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) k)))),
    φ.paramVal (OrderHom.const (Fin 1) k) x ⟶ ψ.paramVal (OrderHom.const (Fin 1) k) x
  /-- They commute with the isomorphisms between vertices. -/
  edge : ∀ {e : BoxCell} (a : ParamElement e P) (i j : Fin (a.dim + 1)),
    (φ.edge a i j).hom ≫ app (a.param j) (a.vertex j).element =
      app (a.param i) (a.vertex i).element ≫ (ψ.edge a i j).hom
  /-- They are natural in operators. -/
  map : ∀ {e e' : BoxCell} (u : e' ⟶ e) (k : Fin (e'.cell.dim + 1))
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) (u.1.1 k))))),
    ((indexed M).map u.op).toFunctor.map (app (u.1.1 k) x) ≫
        (ψ.liftTo u (OrderHom.const (Fin 1) k) x).hom =
      (φ.liftTo u (OrderHom.const (Fin 1) k) x).hom ≫ app k
        (P.map (restrictMap u (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) k)
          OrderHom.id rfl).op x)

variable {φ ψ} (F : VertexHom φ ψ)

/-- The component at equal pictures. -/
theorem VertexHom.app_congr {k : Fin (e.cell.dim + 1)}
    {x x' : P.obj (op (e.param (OrderHom.const (Fin 1) k)))} (hx : x = x') :
    eqToHom (congrArg (φ.paramVal _) hx) ≫ F.app k x' =
      F.app k x ≫ eqToHom (congrArg (ψ.paramVal _) hx) := by
  subst hx
  simp

/-- The component at a picture, through its first vertex. -/
def VertexHom.homApp (h : P.obj (op e)) : φ.val h ⟶ ψ.val h :=
  (φ.vertexLift h 0).hom ≫ F.app 0 (vertexOf h 0) ≫ (ψ.vertexLift h 0).inv

/-- It is the same through every vertex. -/
theorem VertexHom.homApp_comp_vertexLift (h : P.obj (op e)) (k : Fin (e.cell.dim + 1)) :
    F.homApp h ≫ (ψ.vertexLift h k).hom = (φ.vertexLift h k).hom ≫ F.app k (vertexOf h k) := by
  let a : ParamElement e P := ParamElement.full h
  have hL : ∀ (χ : PseudoSection P (indexed M)) (i : Fin (e.cell.dim + 1)),
      (χ.vertexLift h i).hom = (χ.fullLift h ≫ χ.read.map (a.vertexHom i)) ≫
        eqToHom (congrArg χ.read.obj (ParamElement.full_vertex h i)) := fun χ i =>
    (χ.fullLift_comp_vertex h i).symm
  have hE : ∀ χ : PseudoSection P (indexed M),
      χ.fullLift h ≫ χ.read.map (a.vertexHom k) =
        (χ.fullLift h ≫ χ.read.map (a.vertexHom 0)) ≫ (χ.edge a 0 k).hom := fun χ => by
    simp [PseudoSection.edge, a]
  have hx : ∀ i, (a.vertex i).element = vertexOf h i := fun i =>
    eq_of_heq (congr_arg_heq ParamElement.element (ParamElement.full_vertex h i))
  exact comp_inv_comp_of_square _ _ _ _ _ (hL φ 0)
    ((hL φ k).trans (congrArg (· ≫ _) (hE φ))) (hL ψ 0)
    ((hL ψ k).trans (congrArg (· ≫ _) (hE ψ)))
    (F.app_congr (hx 0)) (F.app_congr (hx k)) (F.edge a 0 k)

/-- The lifts to vertices are natural in operators, as an equation. -/
theorem vertexLift_map_eq (χ : PseudoSection P (indexed M)) (u : e' ⟶ e) (h : P.obj (op e))
    (k : Fin (e'.cell.dim + 1)) :
    ((indexed M).map u.op).toFunctor.map (χ.vertexLift h (u.1.1 k)).hom ≫
        (χ.liftTo u (OrderHom.const (Fin 1) k) (vertexOf h (u.1.1 k))).hom =
      (χ.lift u h).hom ≫ (χ.vertexLift (P.map u.op h) k).hom ≫
        eqToHom (congrArg (χ.paramVal (OrderHom.const (Fin 1) k))
          (vertexOf_map u h k).symm) := by
  refine (map_through ((indexed M).map u.op) (M.map_id _) (M.map_id _)
    (paramMap_obj _).symm _ _ _ (paramMap_obj _).symm _ _
    (χ.iso_square (f := (restrictOperator e.cell (OrderHom.const (Fin 1) (u.1.1 k))).op)
      (g := (restrictMap u (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) k)
        OrderHom.id rfl).op)
      (f' := u.op) (g' := (restrictOperator e'.cell (OrderHom.const (Fin 1) k)).op)
      (congrArg Quiver.Hom.op (restrictMap_restrictOperator u rfl)) h)).trans ?_
  exact rfl

/-- **Components at the vertices extend to a morphism.** -/
def VertexHom.toHom : φ ⟶ ψ where
  app {d} h := F.homApp (e := d.unop) h
  naturality {d d'} f h := by
    change (φ.lift f.unop h).hom ≫ F.homApp _ =
      ((indexed M).map f).toFunctor.map (F.homApp h) ≫ (ψ.lift f.unop h).hom
    rw [← cancel_mono (ψ.vertexLift _ (0 : Fin (d'.unop.cell.dim + 1))).hom, Category.assoc,
      Category.assoc, F.homApp_comp_vertexLift]
    have hψ := vertexLift_map_eq ψ f.unop h 0
    have hφ := vertexLift_map_eq φ f.unop h 0
    have hF := F.map f.unop 0 (vertexOf h (f.unop.1.1 0))
    have hT := congrArg ((indexed M).map f).toFunctor.map
      (F.homApp_comp_vertexLift h (f.unop.1.1 0))
    simp only [Functor.map_comp] at hT
    have hx := vertexOf_map f.unop h 0
    exact comp_square_conjugate _ hφ hψ hT hF (F.app_congr hx.symm)

/-- An identity functor is injective on morphisms. -/
theorem map_injective_of_id {C : Cat.{v, u}} {F : C ⟶ C} (hF : F = 𝟙 C) {x y : C} {a b : x ⟶ y}
    (h : F.toFunctor.map a = F.toFunctor.map b) : a = b := by
  subst hF
  exact h

/-- A morphism is determined by its components at the vertices. -/
theorem hom_ext_vertices {f g : φ ⟶ ψ}
    (h : ∀ {e : BoxCell} (k : Fin (e.cell.dim + 1))
      (x : P.obj (op (e.param (OrderHom.const (Fin 1) k)))),
      Hom.app f (d := op (e.param (OrderHom.const (Fin 1) k))) x = Hom.app g x) : f = g := by
  refine hom_ext fun {d} x => ?_
  have hf := f.naturality (restrictOperator d.unop.cell (OrderHom.const (Fin 1) 0)).op x
  have hg := g.naturality (restrictOperator d.unop.cell (OrderHom.const (Fin 1) 0)).op x
  rw [h] at hf
  have := hf.symm.trans hg
  rw [cancel_mono] at this
  exact map_injective_of_id (M.map_id _) this

/-- **At the vertices the extension is the component given.** -/
theorem VertexHom.readHom_toHom {k : Fin (e.cell.dim + 1)}
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    (readHom F.toHom).app (⟨0, OrderHom.const (Fin 1) k, x⟩ : ParamElement e P) = F.app k x := by
  let c₀ : Fin 1 →o Fin 1 := OrderHom.const (Fin 1) 0
  let u : e.param (OrderHom.const (Fin 1) k) ⟶ e :=
    restrictOperator e.cell (OrderHom.const (Fin 1) k)
  let b : (e.param (OrderHom.const (Fin 1) k)).param c₀ ⟶ e.param (OrderHom.const (Fin 1) k) :=
    restrictMap u (OrderHom.const (Fin 1) k) c₀ OrderHom.id rfl
  have key : ∀ c (_ : b = c) (p : φ.val x = ((indexed M).map c.op).toFunctor.obj (φ.val x))
      (p' : ψ.val x = ((indexed M).map c.op).toFunctor.obj (ψ.val x)),
      F.app k x ≫ (eqToHom p' ≫ (ψ.iso c.op x).hom) =
        (eqToHom p ≫ (φ.iso c.op x).hom) ≫
          F.app (e := e.param (OrderHom.const (Fin 1) k)) 0 (P.map c.op x) := by
    rintro _ rfl p p'
    exact (natural_through (M.map_id _) _ _ _ _ _ _ (F.map u (0 : Fin 1) x).symm).symm
  change F.homApp x = F.app k x
  refine (cancel_mono (ψ.vertexLift x (0 : Fin 1)).hom).1
    ((F.homApp_comp_vertexLift x _).trans (Eq.symm ?_))
  exact key (restrictOperator (e.param (OrderHom.const (Fin 1) k)).cell c₀)
    (Subtype.ext (Prod.ext (OrderHom.ext _ _
      (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)) rfl)) (paramMap_obj _).symm
    (paramMap_obj _).symm

end PseudoSection

end HigherFusion

end
