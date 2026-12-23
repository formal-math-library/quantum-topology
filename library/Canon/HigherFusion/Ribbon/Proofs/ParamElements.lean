import Canon.HigherFusion.Ribbon.Proofs.SectionEdges

/-!
# Elements over simplices of parameters of a cell

The elements over the restrictions of a cell form a category whose arrows restrict along
operators on parameters.  A pseudosection reads it in the category of values on the cell, with all
arrows invertible.  So any two vertices of an element have values joined by an isomorphism.

## Main definitions

* `HigherFusion.Conjugate`: morphisms that agree up to equalities of their ends.
* `HigherFusion.ParamElement e P`: the category of pictures over simplices of parameters.
* `HigherFusion.PseudoSection.read`: the functor to the values.
* `HigherFusion.PseudoSection.edge`: the isomorphism between the values at two vertices.
-/

universe v u

open CategoryTheory Opposite HigherBord

noncomputable section

namespace HigherFusion

/-- Two morphisms are conjugate by equalities of their ends. -/
def Conjugate {C : Type*} [Category C] {x y x' y' : C} (f : x ⟶ y) (g : x' ⟶ y') : Prop :=
  ∃ (p : x = x') (q : y' = y), f = eqToHom p ≫ g ≫ eqToHom q

namespace Conjugate

variable {C : Type*} [Category C] {x y z x' y' z' x'' y'' : C}

/-- A morphism is conjugate to itself. -/
theorem refl (f : x ⟶ y) : Conjugate f f :=
  ⟨rfl, rfl, by simp⟩

/-- Equal morphisms are conjugate. -/
theorem of_eq {f g : x ⟶ y} (h : f = g) : Conjugate f g :=
  h ▸ refl f

/-- Conjugacy is symmetric. -/
theorem symm {f : x ⟶ y} {g : x' ⟶ y'} (h : Conjugate f g) : Conjugate g f := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp [refl]

/-- Conjugacy is transitive. -/
theorem trans {f : x ⟶ y} {g : x' ⟶ y'} {k : x'' ⟶ y''} (h : Conjugate f g)
    (h' : Conjugate g k) : Conjugate f k := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  simpa using h'

/-- Conjugates compose to conjugates. -/
theorem comp {f : x ⟶ y} {g : y ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'} (h : Conjugate f f')
    (h' : Conjugate g g') : Conjugate (f ≫ g) (f' ≫ g') := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨_, rfl, rfl⟩ := h'
  simp [refl]

/-- A conjugate of an identity is neutral on the left. -/
theorem id_comp {f : x ⟶ y} (g : y ⟶ z) (h : Conjugate f (𝟙 x')) : Conjugate (f ≫ g) g := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp [refl]

/-- A conjugate of an identity is neutral on the right. -/
theorem comp_id {g : y ⟶ z} (f : x ⟶ y) (h : Conjugate g (𝟙 x')) : Conjugate (f ≫ g) f := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp [refl]

/-- The identities of equal objects are conjugate. -/
theorem id (h : x = x') : Conjugate (𝟙 x) (𝟙 x') := by
  subst h
  exact refl _

/-- Equalities on both sides are absorbed. -/
theorem sandwich (p : x = x') {f : x' ⟶ y'} (q : y' = y) :
    Conjugate (eqToHom p ≫ f ≫ eqToHom q) f :=
  ⟨p, q, rfl⟩

/-- An equality at the start is absorbed. -/
theorem eqToHom_comp (p : x = x') (f : x' ⟶ y) : Conjugate (eqToHom p ≫ f) f :=
  ⟨p, rfl, by simp⟩

end Conjugate

/-- An element over a restriction of a cell. -/
structure ParamElement (e : BoxCell) (P : BoxCellᵒᵖ ⥤ Type) where
  /-- The dimension of the restriction. -/
  dim : ℕ
  /-- The operator on parameters. -/
  param : Fin (dim + 1) →o Fin (e.cell.dim + 1)
  /-- The picture. -/
  element : P.obj (op (e.param param))

namespace ParamElement

variable {e : BoxCell} {P : BoxCellᵒᵖ ⥤ Type}

/-- A restriction of pictures along an operator on parameters. -/
@[ext]
structure Hom (a b : ParamElement e P) where
  /-- The operator. -/
  reparam : Fin (b.dim + 1) →o Fin (a.dim + 1)
  /-- It is an operator over the cell. -/
  param_eq : a.param.comp reparam = b.param
  /-- It carries the one picture to the other. -/
  element_eq : P.map (paramOp a.param b.param reparam param_eq).op a.element =
    b.element

/-- The category of pictures over simplices of parameters. -/
instance category : Category (ParamElement e P) where
  Hom := Hom
  id a :=
    { reparam := OrderHom.id
      param_eq := rfl
      element_eq := P.map_id_apply (op (e.param a.param)) a.element }
  comp {a b c} f g :=
    { reparam := f.reparam.comp g.reparam
      param_eq := by
        rw [← g.param_eq, ← f.param_eq]
        rfl
      element_eq := by
        have h := PseudoSection.map_restrictMap_comp (e := e) (h := f.param_eq)
          (h' := g.param_eq) (h'' := by rw [← g.param_eq, ← f.param_eq]; rfl) a.element
        rw [← g.element_eq, ← f.element_eq]
        exact h.symm }
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

/-- The restriction of a picture to a vertex. -/
def vertex (a : ParamElement e P) (i : Fin (a.dim + 1)) : ParamElement e P :=
  ⟨0, OrderHom.const (Fin 1) (a.param i),
    P.map (paramOp a.param _ (OrderHom.const (Fin 1) i) rfl).op a.element⟩

/-- The arrow to a vertex. -/
def vertexHom (a : ParamElement e P) (i : Fin (a.dim + 1)) : a ⟶ a.vertex i :=
  ⟨OrderHom.const (Fin 1) i, rfl, rfl⟩

/-- Vertices of a restriction are vertices. -/
theorem vertex_map {a b : ParamElement e P} (f : a ⟶ b) (i : Fin (b.dim + 1)) :
    b.vertex i = a.vertex (f.reparam i) := by
  have key : ∀ (γ : Fin (b.dim + 1) →o Fin (e.cell.dim + 1)) (h : a.param.comp f.reparam = γ)
      (q : P.obj (op (e.param γ))),
      P.map (paramOp a.param γ f.reparam h).op a.element = q →
      (⟨b.dim, γ, q⟩ : ParamElement e P).vertex i = a.vertex (f.reparam i) := by
    rintro _ rfl _ rfl
    exact congrArg (fun q => (⟨0, _, q⟩ : ParamElement e P))
      (PseudoSection.map_restrictMap_comp (h := rfl) (h' := rfl) (h'' := rfl) a.element)
  exact key _ f.param_eq _ f.element_eq

variable {e' : BoxCell}

/-- A picture over parameters of the target of an operator, pulled back to its source. -/
def pull (u : e' ⟶ e) {m : ℕ} (α' : Fin (m + 1) →o Fin (e'.cell.dim + 1))
    (g : P.obj (op (e.param (u.1.1.comp α')))) : ParamElement e' P :=
  ⟨m, α', P.map (restrictMap u (u.1.1.comp α') α' OrderHom.id rfl).op g⟩

/-- The vertices of a picture pulled back are the vertices pulled back. -/
theorem pull_vertex (u : e' ⟶ e) {m : ℕ} (α' : Fin (m + 1) →o Fin (e'.cell.dim + 1))
    (g : P.obj (op (e.param (u.1.1.comp α')))) (i : Fin (m + 1)) :
    pull u (OrderHom.const (Fin 1) (α' i))
        ((⟨m, u.1.1.comp α', g⟩ : ParamElement e P).vertex i).element =
      (pull u α' g).vertex i := by
  have h := congrArg Quiver.Hom.op (paramOp_restrictMap u (α' := α')
    (γ' := OrderHom.const (Fin 1) (α' i)) (β := OrderHom.const (Fin 1) i) rfl rfl)
  have h' := congrArg (fun k => P.map k g) h
  simp only [op_comp, P.map_comp_apply] at h'
  exact (congrArg (fun q => (⟨0, OrderHom.const (Fin 1) (α' i), q⟩ : ParamElement e' P)) h').symm

/-- The restriction of an element along an operator on parameters. -/
abbrev restrict (a : ParamElement e P) {n : ℕ} (δ : Fin (n + 1) →o Fin (a.dim + 1)) :
    ParamElement e P :=
  ⟨n, a.param.comp δ, P.map (paramOp a.param (a.param.comp δ) δ rfl).op a.element⟩

/-- The arrow to a restriction. -/
abbrev restrictHom (a : ParamElement e P) {n : ℕ} (δ : Fin (n + 1) →o Fin (a.dim + 1)) :
    a ⟶ a.restrict δ :=
  ⟨δ, rfl, rfl⟩

end ParamElement

namespace PseudoSection

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} {P : BoxCellᵒᵖ ⥤ Type}
  (φ ψ : PseudoSection P (indexed M)) {e : BoxCell}

/-- A morphism along a restriction of pictures. -/
def readMap {a b : ParamElement e P} (f : a ⟶ b) :
    φ.paramVal a.param a.element ⟶ φ.paramVal b.param b.element :=
  φ.paramHom f.reparam f.param_eq a.element ≫ eqToHom (congrArg _ f.element_eq)

/-- Along an identity operator nothing moves. -/
theorem paramHom_id {m : ℕ} (α : Fin (m + 1) →o Fin (e.cell.dim + 1))
    (g : P.obj (op (e.param α))) :
    φ.paramHom (γ := α) OrderHom.id rfl g = eqToHom (congrArg _
      (P.map_id_apply (op (e.param α)) g).symm) := by
  have h : (φ.paramLift OrderHom.id (rfl : α.comp OrderHom.id = α) g).hom = eqToHom _ :=
    φ.iso_id (d := op (e.param α)) g
  exact (congrArg (eqToHom _ ≫ ·) h).trans (eqToHom_trans _ _)

/-- Moves of parameters with named ends compose. -/
theorem paramHom_comp_eqToHom {m m' m'' : ℕ} {α : Fin (m + 1) →o Fin (e.cell.dim + 1)}
    {γ : Fin (m' + 1) →o Fin (e.cell.dim + 1)} {δ : Fin (m'' + 1) →o Fin (e.cell.dim + 1)}
    {β : Fin (m' + 1) →o Fin (m + 1)} {β' : Fin (m'' + 1) →o Fin (m' + 1)}
    (h : α.comp β = γ) (h' : γ.comp β' = δ) (h'' : α.comp (β.comp β') = δ)
    {g : P.obj (op (e.param α))} {g' : P.obj (op (e.param γ))}
    {g'' : P.obj (op (e.param δ))}
    (hg : P.map (paramOp α γ β h).op g = g')
    (hg' : P.map (paramOp γ δ β' h').op g' = g'')
    (hg'' : P.map (paramOp α δ (β.comp β') h'').op g = g'') :
    (φ.paramHom β h g ≫ eqToHom (congrArg _ hg)) ≫ φ.paramHom β' h' g' ≫
        eqToHom (congrArg _ hg') =
      φ.paramHom (β.comp β') h'' g ≫ eqToHom (congrArg _ hg'') := by
  subst hg hg'
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id,
    φ.paramHom_comp h h' h'' g]

/-- The values on pictures over simplices of parameters of a cell, as a functor. -/
def read : ParamElement e P ⥤ (indexed M).obj (op e) where
  obj a := φ.paramVal a.param a.element
  map f := φ.readMap f
  map_id a := (congrArg (· ≫ _) (φ.paramHom_id a.param a.element)).trans
    ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
  map_comp f g :=
    (φ.paramHom_comp_eqToHom f.param_eq g.param_eq (f ≫ g).param_eq f.element_eq g.element_eq
      (f ≫ g).element_eq).symm

/-- Every move of parameters is invertible. -/
instance isIso_read_map {a b : ParamElement e P} (f : a ⟶ b) : IsIso (φ.read.map f) :=
  (eqToIso (paramMap_obj (φ.paramVal a.param a.element)).symm ≪≫
    φ.paramLift f.reparam f.param_eq a.element ≪≫
      eqToIso (congrArg (φ.paramVal b.param) f.element_eq)).isIso_hom |> fun h => by
    change IsIso ((eqToHom _ ≫ _) ≫ eqToHom _)
    rw [Category.assoc]
    exact h

/-- The isomorphism between the values at two vertices. -/
def edge (a : ParamElement e P) (i j : Fin (a.dim + 1)) :
    φ.read.obj (a.vertex i) ≅ φ.read.obj (a.vertex j) :=
  (asIso (φ.read.map (a.vertexHom i))).symm ≪≫ asIso (φ.read.map (a.vertexHom j))

/-- Isomorphisms between vertices compose. -/
theorem edge_trans (a : ParamElement e P) (i j k : Fin (a.dim + 1)) :
    (φ.edge a i j).hom ≫ (φ.edge a j k).hom = (φ.edge a i k).hom := by
  simp [edge]

/-- The isomorphism from a vertex to itself is the identity. -/
theorem edge_self (a : ParamElement e P) (i : Fin (a.dim + 1)) :
    (φ.edge a i i).hom = 𝟙 _ := by
  simp [edge]

/-- The isomorphisms between vertices restrict. -/
theorem edge_restrict {a b : ParamElement e P} (f : a ⟶ b) (i j : Fin (b.dim + 1)) :
    (φ.edge b i j).hom = eqToHom (congrArg φ.read.obj (ParamElement.vertex_map f i)) ≫
      (φ.edge a (f.reparam i) (f.reparam j)).hom ≫
        eqToHom (congrArg φ.read.obj (ParamElement.vertex_map f j)).symm := by
  have key : ∀ k, φ.read.map (a.vertexHom (f.reparam k)) =
      φ.read.map f ≫ φ.read.map (b.vertexHom k) ≫
        eqToHom (congrArg φ.read.obj (ParamElement.vertex_map f k)) := fun k => by
    rw [← eqToHom_map φ.read (ParamElement.vertex_map f k), ← φ.read.map_comp, ← φ.read.map_comp]
    congr 1
  simp only [edge, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, key, Category.assoc,
    IsIso.inv_comp, inv_eqToHom, IsIso.inv_hom_id_assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Two arrows compared through an endomorphism that is the identity. -/
theorem natural_through {C : Cat.{v, u}} {F : C ⟶ C} (hF : F = 𝟙 C) {x x' y y' : C}
    (p : x = F.toFunctor.obj x) (p' : x' = F.toFunctor.obj x') (L : F.toFunctor.obj x ⟶ y)
    (L' : F.toFunctor.obj x' ⟶ y') (a : x ⟶ x') (b : y ⟶ y')
    (h : L ≫ b = F.toFunctor.map a ≫ L') :
    (eqToHom p ≫ L) ≫ b = a ≫ eqToHom p' ≫ L' := by
  subst hF
  rw [Category.assoc, h]
  change eqToHom _ ≫ a ≫ L' = a ≫ eqToHom _ ≫ L'
  simp

variable {φ ψ} in
/-- A morphism of pseudosections, as a transformation of the values read. -/
def readHom (f : φ ⟶ ψ) : φ.read (e := e) ⟶ ψ.read where
  app a := f.app (d := op (e.param a.param)) a.element
  naturality a b g := by
    have h : φ.paramHom g.reparam g.param_eq a.element ≫ f.app (d := op (e.param b.param))
        (P.map (paramOp a.param b.param g.reparam g.param_eq).op a.element) =
        f.app (d := op (e.param a.param)) a.element ≫
          ψ.paramHom g.reparam g.param_eq a.element :=
      natural_through (M.map_id _) _ _ _ _ _ _
        (f.naturality (paramOp a.param b.param g.reparam g.param_eq).op a.element)
    have key : ∀ (q : P.obj (op (e.param b.param)))
        (hq : P.map (paramOp a.param b.param g.reparam g.param_eq).op a.element = q),
        (φ.paramHom g.reparam g.param_eq a.element ≫ eqToHom (congrArg _ hq)) ≫
            f.app (d := op (e.param b.param)) q =
          f.app (d := op (e.param a.param)) a.element ≫
            ψ.paramHom g.reparam g.param_eq a.element ≫ eqToHom (congrArg _ hq) := by
      rintro q rfl
      exact (congrArg (· ≫ _) (Category.comp_id _)).trans
        (h.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))
    exact key b.element g.element_eq

variable {φ ψ} in
/-- The isomorphisms between vertices are natural in morphisms of pseudosections. -/
theorem edge_naturality (f : φ ⟶ ψ) (a : ParamElement e P) (i j : Fin (a.dim + 1)) :
    (φ.edge a i j).hom ≫ (readHom f).app (a.vertex j) =
      (readHom f).app (a.vertex i) ≫ (ψ.edge a i j).hom := by
  simp only [edge, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc,
    (readHom f).naturality]
  rw [IsIso.inv_comp_eq, reassoc_of% (readHom f).naturality (a.vertexHom i)]
  simp

/-- An equation between conjugates of invertible morphisms. -/
theorem inv_comp_through {C C' : Cat.{v, u}} (U : C ⟶ C') {x y z : C} {s : x ⟶ y} {t : x ⟶ z}
    [IsIso s] {x' y' z' y'' z'' : C'} {s' : x' ⟶ y''} {t' : x' ⟶ z''} [IsIso s']
    (L₀ : U.toFunctor.obj x ⟶ x') (L₁ : U.toFunctor.obj y ⟶ y') (L₂ : U.toFunctor.obj z ⟶ z')
    (p : y'' = y') (q : z'' = z')
    (h₁ : U.toFunctor.map s ≫ L₁ = L₀ ≫ s' ≫ eqToHom p)
    (h₂ : U.toFunctor.map t ≫ L₂ = L₀ ≫ t' ≫ eqToHom q) :
    U.toFunctor.map (inv s ≫ t) ≫ L₂ =
      L₁ ≫ eqToHom p.symm ≫ (inv s' ≫ t') ≫ eqToHom q := by
  subst p q
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h₁ h₂ ⊢
  rw [Functor.map_comp, Category.assoc, h₂, Functor.map_inv, IsIso.inv_comp_eq, ← Category.assoc,
    h₁]
  simp

/-- **The isomorphisms between vertices are natural in operators of cells.** -/
theorem map_edge {e' : BoxCell} (u : e' ⟶ e) {m : ℕ}
    (α' : Fin (m + 1) →o Fin (e'.cell.dim + 1))
    (g : P.obj (op (e.param (u.1.1.comp α')))) (i j : Fin (m + 1)) :
    ((indexed M).map u.op).toFunctor.map (φ.edge ⟨m, u.1.1.comp α', g⟩ i j).hom ≫
        (φ.liftTo u (OrderHom.const (Fin 1) (α' j))
          ((⟨m, u.1.1.comp α', g⟩ : ParamElement e P).vertex j).element).hom =
      (φ.liftTo u (OrderHom.const (Fin 1) (α' i))
          ((⟨m, u.1.1.comp α', g⟩ : ParamElement e P).vertex i).element).hom ≫
        eqToHom (congrArg φ.read.obj (ParamElement.pull_vertex u α' g i)) ≫
          (φ.edge (ParamElement.pull u α' g) i j).hom ≫
            eqToHom (congrArg φ.read.obj (ParamElement.pull_vertex u α' g j)).symm := by
  let a : ParamElement e P := ⟨m, u.1.1.comp α', g⟩
  let b := ParamElement.pull u α' g
  have key : ∀ k, ((indexed M).map u.op).toFunctor.map (φ.read.map (a.vertexHom k)) ≫
      (φ.liftTo u (OrderHom.const (Fin 1) (α' k)) (a.vertex k).element).hom =
      (φ.liftTo u α' g).hom ≫ φ.read.map (b.vertexHom k) ≫
        eqToHom (congrArg φ.read.obj (ParamElement.pull_vertex u α' g k)).symm := fun k => by
    have h := φ.map_paramHom u (β := OrderHom.const (Fin 1) k)
      (γ' := OrderHom.const (Fin 1) (α' k)) rfl rfl g
    have hr : φ.read.map (a.vertexHom k) =
        φ.paramHom (OrderHom.const (Fin 1) k) rfl g := Category.comp_id _
    have hr' : φ.read.map (b.vertexHom k) =
        φ.paramHom (OrderHom.const (Fin 1) k) rfl b.element := Category.comp_id _
    rw [hr, hr']
    exact h
  exact inv_comp_through ((indexed M).map u.op) _ _ _ _ _ (key i) (key j)

/-- The isomorphisms between vertices of a restriction are those of the element. -/
theorem edge_conjugate_of_hom {a b : ParamElement e P} (f : a ⟶ b) (i j : Fin (b.dim + 1)) :
    Conjugate (φ.edge b i j).hom (φ.edge a (f.reparam i) (f.reparam j)).hom :=
  ⟨_, _, φ.edge_restrict f i j⟩

/-- They depend only on the element and the vertices. -/
theorem edge_conjugate_congr {n : ℕ} {α α' : Fin (n + 1) →o Fin (e.cell.dim + 1)}
    {g : P.obj (op (e.param α))} {g' : P.obj (op (e.param α'))}
    (h : (⟨n, α, g⟩ : ParamElement e P) = ⟨n, α', g'⟩) {i i' j j' : Fin (n + 1)} (hi : i = i')
    (hj : j = j') : Conjugate (φ.edge ⟨n, α, g⟩ i j).hom (φ.edge ⟨n, α', g'⟩ i' j').hom := by
  subst hi hj
  simp only [ParamElement.mk.injEq, heq_eq_eq, true_and] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  exact Conjugate.refl _

end PseudoSection

end HigherFusion

end
