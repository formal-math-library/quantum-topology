import Canon.HigherFusion.Ribbon.Proofs.LoopLift

/-!
# Homotopies of loops of frames at sections on framed pictures

A family over the interval of loops of frames, staged over the simplices of a framed picture,
joins the actions of the loops at its ends by a morphism of the restrictions of any section on
framed pictures.

## Main definitions

* `HigherFusion.ParamElement.staged`: the framed pictures after stages of a family of loops.
* `HigherFusion.PseudoSection.homotopyHom`: the morphism.
-/

universe v u

open CategoryTheory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

/-- A family of loops pulls back to loops. -/
theorem FramePath.comap_rot {l m : ℕ} {H : FramePath l} (hH : H.rot = 1)
    (f : Fin (m + 1) →o Fin (l + 1)) : (H.comap f).rot = 1 :=
  congrArg (fun r : C(ExtSimplex l, Matrix.rotationGroup 3) =>
    r.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map _⟩) hH

namespace Conjugate

variable {C : Type*} [Category C]

/-- A square inverted along invertible pairs. -/
theorem square_symm {a b c d : C} {E₁ : a ⟶ b} {E₂ : b ⟶ a} {F₁ : c ⟶ d} {F₂ : d ⟶ c}
    {f : a ⟶ c} {g : b ⟶ d} (h : E₁ ≫ g = f ≫ F₁) (hE : E₂ ≫ E₁ = 𝟙 b) (hF : F₁ ≫ F₂ = 𝟙 c) :
    E₂ ≫ f = g ≫ F₂ := by
  rw [← Category.comp_id f, ← hF, ← Category.assoc f, ← h, Category.assoc, reassoc_of% hE]

end Conjugate

namespace ParamElement

variable {e : BoxCell} {X : FramedPictureCell} {n k : ℕ}

/-- An arrow of framed elements after a family of loops. -/
abbrev rotateLoopHom {a b : FramedElement e X} (f : a ⟶ b) (H : FramePath a.dim)
    (h : H.rot = 1) :
    a.rotateLoop H h ⟶ b.rotateLoop (H.comap f.reparam) (FramePath.comap_rot h _) :=
  ⟨f.reparam, f.param_eq, ULift.ext _ _ (congrArg Quiver.Hom.op
    (Subtype.ext (picture_eq (rotateHom (forgetFrameHom f) H))))⟩

/-- The family matters only as a family. -/
theorem rotateLoop_congr (a : FramedElement e X) {H H' : FramePath a.dim} (h : H = H')
    (hH : H.rot = 1) (hH' : H'.rot = 1) : a.rotateLoop H hH = a.rotateLoop H' hH' := by
  subst h
  rfl

/-- A restriction of a restriction is a restriction. -/
theorem restrict_restrict' {P : BoxCellᵒᵖ ⥤ Type} (a : ParamElement e P)
    (ρ : Fin (n + 1) →o Fin (a.dim + 1)) (δ : Fin (k + 1) →o Fin (n + 1)) :
    (a.restrict ρ).restrict δ = a.restrict (ρ.comp δ) :=
  congrArg (fun q => (⟨k, a.param.comp (ρ.comp δ), q⟩ : ParamElement e P))
    (PseudoSection.map_restrictMap_comp (h := rfl) (h' := rfl) (h'' := rfl) a.element)

variable (a : FramedElement e X) (H : FramePath 1) (hH : H.rot = 1)

/-- The stages of a family of loops over a simplex of points and ends. -/
abbrev staged (ρ : Fin (n + 1) →o Fin (a.dim + 1)) (ε : Fin (n + 1) →o Fin 2) :
    FramedElement e X :=
  (a.restrict ρ).rotateLoop (H.comap ε) (FramePath.comap_rot hH ε)

/-- Stages restrict to stages. -/
theorem staged_restrict (ρ : Fin (n + 1) →o Fin (a.dim + 1)) (ε : Fin (n + 1) →o Fin 2)
    (δ : Fin (k + 1) →o Fin (n + 1)) :
    (a.staged H hH ρ ε).restrict δ = a.staged H hH (ρ.comp δ) (ε.comp δ) := by
  have h₁ : (a.staged H hH ρ ε).restrict δ =
      ((a.restrict ρ).restrict δ).rotateLoop ((H.comap ε).comap δ)
        (FramePath.comap_rot (FramePath.comap_rot hH ε) δ) :=
    congrArg (fun q => (⟨k, (a.param.comp ρ).comp δ, q⟩ : FramedElement e X))
      (rotateLoopHom ((a.restrict ρ).restrictHom δ) (H.comap ε)
        (FramePath.comap_rot hH ε)).element_eq
  have key : ∀ (b : FramedElement e X) (K : FramePath b.dim) (hK : K.rot = 1)
      (b' : FramedElement e X) (_ : b = b') (K' : FramePath b'.dim) (hK' : K'.rot = 1)
      (_ : K ≍ K'), b.rotateLoop K hK = b'.rotateLoop K' hK' := by
    rintro b K hK _ rfl K' hK' h
    exact rotateLoop_congr b (eq_of_heq h) hK hK'
  exact h₁.trans (key _ _ _ _ (restrict_restrict' a ρ δ) _ _
    (heq_of_eq (FramePath.comap_comap δ ε H)))

/-- A stage at a constant end restricts the action of the loop there. -/
theorem mapAlong_restrict (ρ : Fin (n + 1) →o Fin (a.dim + 1)) (v : Fin 2) :
    (a.mapAlong (framedLoopMap (H.comap (OrderHom.const (Fin 1) v))
      (FramePath.comap_rot hH _) X)).restrict ρ =
        a.staged H hH ρ (OrderHom.const (Fin (n + 1)) v) :=
  (congrArg (fun q => (⟨n, a.param.comp ρ, q⟩ : FramedElement e X))
    (mapAlongHom (framedLoopMap (H.comap (OrderHom.const (Fin 1) v)) (FramePath.comap_rot hH _) X)
      (a.restrictHom ρ)).element_eq).trans
    (rotateLoop_congr (a.restrict ρ) (FramePath.comap_comap _ _ H)
      (FramePath.constFamily_rot (FramePath.comap_rot hH _) _) (FramePath.comap_rot hH _))

/-- The vertices of stages. -/
theorem staged_vertex (ρ : Fin (n + 1) →o Fin (a.dim + 1)) (ε : Fin (n + 1) →o Fin 2)
    (v : Fin (n + 1)) :
    (a.staged H hH ρ ε).vertex v = (a.mapAlong
      (framedLoopMap (H.comap (OrderHom.const (Fin 1) (ε v))) (FramePath.comap_rot hH _) X)).vertex
        (ρ v) :=
  (staged_restrict a H hH ρ ε (OrderHom.const (Fin 1) v)).trans
    (mapAlong_restrict a H hH (OrderHom.const (Fin 1) (ρ v)) (ε v)).symm

/-- Stages over a restriction are stages. -/
theorem restrict_staged {m : ℕ} (γ : Fin (m + 1) →o Fin (a.dim + 1))
    (ρ : Fin (n + 1) →o Fin (m + 1)) (ε : Fin (n + 1) →o Fin 2) :
    (a.restrict γ).staged H hH ρ ε = a.staged H hH (γ.comp ρ) ε := by
  have key : ∀ (b b' : FramedElement e X) (_ : b = b') (K : FramePath b.dim)
      (K' : FramePath b'.dim) (hK : K.rot = 1) (hK' : K'.rot = 1) (_ : K ≍ K'),
      b.rotateLoop K hK = b'.rotateLoop K' hK' := by
    rintro b _ rfl K K' hK hK' h
    exact rotateLoop_congr b (eq_of_heq h) hK hK'
  exact key _ _ (restrict_restrict' a γ ρ) _ _ _ _ HEq.rfl

/-- Stages pulled back along an operator are the stages of the picture pulled back. -/
theorem pull_staged {e' : BoxCell} (u : e' ⟶ e) {m : ℕ}
    (γ : Fin (m + 1) →o Fin (e'.cell.dim + 1))
    (q : (framedSet X).obj (op (e.param (u.1.1.comp γ)))) (H : FramePath 1) (hH : H.rot = 1)
    (ρ : Fin (n + 1) →o Fin (m + 1)) (ε : Fin (n + 1) →o Fin 2) :
    pull u (γ.comp ρ) ((⟨m, u.1.1.comp γ, q⟩ : FramedElement e X).staged H hH ρ ε).element =
      (pull u γ q).staged H hH ρ ε := by
  refine congrArg (fun t => (⟨n, γ.comp ρ, t⟩ : FramedElement e' X))
    (ULift.ext _ _ (congrArg Quiver.Hom.op (Subtype.ext ?_)))
  let v : e'.param (γ.comp ρ) ⟶ e.param (u.1.1.comp (γ.comp ρ)) :=
    restrictMap u (u.1.1.comp (γ.comp ρ)) (γ.comp ρ) OrderHom.id rfl
  have h := (FramePath.toPicture_comp_picture v (H.comap ε)).trans
    (congrArg (fun t : FramePath n => FramePath.picture (J := (e'.param (γ.comp ρ)).cell) t ≫
      BoxCell.toPicture.map v) (FramePath.comap_id (H.comap ε)))
  have hm : BoxCell.toPicture.map v ≫ BoxCell.toPicture.map
        (paramOp (e := e) (u.1.1.comp γ) ((u.1.1.comp γ).comp ρ) ρ rfl) =
      BoxCell.toPicture.map (paramOp (e := e') γ (γ.comp ρ) ρ rfl) ≫
        BoxCell.toPicture.map (restrictMap u (u.1.1.comp γ) γ OrderHom.id rfl) :=
    (BoxCell.toPicture.map_comp _ _).symm.trans ((congrArg BoxCell.toPicture.map
      (paramOp_restrictMap u (α' := γ) (β := ρ) (γ' := γ.comp ρ) rfl rfl).symm).trans
        (BoxCell.toPicture.map_comp _ _))
  let w : BoxCell.toPicture.obj (e.param (u.1.1.comp (γ.comp ρ))) ⟶
      BoxCell.toPicture.obj (e.param (u.1.1.comp γ)) :=
    BoxCell.toPicture.map (paramOp (u.1.1.comp γ) ((u.1.1.comp γ).comp ρ) ρ rfl)
  change BoxCell.toPicture.map v ≫
      (FramePath.picture (J := (e.param (u.1.1.comp (γ.comp ρ))).cell) (H.comap ε) ≫
        (w ≫ q.down.unop.1)) =
    FramePath.picture (J := (e'.param (γ.comp ρ)).cell) (H.comap ε) ≫
      (BoxCell.toPicture.map (paramOp γ (γ.comp ρ) ρ rfl) ≫
        (BoxCell.toPicture.map (restrictMap u (u.1.1.comp γ) γ OrderHom.id rfl) ≫ q.down.unop.1))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (w ≫ q.down.unop.1)) h).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ q.down.unop.1) hm).trans (Category.assoc _ _ _))

end ParamElement

namespace PseudoSection

open ParamElement

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} {X : FramedPictureCell}
  (σ : PseudoSection (framedSet X) (indexed M)) (H : FramePath 1) (hH : H.rot = 1) {e : BoxCell}

/-- Isomorphisms between vertices of stages restrict. -/
theorem edge_staged (a : FramedElement e X) {n k : ℕ} (ρ : Fin (n + 1) →o Fin (a.dim + 1))
    (ε : Fin (n + 1) →o Fin 2) (δ : Fin (k + 1) →o Fin (n + 1)) (i j : Fin (k + 1)) :
    Conjugate (σ.edge (a.staged H hH (ρ.comp δ) (ε.comp δ)) i j).hom
      (σ.edge (a.staged H hH ρ ε) (δ i) (δ j)).hom :=
  (σ.edge_conjugate_congr (staged_restrict a H hH ρ ε δ).symm rfl rfl).trans
    (σ.edge_conjugate_of_hom ((a.staged H hH ρ ε).restrictHom δ) i j)

/-- The morphism of a homotopy of loops at a picture over a point. -/
def homotopyApp (k : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    ((precomp (framedLoopMap (H.comap (OrderHom.const (Fin 1) (0 : Fin 2)))
        (FramePath.comap_rot hH _) X)).obj σ).paramVal (OrderHom.const (Fin 1) k) x ⟶
      ((precomp (framedLoopMap (H.comap (OrderHom.const (Fin 1) (1 : Fin 2)))
        (FramePath.comap_rot hH _) X)).obj σ).paramVal (OrderHom.const (Fin 1) k) x :=
  let a : FramedElement e X := ⟨0, OrderHom.const (Fin 1) k, x⟩
  let ρ : Fin (1 + 1) →o Fin 1 := OrderHom.const _ 0
  let ε : Fin (1 + 1) →o Fin 2 := pairHom (show (0 : Fin 2) ≤ 1 by decide)
  eqToHom (congrArg σ.read.obj ((staged_vertex a H hH ρ ε 0).trans (vertex_self _)).symm) ≫
    (σ.edge (a.staged H hH ρ ε) 0 1).hom ≫
      eqToHom (congrArg σ.read.obj ((staged_vertex a H hH ρ ε 1).trans (vertex_self _)))

/-- It is the isomorphism between the ends of the stages. -/
theorem homotopyApp_conjugate (k : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    Conjugate (σ.homotopyApp H hH k x)
      (σ.edge ((⟨0, OrderHom.const (Fin 1) k, x⟩ : FramedElement e X).staged H hH
        (OrderHom.const (Fin (1 + 1)) (0 : Fin 1))
        (pairHom (show (0 : Fin 2) ≤ 1 by decide))) 0 1).hom :=
  Conjugate.sandwich _ _

/-- At a vertex it is the isomorphism between the ends of the stages there. -/
theorem homotopyApp_vertex (a : FramedElement e X) (i : Fin (a.dim + 1)) :
    Conjugate (σ.homotopyApp H hH (a.param i) (a.vertex i).element)
      (σ.edge (a.staged H hH (OrderHom.const (Fin (1 + 1)) i)
        (pairHom (show (0 : Fin 2) ≤ 1 by decide))) 0 1).hom := by
  have h : (a.vertex i).staged H hH (OrderHom.const (Fin (1 + 1)) (0 : Fin 1))
        (pairHom (show (0 : Fin 2) ≤ 1 by decide)) =
      a.staged H hH (OrderHom.const (Fin (1 + 1)) i)
        (pairHom (show (0 : Fin 2) ≤ 1 by decide)) :=
    restrict_staged a H hH (OrderHom.const (Fin 1) i) (OrderHom.const (Fin (1 + 1)) (0 : Fin 1)) _
  exact (σ.homotopyApp_conjugate H hH _ _).trans (σ.edge_conjugate_congr h rfl rfl)

/-- An action at an end moves vertices as the stages at that end. -/
theorem edge_mapAlong_staged (a : FramedElement e X) (v : Fin 2) {i j : Fin (a.dim + 1)}
    (h : i ≤ j) :
    Conjugate ((((precomp (framedLoopMap (H.comap (OrderHom.const (Fin 1) v))
        (FramePath.comap_rot hH _) X)).obj σ).edge a i j).hom)
      (σ.edge (a.staged H hH (pairHom h) (OrderHom.const (Fin (1 + 1)) v)) 0 1).hom :=
  (σ.edge_precomp _ a i j).trans
    ((σ.edge_conjugate_of_hom ((a.mapAlong (framedLoopMap (H.comap (OrderHom.const (Fin 1) v))
      (FramePath.comap_rot hH _) X)).restrictHom (pairHom h)) 0 1).symm.trans
        (σ.edge_conjugate_congr (mapAlong_restrict a H hH (pairHom h) v) rfl rfl))

/-- A move along vertices at the first end, then the homotopy, is the diagonal of the stages. -/
theorem edge_comp_homotopyApp (a : FramedElement e X) {i j : Fin (a.dim + 1)} (h : i ≤ j) :
    Conjugate
      ((((precomp (framedLoopMap (H.comap (OrderHom.const (Fin 1) (0 : Fin 2)))
          (FramePath.comap_rot hH _) X)).obj σ).edge a i j).hom ≫
        σ.homotopyApp H hH (a.param j) (a.vertex j).element)
      (σ.edge (a.staged H hH (pairHom h) (pairHom (show (0 : Fin 2) ≤ 1 by decide))) 0 1).hom := by
  let ρ : Fin (2 + 1) →o Fin (a.dim + 1) := tripleHom h (le_refl j)
  let δ₀ : Fin (1 + 1) →o Fin (2 + 1) := pairHom (show (0 : Fin 3) ≤ 1 by decide)
  let δ₁ : Fin (1 + 1) →o Fin (2 + 1) := pairHom (show (1 : Fin 3) ≤ 2 by decide)
  let δ : Fin (1 + 1) →o Fin (2 + 1) := pairHom (show (0 : Fin 3) ≤ 2 by decide)
  let ε : Fin (2 + 1) →o Fin 2 :=
    tripleHom (le_refl (0 : Fin 2)) (show (0 : Fin 2) ≤ 1 by decide)
  have hc : ∀ {α α' : Fin (1 + 1) →o Fin (a.dim + 1)} {β β' : Fin (1 + 1) →o Fin 2},
      α = α' → β = β' → Conjugate (σ.edge (a.staged H hH α β) 0 1).hom
        (σ.edge (a.staged H hH α' β') 0 1).hom := by
    rintro _ _ _ _ rfl rfl
    exact Conjugate.refl _
  have ext' : ∀ {m : ℕ} {α α' : Fin (1 + 1) →o Fin m}, α 0 = α' 0 → α 1 = α' 1 → α = α' :=
    fun h₀ h₁ => OrderHom.ext _ _ (funext fun t => by fin_cases t <;> assumption)
  have d₀ : Conjugate ((σ.edge (a.staged H hH ρ ε) (0 : Fin 3) (2 : Fin 3)).hom)
      (σ.edge (a.staged H hH (pairHom h) (pairHom (show (0 : Fin 2) ≤ 1 by decide))) 0 1).hom :=
    (σ.edge_staged H hH a ρ ε δ 0 1).symm.trans (hc (ext' rfl rfl) (ext' rfl rfl))
  have l₀ := ((σ.edge_mapAlong_staged H hH a 0 h).trans
    (hc (ext' (α' := ρ.comp δ₀) rfl rfl) (ext' (α' := ε.comp δ₀) rfl rfl))).trans
      (σ.edge_staged H hH a ρ ε δ₀ 0 1)
  have l₁ := ((σ.homotopyApp_vertex H hH a j).trans
    (hc (ext' (α' := ρ.comp δ₁) rfl rfl) (ext' (α' := ε.comp δ₁) rfl rfl))).trans
      (σ.edge_staged H hH a ρ ε δ₁ 0 1)
  exact ((l₀.comp l₁).trans (Conjugate.of_eq (σ.edge_trans _ _ _ _))).trans d₀

/-- The morphisms of a homotopy commute with moves along vertices, for an increasing pair. -/
theorem edge_homotopyApp_of_le (a : FramedElement e X) {i j : Fin (a.dim + 1)} (h : i ≤ j) :
    (((precomp (framedLoopMap (H.comap (OrderHom.const (Fin 1) (0 : Fin 2)))
          (FramePath.comap_rot hH _) X)).obj σ).edge a i j).hom ≫
        σ.homotopyApp H hH (a.param j) (a.vertex j).element =
      σ.homotopyApp H hH (a.param i) (a.vertex i).element ≫
        (((precomp (framedLoopMap (H.comap (OrderHom.const (Fin 1) (1 : Fin 2)))
          (FramePath.comap_rot hH _) X)).obj σ).edge a i j).hom := by
  let ρ' : Fin (2 + 1) →o Fin (a.dim + 1) := tripleHom (le_refl i) h
  let δ₀ : Fin (1 + 1) →o Fin (2 + 1) := pairHom (show (0 : Fin 3) ≤ 1 by decide)
  let δ₁ : Fin (1 + 1) →o Fin (2 + 1) := pairHom (show (1 : Fin 3) ≤ 2 by decide)
  let δ : Fin (1 + 1) →o Fin (2 + 1) := pairHom (show (0 : Fin 3) ≤ 2 by decide)
  let ε' : Fin (2 + 1) →o Fin 2 :=
    tripleHom (show (0 : Fin 2) ≤ 1 by decide) (le_refl (1 : Fin 2))
  have hc : ∀ {α α' : Fin (1 + 1) →o Fin (a.dim + 1)} {β β' : Fin (1 + 1) →o Fin 2},
      α = α' → β = β' → Conjugate (σ.edge (a.staged H hH α β) 0 1).hom
        (σ.edge (a.staged H hH α' β') 0 1).hom := by
    rintro _ _ _ _ rfl rfl
    exact Conjugate.refl _
  have ext' : ∀ {m : ℕ} {α α' : Fin (1 + 1) →o Fin m}, α 0 = α' 0 → α 1 = α' 1 → α = α' :=
    fun h₀ h₁ => OrderHom.ext _ _ (funext fun t => by fin_cases t <;> assumption)
  have d₁ : Conjugate ((σ.edge (a.staged H hH ρ' ε') (0 : Fin 3) (2 : Fin 3)).hom)
      (σ.edge (a.staged H hH (pairHom h) (pairHom (show (0 : Fin 2) ≤ 1 by decide))) 0 1).hom :=
    (σ.edge_staged H hH a ρ' ε' δ 0 1).symm.trans (hc (ext' rfl rfl) (ext' rfl rfl))
  have r₀ := ((σ.homotopyApp_vertex H hH a i).trans
    (hc (ext' (α' := ρ'.comp δ₀) rfl rfl) (ext' (α' := ε'.comp δ₀) rfl rfl))).trans
      (σ.edge_staged H hH a ρ' ε' δ₀ 0 1)
  have r₁ := ((σ.edge_mapAlong_staged H hH a 1 h).trans
    (hc (ext' (α' := ρ'.comp δ₁) rfl rfl) (ext' (α' := ε'.comp δ₁) rfl rfl))).trans
      (σ.edge_staged H hH a ρ' ε' δ₁ 0 1)
  exact Conjugate.eq (((σ.edge_comp_homotopyApp H hH a h).trans d₁.symm).trans
    (((r₀.comp r₁).trans (Conjugate.of_eq (σ.edge_trans _ _ _ _))).symm))

/-- The morphisms of a homotopy are natural in operators. -/
theorem homotopyApp_map {e' : BoxCell} (u : e' ⟶ e) (k : Fin (e'.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) (u.1.1 k))))) :
    ((indexed M).map u.op).toFunctor.map (σ.homotopyApp H hH (u.1.1 k) x) ≫
        (((precomp (framedLoopMap (H.comap (OrderHom.const (Fin 1) (1 : Fin 2)))
          (FramePath.comap_rot hH _) X)).obj σ).liftTo u (OrderHom.const (Fin 1) k) x).hom =
      (((precomp (framedLoopMap (H.comap (OrderHom.const (Fin 1) (0 : Fin 2)))
          (FramePath.comap_rot hH _) X)).obj σ).liftTo u (OrderHom.const (Fin 1) k) x).hom ≫
        σ.homotopyApp H hH k
          ((framedSet X).map (restrictMap u (OrderHom.const (Fin 1) (u.1.1 k))
            (OrderHom.const (Fin 1) k) OrderHom.id rfl).op x) := by
  let a : FramedElement e X := ⟨0, OrderHom.const (Fin 1) (u.1.1 k), x⟩
  let ρ : Fin (1 + 1) →o Fin 1 := OrderHom.const _ 0
  let ε : Fin (1 + 1) →o Fin 2 := pairHom (show (0 : Fin 2) ≤ 1 by decide)
  let c := a.staged H hH ρ ε
  let α' : Fin (1 + 1) →o Fin (e'.cell.dim + 1) := (OrderHom.const (Fin 1) k).comp ρ
  have hc := pull_staged u (OrderHom.const (Fin 1) k) x H hH ρ ε
  have v₀ : c.vertex (0 : Fin 2) = ⟨0, OrderHom.const (Fin 1) (u.1.1 k),
      (framedLoopMap (H.comap (OrderHom.const (Fin 1) (0 : Fin 2))) (FramePath.comap_rot hH _)
        X).app _
        x⟩ :=
    (staged_vertex a H hH ρ ε 0).trans (vertex_self _)
  have v₁ : c.vertex (1 : Fin 2) = ⟨0, OrderHom.const (Fin 1) (u.1.1 k),
      (framedLoopMap (H.comap (OrderHom.const (Fin 1) (1 : Fin 2))) (FramePath.comap_rot hH _)
        X).app _
        x⟩ :=
    (staged_vertex a H hH ρ ε 1).trans (vertex_self _)
  have hT' := (σ.homotopyApp_conjugate H hH k ((framedSet X).map (restrictMap u
    (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) k) OrderHom.id rfl).op x)).trans
      (σ.edge_conjugate_congr hc.symm rfl rfl)
  have hx := NatTrans.naturality_apply (framedLoopMap (H.comap (OrderHom.const (Fin 1) (0 : Fin 2)))
    (FramePath.comap_rot hH _) X) (restrictMap u (OrderHom.const (Fin 1) (u.1.1 k))
      (OrderHom.const (Fin 1) k) OrderHom.id rfl).op x
  refine Conjugate.eq (((comp_liftTo_precomp_conjugate _ σ u (OrderHom.const (Fin 1) k) x
    (((indexed M).map u.op).toFunctor.map (σ.homotopyApp H hH (u.1.1 k) x))).trans
      (σ.map_conjugate_edge u α' c.element (k₀ := k) (k₁ := k) rfl rfl v₀ v₁ _
        (σ.homotopyApp_conjugate H hH _ _)
        (eqToHom (congrArg (σ.paramVal _) hx.symm) ≫ σ.homotopyApp H hH k _)
        ((Conjugate.eqToHom_comp _ _).trans hT'))).trans ?_)
  exact Conjugate.of_eq (Category.assoc _ _ _).symm

/-- **A homotopy of loops joins their actions on any section on framed pictures.** -/
def homotopyVertexHom :
    VertexHom ((precomp (framedLoopMap (H.comap (OrderHom.const (Fin 1) (0 : Fin 2)))
        (FramePath.comap_rot hH _) X)).obj σ)
      ((precomp (framedLoopMap (H.comap (OrderHom.const (Fin 1) (1 : Fin 2)))
        (FramePath.comap_rot hH _) X)).obj σ) where
  app k x := σ.homotopyApp H hH k x
  edge a i j := by
    rcases le_total i j with h | h
    · exact σ.edge_homotopyApp_of_le H hH a h
    · have := σ.edge_homotopyApp_of_le H hH a h
      exact Conjugate.square_symm this ((edge_trans _ a i j i).trans (edge_self _ a i))
        ((edge_trans _ a j i j).trans (edge_self _ a j))
  map u k x := σ.homotopyApp_map H hH u k x

end PseudoSection

end HigherFusion

end
