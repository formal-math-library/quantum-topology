import Canon.HigherFusion.Ribbon.Proofs.FrameContraction
import Canon.HigherFusion.Ribbon.Proofs.ParamElements

/-!
# Values over the contraction of a family of paths of frames

The stages of the contraction of a family of paths, put in front of a picture over a simplex of
parameters, form pictures over the product of that simplex with the interval of stages.  Reading
them, a pseudosection joins the values before and after the family is put in front.

## Main definitions

* `HigherFusion.ParamElement.prism`: the pictures of the stages.
* `HigherFusion.PseudoSection.transport`: the isomorphism along a path of frames at a vertex.

## Main results

* `HigherFusion.PseudoSection.edge_rotate`: the isomorphisms between vertices after a family of
  paths are those before it, conjugated by the transports.
-/

universe v u

open CategoryTheory Opposite HigherBord

noncomputable section

namespace HigherFusion

namespace FramePath

variable {l m k : ℕ}

/-- The map of extended simplices of an operator, as a continuous map. -/
abbrev simplexMap (f : Fin (m + 1) →o Fin (l + 1)) : C(ExtSimplex m, ExtSimplex l) :=
  ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩

/-- The stage at a point of a simplex over the interval of stages. -/
def stage (ε : Fin (m + 1) →o Fin 2) : C(ExtSimplex m, unitInterval) :=
  ⟨fun s => Set.projIcc 0 1 zero_le_one ((ExtSimplex.map ε s).1 1),
    continuous_projIcc.comp' ((continuous_apply 1).comp'
      (continuous_subtype_val.comp' (ExtSimplex.continuous_map ε)))⟩

/-- Stages restrict along operators. -/
theorem stage_comp (ε : Fin (m + 1) →o Fin 2) (f : Fin (k + 1) →o Fin (m + 1)) :
    (stage ε).comp (simplexMap f) = stage (ε.comp f) :=
  ContinuousMap.ext fun s =>
    congrArg (fun y : ExtSimplex 1 => Set.projIcc 0 1 zero_le_one (y.1 1))
      (ExtSimplex.map_comp f ε s).symm

/-- At a vertex of the interval of stages the stage is the vertex. -/
theorem stage_const (x : Fin 2) :
    stage (OrderHom.const (Fin (m + 1)) x) = .const _ (if x = 1 then 1 else 0) := by
  refine ContinuousMap.ext fun s => Subtype.ext ?_
  have h : (ExtSimplex.map (OrderHom.const (Fin (m + 1)) x) s).1 1 =
      if x = 1 then (1 : ℝ) else 0 := by
    rw [ExtSimplex.map_val, ExtSimplex.pushforward_apply]
    simp only [OrderHom.const_coe_coe, Function.const_apply]
    split_ifs with hx
    · rw [Finset.filter_true_of_mem fun _ _ => hx]
      exact s.2
    · rw [Finset.filter_false_of_mem fun _ _ => hx, Finset.sum_empty]
  change (Set.projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) = _
  rw [h]
  split_ifs <;> simp [Set.projIcc]

/-- Contracting a pulled back family is contracting along the composite. -/
theorem comap_contract {n : ℕ} (p : FramePath l) (f : Fin (m + 1) →o Fin (l + 1))
    (a : C(ExtSimplex n, ExtSimplex m)) (u : C(ExtSimplex n, unitInterval)) :
    (p.comap f).contract a u = p.contract ((simplexMap f).comp a) u :=
  ext_of_frame rfl

/-- Maps of extended simplices compose. -/
theorem simplexMap_comp (g : Fin (m + 1) →o Fin (l + 1)) (f : Fin (k + 1) →o Fin (m + 1)) :
    (simplexMap g).comp (simplexMap f) = simplexMap (g.comp f) :=
  ContinuousMap.ext fun s => (ExtSimplex.map_comp f g s).symm

end FramePath

/-- A picture out of a restriction of a cell. -/
abbrev ParamPicture (e : BoxCell) (X : PictureCell) : Type :=
  ParamElement e (pictureSet X)

namespace ParamElement

variable {e : BoxCell} {X : PictureCell} {n k : ℕ}

/-- The picture of an element over a restriction. -/
abbrev picture (a : ParamPicture e X) : BoxCell.toPicture.obj (e.param a.param) ⟶ X :=
  a.element.down.unop

/-- The element over a restriction of a picture. -/
abbrev ofPicture (n : ℕ) (γ : Fin (n + 1) →o Fin (e.cell.dim + 1))
    (q : BoxCell.toPicture.obj (e.param γ) ⟶ X) : ParamPicture e X :=
  ⟨n, γ, ULift.up q.op⟩

/-- An arrow carries the picture. -/
theorem picture_eq {a b : ParamPicture e X} (f : a ⟶ b) :
    BoxCell.toPicture.map (paramOp a.param b.param f.reparam f.param_eq) ≫ a.picture = b.picture :=
  congrArg (fun x => x.down.unop) f.element_eq

/-- An arrow from an equation of pictures. -/
theorem element_eq_of (a b : ParamPicture e X) {f : Fin (b.dim + 1) →o Fin (a.dim + 1)}
    (hf : a.param.comp f = b.param)
    (h : BoxCell.toPicture.map (paramOp a.param b.param f hf) ≫ a.picture = b.picture) :
    (pictureSet X).map (paramOp a.param b.param f hf).op a.element = b.element :=
  congrArg (fun q : BoxCell.toPicture.obj (e.param b.param) ⟶ X => ULift.up.{0} q.op) h

/-- Pictures along operators on parameters compose. -/
theorem map_paramOp_comp {m m' m'' : ℕ} {α : Fin (m + 1) →o Fin (e.cell.dim + 1)}
    {γ : Fin (m' + 1) →o Fin (e.cell.dim + 1)} {δ : Fin (m'' + 1) →o Fin (e.cell.dim + 1)}
    {β : Fin (m' + 1) →o Fin (m + 1)} {β' : Fin (m'' + 1) →o Fin (m' + 1)} {h : α.comp β = γ}
    {h' : γ.comp β' = δ} {h'' : α.comp (β.comp β') = δ}
    (g : BoxCell.toPicture.obj (e.param α) ⟶ X) :
    BoxCell.toPicture.map (paramOp γ δ β' h') ≫ BoxCell.toPicture.map (paramOp α γ β h) ≫ g =
      BoxCell.toPicture.map (paramOp α δ (β.comp β') h'') ≫ g := by
  rw [← Category.assoc, ← BoxCell.toPicture.map_comp]
  rfl

/-- The picture of the stages of the contraction of a family of paths over a simplex of points of
a picture and stages, followed by the picture. -/
def prism (a : ParamPicture e X) (H : FramePath a.dim) (ρ : Fin (n + 1) →o Fin (a.dim + 1))
    (ε : Fin (n + 1) →o Fin 2) : ParamPicture e X :=
  ofPicture n (a.param.comp ρ)
    (FramePath.picture (J := e.cell.restrictParam (a.param.comp ρ))
        (H.contract (FramePath.simplexMap ρ) (FramePath.stage ε)) ≫
      BoxCell.toPicture.map (paramOp a.param (a.param.comp ρ) ρ rfl) ≫ a.picture)

/-- Prisms restrict to prisms. -/
def prismHom (a : ParamPicture e X) (H : FramePath a.dim) {ρ : Fin (n + 1) →o Fin (a.dim + 1)}
    {ε : Fin (n + 1) →o Fin 2} {ρ' : Fin (k + 1) →o Fin (a.dim + 1)} {ε' : Fin (k + 1) →o Fin 2}
    (f : Fin (k + 1) →o Fin (n + 1)) (hρ : ρ.comp f = ρ') (hε : ε.comp f = ε') :
    a.prism H ρ ε ⟶ a.prism H ρ' ε' where
  reparam := f
  param_eq := by
    subst hρ
    rfl
  element_eq := element_eq_of _ _ _ <| by
    subst hρ hε
    have hc : (H.contract (FramePath.simplexMap ρ) (FramePath.stage ε)).comap f =
        H.contract (FramePath.simplexMap (ρ.comp f)) (FramePath.stage (ε.comp f)) :=
      (FramePath.contract_comap H _ _ f).trans
        (congrArg₂ (H.contract) (FramePath.simplexMap_comp ρ f) (FramePath.stage_comp ε f))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (FramePath.toPicture_comp_picture (paramOp (a.param.comp ρ) (a.param.comp (ρ.comp f)) f rfl)
        (H.contract (FramePath.simplexMap ρ) (FramePath.stage ε)))).trans
      ((Category.assoc _ _ _).trans ?_))
    exact congrArg₂ (fun c t => FramePath.picture (J := e.cell.restrictParam
      (a.param.comp (ρ.comp f))) c ≫ t) hc
      (ParamElement.map_paramOp_comp (h := rfl) (h' := rfl) (h'' := rfl) a.picture)

/-- The vertices of a prism are its restrictions to the vertices. -/
theorem prism_vertex (a : ParamPicture e X) (H : FramePath a.dim)
    (ρ : Fin (n + 1) →o Fin (a.dim + 1)) (ε : Fin (n + 1) →o Fin 2) (i : Fin (n + 1)) :
    (a.prism H ρ ε).vertex i =
      a.prism H (OrderHom.const (Fin 1) (ρ i)) (OrderHom.const (Fin 1) (ε i)) :=
  congrArg (fun q => (ParamElement.ofPicture 0 (a.param.comp (OrderHom.const (Fin 1) (ρ i))) q :
      ParamPicture e X))
    (picture_eq (a.prismHom H (ρ := ρ) (ε := ε) (OrderHom.const (Fin 1) i) rfl rfl))

/-- The picture after a family of paths. -/
abbrev rotate (a : ParamPicture e X) (H : FramePath a.dim) : ParamPicture e X :=
  ofPicture a.dim a.param (FramePath.picture (J := e.cell.restrictParam a.param) H ≫ a.picture)

/-- At the first stage a prism restricts the picture. -/
def prismStart (a : ParamPicture e X) (H : FramePath a.dim)
    (ρ : Fin (n + 1) →o Fin (a.dim + 1)) :
    a ⟶ a.prism H ρ (OrderHom.const (Fin (n + 1)) 0) where
  reparam := ρ
  param_eq := rfl
  element_eq := element_eq_of _ _ _ <| by
    have hc : H.contract (FramePath.simplexMap ρ)
        (FramePath.stage (OrderHom.const (Fin (n + 1)) 0)) = 1 := by
      rw [FramePath.stage_const, if_neg (by decide), FramePath.contract_zero]
    exact ((congrArg (· ≫ _) ((congrArg (FramePath.picture
      (J := e.cell.restrictParam (a.param.comp ρ))) hc).trans FramePath.picture_one)).trans
        (Category.id_comp _)).symm

/-- At the last stage it restricts the picture after the family. -/
def prismEnd (a : ParamPicture e X) (H : FramePath a.dim)
    (ρ : Fin (n + 1) →o Fin (a.dim + 1)) :
    a.rotate H ⟶ a.prism H ρ (OrderHom.const (Fin (n + 1)) 1) where
  reparam := ρ
  param_eq := rfl
  element_eq := element_eq_of _ _ _ <| by
    have hc : H.contract (FramePath.simplexMap ρ)
        (FramePath.stage (OrderHom.const (Fin (n + 1)) 1)) = H.comap ρ := by
      rw [FramePath.stage_const, if_pos rfl, FramePath.contract_one]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.picture)
      (FramePath.toPicture_comp_picture (paramOp a.param (a.param.comp ρ) ρ rfl) H)).trans
      ((Category.assoc _ _ _).trans ?_))
    exact congrArg (fun c => FramePath.picture (J := e.cell.restrictParam (a.param.comp ρ)) c ≫ _)
      hc.symm

/-- Prisms over a restriction are prisms. -/
theorem prism_restrict {a b : ParamPicture e X} (f : a ⟶ b) (H : FramePath a.dim)
    (ρ : Fin (n + 1) →o Fin (b.dim + 1)) (ε : Fin (n + 1) →o Fin 2) :
    b.prism (H.comap f.reparam) ρ ε = a.prism H (f.reparam.comp ρ) ε := by
  have key : ∀ (γ : Fin (b.dim + 1) →o Fin (e.cell.dim + 1)) (h : a.param.comp f.reparam = γ)
      (q : BoxCell.toPicture.obj (e.param γ) ⟶ X),
      BoxCell.toPicture.map (paramOp a.param γ f.reparam h) ≫ a.picture = q →
      (ParamElement.ofPicture b.dim (γ) q : ParamPicture e X).prism (H.comap f.reparam) ρ ε =
        a.prism H (f.reparam.comp ρ) ε := by
    rintro _ rfl _ rfl
    refine congrArg (fun q => (ParamElement.ofPicture n (a.param.comp (f.reparam.comp ρ)) q :
        ParamPicture e X)) ?_
    exact congrArg₂ (fun c t => FramePath.picture
        (J := e.cell.restrictParam (a.param.comp (f.reparam.comp ρ))) c ≫ t)
      ((FramePath.comap_contract H f.reparam _ _).trans
        (congrArg (H.contract · _) (FramePath.simplexMap_comp f.reparam ρ)))
      (ParamElement.map_paramOp_comp (h := rfl) (h' := rfl) (h'' := rfl) a.picture)
  exact key _ f.param_eq _ (picture_eq f)

end ParamElement

namespace PseudoSection

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} {X : PictureCell}
  (φ : PseudoSection (pictureSet X) (indexed M)) {e : BoxCell}

/-- The isomorphism along an edge of points and stages. -/
def prismEdge (a : ParamPicture e X) (H : FramePath a.dim)
    (ρ : Fin (1 + 1) →o Fin (a.dim + 1)) (ε : Fin (1 + 1) →o Fin 2) :
    φ.read.obj (a.prism H (OrderHom.const (Fin 1) (ρ 0)) (OrderHom.const (Fin 1) (ε 0))) ≅
      φ.read.obj (a.prism H (OrderHom.const (Fin 1) (ρ 1)) (OrderHom.const (Fin 1) (ε 1))) :=
  eqToIso (congrArg φ.read.obj (a.prism_vertex H ρ ε 0).symm) ≪≫
    φ.edge (a.prism H ρ ε) 0 1 ≪≫ eqToIso (congrArg φ.read.obj (a.prism_vertex H ρ ε 1))

/-- An edge of a simplex of points and stages is read in the prism of the simplex. -/
theorem prismEdge_eq {n : ℕ} (a : ParamPicture e X) (H : FramePath a.dim)
    (ρ : Fin (n + 1) →o Fin (a.dim + 1)) (ε : Fin (n + 1) →o Fin 2)
    (f : Fin (1 + 1) →o Fin (n + 1)) {x y : Fin (n + 1)} (hx : f 0 = x) (hy : f 1 = y) :
    (φ.prismEdge a H (ρ.comp f) (ε.comp f)).hom =
      eqToHom (by
        rw [show (ρ.comp f) 0 = ρ x from congrArg ρ hx, show (ε.comp f) 0 = ε x from congrArg ε hx,
          a.prism_vertex H ρ ε x]) ≫
        (φ.edge (a.prism H ρ ε) x y).hom ≫
          eqToHom (by
            rw [show (ρ.comp f) 1 = ρ y from congrArg ρ hy,
              show (ε.comp f) 1 = ε y from congrArg ε hy, a.prism_vertex H ρ ε y]) := by
  subst hx hy
  have conj : ∀ {C : Cat.{v, u}} {x x₁ x₂ y y₁ y₂ : C} (p : x = x₁) (q : x₁ = x₂)
      (t : x₂ ⟶ y₂) (r : y₂ = y₁) (s : y₁ = y) {w : x₁ ⟶ y₁},
      w = eqToHom q ≫ t ≫ eqToHom r →
        eqToHom p ≫ w ≫ eqToHom s = eqToHom (p.trans q) ≫ t ≫ eqToHom (r.trans s) := by
    intros _ _ _ _ _ _ _ p q t r s _ h
    simp [h]
  exact conj (congrArg φ.read.obj (a.prism_vertex H (ρ.comp f) (ε.comp f) 0).symm) _ _ _
    (congrArg φ.read.obj (a.prism_vertex H (ρ.comp f) (ε.comp f) 1))
    (φ.edge_restrict (a.prismHom H f rfl rfl) 0 1)

/-- The edges of a simplex of points and stages compose. -/
theorem prismEdge_trans (a : ParamPicture e X) (H : FramePath a.dim)
    (ρ : Fin (2 + 1) →o Fin (a.dim + 1)) (ε : Fin (2 + 1) →o Fin 2)
    (f g h : Fin (1 + 1) →o Fin (2 + 1)) (h₀ : f 1 = g 0) (h₁ : h 0 = f 0) (h₂ : h 1 = g 1) :
    (φ.prismEdge a H (ρ.comp f) (ε.comp f)).hom ≫
        eqToHom (congrArg (fun p => φ.read.obj (a.prism H (OrderHom.const (Fin 1) (ρ p))
          (OrderHom.const (Fin 1) (ε p)))) h₀) ≫
          (φ.prismEdge a H (ρ.comp g) (ε.comp g)).hom =
      eqToHom (congrArg (fun p => φ.read.obj (a.prism H (OrderHom.const (Fin 1) (ρ p))
          (OrderHom.const (Fin 1) (ε p)))) h₁.symm) ≫
        (φ.prismEdge a H (ρ.comp h) (ε.comp h)).hom ≫
          eqToHom (congrArg (fun p => φ.read.obj (a.prism H (OrderHom.const (Fin 1) (ρ p))
            (OrderHom.const (Fin 1) (ε p)))) h₂) := by
  rw [φ.prismEdge_eq a H ρ ε f rfl rfl, φ.prismEdge_eq a H ρ ε g h₀.symm rfl,
    φ.prismEdge_eq a H ρ ε h h₁ h₂]
  simp only [← φ.edge_trans (a.prism H ρ ε) (f 0) (f 1) (g 1)]
  have collapse : ∀ {C : Cat.{v, u}} {c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : C} (p : c₀ = c₁)
      (t : c₁ ⟶ c₂) (q₁ : c₂ = c₃) (q₂ : c₃ = c₄) (q₃ : c₄ = c₂) (v : c₂ ⟶ c₅) (w : c₅ = c₆)
      (r₁ : c₀ = c₇) (r₂ : c₇ = c₁) (r₃ : c₅ = c₈) (r₄ : c₈ = c₆),
      (eqToHom p ≫ t ≫ eqToHom q₁) ≫ eqToHom q₂ ≫ eqToHom q₃ ≫ v ≫ eqToHom w =
        eqToHom r₁ ≫ (eqToHom r₂ ≫ (t ≫ v) ≫ eqToHom r₃) ≫ eqToHom r₄ := by
    intros _ c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ p t q₁ q₂ q₃ v w r₁ r₂ r₃ r₄
    subst p q₁ q₂ w r₁ r₃
    simp
  exact collapse _ _ _ _ _ _ _ _ _ _ _

end PseudoSection

end HigherFusion

end
