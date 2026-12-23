import Canon.HigherFusion.Ribbon.Proofs.ParameterOperators
import Canon.Lemmas.HigherFusion.Ribbon.TwistedSections

/-!
# Pseudosections on cells along operators on parameters

A diagram of categories on multi-indices gives one on cells on which operators that only move
parameters act by identities.  So a pseudosection of it over the pictures into a cell identifies
the values at the vertices of a picture over a simplex of parameters, compatibly with operators.

## Main definitions

* `HigherFusion.indexed M`: a diagram on multi-indices as a diagram on cells.
* `HigherFusion.PseudoSection.paramHom`: the morphism along an operator on parameters.
* `HigherFusion.PseudoSection.liftTo`: the isomorphism along an operator between restricted cells.
-/

universe v u

open CategoryTheory Opposite HigherBord

noncomputable section

namespace HigherFusion

/-- A diagram on multi-indices, as a diagram on cells and operators. -/
abbrev indexed (M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}) : BoxCellᵒᵖ ⥤ Cat.{v, u} :=
  BoxCell.toIndex.op ⋙ M

namespace PseudoSection

/-- Around a commutative square of arrows the isomorphisms agree. -/
theorem iso_square {D : Type} [SmallCategory D] {P : D ⥤ Type} {K : D ⥤ Cat.{v, u}}
    (φ : PseudoSection P K) {d d₁ d₂ d' : D} {f : d ⟶ d₁} {g : d₁ ⟶ d'} {f' : d ⟶ d₂}
    {g' : d₂ ⟶ d'} (h : f ≫ g = f' ≫ g') (x : P.obj d) :
    (K.map g).toFunctor.map (φ.iso f x).hom ≫ (φ.iso g (P.map f x)).hom =
      eqToHom ((Functor.congr_obj (congrArg Cat.Hom.toFunctor (K.map_comp f g)) _).symm.trans
          ((congrArg (fun k => (K.map k).toFunctor.obj (φ.obj x)) h).trans
            (Functor.congr_obj (congrArg Cat.Hom.toFunctor (K.map_comp f' g')) _))) ≫
        ((K.map g').toFunctor.map (φ.iso f' x).hom ≫ (φ.iso g' (P.map f' x)).hom) ≫
          eqToHom (congrArg φ.obj (by rw [← P.map_comp_apply, ← P.map_comp_apply, h])) := by
  have hc : ∀ {k k' : d ⟶ d'} (e : k = k'), (φ.iso k x).hom =
      eqToHom (by rw [e]) ≫ (φ.iso k' x).hom ≫ eqToHom (by rw [e]) := by
    rintro k _ rfl
    simp
  have h₁ := φ.iso_comp f g x
  rw [hc h, φ.iso_comp f' g' x] at h₁
  rw [← cancel_epi (eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor (K.map_comp f g))
      (φ.obj x))),
    ← cancel_mono (eqToHom (congrArg φ.obj (P.map_comp_apply f g x).symm))]
  simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using h₁.symm

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} {P : BoxCellᵒᵖ ⥤ Type}
  (φ ψ : PseudoSection P (indexed M)) {e e' e'' : BoxCell}

/-- The value at a picture. -/
abbrev val (g : P.obj (op e)) : (indexed M).obj (op e) :=
  φ.obj (d := op e) g

/-- The isomorphism along an operator. -/
abbrev lift (u : e' ⟶ e) (g : P.obj (op e)) :
    ((indexed M).map u.op).toFunctor.obj (φ.val g) ≅ φ.val (P.map u.op g) :=
  φ.iso u.op g

variable {φ} in
/-- A morphism at a picture. -/
abbrev Hom.valApp {ψ : PseudoSection P (indexed M)} (f : φ ⟶ ψ)
    (g : P.obj (op e)) : φ.val g ⟶ ψ.val g :=
  Hom.app f (d := op e) g

/-- Values at equal pictures are equal. -/
theorem val_congr {g g' : P.obj (op e)} (hg : g = g') : φ.val g = φ.val g' :=
  congrArg _ hg

variable {m m' m'' : ℕ} {α : Fin (m + 1) →o Fin (e.cell.dim + 1)}
  {γ : Fin (m' + 1) →o Fin (e.cell.dim + 1)} {δ : Fin (m'' + 1) →o Fin (e.cell.dim + 1)}

/-- The value at a picture of a restricted cell, among the values on the cell. -/
abbrev paramVal (φ : PseudoSection P (indexed M))
    (α : Fin (m + 1) →o Fin (e.cell.dim + 1)) (g : P.obj (op (e.param α))) :
    (indexed M).obj (op e) :=
  φ.obj (d := op (e.param α)) g

variable (M) in
/-- The identity of the index of a cell, through which operators that only move parameters act. -/
abbrev paramMap (e : BoxCell) : (indexed M).obj (op e) ⟶ (indexed M).obj (op e) :=
  M.map (𝟙 (op (BoxCell.toIndex.obj e)))

/-- The isomorphism of the pseudosection along such an operator. -/
def paramLift (β : Fin (m' + 1) →o Fin (m + 1)) (h : α.comp β = γ)
    (g : P.obj (op (e.param α))) :
    (paramMap M e).toFunctor.obj (φ.paramVal α g) ≅
      φ.paramVal γ (P.map (paramOp α γ β h).op g) :=
  φ.iso (paramOp α γ β h).op g

/-- It moves nothing. -/
theorem paramMap_obj (x : (indexed M).obj (op e)) : (paramMap M e).toFunctor.obj x = x :=
  congrArg (fun F : (indexed M).obj (op e) ⟶ (indexed M).obj (op e) => F.toFunctor.obj x)
    (M.map_id _)

/-- The isomorphism along such an operator, as a morphism between values on the cell. -/
def paramHom (β : Fin (m' + 1) →o Fin (m + 1)) (h : α.comp β = γ)
    (g : P.obj (op (e.param α))) :
    φ.paramVal α g ⟶ φ.paramVal γ (P.map (paramOp α γ β h).op g) :=
  eqToHom (paramMap_obj _).symm ≫ (φ.paramLift β h g).hom

/-- The picture of a composite of such operators. -/
theorem map_restrictMap_comp {β : Fin (m' + 1) →o Fin (m + 1)}
    {β' : Fin (m'' + 1) →o Fin (m' + 1)} {h : α.comp β = γ} {h' : γ.comp β' = δ}
    {h'' : α.comp (β.comp β') = δ} (g : P.obj (op (e.param α))) :
    P.map (paramOp γ δ β' h').op (P.map (paramOp α γ β h).op g) =
      P.map (paramOp α δ (β.comp β') h'').op g := by
  rw [← P.map_comp_apply, ← op_comp]
  rfl

/-- The isomorphism along a composite of such operators is the composite. -/
theorem paramLift_comp {β : Fin (m' + 1) →o Fin (m + 1)}
    {β' : Fin (m'' + 1) →o Fin (m' + 1)} (h : α.comp β = γ) (h' : γ.comp β' = δ)
    (h'' : α.comp (β.comp β') = δ) (g : P.obj (op (e.param α))) :
    (φ.paramLift (β.comp β') h'' g).hom =
      eqToHom (by simp only [paramMap_obj]) ≫
        (paramMap M e).toFunctor.map (φ.paramLift β h g).hom ≫
          (φ.paramLift β' h' _).hom ≫ eqToHom (congrArg _ (map_restrictMap_comp g)) :=
  φ.iso_comp (paramOp α γ β h).op (paramOp γ δ β' h').op g

/-- The isomorphism along the operator of an operator of cells on restricted cells. -/
def liftTo (u : e' ⟶ e) (α' : Fin (m + 1) →o Fin (e'.cell.dim + 1))
    (g : P.obj (op (e.param (u.1.1.comp α')))) :
    ((indexed M).map u.op).toFunctor.obj (φ.paramVal (u.1.1.comp α') g) ≅
      φ.paramVal α' (P.map (restrictMap u (u.1.1.comp α') α' OrderHom.id rfl).op g) :=
  φ.iso (restrictMap u (u.1.1.comp α') α' OrderHom.id rfl).op g

/-- Two morphisms joined through an endomorphism that is the identity. -/
theorem comp_through {C : Cat.{v, u}} {F : C ⟶ C} (hF : F = 𝟙 C) {x₀ x y z x' w : C}
    (p : x₀ = x) (L₁ : x ⟶ y) (q : y = F.toFunctor.obj y) (L₂ : F.toFunctor.obj y ⟶ z)
    (r : x₀ = x') (L₁₂ : x' ⟶ w) (s : w = z) {i : x' = F.toFunctor.obj x} {j : z = w}
    (h : L₁₂ = eqToHom i ≫ F.toFunctor.map L₁ ≫ L₂ ≫ eqToHom j) :
    (eqToHom p ≫ L₁) ≫ eqToHom q ≫ L₂ = (eqToHom r ≫ L₁₂) ≫ eqToHom s := by
  subst hF p r j h
  change _ = (_ ≫ eqToHom i ≫ L₁ ≫ L₂ ≫ _) ≫ _
  simp

/-- Such morphisms compose. -/
theorem paramHom_comp {β : Fin (m' + 1) →o Fin (m + 1)}
    {β' : Fin (m'' + 1) →o Fin (m' + 1)} (h : α.comp β = γ) (h' : γ.comp β' = δ)
    (h'' : α.comp (β.comp β') = δ) (g : P.obj (op (e.param α))) :
    φ.paramHom β h g ≫ φ.paramHom β' h' _ =
      φ.paramHom (β.comp β') h'' g ≫
        eqToHom (congrArg _ (map_restrictMap_comp g).symm) :=
  comp_through (M.map_id _) _ _ _ _ _ _ _ (φ.paramLift_comp h h' h'' g)

/-- Two morphisms carried across a functor between endomorphisms that are identities. -/
theorem map_through {C C' : Cat.{v, u}} (U : C ⟶ C') {F : C ⟶ C} (hF : F = 𝟙 C) {F' : C' ⟶ C'}
    (hF' : F' = 𝟙 C') {x y : C} {a b c : C'} (p : x = F.toFunctor.obj x)
    (L : F.toFunctor.obj x ⟶ y) (Tγ : U.toFunctor.obj y ⟶ b) (Tα : U.toFunctor.obj x ⟶ a)
    (q : a = F'.toFunctor.obj a) (L' : F'.toFunctor.obj a ⟶ c) (r : c = b)
    {i : U.toFunctor.obj (F.toFunctor.obj x) = F'.toFunctor.obj (U.toFunctor.obj x)}
    (h : U.toFunctor.map L ≫ Tγ =
      eqToHom i ≫ (F'.toFunctor.map Tα ≫ L') ≫ eqToHom r) :
    U.toFunctor.map (eqToHom p ≫ L) ≫ Tγ = Tα ≫ (eqToHom q ≫ L') ≫ eqToHom r := by
  subst hF hF' r
  rw [Functor.map_comp, Category.assoc, h]
  change _ ≫ eqToHom i ≫ (Tα ≫ L') ≫ _ = _
  simp

/-- Isomorphisms along moves of parameters are natural in operators of cells. -/
theorem map_paramHom (u : e' ⟶ e) {α' : Fin (m + 1) →o Fin (e'.cell.dim + 1)}
    {γ' : Fin (m' + 1) →o Fin (e'.cell.dim + 1)} {β : Fin (m' + 1) →o Fin (m + 1)}
    (h : α'.comp β = γ') (h' : (u.1.1.comp α').comp β = u.1.1.comp γ')
    (g : P.obj (op (e.param (u.1.1.comp α')))) :
    ((indexed M).map u.op).toFunctor.map (φ.paramHom β h' g) ≫ (φ.liftTo u γ' _).hom =
      (φ.liftTo u α' g).hom ≫ φ.paramHom β h _ ≫ eqToHom (congrArg _ (by
        rw [← P.map_comp_apply, ← P.map_comp_apply, ← op_comp, ← op_comp,
          paramOp_restrictMap u h h'])) :=
  map_through ((indexed M).map u.op) (M.map_id _) (M.map_id _) _ _ _ _ _ _ _
    (φ.iso_square (f := (paramOp (u.1.1.comp α') (u.1.1.comp γ') β h').op)
      (g := (restrictMap u (u.1.1.comp γ') γ' OrderHom.id rfl).op)
      (f' := (restrictMap u (u.1.1.comp α') α' OrderHom.id rfl).op)
      (g' := (paramOp α' γ' β h).op)
      (congrArg Quiver.Hom.op (paramOp_restrictMap u h h')).symm g)

end PseudoSection

end HigherFusion

end
