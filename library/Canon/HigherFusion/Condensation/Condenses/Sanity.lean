import Canon.HigherFusion.Condensation.Condenses
import Canon.HigherFusion.Condensation.Shape
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.UnderlyingSegalTwo
import Canon.Lemmas.HigherCat.ZeroLineComplete
import Canon.Models.HigherFusion.Condensation.ShapeCondensation
import Canon.Models.HigherFusion.Condensation.ShapeTwo
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests of condensations

Every object condenses onto itself, and maps of n-uple simplicial spaces preserve
condensations. In the nerve of a category, with discrete levels, `x` condenses onto `y` exactly
when `y` is a retract of `x`: a two-element set condenses onto a one-element set and the rational
plane onto the line, not conversely, and a commuting square of condensations has a diagonal one.
In a homotopically discrete space only equal points condense. One dimension up, in the 2-category
of the line and the zero space, where the zero space is a retract of the unit and not conversely,
every condensation of the object onto itself has the line as its composite. Where loops through
the big object are big, a condensation in two directions has a composite of which the identity is
a proper retract, so the composite need not be equivalent to the identity. In a single space a
condensation is also the same as a functor out of the presentation of the walking condensation.
-/

namespace HigherFusion.CondensationSanity

universe u v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

/-- Every object condenses onto itself, in any number of directions. -/
theorem refl : ∀ {n : ℕ} (X : NUpleSimplicialSpace.{u} n) (x : X.Obj), Condenses X x x
  | 0, _, x => ⟨SSet.Edge.id x⟩
  | _ + 1, X, x => by
    obtain ⟨c⟩ := refl (X.homSpace x x) (X.idHom x)
    refine ⟨⟨X.idComp x, ?_⟩⟩
    have h : objMap (X.compComposite x x x) (X.idComp x) = X.idHom x := compComposite_idComp X x
    exact h.symm ▸ c

/-- A map of n-uple simplicial spaces carries condensations to condensations. -/
theorem map : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) {x y : X.Obj},
    Condenses X x y → Condenses Y (objMap f x) (objMap f y)
  | 0, _, _, f, _, _, ⟨e⟩ => ⟨e.map (f.app _)⟩
  | n + 1, X, Y, f, x, y, ⟨⟨t, c⟩⟩ => by
    obtain ⟨d⟩ := map (homSpaceMap f y y) ⟨c⟩
    have h : objMap (Y.compComposite (objMap f y) (objMap f x) (objMap f y))
        (objMap (compSpaceMap f y x y) t) =
          objMap (homSpaceMap f y y) (objMap (X.compComposite y x y) t) :=
      congrArg (fun g => objMap g t) (compSpaceMap_comp_compComposite f y x y)
    rw [objMap_homSpaceMap_idHom, ← h] at d
    exact ⟨⟨objMap (compSpaceMap f y x y) t, d⟩⟩

/-- In a single space a condensation lies in one path component. -/
theorem π₀_eq_of_condenses {X : NUpleSimplicialSpace.{u} 0} {x y : X.Obj} (h : Condenses X x y) :
    SSet.π₀.mk x = SSet.π₀.mk y :=
  h.elim fun e => SSet.π₀.sound e

/-- A condensation in `n + 1` directions is a composition witness whose composite condenses onto
the identity arrow. -/
theorem condenses_succ_iff {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {x y : X.Obj} :
    Condenses X x y ↔ ∃ t : (X.compSpace y x y).Obj,
      Condenses (X.homSpace y y) (objMap (X.compComposite y x y) t) (X.idHom y) :=
  ⟨fun ⟨⟨t, c⟩⟩ => ⟨t, ⟨c⟩⟩, fun ⟨t, ⟨c⟩⟩ => ⟨⟨t, c⟩⟩⟩

section Nerve

variable (C : Type u) [Category.{v} C]

/-- In the nerve of a category `x` condenses onto `y` exactly when `y` is a retract of `x`. -/
theorem condenses_nerve_iff (x y : C) :
    Condenses (discreteSpace.obj (nerve C)) (nerveEquiv.symm x) (nerveEquiv.symm y) ↔
      ∃ (g : y ⟶ x) (f : x ⟶ y), g ≫ f = 𝟙 y := by
  refine (condenses_succ_iff (X := discreteSpace.obj (nerve C)) (x := nerveEquiv.symm x)
    (y := nerveEquiv.symm y)).trans ⟨?_, ?_⟩
  · rintro ⟨t, e⟩
    have h₁ := (discreteSpace.nerve_exists_comp_iff (x := y) (y := x) (z := y)
      (objMap ((discreteSpace.obj (nerve C)).compFirst _ _ _) t)
      (objMap ((discreteSpace.obj (nerve C)).compSecond _ _ _) t)
      (objMap ((discreteSpace.obj (nerve C)).compComposite _ _ _) t)).1 ⟨t, rfl, rfl, rfl⟩
    have h₂ := (discreteSpace.nerve_π₀_mk_eq_iff (x := y) (y := y)
      (objMap ((discreteSpace.obj (nerve C)).compComposite _ _ _) t)
      ((discreteSpace.obj (nerve C)).idHom _)).1 (π₀_eq_of_condenses e)
    exact ⟨_, _, h₁.trans (h₂.trans (discreteSpace.nerveHomEquiv_idHom y))⟩
  · rintro ⟨g, f, h⟩
    obtain ⟨t, -, -, ht⟩ := (discreteSpace.nerve_exists_comp_iff
      ((discreteSpace.nerveHomEquiv y x).symm g) ((discreteSpace.nerveHomEquiv x y).symm f)
      ((discreteSpace.obj (nerve C)).idHom _)).2 (by
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, discreteSpace.nerveHomEquiv_idHom, h])
    refine ⟨t, ?_⟩
    rw [(discreteSpace.nerveHomEquiv y y).injective
      ((discreteSpace.nerve_π₀_mk_eq_iff _ _).1 ht)]
    exact refl _ _

/-- A two-element set condenses onto a one-element set. -/
theorem bool_condenses_unit :
    Condenses (discreteSpace.obj (nerve Type)) (nerveEquiv.symm Bool) (nerveEquiv.symm Unit) :=
  (condenses_nerve_iff Type Bool Unit).2
    ⟨↾fun _ => true, ↾fun _ => (), rfl⟩

/-- A one-element set does not condense onto a two-element set. -/
theorem not_unit_condenses_bool :
    ¬ Condenses (discreteSpace.obj (nerve Type)) (nerveEquiv.symm Unit) (nerveEquiv.symm Bool) := by
  rw [condenses_nerve_iff]
  rintro ⟨g, f, h⟩
  have h₀ := ConcreteCategory.congr_hom h true
  have h₁ := ConcreteCategory.congr_hom h false
  exact Bool.noConfusion (h₀.symm.trans ((congrArg f (Subsingleton.elim (g true) (g false))).trans
      h₁))

/-- The two arrows of a condensation in the nerve of a category form a retraction: the inclusion
followed by the projection is the identity of the condensate. -/
theorem inclusion_comp_projection {x y : C}
    (c : Condensation (discreteSpace.obj (nerve C)) (nerveEquiv.symm x) (nerveEquiv.symm y)) :
    discreteSpace.nerveHomEquiv y x c.inclusion ≫ discreteSpace.nerveHomEquiv x y c.projection =
      𝟙 y := by
  have h₁ := (discreteSpace.nerve_exists_comp_iff (x := y) (y := x) (z := y)
    c.inclusion c.projection c.composite).1 ⟨c.1, rfl, rfl, rfl⟩
  exact h₁.trans (((discreteSpace.nerve_π₀_mk_eq_iff _ _).1 (π₀_eq_of_condenses ⟨c.inner⟩)).trans
    (discreteSpace.nerveHomEquiv_idHom y))

/-- There is no condensation of a one-element set onto a two-element set, and there is one the
other way round. -/
theorem isEmpty_condensation_unit_bool :
    IsEmpty (Condensation (discreteSpace.obj (nerve Type)) (nerveEquiv.symm Unit)
        (nerveEquiv.symm Bool)) ∧
      Nonempty (Condensation (discreteSpace.obj (nerve Type)) (nerveEquiv.symm Bool)
        (nerveEquiv.symm Unit)) :=
  ⟨⟨fun c => not_unit_condenses_bool ⟨c⟩⟩, bool_condenses_unit⟩


/-- The rational plane condenses onto the line by a projection and an inclusion. -/
theorem plane_condenses_line :
    Condenses (discreteSpace.obj (nerve (ModuleCat.{0} ℚ)))
      (nerveEquiv.symm (ModuleCat.of ℚ (ℚ × ℚ))) (nerveEquiv.symm (ModuleCat.of ℚ ℚ)) :=
  (condenses_nerve_iff _ _ _).2
    ⟨ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ), ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ),
      ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)⟩

/-- The line does not condense onto the plane. -/
theorem not_line_condenses_plane :
    ¬ Condenses (discreteSpace.obj (nerve (ModuleCat.{0} ℚ)))
      (nerveEquiv.symm (ModuleCat.of ℚ ℚ)) (nerveEquiv.symm (ModuleCat.of ℚ (ℚ × ℚ))) := by
  rw [condenses_nerve_iff]
  rintro ⟨g, f, h⟩
  have hinj : Function.Injective g.hom := fun a b e => by
    have ha := ConcreteCategory.congr_hom h a
    have hb := ConcreteCategory.congr_hom h b
    exact ha.symm.trans ((congrArg f.hom e).trans hb)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp [ModuleCat.of] at this

/-- A commuting square of condensations in a category has a diagonal condensation: the composites
of the projections and of the inclusions along either side form one, and so do the mixed ones. -/
theorem condenses_diagonal (C : Type u) [Category.{v} C] {x y₁ y₂ z : C}
    {f₁ : x ⟶ y₁} {g₁ : y₁ ⟶ x} {f₂ : x ⟶ y₂} {g₂ : y₂ ⟶ x}
    {p₁ : y₁ ⟶ z} {q₁ : z ⟶ y₁} {p₂ : y₂ ⟶ z} {q₂ : z ⟶ y₂}
    (h₁ : g₁ ≫ f₁ = 𝟙 y₁) (h₂ : g₂ ≫ f₂ = 𝟙 y₂)
    (k₁ : q₁ ≫ p₁ = 𝟙 z) (k₂ : q₂ ≫ p₂ = 𝟙 z)
    (hp : f₁ ≫ p₁ = f₂ ≫ p₂) (hq : q₁ ≫ g₁ = q₂ ≫ g₂) :
    Condenses (discreteSpace.obj (nerve C)) (nerveEquiv.symm x) (nerveEquiv.symm z) ∧
      (q₁ ≫ g₁) ≫ (f₁ ≫ p₁) = 𝟙 z ∧ (q₂ ≫ g₂) ≫ (f₁ ≫ p₁) = 𝟙 z ∧
      (q₁ ≫ g₁) ≫ (f₂ ≫ p₂) = 𝟙 z := by
  have e₁ : (q₁ ≫ g₁) ≫ (f₁ ≫ p₁) = 𝟙 z := by rw [Category.assoc, reassoc_of% h₁, k₁]
  have e₂ : (q₂ ≫ g₂) ≫ (f₂ ≫ p₂) = 𝟙 z := by rw [Category.assoc, reassoc_of% h₂, k₂]
  exact ⟨(condenses_nerve_iff C x z).2 ⟨q₁ ≫ g₁, f₁ ≫ p₁, e₁⟩, e₁, by rw [hp, e₂],
    by rw [hq, e₂]⟩

end Nerve

/-- In a discrete space only equal points condense. -/
theorem eq_of_condenses_discrete (S : Type u) {x y : S}
    (h : Condenses (NUpleSimplicialSpace.const 0 ((SimplicialObject.const (Type u)).obj S)) x y) :
    x = y := by
  obtain ⟨e⟩ := h
  exact e.src_eq.symm.trans e.tgt_eq

/-! ### A test in two directions -/

/-- The arrows of the one-object 2-category of the line and the zero space, as the row of
one-term chains. -/
noncomputable def oneObjectRow :
    (deloopingSpace zeroLineGamma).curry.obj (op ⦋1⦌) ⟶ discreteSpace.obj (zeroLineRow 1) :=
  (joinFirstCurryObjIso (SegalGamma.ofSimplex ⋙ zeroLineGamma) ⦋1⦌).inv

/-- The underlying row vertex of an arrow of that 2-category. -/
noncomputable def toRow (x y : (deloopingSpace zeroLineGamma).Obj) :
    (deloopingSpace zeroLineGamma).homSpace x y ⟶ discreteSpace.obj (zeroLineRow 1) :=
  hoPullbackFunctor.fst _ _ ≫ oneObjectRow

/-- Whether a vertex of the row is the line. -/
def isLineVertex (c : (discreteSpace.obj (zeroLineRow 1)).Obj) : Bool :=
  ((show MonoidChain (ZeroLineChain 0) 1 from c).1 0 1).val 0 0

/-- Whether an arrow of the delooping is the line. -/
noncomputable def isLineArrow {x y : (deloopingSpace zeroLineGamma).Obj}
    (u : ((deloopingSpace zeroLineGamma).homSpace x y).Obj) : Bool :=
  isLineVertex (objMap (toRow x y) u)

/-- The underlying point of an identity arrow is the degenerate one. -/
theorem objMap_fst_idHom {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1)) (x : X.Obj) :
    objMap (hoPullbackFunctor.fst _ _ : X.homSpace x x ⟶ X.curry.obj (op ⦋1⦌)) (X.idHom x) =
      SSet.yonedaEquiv ((X.objPoint x).app (op (zeroIndex n)) ≫
        (X.curry.σ 0).app (op (zeroIndex n))) := by
  unfold NUpleSimplicialSpace.idHom
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _) (hoPullback.fst _ _)).symm.trans ?_
  exact congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)

/-- The identity arrow is the line. -/
theorem isLineArrow_idHom (x : (deloopingSpace zeroLineGamma).Obj) :
    isLineArrow ((deloopingSpace zeroLineGamma).idHom x) = true := by
  have h := congrArg (fun v => isLineVertex (objMap oneObjectRow v))
    (objMap_fst_idHom (deloopingSpace zeroLineGamma) x)
  refine h.trans ?_
  have key : ∀ (c : MonoidChain (ZeroLineChain 0) 0) (φ : Fin (0 + 1) → Fin (1 + 1)),
      ((MonoidChain.push φ c).1 0 1).val 0 0 = true := fun c φ => by
    have hp : (MonoidChain.push φ c).1 0 1 = 1 := by
      show (∏ j : Fin 0, if (0 : Fin 2) < φ j.succ ∧ φ j.succ ≤ 1 then c.1 j.castSucc j.succ
        else (1 : ZeroLineChain 0)) = 1
      exact Finset.prod_eq_one fun j _ => j.elim0
    rw [hp]
    rfl
  have key' : ∀ v : ((deloopingSpace zeroLineGamma).curry.obj (op ⦋0⦌)).Obj,
      isLineVertex (objMap oneObjectRow (objMap ((deloopingSpace zeroLineGamma).curry.σ 0) v)) =
        true := fun v =>
    key (show MonoidChain (ZeroLineChain 0) 0 from v)
      (SegalGamma.ofSimplex.map (SimplexCategory.σ (0 : Fin 1)).op).hom.toFun
  refine Eq.trans ?_ (key' (SSet.yonedaEquiv (((deloopingSpace zeroLineGamma).objPoint x).app
    (op (zeroIndex 1)))))
  exact congrArg (fun v => isLineVertex (objMap oneObjectRow v)) (SSet.yonedaEquiv_comp _ _)

/-- In the nerve of the row, only the line condenses onto the line. -/
theorem isLineVertex_of_condenses {a b : (discreteSpace.obj (zeroLineRow 1)).Obj}
    (h : Condenses (discreteSpace.obj (zeroLineRow 1)) a b) (hb : isLineVertex b = true) :
    isLineVertex a = true := by
  obtain ⟨t, e⟩ := condenses_succ_iff.1 h
  have h₁ := congrArg SSet.Edge.edge
    ((discreteSpace.π₀_mk_eq_iff (zeroLineRow 1) b b _ _).1 (π₀_eq_of_condenses e))
  have h₂ := (discreteSpace.homEdge_compComposite (zeroLineRow 1) b a b t).symm.trans
    (h₁.trans (congrArg SSet.Edge.edge (discreteSpace.homObjEquiv_idHom (zeroLineRow 1) b)))
  have h₃ := (discreteSpace.compSimplex_vertices (zeroLineRow 1) b a b t).2.1
  let τ : MonoidChain (ZeroLineChain 2) 1 := discreteSpace.compSimplex (zeroLineRow 1) b a b t
  have e₂ : (τ.1 0 1).val 0 2 = true :=
    (congrArg (fun c : (zeroLineRow 1) _⦋1⦌ =>
      ((show MonoidChain (ZeroLineChain 1) 1 from c).1 0 1).val 0 1) h₂).trans hb
  have e₁ : isLineVertex a = (τ.1 0 1).val 1 1 :=
    congrArg isLineVertex h₃.symm
  rw [e₁]
  exact (τ.1 0 1).val_self_of_val (by decide) (by decide) e₂

/-- In the 2-category of the line and the zero space every condensation of the object onto
itself has the line as its composite: the identity must be a retract of the composite. -/
theorem isLineArrow_composite {x y : (deloopingSpace zeroLineGamma).Obj}
    (c : Condensation (deloopingSpace zeroLineGamma) x y) : isLineArrow c.composite = true :=
  isLineVertex_of_condenses (map (toRow y y) ⟨c.inner⟩) (isLineArrow_idHom y)

/-! ### A composite that is not the identity -/

/-- The value of a function on edges at the edge of an arrow. -/
def loopRuleArrow : loopRule.{u}.curry.obj (op ⦋1⦌) ⟶ discreteSpace.obj (nerve WalkingRetract.{u})
    where
  app K :=
    { app := fun _ => ↾fun F => F.1 (𝟙 ⦋1⦌)
      naturality := fun _ _ _ => rfl }
  naturality K K' f := by
    ext L F
    refine congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ => (nerve WalkingRetract.{u}).map (f.unop 0).op
      ((show {G // G ∈ loopRulePresheaf.{u}.obj (op ((consFunctor 1).obj (⦋1⦌, K.unop)))} from F).1
          g)) ?_
    exact Category.id_comp _

/-- The value of an arrow at its edge. -/
noncomputable def toLoop (a b : loopRule.{u}.Obj) :
    loopRule.{u}.homSpace a b ⟶ discreteSpace.obj (nerve WalkingRetract.{u}) :=
  hoPullbackFunctor.fst _ _ ≫ loopRuleArrow

/-- The identity arrow has the value of its object. -/
theorem objMap_toLoop_idHom (a : loopRule.{0}.Obj) :
    objMap (toLoop a a) (loopRule.idHom a) = a.1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) := by
  refine (congrArg (objMap loopRuleArrow) (objMap_fst_idHom _ _)).trans ?_
  refine (congrArg (objMap loopRuleArrow) (SSet.yonedaEquiv_comp _ _)).trans ?_
  refine ComposableArrows.ext₀ ?_
  rfl

/-- A witness whose composite condenses onto the identity is a condensation with that composite. -/
theorem exists_condensation_of_witness {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {x y : X.Obj}
    (t : (X.compSpace y x y).Obj)
    (h : Condenses (X.homSpace y y) (objMap (X.compComposite y x y) t) (X.idHom y)) :
    ∃ c : Condensation X x y, c.composite = objMap (X.compComposite y x y) t :=
  h.elim fun c => ⟨⟨t, c⟩, rfl⟩

/-- An arrow with the big value and one with the small value lie in different components, and the
small one does not condense onto the big one. -/
theorem not_condenses_of_values {a b : loopRule.{0}.Obj} {p q : (loopRule.homSpace a b).Obj}
    (hp : objMap (toLoop a b) p = nerveEquiv.symm WalkingRetract.big)
    (hq : objMap (toLoop a b) q = nerveEquiv.symm WalkingRetract.small) :
    SSet.π₀.mk p ≠ SSet.π₀.mk q ∧ ¬ Condenses (loopRule.homSpace a b) q p := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e⟩ : Nonempty _ := ⟨congrArg (SSet.mapπ₀ ((toLoop a b).app (op (zeroIndex 1)))) h⟩
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
    have e' := congrArg (discreteHomEquiv (S := ComposableArrows WalkingRetract.{0} 0) (𝟙 _)) e
    erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at e'
    exact WalkingRetract.noConfusion (nerveEquiv.symm.injective (hp.symm.trans (e'.trans hq)))
  · have h' := map (toLoop a b) h
    rw [hp, hq] at h'
    obtain ⟨i, p, w⟩ := (condenses_nerve_iff WalkingRetract.{0} _ _).1 h'
    change WalkingRetract.Hom _ _ at i p
    cases i
    cases p
    exact WalkingRetract.idem_ne_id w

/-- In two directions the composite of a condensation need not be equivalent to the identity. -/
theorem exists_composite_ne_idHom :
    ∃ (x y : loopRule.{0}.Obj) (c : Condensation loopRule x y),
      SSet.π₀.mk c.composite ≠ SSet.π₀.mk (loopRule.idHom y) ∧
        ¬ Condenses (loopRule.homSpace y y) (loopRule.idHom y) c.composite := by
  obtain ⟨φ, hx, hy⟩ := exists_shape_two_map.{0}
  obtain ⟨t, Φ, hX, hY, hv⟩ := ShapeCondensation.exists_shapeArrows φ
  obtain ⟨t₁, Φ₁, hX₁, hY₁, -⟩ := ShapeCondensation.exists_shapeArrows Φ
  have e : SSet.Edge (X := (condensationPresentation.{0} 0).obj (op (zeroIndex 0)))
      (condensationPresentationX 0) (condensationPresentationY 0) :=
    SSet.Edge.mk (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      (SSet.stdSimplex.obj₀Equiv.injective rfl) (SSet.stdSimplex.obj₀Equiv.injective rfl)
  have h₁ := map Φ₁ ⟨e⟩
  rw [hX₁, hY₁] at h₁
  have h₂ := condenses_succ_iff.2 ⟨t₁, h₁⟩
  rw [hX, hY] at h₂
  obtain ⟨d, hd⟩ := exists_condensation_of_witness t h₂
  have hid : objMap (toLoop (objMap φ (condensationPresentationY (1 + 1)))
      (objMap φ (condensationPresentationY (1 + 1)))) (loopRule.idHom _) =
      nerveEquiv.symm WalkingRetract.small :=
    (objMap_toLoop_idHom _).trans
      ((congrFun hy (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).trans (ComposableArrows.ext₀ rfl))
  have hc : objMap (toLoop _ _) (objMap (loopRule.compComposite (objMap φ (condensationPresentationY
      (1 + 1)))
      (objMap φ (condensationPresentationX (1 + 1))) (objMap φ (condensationPresentationY (1 + 1))))
          t) =
      nerveEquiv.symm WalkingRetract.big := by
    rw [← hX]
    refine (congrArg (objMap loopRuleArrow) hv).trans ?_
    have nat : ∀ {a b : Fin 2 → SimplexCategory} (f : a ⟶ b)
        (z : ((condensationPresentation.{0} 2).obj (op b)) _⦋0⦌),
        (φ.app (op a)).app (op ⦋0⦌) (((condensationPresentation.{0} 2).map f.op).app (op ⦋0⦌) z) =
          (loopRule.map f.op).app (op ⦋0⦌) ((φ.app (op b)).app (op ⦋0⦌) z) :=
      fun f z => congrArg (fun m => m.app (op ⦋0⦌) z) (φ.naturality f.op)
    have v₀ := (nat (firstVertex 1 (a := ⦋2⦌) 0) _).symm.trans
      (congrArg (objMap φ) (Condensation.map_firstVertex_zero_shapeTriangle 1))
    have v₁ := (nat (firstVertex 1 (a := ⦋2⦌) 1) _).symm.trans
      (congrArg (objMap φ) (Condensation.map_firstVertex_one_shapeTriangle 1))
    have v₂ := (nat (firstVertex 1 (a := ⦋2⦌) 2) _).symm.trans
      (congrArg (objMap φ) (Condensation.map_firstVertex_two_shapeTriangle 1))
    let F := (φ.app (op (firstIndex 1 ⦋2⦌))).app (op ⦋0⦌) (Condensation.shapeTriangle 1)
    have key := F.2 (𝟙 ⦋2⦌) 0
      ((congrArg (fun G => (show ComposableArrows WalkingRetract.{0} 0 from G.1
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).obj 0) v₀).trans
        (congrArg (fun G => (show ComposableArrows WalkingRetract.{0} 0 from
          G (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).obj 0) hy))
      ((congrArg (fun G => (show ComposableArrows WalkingRetract.{0} 0 from G.1
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).obj 0) v₁).trans
        (congrArg (fun G => (show ComposableArrows WalkingRetract.{0} 0 from
          G (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).obj 0) hx))
      ((congrArg (fun G => (show ComposableArrows WalkingRetract.{0} 0 from G.1
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).obj 0) v₂).trans
        (congrArg (fun G => (show ComposableArrows WalkingRetract.{0} 0 from
          G (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).obj 0) hy))
    refine (congrArg (objMap loopRuleArrow) (nat _ _)).trans ?_
    exact ComposableArrows.ext₀ key
  refine ⟨_, _, d, ?_⟩
  rw [hd]
  exact not_condenses_of_values hc hid

/-! ### The link with functors out of the walking condensation -/

/-- In a space a functor out of the walking 0-condensation is a path: its two objects go to one
path component. -/
theorem shapeMap_zero_iff (C : NUpleSimplicialSpace.{u} 0) (x y : C.Obj) :
    (∃ φ : (coherentNat (condensationPresentation.{u} 0) C) _⦋0⦌,
        SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex 0)) (condensationPresentationX 0)).app (op
            ⦋0⦌) φ) =
            SSet.π₀.mk x ∧
          SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex 0)) (condensationPresentationY 0)).app (op
              ⦋0⦌)
            φ) = SSet.π₀.mk y) ↔
      SSet.π₀.mk x = SSet.π₀.mk y := by
  constructor
  · rintro ⟨φ, hx, hy⟩
    let A : SSet.{u} := (condensationPresentation.{u} 0).obj (op (zeroIndex 0))
    let m : A ⟶ C.obj (op (zeroIndex 0)) :=
      lift (𝟙 A) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫
          φ.1 0 (ComposableArrows.mk₀ (op (zeroIndex 0)))
    have hm : ∀ p : A _⦋0⦌, m.app (op ⦋0⦌) p =
        (coherentNat.evalAt (op (zeroIndex 0)) p).app (op ⦋0⦌) φ := by
      intro p
      refine congrArg ((φ.1 0 (ComposableArrows.mk₀ _)).app (op ⦋0⦌)) (Prod.ext ?_ (Prod.ext ?_ ?_))
      · symm
        change A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op p = p
        rw [SimplexCategory.const_eq_id]
        simp
      · exact SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      · exact SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    have hA : SSet.π₀.mk (X := A) (condensationPresentationX 0) = SSet.π₀.mk
        (condensationPresentationY 0) := by
      refine SSet.π₀.sound ?_
      exact SSet.Edge.mk (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
        (SSet.stdSimplex.obj₀Equiv.injective rfl) (SSet.stdSimplex.obj₀Equiv.injective rfl)
    have h := congrArg (SSet.mapπ₀ m) hA
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hm, hm] at h
    exact hx.symm.trans (h.trans hy)
  · intro h
    let α : condensationPresentation.{u} 0 ⟶ C :=
      { app := fun K => SSet.const ((C.map (toZero K.unop).op).app _ x)
        naturality := fun K K' f => by
          have h0 : toZero K'.unop = f.unop ≫ toZero K.unop := hom_zeroIndex_ext _ _
          rw [SSet.comp_const, SSet.const_comp, h0, op_comp, C.map_comp]
          rfl }
    have hc : ∀ p : (condensationPresentation.{u} 0).Obj,
        (coherentNat.evalAt (op (zeroIndex 0)) p).app (op ⦋0⦌) (coherentNat.ofNatTrans α) = x := by
      intro p
      refine (coherentNat.evalAt_ofNatTrans _ _ _).trans ?_
      change (C.obj (op (zeroIndex 0))).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        ((C.map (toZero (zeroIndex 0)).op).app (op ⦋0⦌) x) = x
      rw [SimplexCategory.const_eq_id, hom_zeroIndex_ext (toZero (zeroIndex 0)) (𝟙 _)]
      simp
    exact ⟨coherentNat.ofNatTrans α, congrArg SSet.π₀.mk (hc _),
      (congrArg SSet.π₀.mk (hc _)).trans h⟩

/-- In a single space the recursive condensations are the functors out of the walking
condensation. -/
theorem shapeMap_zero_iff_condenses (C : NUpleSimplicialSpace.{u} 0)
    [SSet.KanComplex (C.obj (op (zeroIndex 0)))] (x y : C.Obj) :
    (∃ φ : (coherentNat (condensationPresentation.{u} 0) C) _⦋0⦌,
        SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex 0)) (condensationPresentationX 0)).app (op
            ⦋0⦌) φ) =
            SSet.π₀.mk x ∧
          SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex 0)) (condensationPresentationY 0)).app (op
              ⦋0⦌)
            φ) = SSet.π₀.mk y) ↔ Condenses C x y :=
  (shapeMap_zero_iff C x y).trans
    ⟨fun h => nonempty_edge_of_π₀_mk_eq _ h, fun h => h.elim fun e => SSet.π₀.sound e⟩

end HigherFusion.CondensationSanity
