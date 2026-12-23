/-
Whiskering with a universal arrow carries products with endomorphisms of the unit to products.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.PairScalars
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.PathScalars
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.WhiskerBase
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Horizontal

/-!
# Whiskering and products with endomorphisms of the unit

An arrow between two points of the span of a pairing has a trivial first part, so its fold is a
product with an endomorphism `φ` of the unit when its second part is one, and then so is the
composite of the witness, composition along objects with a fixed 2-morphism taking products to
products.  Hence whiskering with a universal arrow is linear.

* `HigherFusion.PairingSpan.isUnitMultiple_toComposite`: the composite of a product is one.
* `HigherFusion.PairingSpan.exists_whisker_equivalence`: the linear equivalence from the
  endomorphisms of the identity of the second part to those of the arrow.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open HigherFusion.LevelTheory
open CobordismLow (IsDualizable)
open CobordismLow.DimensionOne (IsUniversalArrow)

noncomputable section

namespace HigherFusion

/-- Equal functors identify the same morphisms. -/
theorem map_eq_of_functor_eq {K L : Type*} [Category K] [Category L] {F G : K ⥤ L} (e : F = G)
    {p q : K} {u u' : p ⟶ q} (h : F.map u = F.map u') : G.map u = G.map u' := by
  subst e
  exact h

/-- Classes identified by a map are identified by maps through it. -/
theorem map_homSpaceMap_eq_of_factor {W Q R : NUpleSimplicialSpace.{0} 2} (P : W ⟶ Q) (E : Q ⟶ R)
    {m : W ⟶ R} (e : m = P ≫ E) {w w' : W.Obj} {p q : hoCat (W.homSpace w w')} {u u' : p ⟶ q}
    (h : (hoCat.map (homSpaceMap P w w')).map u = (hoCat.map (homSpaceMap P w w')).map u') :
    (hoCat.map (homSpaceMap m w w')).map u = (hoCat.map (homSpaceMap m w w')).map u' := by
  subst e
  refine map_eq_of_functor_eq ((hoCat.map_comp _ _).symm.trans
    (congrArg hoCat.map (homSpaceMap_comp P E w w')).symm) ?_
  exact congrArg (hoCat.map _).map h

/-- A constant map identifies parallel classes of arrows. -/
theorem map_homSpaceMap_constAt_eq {W A Z : NUpleSimplicialSpace.{0} 2} (g : W ⟶ A) (z : Z.Obj)
    {w w' : W.Obj} {p q : hoCat (W.homSpace w w')} (u u' : p ⟶ q) :
    (hoCat.map (homSpaceMap (g ≫ PairingSpan.constAt Z z) w w')).map u =
      (hoCat.map (homSpaceMap (g ≫ PairingSpan.constAt Z z) w w')).map u' :=
  map_homSpaceMap_eq_of_factor (HigherCat.toPoint W) (PairingSpan.constAt Z z)
    (NatTrans.ext (funext fun _ => (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm))
    ((hoCat.subsingleton_hom_of_isTerminal _
      (nonempty_isTerminal_homSpace_obj _ (fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩) _ _) _ _).elim
        _ _)

section Generic

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {W P : NUpleSimplicialSpace.{0} 2}
  {x y : (C.obj (1 : ℕ)).Obj} {m₀ m₁ : W ⟶ (C.obj (1 : ℕ)).homSpace x y} {w w' : W.Obj}
  {p q : hoCat (W.homSpace w w')} {u u' : p ⟶ q}

/-- A map through a middle space on classes of arrows. -/
theorem map_homSpaceMap_comp (r : W ⟶ P) (d : P ⟶ (C.obj (1 : ℕ)).homSpace x y) :
    hoCat.map (homSpaceMap (r ≫ d) w w') =
      hoCat.map (homSpaceMap r w w') ⋙
        hoCat.map (homSpaceMap d (objMap r w) (objMap r w')) := by
  rw [← hoCat.map_comp, ← homSpaceMap_comp]
  rfl

/-- Products along a map through a middle space. -/
theorem isUnitMultiple_map_comp (r : W ⟶ P) (d : P ⟶ (C.obj (1 : ℕ)).homSpace x y)
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a} :
    IsUnitMultiple φ ((hoCat.map (homSpaceMap (r ≫ d) w w')).map u)
        ((hoCat.map (homSpaceMap (r ≫ d) w w')).map u') ↔
      IsUnitMultiple φ
        ((hoCat.map (homSpaceMap d (objMap r w) (objMap r w'))).map
          ((hoCat.map (homSpaceMap r w w')).map u))
        ((hoCat.map (homSpaceMap d (objMap r w) (objMap r w'))).map
          ((hoCat.map (homSpaceMap r w w')).map u')) := by
  have key : ∀ (F : hoCat (W.homSpace w w') ⥤ hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace
      (objMap (r ≫ d) w) (objMap (r ≫ d) w'))), hoCat.map (homSpaceMap (r ≫ d) w w') = F →
      (IsUnitMultiple φ ((hoCat.map (homSpaceMap (r ≫ d) w w')).map u)
        ((hoCat.map (homSpaceMap (r ≫ d) w w')).map u') ↔
          IsUnitMultiple φ (F.map u) (F.map u')) := by
    rintro F rfl
    exact Iff.rfl
  exact key _ (map_homSpaceMap_comp r d)

end Generic

/-- Products through two legs: the third map of a first span, then the third leg of a second. -/
theorem isUnitMultiple_twoSpans {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {W P Y : NUpleSimplicialSpace.{0} 2} {x₀ y₀ x₁ y₁ x y x₂ y₂ xc yc : (C.obj (1 : ℕ)).Obj}
    (R : W ⟶ P) (V : W ⟶ Y) (p₀ : P ⟶ (C.obj (1 : ℕ)).homSpace x₀ y₀)
    (p₁ : P ⟶ (C.obj (1 : ℕ)).homSpace x₁ y₁) (pf : P ⟶ (C.obj (1 : ℕ)).homSpace x y)
    (d₂ : Y ⟶ (C.obj (1 : ℕ)).homSpace x y) (d₀ : Y ⟶ (C.obj (1 : ℕ)).homSpace x₂ y₂)
    (d₁ : Y ⟶ (C.obj (1 : ℕ)).homSpace xc yc) {w w' : W.Obj}
    {p q : hoCat (W.homSpace w w')} {u u' : p ⟶ q}
    {b : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : b ⟶ b}
    (hfold : ∀ {r s : P.Obj} {g g' : hoCat (P.homSpace r s)} (v v' : g ⟶ g'),
      (hoCat.map (homSpaceMap p₀ r s)).map v' = (hoCat.map (homSpaceMap p₀ r s)).map v →
        IsUnitMultiple φ ((hoCat.map (homSpaceMap p₁ r s)).map v)
          ((hoCat.map (homSpaceMap p₁ r s)).map v') →
          IsUnitMultiple φ ((hoCat.map (homSpaceMap pf r s)).map v)
            ((hoCat.map (homSpaceMap pf r s)).map v'))
    (hcomp : ∀ {r s : Y.Obj} {g g' : hoCat (Y.homSpace r s)} (v v' : g ⟶ g'),
      (hoCat.map (homSpaceMap d₀ r s)).map v = (hoCat.map (homSpaceMap d₀ r s)).map v' →
        IsUnitMultiple φ ((hoCat.map (homSpaceMap d₂ r s)).map v)
          ((hoCat.map (homSpaceMap d₂ r s)).map v') →
          IsUnitMultiple φ ((hoCat.map (homSpaceMap d₁ r s)).map v)
            ((hoCat.map (homSpaceMap d₁ r s)).map v'))
    (h₀ : (hoCat.map (homSpaceMap (R ≫ p₀) w w')).map u' =
      (hoCat.map (homSpaceMap (R ≫ p₀) w w')).map u)
    (h₁ : IsUnitMultiple φ ((hoCat.map (homSpaceMap (R ≫ p₁) w w')).map u)
      ((hoCat.map (homSpaceMap (R ≫ p₁) w w')).map u'))
    (h₂ : IsUnitMultiple φ ((hoCat.map (homSpaceMap (R ≫ pf) w w')).map u)
        ((hoCat.map (homSpaceMap (R ≫ pf) w w')).map u') →
      IsUnitMultiple φ ((hoCat.map (homSpaceMap (V ≫ d₂) w w')).map u)
        ((hoCat.map (homSpaceMap (V ≫ d₂) w w')).map u'))
    (h₃ : (hoCat.map (homSpaceMap (V ≫ d₀) w w')).map u =
      (hoCat.map (homSpaceMap (V ≫ d₀) w w')).map u') :
    IsUnitMultiple φ ((hoCat.map (homSpaceMap (V ≫ d₁) w w')).map u)
      ((hoCat.map (homSpaceMap (V ≫ d₁) w w')).map u') := by
  have h₀' := map_eq_of_functor_eq (map_homSpaceMap_comp R p₀) h₀
  have h₁' := (isUnitMultiple_map_comp R p₁).1 h₁
  have h₄ := hfold (r := objMap R w) (s := objMap R w')
    ((hoCat.map (homSpaceMap R w w')).map u) ((hoCat.map (homSpaceMap R w w')).map u') h₀'
  have h₅ := h₄ h₁'
  have h₆ := (isUnitMultiple_map_comp (u := u) (u' := u') R pf).2 h₅
  have h₃' := map_eq_of_functor_eq (map_homSpaceMap_comp V d₀) h₃
  have h₇ := (isUnitMultiple_map_comp V d₂).1 (h₂ h₆)
  have h₈ := hcomp (r := objMap V w) (s := objMap V w')
    ((hoCat.map (homSpaceMap V w w')).map u) ((hoCat.map (homSpaceMap V w w')).map u') h₃' h₇
  exact (isUnitMultiple_map_comp (u := u) (u' := u') V d₁).2 h₈

section Pullback

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)
  {W A B H : NUpleSimplicialSpace.{0} 2} {x y : (C.obj (1 : ℕ)).Obj} {f : A ⟶ H} {g : B ⟶ H}
  (r : W ⟶ hoPullbackFunctor f g) (π : H ⟶ (C.obj (1 : ℕ)).homSpace x y)
  {m₀ m₁ : W ⟶ (C.obj (1 : ℕ)).homSpace x y}
  (e₀ : r ≫ hoPullbackFunctor.fst f g ≫ f ≫ π = m₀)
  (e₁ : r ≫ hoPullbackFunctor.snd f g ≫ g ≫ π = m₁) {w w' : W.Obj}

include hC e₀ e₁

/-- Classes with one image at the second side of a fibre product have one at the first. -/
theorem map_pullbackSide_eq {p q : hoCat (W.homSpace w w')} {u u' : p ⟶ q}
    (h : (hoCat.map (homSpaceMap m₁ w w')).map u = (hoCat.map (homSpaceMap m₁ w w')).map u') :
    (hoCat.map (homSpaceMap m₀ w w')).map u = (hoCat.map (homSpaceMap m₀ w w')).map u' := by
  rw [← homSpaceMapOfEq_rfl] at h ⊢
  refine map_homSpaceMapOfEq_pathEnd hC (r ≫ pullbackPath f g ≫ pathUple.map π) (m₁ := m₁)
    ?_ ?_ rfl rfl rfl rfl h
  · rw [Category.assoc, Category.assoc, pathUple.map_ev, ← Category.assoc (pullbackPath f g),
      pullbackPath_ev_zero, Category.assoc, e₀]
  · rw [Category.assoc, Category.assoc, pathUple.map_ev, ← Category.assoc (pullbackPath f g),
      pullbackPath_ev_one, Category.assoc, e₁]

/-- Products at the second side of a fibre product are products at the first. -/
theorem isUnitMultiple_pullbackSide
    {b : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : b ⟶ b}
    {p q : hoCat (W.homSpace w w')} {u u' : p ⟶ q}
    (h : IsUnitMultiple φ ((hoCat.map (homSpaceMap m₁ w w')).map u)
      ((hoCat.map (homSpaceMap m₁ w w')).map u')) :
    IsUnitMultiple φ ((hoCat.map (homSpaceMap m₀ w w')).map u)
      ((hoCat.map (homSpaceMap m₀ w w')).map u') := by
  rw [← homSpaceMapOfEq_rfl] at h ⊢
  refine isUnitMultiple_pathEnd hC (r ≫ pullbackPath f g ≫ pathUple.map π) (m₁ := m₁)
    ?_ ?_ rfl rfl rfl rfl h
  · rw [Category.assoc, Category.assoc, pathUple.map_ev, ← Category.assoc (pullbackPath f g),
      pullbackPath_ev_zero, Category.assoc, e₀]
  · rw [Category.assoc, Category.assoc, pathUple.map_ev, ← Category.assoc (pullbackPath f g),
      pullbackPath_ev_one, Category.assoc, e₁]

end Pullback

namespace PairingSpan

section Span

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)
  {P Y : NUpleSimplicialSpace.{0} 2} {x₀ y₀ x₁ y₁ x y x₂ y₂ xc yc : (C.obj (1 : ℕ)).Obj}
  {p₀ : P ⟶ (C.obj (1 : ℕ)).homSpace x₀ y₀} {p₁ : P ⟶ (C.obj (1 : ℕ)).homSpace x₁ y₁}
  {pf : P ⟶ (C.obj (1 : ℕ)).homSpace x y} {d₂ : Y ⟶ (C.obj (1 : ℕ)).homSpace x y}
  {d₀ : Y ⟶ (C.obj (1 : ℕ)).homSpace x₂ y₂} {d₁ : Y ⟶ (C.obj (1 : ℕ)).homSpace xc yc}
  {a₀ : ((C.obj (1 : ℕ)).homSpace x₀ y₀).Obj} {e₀ : ((C.obj (1 : ℕ)).homSpace x₂ y₂).Obj}
  {w w' : (apex p₀ p₁ pf d₂ d₀ a₀ e₀).Obj}
  {b : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : b ⟶ b}
  {p q : hoCat ((apex p₀ p₁ pf d₂ d₀ a₀ e₀).homSpace w w')} {u u' : p ⟶ q}

include hC

/-- The first part of a point is constant, so parallel classes have one first part. -/
theorem map_toPoint_first :
    (hoCat.map (homSpaceMap (toPoint p₀ p₁ pf d₂ d₀ a₀ e₀ ≫ p₀) w w')).map u =
      (hoCat.map (homSpaceMap (toPoint p₀ p₁ pf d₂ d₀ a₀ e₀ ≫ p₀) w w')).map u' :=
  map_pullbackSide_eq hC
    (g := lift (constAt (A := (C.obj (1 : ℕ)).homSpace x₁ y₁) _ a₀) (𝟙 _)) (f := lift p₀ p₁)
    (hoPullbackFunctor.snd (lift d₂ d₀) (fibreEnds p₀ p₁ pf a₀ e₀)) (fst _ _)
    (by rw [lift_fst, Category.assoc]) (by rw [lift_fst, ← Category.assoc])
    (map_homSpaceMap_constAt_eq (toTarget p₀ p₁ pf d₂ d₀ a₀ e₀) a₀ u u')

/-- A product at the target is one at the second part. -/
theorem isUnitMultiple_toPoint_second
    (H : IsUnitMultiple φ ((hoCat.map (homSpaceMap (toTarget p₀ p₁ pf d₂ d₀ a₀ e₀) w w')).map u)
      ((hoCat.map (homSpaceMap (toTarget p₀ p₁ pf d₂ d₀ a₀ e₀) w w')).map u')) :
    IsUnitMultiple φ
      ((hoCat.map (homSpaceMap (toPoint p₀ p₁ pf d₂ d₀ a₀ e₀ ≫ p₁) w w')).map u)
      ((hoCat.map (homSpaceMap (toPoint p₀ p₁ pf d₂ d₀ a₀ e₀ ≫ p₁) w w')).map u') :=
  isUnitMultiple_pullbackSide hC
    (g := lift (constAt (A := (C.obj (1 : ℕ)).homSpace x₁ y₁) _ a₀) (𝟙 _)) (f := lift p₀ p₁)
    (hoPullbackFunctor.snd (lift d₂ d₀) (fibreEnds p₀ p₁ pf a₀ e₀)) (snd _ _)
    (by rw [lift_snd, Category.assoc]) (by rw [lift_snd, Category.comp_id]) H

/-- The witnesses have one second side. -/
theorem map_toWitness_second :
    (hoCat.map (homSpaceMap (toWitness p₀ p₁ pf d₂ d₀ a₀ e₀ ≫ d₀) w w')).map u =
      (hoCat.map (homSpaceMap (toWitness p₀ p₁ pf d₂ d₀ a₀ e₀ ≫ d₀) w w')).map u' :=
  map_pullbackSide_eq hC (f := lift d₂ d₀) (g := fibreEnds p₀ p₁ pf a₀ e₀) (𝟙 _) (snd _ _)
    (by rw [lift_snd, Category.id_comp]) (by rw [lift_snd, Category.id_comp])
    (map_homSpaceMap_constAt_eq
      (hoPullbackFunctor.snd (lift d₂ d₀) (fibreEnds p₀ p₁ pf a₀ e₀)) e₀ u u')

/-- A product at the fold is one at the first side of the witness. -/
theorem isUnitMultiple_toWitness_first
    (H : IsUnitMultiple φ
      ((hoCat.map (homSpaceMap (toPoint p₀ p₁ pf d₂ d₀ a₀ e₀ ≫ pf) w w')).map u)
      ((hoCat.map (homSpaceMap (toPoint p₀ p₁ pf d₂ d₀ a₀ e₀ ≫ pf) w w')).map u')) :
    IsUnitMultiple φ
      ((hoCat.map (homSpaceMap (toWitness p₀ p₁ pf d₂ d₀ a₀ e₀ ≫ d₂) w w')).map u)
      ((hoCat.map (homSpaceMap (toWitness p₀ p₁ pf d₂ d₀ a₀ e₀ ≫ d₂) w w')).map u') :=
  isUnitMultiple_pullbackSide hC (f := lift d₂ d₀) (g := fibreEnds p₀ p₁ pf a₀ e₀) (𝟙 _) (fst _ _)
    (by rw [lift_fst, Category.id_comp]) (by rw [lift_fst, Category.id_comp, Category.assoc]) H

/-- **The composite of a product is a product**, when the third map of the first span and the
third leg of the second keep products. -/
theorem isUnitMultiple_toComposite
    (hfold : ∀ {r s : P.Obj} {g g' : hoCat (P.homSpace r s)} (v v' : g ⟶ g'),
      (hoCat.map (homSpaceMap p₀ r s)).map v' = (hoCat.map (homSpaceMap p₀ r s)).map v →
        IsUnitMultiple φ ((hoCat.map (homSpaceMap p₁ r s)).map v)
          ((hoCat.map (homSpaceMap p₁ r s)).map v') →
          IsUnitMultiple φ ((hoCat.map (homSpaceMap pf r s)).map v)
            ((hoCat.map (homSpaceMap pf r s)).map v'))
    (hcomp : ∀ {r s : Y.Obj} {g g' : hoCat (Y.homSpace r s)} (v v' : g ⟶ g'),
      (hoCat.map (homSpaceMap d₀ r s)).map v = (hoCat.map (homSpaceMap d₀ r s)).map v' →
        IsUnitMultiple φ ((hoCat.map (homSpaceMap d₂ r s)).map v)
          ((hoCat.map (homSpaceMap d₂ r s)).map v') →
          IsUnitMultiple φ ((hoCat.map (homSpaceMap d₁ r s)).map v)
            ((hoCat.map (homSpaceMap d₁ r s)).map v'))
    {f f' : ((C.obj (1 : ℕ)).homSpace x₁ y₁).Obj} {k k' : ((C.obj (1 : ℕ)).homSpace xc yc).Obj}
    (h : objMap (toTarget p₀ p₁ pf d₂ d₀ a₀ e₀) w = f)
    (h' : objMap (toTarget p₀ p₁ pf d₂ d₀ a₀ e₀) w' = f')
    (hk : objMap (toComposite p₀ p₁ pf d₂ d₀ d₁ a₀ e₀) w = k)
    (hk' : objMap (toComposite p₀ p₁ pf d₂ d₀ d₁ a₀ e₀) w' = k')
    (H : IsUnitMultiple φ
      ((hoCat.map (homSpaceMapOfEq (toTarget p₀ p₁ pf d₂ d₀ a₀ e₀) h h')).map u)
      ((hoCat.map (homSpaceMapOfEq (toTarget p₀ p₁ pf d₂ d₀ a₀ e₀) h h')).map u')) :
    IsUnitMultiple φ
      ((hoCat.map (homSpaceMapOfEq (toComposite p₀ p₁ pf d₂ d₀ d₁ a₀ e₀) hk hk')).map u)
      ((hoCat.map (homSpaceMapOfEq (toComposite p₀ p₁ pf d₂ d₀ d₁ a₀ e₀) hk hk')).map u') := by
  subst h h' hk hk'
  rw [homSpaceMapOfEq_rfl] at H ⊢
  exact isUnitMultiple_twoSpans (toPoint p₀ p₁ pf d₂ d₀ a₀ e₀) (toWitness p₀ p₁ pf d₂ d₀ a₀ e₀)
    p₀ p₁ pf d₂ d₀ d₁ hfold hcomp (map_toPoint_first hC (u := u') (u' := u))
    (isUnitMultiple_toPoint_second hC H) (isUnitMultiple_toWitness_first hC)
    (map_toWitness_second hC (u := u) (u' := u'))

end Span

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {T : (D.obj (2 : ℕ)).Obj}
  {O : (D.obj (0 : ℕ)).Obj} (a : ((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).Obj)
  (hD : IsSymmetricMonoidalComplete D)

include hD

/-- The fold keeps products in the second part. -/
theorem isUnitMultiple_homSpaceMap_fold {r s : ((D.obj (2 : ℕ)).homSpace T T).Obj}
    {b : hoCat (closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))))} {φ : b ⟶ b}
    {g g' : hoCat (((D.obj (2 : ℕ)).homSpace T T).homSpace r s)} (v v' : g ⟶ g')
    (h₀ : (hoCat.map (homSpaceMap (homSpaceMap (D.map (SegalGamma.segalMorphism 2 0)) T T)
        r s)).map v' =
      (hoCat.map (homSpaceMap (homSpaceMap (D.map (SegalGamma.segalMorphism 2 0)) T T) r s)).map v)
    (h₁ : IsUnitMultiple φ
      ((hoCat.map (homSpaceMap (homSpaceMap (D.map (SegalGamma.segalMorphism 2 1)) T T) r s)).map v)
      ((hoCat.map (homSpaceMap (homSpaceMap (D.map (SegalGamma.segalMorphism 2 1)) T T)
        r s)).map v')) :
    IsUnitMultiple φ
      ((hoCat.map (homSpaceMap (homSpaceMap (D.map (SegalGamma.ofFun (m' := 1) ![1, 1])) T T)
        r s)).map v)
      ((hoCat.map (homSpaceMap (homSpaceMap (D.map (SegalGamma.ofFun (m' := 1) ![1, 1])) T T)
        r s)).map v') :=
  PairScalars.isUnitMultiple_fold hD h₀ h₁

/-- **Whiskering with a universal arrow**: the endomorphisms of the identity of the second part
are those of the arrow, products with endomorphisms of the unit kept. -/
theorem exists_whisker_equivalence
    (hf : IsUniversalArrow (baseTheory D) (baseHom T O a))
    (hd : IsDualizable (isSymmetricMonoidalComplete_baseTheory D hD).1
      ((hoCat.map ((baseTheory D).map (SegalGamma.segalMorphism 2 0))).obj
        (hoCat.mk (baseObj (D.obj (2 : ℕ)) T))).as) :
    ∃ G : hoCat (((D.obj (1 : ℕ)).homSpace (secondPart T) (secondPart T)).homSpace
          ((D.obj (1 : ℕ)).idHom (secondPart T)) ((D.obj (1 : ℕ)).idHom (secondPart T))) ⥤
        hoCat (((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).homSpace a a),
      G.IsEquivalence ∧
        ∀ {b : hoCat (closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))))} (φ : b ⟶ b) {g g'}
          (η θ : g ⟶ g'), IsUnitMultiple φ η θ → IsUnitMultiple φ (G.map η) (G.map θ) := by
  obtain ⟨w, h, hk⟩ := exists_whiskerBase a hD
  have := isEquivalence_baseTarget a hD h h
  have := isEquivalence_baseComposite a hD hf hd hk hk
  let e := (hoCat.map (homSpaceMapOfEq (whiskerTarget a) h h)).asEquivalence
  let F := hoCat.map (homSpaceMapOfEq (whiskerComposite a) hk hk)
  refine ⟨e.inverse ⋙ F, inferInstance, fun {b} φ {g g'} η θ H => ?_⟩
  have h₁ := H.comp hD (e.counit.app g) (e.counitInv.app g')
  rw [← e.fun_inv_map, ← e.fun_inv_map] at h₁
  exact isUnitMultiple_toComposite hD
    (p₀ := homSpaceMap (D.map (SegalGamma.segalMorphism 2 0)) T T)
    (p₁ := homSpaceMap (D.map (SegalGamma.segalMorphism 2 1)) T T)
    (pf := homSpaceMap (D.map (SegalGamma.ofFun (m' := 1) ![1, 1])) T T)
    (d₂ := (D.obj (1 : ℕ)).compFirst (foldObj T) (foldObj T) (unitObj O))
    (d₀ := (D.obj (1 : ℕ)).compSecond (foldObj T) (foldObj T) (unitObj O))
    (d₁ := (D.obj (1 : ℕ)).compComposite (foldObj T) (foldObj T) (unitObj O))
    (a₀ := (D.obj (1 : ℕ)).idHom (firstPart T)) (e₀ := a) (w := w) (w' := w)
    (fun v v' e₀ e₁ => isUnitMultiple_homSpaceMap_fold hD v v' e₀ e₁)
    (fun {r s _ _} v v' e₀ e₁ => by
      have k := (isUnitMultiple_horizontal (W := r) (W' := s) hD rfl rfl rfl rfl rfl rfl v v' φ).1
      simp only [homSpaceMapOfEq_rfl] at k
      exact k e₀ e₁) h h hk hk h₁

end PairingSpan

end HigherFusion

end
