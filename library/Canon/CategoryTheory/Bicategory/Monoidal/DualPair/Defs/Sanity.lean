import Canon.CategoryTheory.Bicategory.Monoidal.DualPair.Defs
import Canon.Lemmas.Bicategory.CatMonoidal
import Canon.Lemmas.Bicategory.ChaoticSymmetric
import Canon.Lemmas.Bicategory.Deloop
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for dual pairs

In any monoidal bicategory the evaluation and coevaluation of a dual pair may be replaced by
isomorphic 1-cells. In the locally discrete monoidal bicategory of a monoidal category `C` dual
pairs are exact pairings of `C`; there duals are unique and a morphism of dual pairs is
invertible. The examples are the plane and its dual in rational vector spaces, an adjunction of
endofunctors and two models in which the cusp isomorphisms are no identities; the non-examples are
sets with two elements, a rescaled evaluation and the two sides of that adjunction exchanged. Among
categories with the product as tensor product only those equivalent to the point have a dual.
-/

namespace CategoryTheory.Bicategory.DualPairDefsSanity

open CategoryTheory Bicategory MonoidalCategory

universe w v u₁ v₁ u

section Invariance

variable {B : Type u₁} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- A dual pair stays one when its evaluation and its coevaluation are replaced by isomorphic
1-cells, which need not be equal to them. -/
theorem exists_dualPair_of_iso (P : M.DualPair)
    (e : M.tensorObj P.left P.right ⟶ M.tensorUnit.unit)
    (c : M.tensorUnit.unit ⟶ M.tensorObj P.right P.left) (φ : P.ev ≅ e) (ψ : P.coev ≅ c) :
    ∃ Q : M.DualPair, Q.left = P.left ∧ Q.right = P.right ∧ HEq Q.ev e ∧ HEq Q.coev c :=
  ⟨⟨P.left, P.right, e, c,
      Bicategory.whiskerLeftIso _
        (Bicategory.whiskerRightIso (M.tensorHomIso (Iso.refl _) ψ.symm) _ ≪≫
          Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso _
            (Bicategory.whiskerRightIso (M.tensorHomIso φ.symm (Iso.refl _)) _))) ≪≫ P.cuspLeft,
      Bicategory.whiskerLeftIso _
        (Bicategory.whiskerRightIso (M.tensorHomIso ψ.symm (Iso.refl _)) _ ≪≫
          Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso _
            (Bicategory.whiskerRightIso (M.tensorHomIso (Iso.refl _) φ.symm) _))) ≪≫ P.cuspRight⟩,
    rfl, rfl, HEq.rfl, HEq.rfl⟩

end Invariance

section Monoidal

variable (C : Type u) [Category.{v₁} C] [MonoidalCategory C]

/-- The dual pair of a duality of a monoidal category: an exact pairing of `X` with `Y` gives the
dual pair with objects `Y`, `X`. -/
def ofExactPairing (X Y : C) [ExactPairing X Y] :
    (LocallyDiscrete.monoidalBicategory C).DualPair where
  left := ⟨Y⟩
  right := ⟨X⟩
  ev := ⟨ε_ X Y⟩
  coev := ⟨η_ X Y⟩
  cuspLeft := LocallyDiscrete.isoOfEq (by
    change (ρ_ Y).inv ≫ (𝟙 Y ⊗ₘ η_ X Y) ≫ (α_ Y X Y).inv ≫ (ε_ X Y ⊗ₘ 𝟙 Y) ≫ (λ_ Y).hom = 𝟙 Y
    rw [id_tensorHom, tensorHom_id, ExactPairing.coevaluation_evaluation_assoc]
    simp)
  cuspRight := LocallyDiscrete.isoOfEq (by
    change (λ_ X).inv ≫ (η_ X Y ⊗ₘ 𝟙 X) ≫ (α_ X Y X).hom ≫ (𝟙 X ⊗ₘ ε_ X Y) ≫ (ρ_ X).hom = 𝟙 X
    rw [id_tensorHom, tensorHom_id, ExactPairing.evaluation_coevaluation_assoc]
    simp)

variable {C}

/-- The two triangle identities, from an evaluation and a coevaluation with trivial zigzags. -/
theorem triangles_of_zigzags {L R : C} (e : L ⊗ R ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ R ⊗ L)
    (hα : (ρ_ L).inv ≫ (𝟙 L ⊗ₘ c) ≫ (α_ L R L).inv ≫ (e ⊗ₘ 𝟙 L) ≫ (λ_ L).hom = 𝟙 L)
    (hβ : (λ_ R).inv ≫ (c ⊗ₘ 𝟙 R) ≫ (α_ R L R).hom ≫ (𝟙 R ⊗ₘ e) ≫ (ρ_ R).hom = 𝟙 R) :
    L ◁ c ≫ (α_ L R L).inv ≫ e ▷ L = (ρ_ L).hom ≫ (λ_ L).inv ∧
      c ▷ R ≫ (α_ R L R).hom ≫ R ◁ e = (λ_ R).hom ≫ (ρ_ R).inv := by
  rw [id_tensorHom, tensorHom_id] at hα hβ
  constructor
  · simpa using congrArg (fun t => (ρ_ L).hom ≫ t ≫ (λ_ L).inv) hα
  · simpa using congrArg (fun t => (λ_ R).hom ≫ t ≫ (ρ_ R).inv) hβ

/-- A dual pair of a monoidal category carries an exact pairing of its right with its left
object. -/
@[instance_reducible]
def toExactPairing (P : (LocallyDiscrete.monoidalBicategory C).DualPair) :
    ExactPairing P.right.as P.left.as where
  coevaluation' := P.coev.as
  evaluation' := P.ev.as
  coevaluation_evaluation' := (triangles_of_zigzags P.ev.as P.coev.as
    (Discrete.eq_of_hom P.cuspLeft.hom) (Discrete.eq_of_hom P.cuspRight.hom)).1
  evaluation_coevaluation' := (triangles_of_zigzags P.ev.as P.coev.as
    (Discrete.eq_of_hom P.cuspLeft.hom) (Discrete.eq_of_hom P.cuspRight.hom)).2

/-- In a monoidal category the dual pairs on `Y`, `X` are the exact pairings of `X` with `Y`. -/
theorem exists_dualPair_iff_nonempty_exactPairing (X Y : C) :
    (∃ P : (LocallyDiscrete.monoidalBicategory C).DualPair, P.left = ⟨Y⟩ ∧ P.right = ⟨X⟩) ↔
      Nonempty (ExactPairing X Y) := by
  constructor
  · rintro ⟨⟨l, r, e, c, α, β⟩, hl, hr⟩
    dsimp only at hl hr
    subst hl hr
    exact ⟨toExactPairing ⟨_, _, e, c, α, β⟩⟩
  · rintro ⟨h⟩
    exact ⟨ofExactPairing C X Y, rfl, rfl⟩

/-- In a monoidal category two dual pairs with the same left object have isomorphic right
objects. -/
theorem nonempty_iso_right_of_left_eq (P Q : (LocallyDiscrete.monoidalBicategory C).DualPair)
    (h : P.left = Q.left) : Nonempty (P.right.as ≅ Q.right.as) := by
  obtain ⟨l, r, e, c, α, β⟩ := P
  dsimp only at h ⊢
  subst h
  exact ⟨leftDualIso (toExactPairing ⟨_, r, e, c, α, β⟩) (toExactPairing Q)⟩

/-- Maps between two exact pairings that preserve evaluation and coevaluation are invertible:
the inverse of each is the mate of the other. -/
theorem isIso_of_preserves_pairing {X Y X' Y' : C} [ExactPairing X Y] [ExactPairing X' Y']
    (s : Y ⟶ Y') (t : X ⟶ X') (he : Y ◁ t ≫ s ▷ X' ≫ ε_ X' Y' = ε_ X Y)
    (hc : η_ X Y ≫ t ▷ Y ≫ X' ◁ s = η_ X' Y') : IsIso s ∧ IsIso t := by
  refine ⟨⟨(ρ_ Y').inv ≫ Y' ◁ (η_ X Y ≫ t ▷ Y) ≫ (α_ Y' X' Y).inv ≫ ε_ X' Y' ▷ Y ≫ (λ_ Y).hom,
      ?_, ?_⟩,
    ⟨(λ_ X').inv ≫ η_ X Y ▷ X' ≫ (α_ X Y X').hom ≫ X ◁ (s ▷ X' ≫ ε_ X' Y') ≫ (ρ_ X).hom,
      ?_, ?_⟩⟩
  · calc _ = (ρ_ Y).inv ≫ Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫
          (Y ◁ t ≫ s ▷ X' ≫ ε_ X' Y') ▷ Y ≫ (λ_ Y).hom := by
            rw [MonoidalCategory.rightUnitor_inv_naturality_assoc, ← MonoidalCategory.whisker_exchange_assoc,
              MonoidalCategory.associator_inv_naturality_left_assoc]
            simp
      _ = 𝟙 _ := by rw [he, ExactPairing.coevaluation_evaluation_assoc]; simp
  · calc _ = (ρ_ Y').inv ≫ Y' ◁ (η_ X Y ≫ t ▷ Y ≫ X' ◁ s) ≫ (α_ Y' X' Y').inv ≫
          ε_ X' Y' ▷ Y' ≫ (λ_ Y').hom := by
            simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
            rw [MonoidalCategory.associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange_assoc,
              MonoidalCategory.leftUnitor_naturality]
      _ = 𝟙 _ := by rw [hc, ExactPairing.coevaluation_evaluation_assoc]; simp
  · calc _ = (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ X Y X).hom ≫
          X ◁ (Y ◁ t ≫ s ▷ X' ≫ ε_ X' Y') ≫ (ρ_ X).hom := by
            rw [MonoidalCategory.leftUnitor_inv_naturality_assoc, MonoidalCategory.whisker_exchange_assoc,
              MonoidalCategory.associator_naturality_right_assoc]
            simp
      _ = 𝟙 _ := by rw [he, ExactPairing.evaluation_coevaluation_assoc]; simp
  · calc _ = (λ_ X').inv ≫ (η_ X Y ≫ t ▷ Y ≫ X' ◁ s) ▷ X' ≫ (α_ X' Y' X').hom ≫
          X' ◁ ε_ X' Y' ≫ (ρ_ X').hom := by
            simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp,
              MonoidalCategory.comp_whiskerRight]
            rw [← MonoidalCategory.rightUnitor_naturality, MonoidalCategory.whisker_exchange_assoc,
              MonoidalCategory.whisker_exchange_assoc,
              ← MonoidalCategory.associator_naturality_left_assoc,
              MonoidalCategory.associator_naturality_middle_assoc]
      _ = 𝟙 _ := by rw [hc, ExactPairing.evaluation_coevaluation_assoc]; simp

/-- In a monoidal category a morphism of dual pairs, a map on each side that preserves the
evaluation and the coevaluation, is invertible on both sides. -/
theorem isIso_of_preserves (P Q : (LocallyDiscrete.monoidalBicategory C).DualPair)
    (s : P.left.as ⟶ Q.left.as) (t : P.right.as ⟶ Q.right.as)
    (he : P.left.as ◁ t ≫ s ▷ Q.right.as ≫ Q.ev.as = P.ev.as)
    (hc : P.coev.as ≫ t ▷ P.left.as ≫ Q.right.as ◁ s = Q.coev.as) : IsIso s ∧ IsIso t :=
  let _ := toExactPairing P
  let _ := toExactPairing Q
  isIso_of_preserves_pairing s t he hc

/-- Lemma 2.5 of the source in a monoidal category: tensoring with `L` after the coevaluation
turns maps out of `A ⊗ R` bijectively into maps into `B ⊗ L`, and likewise on the other side. -/
theorem bijective_transpose (P : (LocallyDiscrete.monoidalBicategory C).DualPair) (A B : C) :
    Function.Bijective (fun f : A ⊗ P.right.as ⟶ B => ((ρ_ A).inv ≫ A ◁ P.coev.as ≫
        (α_ A P.right.as P.left.as).inv ≫ f ▷ P.left.as : A ⟶ B ⊗ P.left.as)) ∧
      Function.Bijective (fun f : P.left.as ⊗ A ⟶ B => ((λ_ A).inv ≫ P.coev.as ▷ A ≫
        (α_ P.right.as P.left.as A).hom ≫ P.right.as ◁ f : A ⟶ P.right.as ⊗ B)) :=
  let _ := toExactPairing P
  ⟨(tensorRightHomEquiv A P.right.as P.left.as B).bijective,
    (tensorLeftHomEquiv A P.right.as P.left.as B).bijective⟩

end Monoidal

section Sets

/-- In sets under the cartesian product the point and a set with two elements are no dual pair:
the left zigzag is the identity of the point, and the right one is constant, so it is not the
identity. -/
theorem not_exists_dualPair_punit_bool :
    ¬ ∃ P : (LocallyDiscrete.monoidalBicategory Type).DualPair,
      P.left = ⟨PUnit⟩ ∧ P.right = ⟨Bool⟩ := by
  intro h
  obtain ⟨E⟩ := (exists_dualPair_iff_nonempty_exactPairing (Bool : Type) (PUnit : Type)).1 h
  have h₁ := congrArg
    (fun f : 𝟙_ Type ⊗ Bool ⟶ Bool ⊗ 𝟙_ Type => (f (PUnit.unit, true)).1)
    E.evaluation_coevaluation'
  have h₂ := congrArg
    (fun f : 𝟙_ Type ⊗ Bool ⟶ Bool ⊗ 𝟙_ Type => (f (PUnit.unit, false)).1)
    E.evaluation_coevaluation'
  simp at h₁ h₂
  exact Bool.noConfusion (h₁.symm.trans h₂)

end Sets

section Categories

/-- In the monoidal bicategory of categories and their products, exactly the categories equivalent
to the point have a dual: the zigzag at `C` is a constant functor, and if that is isomorphic to the
identity, there is one morphism between any two objects. -/
theorem exists_dualPair_cat_iff (C : Cat.{0, 0}) :
    (∃ P : CatCartesian.monoidalBicategory.DualPair, P.left = C) ↔
      Nonempty (C ≌ Discrete PUnit.{1}) := by
  rw [equiv_punit_iff_unique]
  constructor
  · rintro ⟨⟨L, R, e, c, α, β⟩, rfl⟩
    let p : L := (c.toFunctor.obj CatCartesian.unitPoint).2
    let i (x : L) : p ≅ x :=
      ⟨α.hom.toNatTrans.app x, α.inv.toNatTrans.app x,
        (Cat.Hom.toNatIso α).hom_inv_id_app x, (Cat.Hom.toNatIso α).inv_hom_id_app x⟩
    refine ⟨⟨p⟩, fun x y => ⟨⟨⟨(i x).inv ≫ (i y).hom⟩, fun f => ?_⟩⟩⟩
    have hf : (CatCartesian.monoidalBicategory.leftCuspPath e c).toFunctor.map f = 𝟙 p :=
      congrArg _root_.Prod.snd (c.toFunctor.map_id CatCartesian.unitPoint)
    have h := α.hom.toNatTrans.naturality f
    rw [hf] at h
    exact ((Iso.inv_comp_eq (i x)).2 ((Category.id_comp _).symm.trans h)).symm
  · rintro ⟨⟨p⟩, h⟩
    let u (x y : C) : Unique (x ⟶ y) := (h x y).some
    let j (F G : C ⟶ C) : F ≅ G := Cat.Hom.isoMk <| NatIso.ofComponents
      (fun _ => ⟨(u _ _).default, (u _ _).default, (u _ _).instSubsingleton.elim _ _,
        (u _ _).instSubsingleton.elim _ _⟩) fun _ => (u _ _).instSubsingleton.elim _ _
    exact ⟨⟨C, C, ((Functor.const (C × C)).obj CatCartesian.unitPoint).toCatHom,
      ((Functor.const Cat.chosenTerminal).obj (p, p)).toCatHom, j _ _, j _ _⟩, rfl⟩

end Categories

section Plane

/-- The plane `ℚ²`. -/
abbrev plane : FGModuleCat ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- The dual `(ℚ²)*` of the plane. -/
abbrev planeDual : FGModuleCat ℚ := FGModuleCat.FGModuleCatDual ℚ plane

/-- The identity of the dual of the plane is not zero. -/
theorem id_planeDual_ne_zero : 𝟙 planeDual ≠ 0 := fun h => one_ne_zero
  (congrArg (fun f : planeDual ⟶ planeDual =>
    (show Module.Dual ℚ (Fin 2 → ℚ) from f.hom.hom (LinearMap.proj 0 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ))
      (fun _ => (1 : ℚ))) h)

/-- `⟨(ℚ²)*, ℚ²⟩` is a dual pair with the contraction, rescaled by `t`, as evaluation and the
canonical element as coevaluation exactly when `t = 1`: for another non-zero `t` the zigzags
are invertible and not isomorphic to identities. -/
theorem exists_dualPair_plane_iff (t : ℚ) :
    (∃ P : (LocallyDiscrete.monoidalBicategory (FGModuleCat ℚ)).DualPair,
      P.left = ⟨planeDual⟩ ∧ P.right = ⟨plane⟩ ∧
        HEq P.ev.as (t • FGModuleCat.FGModuleCatEvaluation ℚ plane) ∧
        HEq P.coev.as (FGModuleCat.FGModuleCatCoevaluation ℚ plane)) ↔ t = 1 := by
  constructor
  · rintro ⟨P, hl, hr, he, hc⟩
    obtain ⟨l, r, e, c, α, β⟩ := P
    dsimp only at hl hr he hc
    subst hl hr
    have h := (triangles_of_zigzags (C := FGModuleCat ℚ) e.as c.as (Discrete.eq_of_hom α.hom)
      (Discrete.eq_of_hom β.hom)).1
    rw [eq_of_heq he, eq_of_heq hc] at h
    simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul] at h
    have h' := h
    erw [ExactPairing.coevaluation_evaluation plane planeDual] at h'
    have h₀ : t • 𝟙 planeDual = 𝟙 planeDual := by
      simpa only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.inv_hom_id,
        Iso.inv_hom_id_assoc] using congrArg (fun f => (ρ_ planeDual).inv ≫ f ≫ (λ_ planeDual).hom) h'
    by_contra ht
    have h₁ : (t - 1) • 𝟙 planeDual = 0 := by rw [sub_smul, h₀, one_smul, sub_self]
    exact id_planeDual_ne_zero ((smul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr ht))
  · rintro rfl
    exact ⟨ofExactPairing _ plane planeDual, rfl, rfl, by simp; rfl, HEq.rfl⟩

end Plane

section Sides

attribute [local instance] endofunctorMonoidalCategory

/-- The constant endofunctor of the order `Bool` with value `false`. -/
def constBot : Bool ⥤ Bool := (Functor.const Bool).obj false

/-- The constant endofunctor of the order `Bool` with value `true`. -/
def constTop : Bool ⥤ Bool := (Functor.const Bool).obj true

/-- The adjunction `constBot ⊣ constTop` as an exact pairing of endofunctors, `F ⊗ G` being
`F` followed by `G`. -/
instance exactPairingConst : ExactPairing constBot constTop where
  coevaluation' := (show 𝟭 Bool ⟶ constBot ⋙ constTop from
    { app := fun x => homOfLE (show x ≤ true from le_top) })
  evaluation' := (show constTop ⋙ constBot ⟶ 𝟭 Bool from
    { app := fun x => homOfLE (show false ≤ x from bot_le) })
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

/-- A dual pair has two different sides: among endofunctors of the order `Bool` the adjunction
`constBot ⊣ constTop` is a dual pair `⟨constTop, constBot⟩`, with an evaluation that is not
invertible, and there is no dual pair with the two objects exchanged. -/
theorem dualPair_constTop_constBot_one_sided :
    (∃ P : (LocallyDiscrete.monoidalBicategory (Bool ⥤ Bool)).DualPair,
        P.left = ⟨constTop⟩ ∧ P.right = ⟨constBot⟩) ∧
      ¬ ∃ Q : (LocallyDiscrete.monoidalBicategory (Bool ⥤ Bool)).DualPair,
        Q.left = ⟨constBot⟩ ∧ Q.right = ⟨constTop⟩ := by
  refine ⟨⟨ofExactPairing _ constBot constTop, rfl, rfl⟩, ?_⟩
  rintro ⟨⟨l, r, e, c, α, β⟩, hl, hr⟩
  dsimp only at hl hr
  subst hl hr
  have h : (constBot ⋙ constTop) ⟶ 𝟭 Bool := e.as
  exact absurd (leOfHom (h.app false)) (by decide)

end Sides

section CuspData

open BraidedHomomorphismAxiomsSanity in
/-- The cusp isomorphisms are data, subject to no equation: in the delooping of `ℤ/2`, where
both zigzags are the only 1-cell, any two permutations `a`, `b` are the cusp isomorphisms of a
dual pair. So `a = b = swap` gives cusps that are no identities, and `a ≠ b` is allowed. -/
theorem exists_dualPair_deloop (a b : Equiv.Perm Bool) :
    ∃ P : monoidalOne.DualPair,
      (P.cuspLeft.hom : Equiv.Perm Bool) = a ∧ (P.cuspRight.hom : Equiv.Perm Bool) = b :=
  ⟨⟨pt, pt, SingleObj.star _, SingleObj.star _, isoOf a, isoOf b⟩, rfl, rfl⟩

open ChaoticSymmetric in
/-- The monoidal bicategory with one object, the natural numbers as 1-cells and one 2-cell
between any two of them. -/
def monoidalChaotic : MonoidalBicategory (MonoidalSingleObj (ChaoticMonoid ℕ)) where
  toTensorAssociator := assoc (fun x y => x * y) 1
  pentagonator := ChaoticSymmetric.pentagonator _ _
  associahedron := ChaoticSymmetric.associahedron _ _
  tensorUnit := ChaoticSymmetric.unit _ _
  twoUnitors := ChaoticSymmetric.twoUnitors _ _
  unitPrism₂ := fun _ _ _ => twoCell_eq _ _
  unitPrism₃ := fun _ _ _ => twoCell_eq _ _

open ChaoticSymmetric in
/-- The cusps are isomorphisms and not equalities of 1-cells: with evaluation `2` and
coevaluation `3` both zigzags are `6`, isomorphic to the identity `1`. -/
theorem exists_dualPair_cuspPath_ne_id :
    ∃ (B : Type) (_ : Bicategory.{0, 0} B) (M : MonoidalBicategory B) (P : M.DualPair),
      M.leftCuspPath P.ev P.coev ≠ 𝟙 P.left ∧ M.rightCuspPath P.ev P.coev ≠ 𝟙 P.right := by
  refine ⟨_, _, monoidalChaotic, ⟨MonoidalSingleObj.star _, MonoidalSingleObj.star _, cell 2,
    cell 3, twoCellIso _ _, twoCellIso _ _⟩, fun h => ?_, fun h => ?_⟩
  · exact absurd (show 1 * (1 * 3 * (1 * (2 * 1 * 1))) = 1 from congrArg elt h) (by decide)
  · exact absurd (show 1 * (3 * 1 * (1 * (1 * 2 * 1))) = 1 from congrArg elt h) (by decide)

end CuspData

end CategoryTheory.Bicategory.DualPairDefsSanity
