import Canon.CategoryTheory.Monoidal.DualityDatum
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.Order.Fin.Basic

namespace CategoryTheory.MonoidalCategory.DualityDatum

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The link with Mathlib: the coevaluation and evaluation of a duality datum form an exact
pairing of `X` with `dual`. -/
@[reducible] def toExactPairing (D : DualityDatum C) : ExactPairing D.X D.dual where
  coevaluation' := D.coev
  evaluation' := D.ev
  coevaluation_evaluation' := by
    have h := D.zigzag_right
    rw [← cancel_epi (ρ_ D.dual).inv, ← cancel_mono (λ_ D.dual).hom]
    simpa using h
  evaluation_coevaluation' := by
    have h := D.zigzag_left
    rw [← cancel_epi (λ_ D.X).inv, ← cancel_mono (ρ_ D.X).hom]
    simpa using h

/-- The link with Mathlib, conversely: an exact pairing of `X` with `Y` is a duality datum with
these two objects, its coevaluation and its evaluation. -/
def ofExactPairing (X Y : C) [ExactPairing X Y] : DualityDatum C where
  X := X
  dual := Y
  coev := η_ X Y
  ev := ε_ X Y
  zigzag_left := by
    rw [ExactPairing.evaluation_coevaluation_assoc]
    simp
  zigzag_right := by
    rw [ExactPairing.coevaluation_evaluation_assoc]
    simp

/-- Passing to an exact pairing and back returns the duality datum. -/
theorem ofExactPairing_toExactPairing (D : DualityDatum C) :
    @ofExactPairing C _ _ D.X D.dual D.toExactPairing = D :=
  rfl

/-- The coevaluation of the exact pairing of a duality datum is its coevaluation. -/
theorem coevaluation_toExactPairing (D : DualityDatum C) :
    @ExactPairing.coevaluation C _ _ D.X D.dual D.toExactPairing = D.coev :=
  rfl

/-- The evaluation of the exact pairing of a duality datum is its evaluation. -/
theorem evaluation_toExactPairing (D : DualityDatum C) :
    @ExactPairing.evaluation C _ _ D.X D.dual D.toExactPairing = D.ev :=
  rfl

/-- A duality datum exhibits `dual` as a right dual of `X`. -/
theorem hasRightDual (D : DualityDatum C) : Nonempty (HasRightDual D.X) :=
  ⟨{ rightDual := D.dual, exact := D.toExactPairing }⟩

/-- A duality datum exhibits `X` as a left dual of `dual`. -/
theorem hasLeftDual (D : DualityDatum C) : Nonempty (HasLeftDual D.dual) :=
  ⟨{ leftDual := D.X, exact := D.toExactPairing }⟩

/-- Example: in every monoidal category the unit object is dual to itself, with the unitor
isomorphisms of the unit as coevaluation and evaluation. -/
def unit (C : Type u) [Category.{v} C] [MonoidalCategory C] : DualityDatum C where
  X := 𝟙_ C
  dual := 𝟙_ C
  coev := (λ_ (𝟙_ C)).inv
  ev := (λ_ (𝟙_ C)).hom
  zigzag_left := by monoidal_coherence
  zigzag_right := by monoidal_coherence

/-- Property: right duals are unique up to isomorphism. Two duality data with the same object
`X` have isomorphic duals. -/
theorem nonempty_dual_iso (D E : DualityDatum C) (h : D.X = E.X) : Nonempty (D.dual ≅ E.dual) := by
  obtain ⟨X, Y, c, e, h₁, h₂⟩ := D
  obtain ⟨X', Y', c', e', h₁', h₂'⟩ := E
  dsimp only at h
  subst h
  exact ⟨rightDualIso (DualityDatum.mk X Y c e h₁ h₂).toExactPairing
    (DualityDatum.mk X Y' c' e' h₁' h₂').toExactPairing⟩

end General

section Types

/-- In the category of types with the cartesian product, the object `X` of a duality datum has
at most one element: the first zigzag identity makes the identity of `X` a constant map. -/
theorem subsingleton_X_of_types (D : DualityDatum (Type u)) : Subsingleton D.X := by
  refine ⟨fun a b => ?_⟩
  have h := D.zigzag_left
  have ha := congrArg (fun f : D.X ⟶ D.X => f a) h
  have hb := congrArg (fun f : D.X ⟶ D.X => f b) h
  simp only [types_comp_apply, types_id_apply] at ha hb
  exact ha.symm.trans hb

/-- In the category of types with the cartesian product, the object `dual` of a duality datum
has at most one element, by the second zigzag identity. -/
theorem subsingleton_dual_of_types (D : DualityDatum (Type u)) : Subsingleton D.dual := by
  refine ⟨fun a b => ?_⟩
  have h := D.zigzag_right
  have ha := congrArg (fun f : D.dual ⟶ D.dual => f a) h
  have hb := congrArg (fun f : D.dual ⟶ D.dual => f b) h
  simp only [types_comp_apply, types_id_apply] at ha hb
  exact ha.symm.trans hb

/-- Non-example: the two-element type is the object `X` of no duality datum in the category of
types with the cartesian product. -/
theorem not_exists_X_eq_bool : ¬ ∃ D : DualityDatum Type, D.X = Bool := by
  rintro ⟨D, h⟩
  have hs := subsingleton_X_of_types D
  rw [h] at hs
  exact Bool.false_ne_true (Subsingleton.elim _ _)

/-- Non-example: the two-element type is the object `dual` of no duality datum in the category
of types with the cartesian product. -/
theorem not_exists_dual_eq_bool : ¬ ∃ D : DualityDatum Type, D.dual = Bool := by
  rintro ⟨D, h⟩
  have hs := subsingleton_dual_of_types D
  rw [h] at hs
  exact Bool.false_ne_true (Subsingleton.elim _ _)

end Types

section Endofunctors

attribute [local instance] endofunctorMonoidalCategory

/-- Two endofunctors of the poset `0 < 1`, seen as a category, are joined by at most one natural
transformation. -/
theorem subsingleton_hom_endoFinTwo (F G : Fin 2 ⥤ Fin 2) : Subsingleton (F ⟶ G) :=
  ⟨fun a b => by ext x; exact Subsingleton.elim _ _⟩

/-- Example in a monoidal category that is not symmetric: among the endofunctors of the poset
`0 < 1`, with composition as tensor product, the constant functor at `0` has the constant
functor at `1` as a right dual. Here a duality datum is an adjunction: `coev` is the unit
`i ≤ 1` and `ev` is the counit `0 ≤ i`. -/
def endoFinTwo : DualityDatum (Fin 2 ⥤ Fin 2) where
  X := (Functor.const (Fin 2)).obj 0
  dual := (Functor.const (Fin 2)).obj 1
  coev := { app := fun i => homOfLE (Fin.le_last i) }
  ev := { app := fun i => homOfLE (Fin.zero_le i) }
  zigzag_left := (subsingleton_hom_endoFinTwo _ _).elim _ _
  zigzag_right := (subsingleton_hom_endoFinTwo _ _).elim _ _

/-- The objects of `endoFinTwo`. -/
theorem endoFinTwo_X_dual :
    endoFinTwo.X = (Functor.const (Fin 2)).obj 0 ∧
      endoFinTwo.dual = (Functor.const (Fin 2)).obj 1 :=
  ⟨rfl, rfl⟩

/-- Non-example, and the difference between the two sides: the constant functor at `1` is the
dual in `endoFinTwo`, but it is the object `X` of no duality datum, because the evaluation would
have a component `1 ⟶ 0`. So the roles of `X` and `dual` cannot be exchanged. -/
theorem not_exists_X_eq_const_one :
    ¬ ∃ D : DualityDatum (Fin 2 ⥤ Fin 2), D.X = (Functor.const (Fin 2)).obj 1 := by
  rintro ⟨D, h⟩
  have hle : (D.X.obj (D.dual.obj 0)) ≤ 0 := leOfHom (D.ev.app 0)
  rw [h] at hle
  exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)

end Endofunctors

section VectorSpaces

variable (K : Type u) [Field K] (V : FGModuleCat.{u} K)

/-- Example: a finite-dimensional vector space `V` and its dual space `V*`, with the coevaluation
`K ⟶ V ⊗ V*` and the evaluation `V* ⊗ V ⟶ K` of linear algebra. -/
noncomputable def fgModule : DualityDatum (FGModuleCat.{u} K) :=
  ofExactPairing V (FGModuleCat.FGModuleCatDual K V)

/-- The object of `fgModule K V` is `V` and its dual is the dual space. -/
theorem fgModule_X_dual :
    (fgModule K V).X = V ∧ (fgModule K V).dual = FGModuleCat.FGModuleCatDual K V :=
  ⟨rfl, rfl⟩

/-- Value: the evaluation of `fgModule K V` sends `f ⊗ x` to `f x`. -/
theorem fgModule_ev_apply (f : Module.Dual K V) (x : V) :
    (fgModule K V).ev.hom (f ⊗ₜ[K] x) = f x :=
  FGModuleCat.FGModuleCatEvaluation_apply K V f x

/-- Value: the coevaluation of `fgModule K V` sends `1` to `∑ i, b i ⊗ b* i`, for the basis `b`
of `V` that Mathlib chooses and its dual basis. -/
theorem fgModule_coev_apply_one :
    (fgModule K V).coev.hom (1 : K) =
      ∑ i : Module.Basis.ofVectorSpaceIndex K V,
        (Module.Basis.ofVectorSpace K V) i ⊗ₜ[K] (Module.Basis.ofVectorSpace K V).coord i :=
  FGModuleCat.FGModuleCatCoevaluation_apply_one K V

end VectorSpaces

end CategoryTheory.MonoidalCategory.DualityDatum
