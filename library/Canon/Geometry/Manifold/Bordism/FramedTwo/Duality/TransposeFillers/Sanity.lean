import Canon.Geometry.Manifold.Bordism.FramedTwo.Duality.TransposeFillers
import Canon.Lemmas.ComplementaryLemmas.IntegerCells
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

open CategoryTheory Bicategory

namespace TransposeFillersSanity

section Integers

open ComplementaryLemmas.IntegerCells

variable {X₀ X₀' X₁ X₁' : Obj} {cap₀ : U.unit ⟶ S.tensorObj X₀' X₀}
  {cup₀ : S.tensorObj X₀' X₀ ⟶ U.unit} {cap₁ : U.unit ⟶ S.tensorObj X₁' X₁}
  {cup₁ : S.tensorObj X₁' X₁ ⟶ U.unit} {f : X₀ ⟶ X₁} {s : X₀' ⟶ X₁'}
  (F : TransposeFillers β U cap₀ cup₀ cap₁ cup₁ f s)

/-- With integers as 2-cells, `ε` is the product of the 2-cell at one elbow and of the cusp of the
first theory. -/
theorem val_counit : val F.counit = val F.cup * val F.cusp₀ := by
  change 1 * (1 * (1 * (1 * ((1 * (val F.cup * 1)) * (1 * 1))))) * val F.cusp₀ = _
  simp only [one_mul, mul_one]

/-- With integers as 2-cells, `η` is the product of the 2-cell at the other elbow and of the cusp of
the second theory. -/
theorem val_unit : val F.unit = val F.cap * val F.cusp₁ := by
  change val F.cusp₁ * (((val F.cap * 1) * 1) * (1 * (1 * (1 * 1)))) = _
  simp only [mul_one]
  exact mul_comm _ _

/-- With integers as 2-cells, `η` and `ε` are the unit and the counit of an adjunction exactly when
the product of all four 2-cells is `1`. -/
theorem adjunction_iff :
    (∃ A : β.transpose U cap₀ cup₁ s ⊣ f, A.unit = F.unit ∧ A.counit = F.counit) ↔
      val F.cup * val F.cusp₀ * (val F.cap * val F.cusp₁) = 1 := by
  have hl : val (leftZigzag F.unit F.counit) = val F.unit * val F.counit := by
    change val F.unit * (1 * val F.counit) = _
    rw [one_mul]
  have hr : val (rightZigzag F.unit F.counit) = val F.unit * val F.counit := by
    change val F.unit * (1 * val F.counit) = _
    rw [one_mul]
  rw [← val_counit, ← val_unit, mul_comm]
  constructor
  · rintro ⟨A, hu, hc⟩
    rw [← hl, ← hu, ← hc, A.left_triangle]
    rfl
  · intro h
    exact ⟨⟨F.unit, F.counit, hom₂_ext (hl.trans h), hom₂_ext (hr.trans h)⟩, rfl, rfl⟩

end Integers

section Duals

open MonoidalCategory

universe v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]

/-- With identities as 2-cells, the value of a transformation at the positive point is invertible,
and its transpose is the inverse. -/
theorem inverse {X₀ X₀' X₁ X₁' : LocallyDiscrete V}
    {cap₀ : (LocallyDiscrete.tensorUnit V).unit ⟶
      (LocallyDiscrete.tensorAssociator V).tensorObj X₀' X₀}
    {cup₀ : (LocallyDiscrete.tensorAssociator V).tensorObj X₀' X₀ ⟶
      (LocallyDiscrete.tensorUnit V).unit}
    {cap₁ : (LocallyDiscrete.tensorUnit V).unit ⟶
      (LocallyDiscrete.tensorAssociator V).tensorObj X₁' X₁}
    {cup₁ : (LocallyDiscrete.tensorAssociator V).tensorObj X₁' X₁ ⟶
      (LocallyDiscrete.tensorUnit V).unit} {f : X₀ ⟶ X₁} {s : X₀' ⟶ X₁'}
    (F : TransposeFillers (LocallyDiscrete.braiding V) (LocallyDiscrete.tensorUnit V)
      cap₀ cup₀ cap₁ cup₁ f s) :
    f ≫ (LocallyDiscrete.braiding V).transpose (LocallyDiscrete.tensorUnit V) cap₀ cup₁ s = 𝟙 X₀ ∧
      (LocallyDiscrete.braiding V).transpose (LocallyDiscrete.tensorUnit V) cap₀ cup₁ s ≫ f =
        𝟙 X₁ :=
  ⟨LocallyDiscrete.eq_of_hom F.counit, (LocallyDiscrete.eq_of_hom F.unit).symm⟩

/-- The elbow that starts at the empty set, for an object `X` with dual `Y`. -/
def cap (Y X : V) [ExactPairing Y X] : (LocallyDiscrete.tensorUnit V).unit ⟶
    (LocallyDiscrete.tensorAssociator V).tensorObj ⟨Y⟩ ⟨X⟩ := ⟨η_ Y X⟩

/-- The elbow that ends in the empty set, for an object `X` with dual `Y`. -/
def cup (Y X : V) [ExactPairing Y X] : (LocallyDiscrete.tensorAssociator V).tensorObj ⟨Y⟩ ⟨X⟩ ⟶
    (LocallyDiscrete.tensorUnit V).unit :=
  ⟨(β_ Y X).hom ≫ ε_ Y X⟩

/-- The transpose of the identity of the dual of `X` is the identity of `X`. -/
theorem transpose_id (Y X : V) [ExactPairing Y X] :
    (LocallyDiscrete.braiding V).transpose (LocallyDiscrete.tensorUnit V) (cap Y X) (cup Y X)
      (𝟙 (⟨Y⟩ : LocallyDiscrete V)) = 𝟙 (⟨X⟩ : LocallyDiscrete V) := by
  refine congrArg Discrete.mk (show (λ_ X).inv ≫ (η_ Y X ⊗ₘ 𝟙 X) ≫ (α_ Y X X).hom ≫
    (𝟙 Y ⊗ₘ (β_ X X).hom) ≫ (α_ Y X X).inv ≫ (((β_ Y X).hom ≫ ε_ Y X) ⊗ₘ 𝟙 X) ≫ (λ_ X).hom =
      𝟙 X from ?_)
  have h := BraidedCategory.hexagon_reverse Y X X
  have h2 := BraidedCategory.braiding_naturality_left (η_ Y X) X
  have h3 := ExactPairing.coevaluation_evaluation Y X
  simp only [tensorHom_id, id_tensorHom, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← reassoc_of% h, Iso.hom_inv_id_assoc, reassoc_of% h2, reassoc_of% h3]
  simp

/-- A morphism that respects the elbows is the value of a transformation at the positive point. -/
def fillers (Y : V) {X X' : V} [ExactPairing Y X] [ExactPairing Y X'] (f : X ⟶ X')
    (h : η_ Y X' = η_ Y X ≫ Y ◁ f) (h' : f ▷ Y ≫ ε_ Y X' = ε_ Y X) :
    TransposeFillers (LocallyDiscrete.braiding V) (LocallyDiscrete.tensorUnit V) (cap Y X) (cup Y X)
      (cap Y X') (cup Y X') ⟨f⟩ (𝟙 (⟨Y⟩ : LocallyDiscrete V)) where
  cup := (LocallyDiscrete.isoOfEq (by
    show (𝟙 Y ⊗ₘ f) ≫ (β_ Y X').hom ≫ ε_ Y X' = (β_ Y X).hom ≫ ε_ Y X
    rw [← h', id_tensorHom, BraidedCategory.braiding_naturality_right_assoc])).hom
  cap := (LocallyDiscrete.isoOfEq (by
    show η_ Y X' = η_ Y X ≫ (𝟙 Y ⊗ₘ f)
    rw [h, id_tensorHom])).hom
  cusp₀ := eqToHom (transpose_id Y X)
  cusp₁ := eqToHom (transpose_id Y X').symm

/-- The identity of the theory with the value `ℚ²` at the negative point. -/
noncomputable def planeFillers :=
  fillers (FGModuleCat.of ℚ (Fin 2 → ℚ))
    (𝟙 (FGModuleCat.FGModuleCatDual ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)))) (by simp) (by simp)

/-- The zero map of `ℚ²` is not the value of a transformation. -/
theorem isEmpty_zero {Y Y' : LocallyDiscrete (ModuleCat.{0} ℚ)} (cap₀ cup₀ cap₁ cup₁)
    (s : Y ⟶ Y') :
    IsEmpty (TransposeFillers (LocallyDiscrete.braiding (ModuleCat.{0} ℚ))
      (LocallyDiscrete.tensorUnit (ModuleCat.{0} ℚ)) cap₀ cup₀ cap₁ cup₁
      (⟨0⟩ : (⟨ModuleCat.of ℚ (Fin 2 → ℚ)⟩ : LocallyDiscrete (ModuleCat.{0} ℚ)) ⟶
        ⟨ModuleCat.of ℚ (Fin 2 → ℚ)⟩) s) := by
  refine ⟨fun F => ?_⟩
  have h : 0 = 𝟙 (ModuleCat.of ℚ (Fin 2 → ℚ)) :=
    Limits.zero_comp.symm.trans (congrArg Discrete.as (inverse F).1)
  have h' := congrArg (fun g : ModuleCat.of ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of ℚ (Fin 2 → ℚ) =>
    (g.hom (fun _ => 1 : Fin 2 → ℚ) : Fin 2 → ℚ) 0) h
  exact zero_ne_one h'

end Duals

end TransposeFillersSanity
