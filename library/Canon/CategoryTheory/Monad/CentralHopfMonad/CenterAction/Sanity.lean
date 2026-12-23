/-
Tests for the action of a half-braiding on a coend of a centralizer.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.CenterAction
import Canon.Lemmas.CategoryTheory.CentralMonad.GroupAlgebraExample
import Canon.Lemmas.CategoryTheory.CentralMonad.CentreIso
import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizer

/-!
# Tests for the action of a half-braiding

* It is the only morphism with its legs; a morphism intertwines two actions exactly if it is a
  morphism of the centre; it is unital at the leg of the unit object and a
  module structure for the central monad; at the unit of the centre it is `Z₀`.
* It gives the half-braiding back after a coevaluation, and every module structure on an object is
  the action of exactly one half-braiding.
* For the representations of the group of order two it sees the half-braiding, and it is unital
  for the regular representation, whose dimension is two.
-/

noncomputable section

namespace CategoryTheory.CenterActionSanity

open MonoidalCategory Limits Opposite CentralMonad

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable (Z : Centralizer C)

/-- The action of a half-braiding is the only morphism with its legs. -/
theorem existsUnique_centerAction (M : Center C) :
    ∃! r : Z.functor.obj M.1 ⟶ M.1, ∀ Y : C,
      Z.ι M.1 Y ≫ r =
        (α_ (Yᘁ : C) M.1 Y).hom ≫ (Yᘁ : C) ◁ (M.2.β Y).hom ≫ (α_ (Yᘁ : C) Y M.1).inv ≫
          ε_ Y (Yᘁ : C) ▷ M.1 ≫ (λ_ M.1).hom :=
  ⟨Z.centerAction M, Z.ι_centerAction M, fun _ hr =>
    Z.hom_ext fun Y => (hr Y).trans (Z.ι_centerAction M Y).symm⟩

/-- The action at the monoidal unit of the centre has the evaluations as legs. -/
theorem centerAction_unit_legs (Y : C) :
    Z.ι (𝟙_ C) Y ≫ Z.centerAction (𝟙_ (Center C)) =
      (ρ_ (Yᘁ : C)).hom ▷ Y ≫ ε_ Y (Yᘁ : C) := by
  have h := Z.ι_centerAction (𝟙_ (Center C)) Y
  dsimp only [Center.tensorUnit_fst, Center.tensorUnit_β] at h
  refine h.trans ?_
  dsimp
  monoidal

/-- The legs of the action are also the inverse half-braiding at the dual object followed by the
evaluation: this reading of `r_σ` is not another convention. -/
theorem centerAction_inverse_legs (M : Center C) (Y : C) :
    Z.ι M.1 Y ≫ Z.centerAction M =
      (M.2.β (Yᘁ : C)).inv ▷ Y ≫ (α_ M.1 (Yᘁ : C) Y).hom ≫ M.1 ◁ ε_ Y (Yᘁ : C) ≫
        (ρ_ M.1).hom := by
  have h := M.2.naturality (ε_ Y (Yᘁ : C))
  have hu : (M.2.β (𝟙_ C)).hom = (ρ_ M.1).hom ≫ (λ_ M.1).inv := by
    have e := congrArg Center.Hom.f (braiding_tensorUnit_right M)
    rw [Center.comp_f, Center.rightUnitor_hom_f, Center.leftUnitor_inv_f] at e
    exact e
  rw [M.2.monoidal, hu] at h
  have h' := congrArg (· ≫ (λ_ M.1).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
  rw [Z.ι_centerAction, h']
  simp

/-- The action recovers the half-braiding at every object. -/
theorem centerAction_injective {V : C} (b b' : HalfBraiding V)
    (h : Z.centerAction ⟨V, b⟩ = Z.centerAction ⟨V, b'⟩) (Y : C) : b.β Y = b'.β Y := by
  refine Iso.ext ?_
  rw [← Z.bend_centerAction ⟨V, b⟩ Y, ← Z.bend_centerAction ⟨V, b'⟩ Y]
  exact congrArg (fun r => bend (fun Y => Z.leg V Y ≫ r) Y) h

/-- The correspondence of the source sends the action back to the half-braiding: a coevaluation
followed by the action at the leg is `σ_Y`. -/
theorem centerAction_recovers (M : Center C) (Y : C) :
    (λ_ (M.1 ⊗ Y)).inv ≫ η_ Y (Yᘁ : C) ▷ (M.1 ⊗ Y) ≫ (α_ Y (Yᘁ : C) (M.1 ⊗ Y)).hom ≫
        Y ◁ ((α_ (Yᘁ : C) M.1 Y).inv ≫ Z.ι M.1 Y ≫ Z.centerAction M) =
      (M.2.β Y).hom := by
  rw [← Z.bend_centerAction M Y]
  simp [bend, tensorLeftHomEquiv, Centralizer.leg]

/-- The counit of every structure is the action at the monoidal unit of the centre. -/
theorem centerAction_unit {Z : Centralizer C} (s : Z.Structure) :
    Z.centerAction (𝟙_ (Center C)) = s.ε :=
  Z.hom_ext fun Y => (centerAction_unit_legs Z Y).trans (s.ι_ε Y).symm

/-- The actions are natural in the object of the centre. -/
theorem centerAction_natural {M N : Center C} (f : M ⟶ N) :
    Z.functor.map f.f ≫ Z.centerAction N = Z.centerAction M ≫ f.f := by
  show Z.map f.f ≫ _ = _
  rw [Z.centerAction_eq, Z.centerAction_eq, Centralizer.map_eq]
  exact (map_comp_actionOfBraiding_iff _ M.2 N.2 f.f).2 f.comm

/-- A morphism intertwines the actions exactly if it commutes with the half-braidings, so the
linear maps between the modules of the actions are the morphisms of the centre. -/
theorem centerAction_natural_iff {M N : Center C} (f : M.1 ⟶ N.1) :
    Z.functor.map f ≫ Z.centerAction N = Z.centerAction M ≫ f ↔ ∃ g : M ⟶ N, g.f = f := by
  refine ⟨fun h => ?_, fun ⟨g, hg⟩ => hg ▸ centerAction_natural Z g⟩
  change Z.map f ≫ _ = _ at h
  rw [Z.centerAction_eq, Z.centerAction_eq, Centralizer.map_eq] at h
  exact ⟨⟨f, (map_comp_actionOfBraiding_iff _ M.2 N.2 f).1 h⟩, rfl⟩

end General

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
variable {Z : Centralizer C} (s : Z.Structure)

/-- The action of a half-braiding makes `M` a module: it is unital and associative. -/
theorem centerAction_module (M : Center C) :
    s.η.app M.1 ≫ Z.centerAction M = 𝟙 _ ∧
      s.μ.app M.1 ≫ Z.centerAction M =
        Z.functor.map (Z.centerAction M) ≫ Z.centerAction M := by
  show _ ∧ s.μ.app M.1 ≫ _ = Z.map (Z.centerAction M) ≫ _
  rw [s.η_app, Z.centerAction_eq, s.μ_app, Centralizer.map_eq]
  exact ⟨ι_actionOfBraiding _ M.2, actionOfBraiding_assoc _ M.2⟩

/-- The action is monoidal: on a tensor product of the centre it is `Z₂` followed by the two
actions. -/
theorem centerAction_tensor (M N : Center C) :
    Z.centerAction (M ⊗ N) = s.δ M.1 N.1 ≫ (Z.centerAction M ⊗ₘ Z.centerAction N) := by
  rw [s.δ_eq, Z.centerAction_eq, Z.centerAction_eq, Z.centerAction_eq]
  exact actionOfBraiding_tensor _ M N _ (fun X => u_comul _ M.1 N.1 X)

/-- Every unital associative action on `V` is the action of exactly one half-braiding on `V`. -/
theorem existsUnique_halfBraiding (V : C) (r : Z.functor.obj V ⟶ V)
    (h₁ : s.η.app V ≫ r = 𝟙 V) (h₂ : s.μ.app V ≫ r = Z.functor.map r ≫ r) :
    ∃! b : HalfBraiding V, Z.centerAction ⟨V, b⟩ = r := by
  rw [s.η_app] at h₁
  rw [s.μ_app] at h₂
  change _ = Z.map r ≫ r at h₂
  rw [Centralizer.map_eq] at h₂
  let b₀ : HalfBraiding V := halfBraidingOfAction Z.conjCoend r h₁ h₂.symm
  have hb₀ : Z.centerAction ⟨V, b₀⟩ = r :=
    (Z.centerAction_eq ⟨V, b₀⟩).trans (actionOfBraiding_eq Z.conjCoend fun _ => rfl)
  exact ⟨b₀, hb₀, fun b hb => CenterInduction.halfBraiding_ext fun Y =>
    congrArg Iso.hom (centerAction_injective Z b b₀ (hb.trans hb₀.symm) Y)⟩

/-- The action followed after the leg at the unit object is the identity. -/
theorem centerAction_unit_leg (Z : Centralizer C) (M : Center C) :
    (ρ_ M.1).inv ≫ ((λ_ M.1).inv ≫ (rightDualUnitIso C).inv ▷ M.1) ▷ 𝟙_ C ≫
      Z.ι M.1 (𝟙_ C) ≫ Z.centerAction M = 𝟙 M.1 := by
  have h := (centerAction_module Z.centralStructure M).1
  rw [Z.centralStructure.η_eq] at h
  simp only [Category.assoc] at h
  exact h

end Rigid

section GroupAlgebra

open Hopf Hopf.DoubleCenter GroupAlgebraExample

attribute [local instance] rigid

/-- A morphism that a dual pairing does not see is the identity. -/
theorem eq_id_of_whisker_evaluation {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {X : C} (f : X ⟶ X) (h : (Xᘁ : C) ◁ f ≫ ε_ X Xᘁ = ε_ X Xᘁ) :
    f = 𝟙 X := by
  have h1 : (tensorLeftHomEquiv X X Xᘁ (𝟙_ C)).symm (f ≫ (ρ_ X).inv) =
      (tensorLeftHomEquiv X X Xᘁ (𝟙_ C)).symm ((ρ_ X).inv) := by
    simp [tensorLeftHomEquiv]
    rw [reassoc_of% h]
  exact (cancel_mono (ρ_ X).inv).1 (((Equiv.injective _) h1).trans (Category.id_comp _).symm)

/-- The action of a half-braiding depends on it: with the generator as half-braiding the unit
object has another action than with the trivial one. -/
theorem centerAction_signUnit :
    sample.centerAction signUnit ≠ sample.centerAction (𝟙_ (Center R)) := by
  intro h
  let X : R := MonoidalOpposite.mop (FDRep.regCoord ℚ H)
  have h1 := congrArg (sample.ι (𝟙_ R) X ≫ ·) h
  erw [sample.ι_centerAction signUnit X, sample.ι_centerAction (𝟙_ (Center R)) X] at h1
  refine signIso_regular_ne (eq_id_of_whisker_evaluation _ ?_)
  simp only [Center.tensorUnit_β, signUnit] at h1
  change _ = (α_ (Xᘁ : R) (𝟙_ R) X).hom ≫ _ ◁ ((λ_ X).hom ≫ (ρ_ X).inv) ≫
    (α_ (Xᘁ : R) X (𝟙_ R)).inv ≫ ε_ X Xᘁ ▷ (𝟙_ R) ≫ (λ_ (𝟙_ R)).hom at h1
  simpa [cancel_epi, unitors_equal] using h1

/-- The action of the flip on the regular representation is unital. -/
theorem centerAction_regularSwap :
    (ρ_ regular).inv ≫ ((λ_ regular).inv ≫ (rightDualUnitIso R).inv ▷ regular) ▷ 𝟙_ R ≫
      sample.ι regular (𝟙_ R) ≫ sample.centerAction regularSwap = 𝟙 regular :=
  centerAction_unit_leg sample regularSwap

end GroupAlgebra

end CategoryTheory.CenterActionSanity

end
