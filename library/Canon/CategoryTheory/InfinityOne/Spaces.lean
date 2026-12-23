import Canon.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

def fullSubspace (S : SSet.{u}) (U : Set (π₀ S)) : S.Subcomplex :=
  sSup {A : S.Subcomplex | ∀ x ∈ A.obj (op ⦋0⦌), π₀.mk x ∈ U}

def connectedComponent (S : SSet.{u}) (c : π₀ S) : S.Subcomplex :=
  S.fullSubspace {c}

noncomputable def homSpace.map {D C : SSet.{u}} (F : D ⟶ C) (x y : D _⦋0⦌) :
    D.homSpace x y ⟶ C.homSpace (F.app _ x) (F.app _ y) := by
  have key (v : Δ[1] _⦋0⦌) : (lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app D) ≫ F =
      (ihom Δ[1]).map F ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app C := by
    rw [Category.assoc, ← ihom.ev_naturality, ← Category.assoc, lift_whiskerLeft,
      Category.id_comp, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
  exact pullback.map _ _ _ _ ((ihom Δ[1]).map F) (𝟙 _) (F ⊗ₘ F)
    (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst, key]
      · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd, key])
    (by simp only [Functor.id_obj, lift_map, const_comp, comp_lift, Category.id_comp])

def IsMonomorphismOfSpaces {S₀ S₁ : SSet.{u}} (f : S₀ ⟶ S₁) : Prop :=
  ∀ x y : S₀ _⦋0⦌, ∃ g : S₁.homSpace (f.app _ x) (f.app _ y) ⟶ S₀.homSpace x y,
    Nonempty (Homotopy (homSpace.map f x y ≫ g) (𝟙 _)) ∧
      Nonempty (Homotopy (g ≫ homSpace.map f x y) (𝟙 _))

def IsOneFullyFaithful {D C : SSet.{u}} (F : D ⟶ C) : Prop :=
  ∀ d₁ d₂ : D _⦋0⦌, IsMonomorphismOfSpaces (homSpace.map F d₁ d₂)

noncomputable def homSpace.edgeOf {X : SSet.{u}} {x y : X _⦋0⦌} (v : (X.homSpace x y) _⦋0⦌) :
    X _⦋1⦌ :=
  yonedaEquiv (lift (𝟙 Δ[1])
    (const ((pullback.fst _ _ : X.homSpace x y ⟶ _).app _ v)) ≫ (ihom.ev Δ[1]).app X)

def IsOneReplete {D C : SSet.{u}} (F : D ⟶ C) : Prop :=
  IsOneFullyFaithful F ∧ ∀ (d₁ d₂ : D _⦋0⦌) (v : (C.homSpace (F.app _ d₁) (F.app _ d₂)) _⦋0⦌),
    Nonempty (Edge.InvStruct (Edge.mk' (homSpace.edgeOf v))) →
      ∃ u : (D.homSpace d₁ d₂) _⦋0⦌, π₀.mk ((homSpace.map F d₁ d₂).app _ u) = π₀.mk v

end SSet
