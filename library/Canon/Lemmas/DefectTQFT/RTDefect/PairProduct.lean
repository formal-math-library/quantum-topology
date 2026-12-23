import Canon.TensorCat.ProdTwist
import Canon.Lemmas.CategoryTheory.MatMonoidal.Embedding
import Canon.Lemmas.CategoryTheory.MatMonoidal.Twist
import Canon.Lemmas.TensorCat.DeligneProductBox
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Lemmas.TensorCat.RevBraided
import Canon.Lemmas.DeligneProduct.LinearProductMap

/-!
# Duals and twists on the pairs of two ribbon categories

In the linear product of `C` and `D` with the reversed braiding the dual of a pair is the pair of
the duals, and `(X, Y) ↦ θ_X ⊗ θ'_Y⁻¹` is a twist on the completion under direct sums.
-/

open CategoryTheory MonoidalCategory
open TensorCat (DeligneProduct LinearProduct RevBraided IsTwist IsProdTwist)

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]

section Rigid

variable [RightRigidCategory C] [RightRigidCategory D]

/-- The dual of a pair is the pair of the duals. -/
@[instance_reducible]
def pairExactPairing (p : LinearProduct k C (RevBraided D)) :
    ExactPairing p ((p.1ᘁ, p.2ᘁ) : LinearProduct k C (RevBraided D)) where
  coevaluation' := LinearProduct.homMk (p := 𝟙_ (LinearProduct k C (RevBraided D)))
    (q := p ⊗ ((p.1ᘁ, p.2ᘁ) : LinearProduct k C (RevBraided D))) (η_ p.1 p.1ᘁ) (η_ p.2 p.2ᘁ)
  evaluation' := LinearProduct.homMk
    (p := ((p.1ᘁ, p.2ᘁ) : LinearProduct k C (RevBraided D)) ⊗ p)
    (q := 𝟙_ (LinearProduct k C (RevBraided D))) (ε_ p.1 p.1ᘁ) (ε_ p.2 p.2ᘁ)
  coevaluation_evaluation' :=
    congrArg₂ (LinearProduct.homMk
        (p := ((p.1ᘁ, p.2ᘁ) : LinearProduct k C (RevBraided D)) ⊗
          𝟙_ (LinearProduct k C (RevBraided D)))
        (q := 𝟙_ (LinearProduct k C (RevBraided D)) ⊗
          ((p.1ᘁ, p.2ᘁ) : LinearProduct k C (RevBraided D))))
      (show (𝟙 (p.1ᘁ : C) ⊗ₘ η_ p.1 p.1ᘁ) ≫ (α_ (p.1ᘁ : C) p.1 p.1ᘁ).inv ≫
          (ε_ p.1 p.1ᘁ ⊗ₘ 𝟙 (p.1ᘁ : C)) = (ρ_ (p.1ᘁ : C)).hom ≫ (λ_ (p.1ᘁ : C)).inv by simp)
      (show (𝟙 (p.2ᘁ : RevBraided D) ⊗ₘ η_ p.2 p.2ᘁ) ≫ (α_ (p.2ᘁ : RevBraided D) p.2 p.2ᘁ).inv ≫
          (ε_ p.2 p.2ᘁ ⊗ₘ 𝟙 (p.2ᘁ : RevBraided D)) =
            (ρ_ (p.2ᘁ : RevBraided D)).hom ≫ (λ_ (p.2ᘁ : RevBraided D)).inv by simp)
  evaluation_coevaluation' :=
    congrArg₂ (LinearProduct.homMk (p := 𝟙_ (LinearProduct k C (RevBraided D)) ⊗ p)
        (q := p ⊗ 𝟙_ (LinearProduct k C (RevBraided D))))
      (show (η_ p.1 p.1ᘁ ⊗ₘ 𝟙 p.1) ≫ (α_ p.1 (p.1ᘁ : C) p.1).hom ≫
          (𝟙 p.1 ⊗ₘ ε_ p.1 p.1ᘁ) = (λ_ p.1).hom ≫ (ρ_ p.1).inv by simp)
      (show (η_ p.2 p.2ᘁ ⊗ₘ 𝟙 p.2) ≫ (α_ p.2 (p.2ᘁ : RevBraided D) p.2).hom ≫
          (𝟙 p.2 ⊗ₘ ε_ p.2 p.2ᘁ) = (λ_ p.2).hom ≫ (ρ_ p.2).inv by simp)

/-- The pairs have duals, componentwise. -/
@[instance_reducible]
def pairRightRigid : RightRigidCategory (LinearProduct k C (RevBraided D)) where
  rightDual p :=
    { rightDual := (p.1ᘁ, p.2ᘁ)
      exact := pairExactPairing p }

end Rigid

/-- The automorphism `θ_X ⊗ θ'_Y⁻¹` of the pairs. -/
def pairTwist (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 D ≅ 𝟭 D) :
    𝟭 (LinearProduct k C (RevBraided D)) ≅ 𝟭 (LinearProduct k C (RevBraided D)) :=
  NatIso.ofComponents
    (fun p => LinearProduct.isoMk (θ.app p.1) ((RevBraided.twist θ').app p.2))
    (fun {p q} s => by
      induction s using LinearProduct.hom_induction with
      | add s s' hs hs' =>
        simp only [Functor.id_map] at hs hs' ⊢
        rw [Preadditive.add_comp, Preadditive.comp_add, hs, hs']
      | homMk f g =>
        exact congrArg₂ (LinearProduct.homMk (p := p) (q := q)) (θ.hom.naturality f)
          ((RevBraided.twist θ').hom.naturality g))

variable [BraidedCategory C] [BraidedCategory D]

/-- The automorphism `θ ⊗ θ'⁻¹` is a twist on the sums of pairs. -/
theorem isTwist_pairTwist {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} (h : IsTwist θ) (h' : IsTwist θ') :
    IsTwist (Mat_.twist (pairTwist (k := k) θ θ')) :=
  Mat_.isTwist_twist fun p q =>
    congrArg₂ (LinearProduct.homMk (p := p ⊗ q) (q := p ⊗ q)) (h p.1 q.1)
      (h'.symm_reverseBraiding (C := D) p.2 q.2)

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory C] [BraidedCategory D] in
/-- On a pair the twist is the image of `(θ_X, θ'_Y⁻¹)`. -/
theorem isProdTwist_pairTwist (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 D ≅ 𝟭 D) :
    IsProdTwist (DeligneProduct.box k C (RevBraided D)) θ θ'.symm
      (Mat_.twist (pairTwist θ θ')) := fun X Y => by
  rw [Mat_.twist_hom_app]
  exact (DeligneProduct.box_map_eq_mono (k := k) (K := C) (L := RevBraided D)
    (Z := (X, Y)) (Z' := (X, Y)) (Prod.mkHom (θ.hom.app X) (θ'.symm.hom.app Y))).symm

end DefectTQFT.RTDefect

end
