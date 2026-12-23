/-
The ball of a pillow with one colour.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.PillowBallExists
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.System

/-!
# The ball of a pillow with one colour

A pillow puts two opposite tetrahedra on the face of a tetrahedron.  For one colour of the faces
and any three coupons the drawing of the pillow is the partial trace of the product of the two
new coupons, so the pillow has a ball as soon as this partial trace is a multiple of the
identity.

## Main definitions

* `FieldTheoryResults.Orbifold.HasColouredPillow hθ X σ g r`: the existence of the ball.

## Main results

* `FieldTheoryResults.Orbifold.hasColouredPillow_of_partialTrace`: the ball.
-/

open CategoryTheory MonoidalCategory TensorCat RibbonGraphB DGGPR
open DefectTQFT DefectTQFT.Pillow
open DefectTQFT.SurgeryHQFT (exists_straight_diagram)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] {k : Type w} [Semiring k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)

/-- **A tetrahedron has a pillow ball with one colour**: it is positive as `σ` says, in the pillow
the lower one of the two new tetrahedra has the other sign; the coupons are `g 0` at the
tetrahedron and `g 1`, `g 2` at the two new ones; the drawing of the pillow is `r` times that of
the tetrahedron. -/
def HasColouredPillow (X : C) (σ : Bool) (g : Fin 3 → (X ⊗ X ⟶ X ⊗ X)) (r : k) : Prop :=
  ∃ (l : ℕ) (M : ModelBall C Bool l) (plain : Fin (M.system false).card)
    (split : Fin 3 ≃ Fin (M.system true).card),
    M.PillowCoordinates plain split ∧ (M.system false).positive plain = σ ∧
    (∀ t, (M.system true).positive (split t) = xor σ (decide (t = 1))) ∧
    M.data false = constData X (fun _ => g 0) ∧
    M.data true = constData X (fun t => g (split.symm t)) ∧
    (M.drawing true).presentedVal hθ M.isCentred_bottom M.isCentred_top =
      r • (M.drawing false).presentedVal hθ M.isCentred_bottom M.isCentred_top

/-- **The ball of a pillow** from the partial trace of its two new coupons. -/
theorem hasColouredPillow_of_partialTrace {X : C} (σ : Bool) (g : Fin 3 → (X ⊗ X ⟶ X ⊗ X)) {r : k}
    (hrel : @Pivotal.leftPartialTrace C _ _ X (Xᘁ : C) _ (twistedPairing θ X) X X
      (g (layer (!σ)) ≫ g (layer σ)) = r • 𝟙 X) :
    HasColouredPillow hθ X σ g r := by
  let d₀ : (onBall (!σ) plain).DualData C :=
    constData (T := onBall (!σ) plain) X fun _ => g 0
  let d₁ : (onBall (!σ) split).DualData C := constData (T := onBall (!σ) split) X g
  have hcol : ∀ j, arcColour (!σ) d₁ j = X := fun j => by fin_cases j <;> rfl
  obtain ⟨D₀, hD₀, hD₀'⟩ := exists_straight_diagram X
  obtain ⟨D₁, hD₁⟩ := Pillow.exists_diagram (col := pillowColouring (!σ) d₁) (hcol 0) (hcol 4)
  refine ⟨4, model (!σ) d₀ d₁ X rfl (hcol 0) (hcol 4) (fun _ => rfl) (fun _ => rfl) rfl D₀ D₁
    hD₀ hD₀' hD₁, (0 : Fin 1), Equiv.refl (Fin 3), pillowCoordinates_model (!σ) d₀ d₁ X rfl
      (hcol 0) (hcol 4) (fun _ => rfl) (fun _ => rfl) rfl D₀ D₁ hD₀ hD₀' hD₁, ?_, ?_, rfl, rfl, ?_⟩
  · show xor (!σ) true = σ
    cases σ <;> rfl
  · intro t
    show xor (!σ) (decide (t ≠ 1)) = xor σ (decide (t = 1))
    cases σ <;> simp
  show D₁.presentedVal hθ (isCentred_axisBoundary X) (isCentred_axisBoundary X) =
    _ • D₀.presentedVal hθ (isCentred_axisBoundary X) (isCentred_axisBoundary X)
  rw [presentedVal_straight hθ X D₀ hD₀, presentedVal_pillow hθ (hcol 0) (hcol 4) hD₁]
  have key : ∀ {E A B : C} (p : E = A) (q : B = E) (T : A ⟶ B) (a : k),
      T = a • eqToHom (p.symm.trans q.symm) → eqToHom p ≫ T ≫ eqToHom q = a • 𝟙 E := by
    rintro E A B rfl rfl T a rfl
    simp
  refine key _ _ _ _ ?_
  cases σ
  all_goals
    rw [show lowerMap (pillowColouring _ d₁) = g (layer _) from
        (Category.id_comp _).trans (Category.comp_id _),
      show upperMap (pillowColouring _ d₁) = g (layer _) from
        (Category.id_comp _).trans (Category.comp_id _)]
    exact hrel

end FieldTheoryResults.Orbifold

end
