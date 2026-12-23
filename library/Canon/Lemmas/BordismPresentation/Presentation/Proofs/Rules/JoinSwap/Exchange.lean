/-
Two components exchanged before they are joined.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.JoinSwap.Ends

/-!
# Components exchanged and joined

Let `x : 1 ⟶ a`, `e : a ⟶ 1` and a scalar on `a` absorbed by the row `t` exchange with the row
`r` by `E`.  Then exchanging the components `x ≫ r ≫ e` and `x ≫ t ≫ e` before joining them is
joining them and then `E`; and the same for splitting.

## Main results

* `BordismPresentation.ScalarSlide.endUnitBraiding_join`, `split_endUnitBraiding`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.BicatSquare Canon.SymmetricMonoidalBicategoryData
open Canon.SymmetricMonoidalBicategory (endUnitBraiding)

noncomputable section

namespace BordismPresentation.ScalarSlide

variable {M : Type u} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M]
  {a : M} {x : (unit : M) ⟶ a} {e : a ⟶ (unit : M)} {r t : a ⟶ a} (E : r ≫ t ≅ t ≫ r)

/-- The braiding as a slide of a scalar. -/
private theorem endUnitBraiding_eq :
    (endUnitBraiding (x ≫ r ≫ e) (x ≫ t ≫ e)).hom =
      (x ≫ r ≫ e) ◁ (scalarUnit (x ≫ t ≫ e)).inv ≫
        (BicatSquare.comp (scalarSlide (x ≫ t ≫ e) x)
          (BicatSquare.comp (scalarSlide (x ≫ t ≫ e) r) (scalarSlide (x ≫ t ≫ e) e))).hom ≫
        (scalarUnit (x ≫ t ≫ e)).hom ▷ (x ≫ r ≫ e) := by
  have h := isCompatible_scalarSlide_unit (x ≫ t ≫ e) (x ≫ r ≫ e)
  rw [scalarSlide_comp, scalarSlide_comp] at h
  simp only [IsCompatible] at h
  rw [← h, whiskerLeft_inv_hom_assoc]

/-- **Exchanged before a join is joined and changed by the exchange of the rows.** -/
theorem endUnitBraiding_join (ν : 𝟙 (unit : M) ⟶ x ≫ e) (μ : e ≫ x ⟶ 𝟙 a)
    (hz : rightZigzag ν μ = (ρ_ e).hom ≫ (λ_ e).inv)
    (Ω : scalar (x ≫ t ≫ e) a ⟶ t)
    (hrow : r ◁ Ω ≫ E.hom = (scalarSlide (x ≫ t ≫ e) r).hom ≫ Ω ▷ r)
    (hΩ : x ◁ Ω = (scalarSlide (x ≫ t ≫ e) x).hom ≫ (scalarUnit (x ≫ t ≫ e)).hom ▷ x ≫
      (𝟙 _ ⊗≫ (x ≫ t) ◁ μ ⊗≫ 𝟙 (x ≫ t))) :
    (endUnitBraiding (x ≫ r ≫ e) (x ≫ t ≫ e)).hom ≫
        (𝟙 _ ⊗≫ (x ≫ t) ◁ μ ▷ (r ≫ e) ⊗≫ 𝟙 (x ≫ (t ≫ r) ≫ e)) =
      (𝟙 _ ⊗≫ (x ≫ r) ◁ μ ▷ (t ≫ e) ⊗≫ 𝟙 (x ≫ (r ≫ t) ≫ e)) ≫ x ◁ E.hom ▷ e := by
  have hend := absorb_counit ν μ hz Ω hΩ
  rw [endUnitBraiding_eq]
  generalize scalarUnit (x ≫ t ≫ e) = ξ at hΩ hend ⊢
  generalize scalarSlide (x ≫ t ≫ e) x = σ at hΩ ⊢
  generalize scalarSlide (x ≫ t ≫ e) r = ρ' at hrow ⊢
  generalize scalarSlide (x ≫ t ≫ e) e = τ at hend ⊢
  generalize scalar (x ≫ t ≫ e) a = S' at σ ρ' τ Ω hrow hΩ hend ⊢
  generalize scalar (x ≫ t ≫ e) (unit : M) = S at ξ σ τ hΩ hend ⊢
  dsimp [BicatSquare.comp, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (x ≫ r ≫ e) ◁ ξ.inv ⊗≫ (x ≫ r) ◁ τ.hom ⊗≫ x ◁ ρ'.hom ▷ e ⊗≫
          (σ.hom ≫ ξ.hom ▷ x ≫ (𝟙 _ ⊗≫ (x ≫ t) ◁ μ ⊗≫ 𝟙 (x ≫ t))) ▷ (r ≫ e) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (x ≫ r ≫ e) ◁ ξ.inv ⊗≫ (x ≫ r) ◁ τ.hom ⊗≫
          x ◁ (ρ'.hom ≫ Ω ▷ r) ▷ e ⊗≫ 𝟙 _ := by rw [← hΩ]; bicategory
    _ = 𝟙 _ ⊗≫ (x ≫ r ≫ e) ◁ ξ.inv ⊗≫ (x ≫ r) ◁ (τ.hom ≫ Ω ▷ e) ⊗≫
          x ◁ E.hom ▷ e ⊗≫ 𝟙 _ := by rw [← hrow]; bicategory
    _ = 𝟙 _ ⊗≫ (x ≫ r ≫ e) ◁ (ξ.inv ≫ ξ.hom) ⊗≫ (x ≫ r) ◁ μ ▷ (t ≫ e) ⊗≫
          x ◁ E.hom ▷ e ⊗≫ 𝟙 _ := by rw [hend]; bicategory
    _ = _ := by rw [ξ.inv_hom_id]; bicategory

/-- **Split and exchanged is changed by the exchange of the rows and split.** -/
theorem split_endUnitBraiding (νd : x ≫ e ⟶ 𝟙 (unit : M)) (μd : 𝟙 a ⟶ e ≫ x)
    (hz : leftZigzag μd νd = (λ_ e).hom ≫ (ρ_ e).inv)
    (Ω : t ⟶ scalar (x ≫ t ≫ e) a)
    (hrow : r ◁ Ω ≫ (scalarSlide (x ≫ t ≫ e) r).hom = E.hom ≫ Ω ▷ r)
    (hΩ : x ◁ Ω ≫ (scalarSlide (x ≫ t ≫ e) x).hom ≫ (scalarUnit (x ≫ t ≫ e)).hom ▷ x =
      𝟙 _ ⊗≫ (x ≫ t) ◁ μd ⊗≫ 𝟙 ((x ≫ t ≫ e) ≫ x)) :
    (𝟙 (x ≫ (r ≫ t) ≫ e) ⊗≫ (x ≫ r) ◁ μd ▷ (t ≫ e) ⊗≫ 𝟙 _) ≫
        (endUnitBraiding (x ≫ r ≫ e) (x ≫ t ≫ e)).hom =
      x ◁ E.hom ▷ e ≫ (𝟙 _ ⊗≫ (x ≫ t) ◁ μd ▷ (r ≫ e) ⊗≫ 𝟙 _) := by
  have hend := emit_counit νd μd hz Ω hΩ
  rw [endUnitBraiding_eq]
  generalize scalarUnit (x ≫ t ≫ e) = ξ at hΩ hend ⊢
  generalize scalarSlide (x ≫ t ≫ e) x = σ at hΩ ⊢
  generalize scalarSlide (x ≫ t ≫ e) r = ρ' at hrow ⊢
  generalize scalarSlide (x ≫ t ≫ e) e = τ at hend ⊢
  generalize scalar (x ≫ t ≫ e) a = S' at σ ρ' τ Ω hrow hΩ hend ⊢
  generalize scalar (x ≫ t ≫ e) (unit : M) = S at ξ σ τ hΩ hend ⊢
  dsimp [BicatSquare.comp, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (x ≫ r) ◁ (𝟙 (t ≫ e) ⊗≫ μd ▷ (t ≫ e) ⊗≫ e ◁ ξ.inv ⊗≫ 𝟙 (e ≫ S)) ⊗≫
          (x ≫ r) ◁ τ.hom ⊗≫ x ◁ ρ'.hom ▷ e ⊗≫ σ.hom ▷ (r ≫ e) ⊗≫
          ξ.hom ▷ (x ≫ r ≫ e) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (x ≫ r) ◁ (Ω ▷ e ≫ τ.inv) ⊗≫
          (x ≫ r) ◁ τ.hom ⊗≫ x ◁ ρ'.hom ▷ e ⊗≫ σ.hom ▷ (r ≫ e) ⊗≫
          ξ.hom ▷ (x ≫ r ≫ e) ⊗≫ 𝟙 _ := by rw [hend]
    _ = 𝟙 _ ⊗≫ (x ≫ r) ◁ Ω ▷ e ⊗≫ (x ≫ r) ◁ (τ.inv ≫ τ.hom) ⊗≫ x ◁ ρ'.hom ▷ e ⊗≫
          σ.hom ▷ (r ≫ e) ⊗≫ ξ.hom ▷ (x ≫ r ≫ e) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ x ◁ (r ◁ Ω ≫ ρ'.hom) ▷ e ⊗≫ (σ.hom ≫ ξ.hom ▷ x) ▷ (r ≫ e) ⊗≫ 𝟙 _ := by
      rw [τ.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ x ◁ E.hom ▷ e ⊗≫ (x ◁ Ω ≫ σ.hom ≫ ξ.hom ▷ x) ▷ (r ≫ e) ⊗≫ 𝟙 _ := by
      rw [hrow]; bicategory
    _ = _ := by rw [hΩ]; bicategory

end BordismPresentation.ScalarSlide
