import Canon.CobordismGeneral.Values.Proofs.FrameChange.Members
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.SaddleLeg

/-!
# The standard member at a reflected framing

A family of standard models with grid and profile independent of the framing, equivariant in the
framing, takes the coordinate framing with one coordinate reversed to the member at the coordinate
framing followed by a symmetry of labelled bordisms.

## Main definitions

* `CobordismGeneral.Values.flippedFraming r h`: the reversed framing, as a parameter.

## Main results

* `CobordismGeneral.Values.insertParam_flippedFraming`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (insertParam)
open CobordismGeneral.Generation

noncomputable section

namespace CobordismGeneral.Values

/-- The coordinate framing with one coordinate reversed, as a parameter. -/
def flippedFraming {k n : ℕ} (r : Fin n) (h : k ≤ n) : (framingSimplices k n) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm
    (flipFraming r (TopCat.toSSetObj₀Equiv (coordinateFraming h)) : FramingSpace k n)

/-- In the top index it is the reflected representative. -/
theorem flippedFraming_self {n : ℕ} (r : Fin n) : flippedFraming r le_rfl = reflectedFraming r :=
  (congrArg (fun x ↦ TopCat.toSSetObj₀Equiv.symm x) (flipFraming_coordinateFraming r)).trans
    (Equiv.symm_apply_apply _ _)

variable {d k : ℕ} (B : C(FramingSpace k (d + 1), FramingSpace k (d + 1)))
  {kk : Fin (d + 1) → SimplexCategory}
  {D : MovingGrid (FramingSpace k (d + 1)) fun r ↦ (kk r).len}
  {μ : (Fin d → ℝ) × FramingSpace k (d + 1) → ℝ} {c : ℕ}
  {X : Local.Diagram (d + 1)} (ρ : X ⟶ Local.corep (Local.Index.mk 1 kk))
  (hρ : ∀ {e : Local.Index (d + 1)} {l : SimplexCategoryᵒᵖ} (x : (X.obj e).obj l),
    IsProfileModel (faceGrid (k := kk) D ((ρ.app e).app l x : Local.Index.mk 1 kk ⟶ e))
      (timedRows B) μ (modelForm B c) (standardFrame d (FramingSpace k (d + 1)))
      (colour (k := kk) ((ρ.app e).app l x : Local.Index.mk 1 kk ⟶ e)))

/-- **The member at the reflected framing** of a family of standard models, equivariant in the
framing and with grid and profile independent of it, is the standard member reflected. -/
theorem insertParam_flippedFraming (hk : k ≤ d + 1) (r : Fin (d + 1))
    (hB : ∀ p, B (flipFraming r p) = flipFraming r (B p))
    (hlo : ∀ i l p p', D.lo i l p = D.lo i l p') (hhi : ∀ i l p p', D.hi i l p = D.hi i l p')
    (hμ : ∀ y p p', μ (y, p) = μ (y, p')) {Q : CriticalData (d + 1) → Prop}
    (hQ : IsReflectionStable Q)
    {w : X ⋙ tensorRight (framingSimplices k (d + 1)) ⟶ (criticalSub Q).toDiagram}
    (hw : w ≫ (criticalSub Q).ι = profileMap (framingLabel B) ρ hρ (Sites.singReading _)) :
    insertParam X (flippedFraming r hk) ≫ w =
      (insertParam X (coordinateFraming hk) ≫ w) ≫
        criticalReflection hQ ((r : ℕ) + 1) r :=
  insertParam_reflect_of_comp_ι hQ r hw <|
    insertParam_profileMap_reflect B ρ hρ _ r default
      (hB _)
      (fun _ _ ↦ hlo _ _ _ _) (fun _ _ ↦ hhi _ _ _ _) fun _ ↦ hμ _ _ _

end CobordismGeneral.Values
