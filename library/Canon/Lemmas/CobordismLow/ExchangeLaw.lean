import Canon.Lemmas.CobordismLow.Exchange
import Canon.Lemmas.CobordismLow.WhiskerRight

/-!
# The exchange law of the whiskerings

## Main results

* `CobordismLow.FramedTwoBordism.isEquivalent_exchange`: exchange of left and right whiskerings.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

namespace FramedTwoBordism

variable {X Y Z : FramedPoints} {f g : FramedBordism X Y} {h i : FramedBordism Y Z}
  {S : FramedTwoBordism f g}
  {T : FramedTwoBordism h i} {A : FramedTwoBordism (f.comp h) (f.comp i)}
  {B : FramedTwoBordism (f.comp i) (g.comp i)} {C : FramedTwoBordism (f.comp h) (g.comp h)}
  {D : FramedTwoBordism (g.comp h) (g.comp i)} {U U' : FramedTwoBordism (f.comp h) (g.comp i)}

/-- Exchange: `f` followed by `T`, then `S` followed by `i`, is equivalent to `S` followed by `h`,
then `g` followed by `T`. -/
theorem isEquivalent_exchange
    (hA : IsWhiskerLeft f T A) (hB : IsWhiskerRight S i B) (hU : IsVertComp A B U)
    (hC : IsWhiskerRight S h C) (hD : IsWhiskerLeft g T D) (hU' : IsVertComp C D U') :
    U.IsEquivalent U' := by
  obtain ⟨c, μ, η, hη, hc, hμ, hμ0, hS, hBl, hBr⟩ := hB
  obtain ⟨μ', η₁, hη₁, hμ', hμ'0, hμ'R, htan⟩ := h.exists_switch
  obtain ⟨δ, hδ, hh, -⟩ := h.exists_collar
  set ζ := min η (min η₁ δ)
  have hζ : 0 < ζ := lt_min hη (lt_min hη₁ hδ)
  have hζη : ζ ≤ η := min_le_left _ _
  have hζ₁ : ζ ≤ η₁ ∧ ζ ≤ δ :=
    ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hSζ : AgreeOn (rightOfCurve fun s ↦ c s - ζ) S.toSurface Y.sheet :=
    hS.mono fun q (hq : c q.1 - ζ < q.2.1) ↦ show c q.1 - η < q.2.1 by linarith
  replace hμ'0 : ∀ r < ζ, μ' r = 0 := fun r hr ↦ hμ'0 r (hr.trans_le hζ₁.1)
  obtain ⟨C', hCl, hCr⟩ := S.exists_isWhiskerRight_of_profile h hζ hc hμ' hμ'0 ⟨_, hμ'R⟩ htan hSζ
    (hh.mono fun q (hq : q.2.1 < ζ) ↦ hq.trans_le hζ₁.2)
  have hle : ∀ q : SurfaceSpace, q ∈ leftOfCurve (fun s ↦ c s + ζ) →
      q ∈ leftOfCurve fun s ↦ c s + η := fun q (hq : q.2.1 < c q.1 + ζ) ↦
    show q.2.1 < c q.1 + η by linarith
  have hle' : ∀ q : SurfaceSpace, q ∈ rightOfCurve (fun s ↦ c s - ζ) →
      q ∈ rightOfCurve fun s ↦ c s - η := fun q (hq : c q.1 - ζ < q.2.1) ↦
    show c q.1 - η < q.2.1 by linarith
  have hC' : IsWhiskerRight S h C' :=
    ⟨c, μ', ζ, hζ, hc, hμ', hμ'0, hSζ, hCl, hCr⟩
  obtain ⟨V, hV⟩ := exists_isVertComp C' D
  exact (isEquivalent_exchange_of_profile hζ hc hμ (fun r hr ↦ hμ0 r (hr.trans_le hζη)) hμ' hμ'0
    hA (hBl.mono hle) (fun q hq ↦ hBr q (hle' q hq)) hCl hCr hD hU hV).trans
      (hV.isEquivalent hU' (hC'.isEquivalent hC (FramedSurface.IsEquivalent.refl _))
        (FramedSurface.IsEquivalent.refl _))

end FramedTwoBordism

end CobordismLow
