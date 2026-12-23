/-
Maps of movies along saddles that agree.
-/
import Canon.Bridge.Proofs.KhRTwo.Products
import Canon.Bridge.Proofs.KhRTwo.SaddleAgrees
import Canon.Bridge.Proofs.KhRTwo.SaddleSlab
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.SaddleComponents

/-!
# Saddles have maps that agree
-/

noncomputable section

open FloerLinks.MorseFlat FloerLinks.MovieExist FoamCat Set
open FurtherProofs.LasagnaAlgebra (mem_carrier_mirror mirrorCobordism)

namespace KhRTwo

/-- **Saddles have maps that agree.** -/
theorem hasAgreeingSteps_saddle : HasAgreeingSteps .saddle := by
  refine holdsOnSteps_saddle isStackClosed_hasAgreeingMap holdsOnProducts_hasAgreeingMap
    hasAgreeingSteps_isotopy fun {n₀ n₁ K₀ K₁ P t ε r w θ} h => ?_
  obtain ⟨D, hc, hR⟩ := h.exists_isRimDrawing
  obtain ⟨E, ρ, hiso, hρc, hρm, hρ₀, hρ₁, hρt, hE⟩ :=
    exists_retimed P (a := 5 / 8) (by norm_num) h.time_mem
  obtain ⟨D₀, D₁, T, Φ, G, hΦ, hf⟩ :=
    h.exists_flatSaddle_of_retimed (N := 2) hR hρc hρm hρ₀ hρ₁ hρt hE
  let A : DrawnLink := ⟨D₀, hf.uncoloured₀, hf.apart₀, n₀, K₀, G 0, hf.draws₀⟩
  let B : DrawnLink := ⟨D₁, hf.uncoloured₁, hf.apart₁, n₁, K₁, G 1, hf.draws₁⟩
  obtain ⟨s, hk, hs⟩ := exists_isSaddleStep_of_isSaddleSlab h hρm hρ₀ hρ₁ (a := 5 / 8)
    (by norm_num) hρt (F := (mirrorRecord A).frame) (G := (mirrorRecord B).frame)
    (E := mirrorCobordism E) (mem_carrier_mirror K₀) fun x z => hE z _
  have himg : A.chart '' roundDisc 0 r = roundDisc 0 r := hf.image
  have hag : Agrees (X := A) (Y := B) E Φ := agrees_of_isSaddleStep hΦ hf.isMap
    (fun q hq => (hf.eqOn 0 hq).trans (hf.eqOn 1 hq).symm)
    (by simpa only [himg] using h.exists_notMem_roundDisc.1)
    (by simpa only [himg] using h.exists_notMem_roundDisc.2) hk hs
  refine isStackClosed_hasAgreeingMap.holdsAlong_of_drawings holdsOnProducts_hasAgreeingMap
    (A := A) (B := B) (Knot.LinkCobordism.SameFrames.refl P)
    ⟨_, Φ, ((AlgebraicTopology.eulerCharacteristic E.surface + A.numComponents -
      B.numComponents) / 2).negOnePow, fun k _ => .event (.inr (.inr ?_)) hiso,
      hag.of_isotopicB hiso.symm⟩
  refine ⟨roundDisc 0 r, T, _, Φ, 0, G, hf.isMap, rfl,
    fun q hq => (hf.eqOn 0 hq).trans (hf.eqOn 1 hq).symm, hf.continuous,
    fun z _ q hq => (hf.eqOn z hq).trans (hf.eqOn 0 hq).symm, eqOn_refl _ _, eqOn_refl _ _,
    fun z hz x hx => hf.rest z hz x ?_, fun z hz x hx => hf.levels z hz x ?_⟩ <;>
  rwa [show A.chart = G 0 from rfl, hf.image] at hx

end KhRTwo

end
