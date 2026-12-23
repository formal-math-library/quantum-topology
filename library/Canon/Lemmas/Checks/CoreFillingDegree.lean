/-
The Euler characteristic of a filling of a 2-handlebody by parallel cores.
-/
import Canon.Lemmas.Lasagna.CoreFilling.Class
import Canon.Lemmas.Lasagna.TwoHandle.CoreSlide.CoreDiscs

/-!
# The degree of parallel cores

A filling by parallel cores has one disc for every strand of its cable, so its Euler
characteristic is the number of strands.  For the cable of a class `α` with `r` further pairs this
is `|α| + 2 |r|`, the shift of quantum degrees in the 2-handle formula.

## Main results

* `Checks.CoreFilling.eulerCharacteristic_eq`
* `Checks.CoreFilling.degree_eq`: the shift for the gl₂ theory.
-/

open scoped Manifold ContDiff
open Metric Set Lasagna

noncomputable section

namespace Checks.CoreFilling

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [T2Space W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}

/-- **One disc for every strand.**  The surface of a filling by parallel cores has the number of
strands as Euler characteristic. -/
theorem eulerCharacteristic_eq
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hF : IsCoreFilling g η T F) :
    AlgebraicTopology.eulerCharacteristic F.surface.carrier = ∑ i, ((k.1 i : ℤ) + k.2 i) := by
  obtain ⟨h, r, hr, hb, y, hy, hc⟩ := isCoreFilling_iff_of_empty.1 hF
  obtain ⟨δ, hδ⟩ := Strand.exists_separation k
  obtain ⟨H, z, hz, he⟩ := h.exists_handleChart_isCoreProfile hδ
  obtain ⟨C, hC⟩ := H.exists_isCores h k hr
  have hCc : C.surface.carrier = profileCarrier g η T r z := by
    rw [hC.2.2.1, H.coreCarrier_eq hr, profileCarrier]
    congr 1
    ext x
    refine exists_congr fun a => ?_
    rw [he a]
    exact ⟨fun ⟨w, hw, e⟩ => ⟨w, hw, e.symm⟩, fun ⟨w, hw, e⟩ => ⟨w, hw, e.symm⟩⟩
  obtain ⟨ψ, G, hψ, -, hG⟩ := h.exists_isIsotopyTo_carrier hr hb hC.2.1 hy hz hc hCc
  have e : ψ 1 '' F.surface.carrier = H.coreCarrier k r :=
    (hψ.2.2.2.2.1.trans hG).trans hC.2.2.1
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
    ((ψ 1).toHomeomorph.image F.surface.carrier), ← Strand.card_eq,
    ← H.eulerCharacteristic_coreCarrier k hr, ← e]
  rfl

/-- **The shift of the 2-handle formula.**  With `r i` further pairs of opposite copies the cores
of the class `α` shift quantum degrees of the gl₂ theory by `-|α| - 2 |r|`. -/
theorem degree_eq {α : Fin m → ℤ} {r : Fin m → ℕ}
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 =>
      cable T (fun i => (α i)⁺.toNat + r i, fun i => (α i)⁻.toNat + r i)}
    (hF : IsCoreFilling g η T F) (d : ℤ × ℤ) :
    F.surface.degree 2 (fun _ : Fin 1 => d) = d + (0, -∑ i, |α i| - 2 * ∑ i, (r i : ℤ)) := by
  rw [Surface.degree, eulerCharacteristic_eq hF]
  have h : ∀ i, ((((α i)⁺.toNat + r i : ℕ) : ℤ) + ((α i)⁻.toNat + r i : ℕ)) =
      |α i| + 2 * r i := fun i => by
    rw [← posPart_add_negPart]
    push_cast
    rw [Int.toNat_of_nonneg (posPart_nonneg _), Int.toNat_of_nonneg (negPart_nonneg _)]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp
  ring

end Checks.CoreFilling

end
