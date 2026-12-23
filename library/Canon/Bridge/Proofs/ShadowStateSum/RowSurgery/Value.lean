import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Assembly

/-!
# The weighted sum of a link that is another with flat unknots

In a modular category a framed link that is Kirby equivalent to a link with `n` split unknots
framed zero has as weighted sum `ξ ^ σ D ^ (m + n + 1)` times the number of that link, where
`ξ = p⁺/D`, `σ` is the signature of its linking matrix and `m` the number of its components.

## Main results

* `Canon.Modular.colouringSum_eq_linkValue_of_flatUnknots`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.Modular

open SlicedTangle

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)]

/-- A framed link Kirby equivalent to a link with `n` split flat unknots has as weighted sum
`ξ ^ σ D ^ (m + n + 1)` times the number of that link. -/
theorem colouringSum_eq_linkValue_of_flatUnknots {D : k} (hD : D ^ 2 = sphericalDim k C) {m : ℕ}
    {d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []} (hd : d.IsComponentLabelled)
    {F : SpatialFramedLink} (hrep : d.linkDiagram.RepresentsFramed F)
    {Q : ℕ → SpatialFramedLink} {n : ℕ}
    (hQ : ∀ i < n, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1)))
    (hF : F.IsKirbyEquivalent (Q n)) :
    colouringSum k C d hd = (gaussSum k C / D) ^ ((F.sigmaPos : ℤ) - F.sigmaNeg) *
      D ^ (m + n + 1) * linkValue k C D (Q 0) := by
  have := Fintype.ofFinite (SimpleClass C)
  have hU := IsModularCategory.isUnit_sMatrix (k := k) (C := C)
  have hp := gaussSum_ne_zero hU
  have hpm := (gaussSum_mul_gaussSumInv hU).trans hD.symm
  have hD0 : D ≠ 0 := fun h0 =>
    mul_ne_zero hp (gaussSumInv_ne_zero hU) (by rw [hpm, h0, zero_pow two_ne_zero])
  have h := linkValue_eq_of_isKirbyEquivalent_of_slide hD
    (fun _ _ => linkValue_eq_of_isBandSlide D) hF
  rw [linkValue_eq D hd hrep, linkValue_flatUnknots hD Q hQ, reshetikhinTuraevFormula] at h
  have hxy : gaussSumInv k C / D = (gaussSum k C / D)⁻¹ := by
    rw [inv_div, div_eq_div_iff hD0 hp, mul_comm, hpm, sq]
  rw [hxy, inv_zpow, mul_assoc, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hD0),
    inv_mul_eq_iff_eq_mul₀ (zpow_ne_zero _ (div_ne_zero hp hD0))] at h
  rw [h]
  ring

end Canon.Modular

end
