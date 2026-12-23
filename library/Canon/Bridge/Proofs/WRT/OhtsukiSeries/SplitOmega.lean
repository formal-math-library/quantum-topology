/-
`Ω_n` under the reduction of a framed link to an algebraically split one.
-/
import Canon.Bridge.Proofs.LMO.SplitUnion
import Canon.Bridge.Proofs.WRT.AlgebraicallySplitting
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.KirbyInvariance
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.SlideValue

/-!
# `Ω_n` and algebraically split links

The elements `Ω_n` are multiplicative under split union and unchanged by Kirby moves, so split
framed unknots and slides carry them to an algebraically split link, as they carry the surgery
ratios.

## Main results

* `Canon.SpatialFramedLink.isOmega_prod_of_multiplicative`
* `Canon.SpatialFramedLink.exists_algebraicallySplit_oddColourValue_isOmega`
-/

noncomputable section

open Matrix Canon.FiniteType

namespace Canon.SpatialFramedLink

/-- Values multiplicative under split union and Kirby invariant include the elements `Ω_m`: if all
such values of `L'` are those of `L` times those of the unknots, then so are these. -/
theorem isOmega_prod_of_multiplicative {L L' : SpatialFramedLink} {n : ℕ} {e : Fin n → ℤ}
    (h : ∀ (α : Type) [CommMonoid α] (V : SpatialFramedLink → α → Prop),
      (∀ A U C x y, A.IsSplitUnion U C → V A x → V U y → V C (x * y)) →
        (∀ A C x, A.IsKirbyEquivalent C → V A x → V C x) →
          ∀ (x : α) (y : Fin n → α), V L x → (∀ i, V (framedUnknot (e i)) (y i)) →
            V L' (x * ∏ i, y i))
    (m : ℕ) (x : TruncatedTrivalentAlgebra ℂ m) (y : Fin n → TruncatedTrivalentAlgebra ℂ m)
    (hx : LMO.IsOmega m L x) (hy : ∀ i, LMO.IsOmega m (framedUnknot (e i)) (y i)) :
    LMO.IsOmega m L' (x * ∏ i, y i) :=
  h _ (fun F v => LMO.IsOmega m F v) (fun _ _ _ _ _ hC hv hw => hC.isOmega hv hw)
    (fun _ _ _ hAC hv => (LMO.isOmega_iff_of_isKirbyEquivalent hAC
      fun _ _ hb _ hw => hw.of_isBandSlide hb).1 hv) x y hx hy

/-- A framed link with nonzero linking determinant and framed unknots have, together, both the
surgery ratios and the elements `Ω_m` of one algebraically split link with nonzero framings. -/
theorem exists_algebraicallySplit_oddColourValue_isOmega (F : SpatialFramedLink)
    (h0 : F.linkingMatrix.det ≠ 0) :
    ∃ (n : ℕ) (e : Fin n → ℤ) (L : SpatialFramedLink) (g : Fin L.numComponents → ℤ),
      (∀ i, e i ≠ 0) ∧ (∀ i, g i ≠ 0) ∧ L.linkingMatrix = diagonal g ∧
        (∏ i, g i).natAbs = F.linkingMatrix.det.natAbs * (∏ i, e i).natAbs ∧
        (∀ (r : ℕ) (a : ℂˣ) (D E : LinkDiagram) (U : Fin n → LinkDiagram), 3 ≤ r → Odd r →
          IsPrimitiveRoot (a : ℂ) (2 * r) → D.RepresentsFramed F → E.RepresentsFramed L →
          (∀ i, (U i).RepresentsFramed (framedUnknot (e i))) →
            E.oddColourValue r a = D.oddColourValue r a * ∏ i, (U i).oddColourValue r a) ∧
        ∀ (m : ℕ) (x : TruncatedTrivalentAlgebra ℂ m)
          (y : Fin n → TruncatedTrivalentAlgebra ℂ m),
          LMO.IsOmega m F x → (∀ i, LMO.IsOmega m (framedUnknot (e i)) (y i)) →
            LMO.IsOmega m L (x * ∏ i, y i) := by
  obtain ⟨n, e, L, g, he, hg, hL, hdet, hv⟩ := F.exists_algebraicallySplit h0
  exact ⟨n, e, L, g, he, hg, hL, hdet, fun r a D E U hr ho ha hD hE hU =>
    oddColourValue_eq_mul_prod h0 he hg hL (isSO3RTValue_prod_of_multiplicative hv) hr ho ha hD hE
      hU, isOmega_prod_of_multiplicative hv⟩

end Canon.SpatialFramedLink

end
