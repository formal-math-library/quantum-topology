/-
The twisted acyclicity of the pieces of the filling cut out by levels of the height.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.FlowCriterion
import Canon.Lemmas.CassonGordon.Trefoil.ClosedShift
import Canon.Lemmas.CassonGordon.Trefoil.FillingSpace

/-!
# The twisted acyclicity of the filling

The shift of the glued space keeps the height and the circle map, so it restricts to the part of
positive height, from the identity to the translation `(1, 0)`.  Hence a piece of the quotient cut
out by values of the height has vanishing twisted relative cohomology for every character of the
deck group nonzero on `(1, 0)`, paired with a class pulled back by the circle map.

## Main definitions

* `Knot.CassonGordon.Hex.fillingProjection`: the projection as a continuous map.

## Main results

* `Knot.CassonGordon.Hex.isQuotientCoveringMap_fillingProjection`.
* `Knot.CassonGordon.Hex.exists_fillingShift`.
* `Knot.CassonGordon.Hex.isBasisMatrix_empty_filling`: the empty intersection matrix.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set Topology
open scoped LaurentPolynomial

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The projection onto the quotient as a continuous map. -/
def fillingProjection : C(Filling, FillingQuotient) :=
  ⟨toFillingQuotient, isLocalDiffeomorph_toFillingQuotient.contMDiff.continuous⟩

theorem isQuotientCoveringMap_fillingProjection :
    IsQuotientCoveringMap fillingProjection (Multiplicative Deck) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- **The shift of the part of positive height.** -/
theorem exists_fillingShift : ∃ F : C(unitInterval × Filling, Filling),
    (∀ p, F (0, p) = p) ∧ (∀ p, F (1, p) = Multiplicative.ofAdd ((1, 0) : Deck) • p) ∧
    ∀ t p, height (F (t, p) : Closed) = height (p : Closed) ∧
      phaseMap (F (t, p) : Closed) = phaseMap (p : Closed) := by
  obtain ⟨F, h0, h1, hl, hr⟩ := exists_closedShift
  have hkeep : ∀ t p, height (F (t, p)) = height p ∧ phaseMap (F (t, p)) = phaseMap p := by
    intro t p
    obtain ⟨a | q, rfl⟩ := capGluing.surjective_proj p
    · obtain ⟨a', ha', hb⟩ := hl t a
      show height (F (t, capGluing.inl a)) = height (capGluing.inl a) ∧
        phaseMap (F (t, capGluing.inl a)) = phaseMap (capGluing.inl a)
      rw [ha', height_inl, height_inl, phaseMap_inl, phaseMap_inl, slopePhase, slopePhase, hb]
      exact ⟨rfl, rfl⟩
    · obtain ⟨q', hq', hn, h3⟩ := hr t q
      show height (F (t, capGluing.inr q)) = height (capGluing.inr q) ∧
        phaseMap (F (t, capGluing.inr q)) = phaseMap (capGluing.inr q)
      rw [hq', height_inr, height_inr, phaseMap_inr, phaseMap_inr, discHeight, discHeight, hn,
        capPhase, capPhase, h3]
      exact ⟨rfl, rfl⟩
  have hmem : ∀ x : unitInterval × Filling, F (x.1, (x.2 : Closed)) ∈ Filling := fun x =>
    show 0 < height (F (x.1, (x.2 : Closed))) by rw [(hkeep _ _).1]; exact x.2.2
  exact ⟨⟨fun x => ⟨F (x.1, (x.2 : Closed)), hmem x⟩,
    (F.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
    fun p => Subtype.ext (h0 p), fun p => Subtype.ext (h1 p), fun t p => hkeep t p⟩

/-- **The empty intersection matrix of the filling.** -/
theorem isBasisMatrix_empty_filling {m : ℕ} [NeZero m] {χ : Deck →+ ZMod m}
    (hχ : χ (1, 0) ≠ 0) {c : singularCochain FillingQuotient Deck 1} {b : Filling → Deck}
    (hp : IsCocycleCover c fillingProjection b)
    (hb : ∀ (g : Multiplicative Deck) e, b (g • e) = g.toAdd + b e)
    {u : singularCochain Circle ℤ 1} (hu : u ∈ singularCocyclesB ℤ Circle ℤ 1)
    {W : Type} [TopologicalSpace W] {k : C(W, FillingQuotient)} (hk : IsEmbedding k)
    {T S : Set ℝ} (hT : range k = heightQuotient ⁻¹' T) (z : singularChain W 4) :
    IsTwistedIntersectionMatrix.IsBasisMatrix (k ⁻¹' (heightQuotient ⁻¹' S))
      (pairCochain χ c u circlePhase k) z (0 : Matrix (Fin 0) (Fin 0) ℂ[T;T⁻¹]) := by
  obtain ⟨F, h0, h1, hk'⟩ := exists_fillingShift
  have hh : ∀ t p, heightQuotient (fillingProjection (F (t, p))) =
      heightQuotient (fillingProjection p) := fun t p => (hk' t p).1
  refine isBasisMatrix_empty_of_flow isQuotientCoveringMap_fillingProjection hp hb hu circlePhase
    hk F hχ h0 h1 (fun t p => (hk' t p).2) (fun t p h => ?_) (fun t p h => ?_) z
  · rw [hT, mem_preimage] at h ⊢
    rwa [hh]
  · rw [mem_preimage] at h ⊢
    rwa [hh]

end Knot.CassonGordon.Hex

end
