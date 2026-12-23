/-
The independence of the quotient from the presentation that is read.
-/
import Canon.Bridge.Proofs.CGP.ReadingGraph
import Canon.CGP.SurgeryInvariant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SurgeryFormula

/-!
# Two presentations of one triple

By the surgery formula of the other part of the library two graphs in space that read presentations of one
triple (`CGP.IsReadingGraph`) have one normalised value.

## Main results

* `CGP.IsSurgeryPresentation.normalizedValue_eq`: the quotient is the normalised value.
* `CGP.normalizedValue_eq_of_isReadingGraph`: two presentations give one normalised value.
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2 Metric

universe u

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {T : RibbonGraphB.InManifold (WeightModuleB r) o}
  {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram
    (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons}
  {Y : Canon.ColouredTriple r} {e : Y.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
  {G : Canon.SpaceRibbonGraph r}

/-- **The quotient is the normalised value** for the link of the annuli. -/
theorem IsSurgeryPresentation.normalizedValue_eq (h : IsSurgeryPresentation Tb φ Λ κ T) (v : ℂ) :
    v / surgeryNormalization r
        (L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1) =
      (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).normalizedValue r v := by
  rw [surgeryNormalization, h.inertia_eq.1, h.inertia_eq.2,
    Canon.SpatialFramedLink.normalizedValue, Bridge.deltaPlus_eq, Bridge.deltaMinus_eq]

open Canon in
/-- **Two presentations of one triple give one normalised value**, for Kirby colours of the
prescribed degrees. -/
theorem normalizedValue_eq_of_isReadingGraph (h4 : ¬ 4 ∣ r)
    (he : IsOrientationPreserving Y.manifold.orientation o.toOther e)
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hY : Y.IsCompatible) (hK : e '' Y.graph.image = T.support)
    (hω : ∀ (γ : C(Circle, ↥Y.graph.imageᶜ)) (γ' : C(Circle, ↥(T.support)ᶜ)),
      (∀ z, (γ' z : M) = e (γ z)) → Y.omega (loopHomologyClass γ) =
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop γ') w)
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : IsComputablePresentation T w Tb φ Λ κ g) (hG : IsReadingGraph h.1.1 e G)
    (hP : n = 0 → G.HasProjectiveStrand)
    {n' : ℕ} {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
    {Tb' : Knot.Tube L'} {φ' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ' : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty}
    {κ' : Fin n' → Fin Λ'.graph.ribbons} {G' : SpaceRibbonGraph r}
    {g' : Fin Λ'.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h' : IsComputablePresentation T w Tb' φ' Λ' κ' g') (hG' : IsReadingGraph h'.1.1 e G')
    (hP' : n' = 0 → G'.HasProjectiveStrand)
    {α : Fin n → ℂ} (hα : ∀ i, ((α i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ i))
    {α' : Fin n' → ℂ}
    (hα' : ∀ i, ((α' i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g' (κ' i)) :
    (Λ.annuliLink h.1.1.2.1 fun j => (h.1.1.2.2.1 j).1).normalizedValue r
        (G.valueWithLoops (Λ.annuliLink h.1.1.2.1 fun j => (h.1.1.2.2.1 j).1).toFramedLink
          fun i => (kirbyColor r (α i)).mapDomain Bridge.toOtherObj) =
      (Λ'.annuliLink h'.1.1.2.1 fun j => (h'.1.1.2.2.1 j).1).normalizedValue r
        (G'.valueWithLoops (Λ'.annuliLink h'.1.1.2.1 fun j => (h'.1.1.2.2.1 j).1).toFramedLink
          fun i => (kirbyColor r (α' i)).mapDomain Bridge.toOtherObj) := by
  obtain ⟨τ, σ, hτ, hg⟩ := h.1.1.exists_gluing_copy he
  obtain ⟨τ', σ', hτ', hg'⟩ := h'.1.1.exists_gluing_copy he
  have hgen : ∀ i (m : ℤ), g (κ i) ≠ QuotientAddGroup.mk (m : ℂ) :=
    h.2.elim (fun hn => hn.2) fun hn i => Fin.elim0 (hn.1 ▸ i)
  have hgen' : ∀ i (m : ℤ), g' (κ' i) ≠ QuotientAddGroup.mk (m : ℂ) :=
    h'.2.elim (fun hn => hn.2) fun hn i => Fin.elim0 (hn.1 ▸ i)
  have hΩ : ∀ i, UnrolledWeightModule.IsKirbyColour r (g (κ i))
      ((kirbyColor r (α i)).mapDomain Bridge.toOtherObj) := fun i => by
    rw [← hα i]
    refine Bridge.isKirbyColour_mapDomain fun k hk => hgen i k ?_
    rw [← hα i, hk]
  have hΩ' : ∀ i, UnrolledWeightModule.IsKirbyColour r (g' (κ' i))
      ((kirbyColor r (α' i)).mapDomain Bridge.toOtherObj) := fun i => by
    rw [← hα' i]
    refine Bridge.isKirbyColour_mapDomain fun k hk => hgen' i k ?_
    rw [← hα' i, hk]
  have hR := hG.isReadBy (h := h.1) hK hω
  have hR' := hG'.isReadBy (h := h'.1) hK hω
  exact ColouredTriple.normalizedValue_eq_of_isReadBy h4 hY hτ hg hR hτ' hg' hR'
    hgen hgen' hP hP' hΩ hΩ'

end CGP
