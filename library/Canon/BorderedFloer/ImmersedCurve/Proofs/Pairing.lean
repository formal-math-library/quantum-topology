/-
The pairing theorem for immersed curves.
-/
import Canon.BorderedFloer.ImmersedCurve.Proofs.PairingAssembly
import Canon.BorderedFloer.ImmersedCurve.Statements
import Canon.Lemmas.FurtherNotions.BorderedCurves.Proofs.CurveInvariant
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Assembly.Pairing

/-!
# The pairing theorem for immersed curves

The properties of bordered Floer homology put into the assembly of the pairing theorem.
-/

open scoped Manifold ContDiff
open FurtherNotions.BorderedCurves FurtherProofs.ImmersedCurves.FloerTheory.BorderedUniqueness

noncomputable section

namespace BorderedFloer

open PuncturedTorus

/-- A curve with a pulled tight position that is not periodic is no proper power. -/
theorem not_isProperPower_of_isImage {c e : DecoratedCurve} (h : c.IsImage id e)
    (he : ¬ e.IsPeriodic) : ¬ c.IsProperPower := fun hc => by
  obtain ⟨ht, -, -, ⟨hh, -⟩ | ⟨hh, -⟩⟩ := h
  · exact he (CurvePosition.isPeriodic_of_isPulledTight ht
      (CurveUniqueness.IsParallel.isProperPower (Or.inl hh) hc))
  · exact he (CurvePosition.isPeriodic_of_isPulledTight ht
      (CurveUniqueness.IsParallel.isProperPower (Or.inr hh) hc))

/-- **The pairing theorem for immersed curves.**

Route: HRW's proof (p. 61).  The lemmas on `CFD` lie in the namespace
`FurtherProofs.ImmersedCurves.FloerTheory.BorderedUniqueness` and read it from nice diagrams, which
is the same by `FurtherNotions.BorderedCurves.isTorusCFD_iff_isCFD`.  Where the proof cites the pairing
theorem of Lipshitz–Ozsváth–Thurston for `CFA` and `CFD`, it is
`isHatHomology_morphismDiff_of_orientation`, with departure: nice diagrams of the two pieces are
glued to one of `Y`, whose complex of polygons is that of the morphisms out of the dual structure,
in place of the box tensor product.  Where it cites that `CFD` in every parametrisation is given by
one collection of curves, it is `exists_reducedInvariant_of_unique` and
`BorderedFloer.hasCurves_of_twist`.  Where it cites that the pairing of two type D structures is the
intersection Floer homology of their curves, it is
`BorderedFloer.CurvePairing.finrank_floerHomology_swap_eq_morphisms`, with departure: in place of
moves of train tracks, the bigons are counted between lifts to the universal cover; so too for its
lemma on regular homotopies, here
`BorderedFloer.CurveFloer.nonempty_floerHomology_equiv_of_isImage`.  Admissible positions are
`BorderedFloer.CurvePosition.exists_positions`, with departure: slightly wobbling geodesics in place
of finger moves. -/
theorem exists_isAdmissiblePair_and_isHatHomology_proved
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace (EuclideanHalfSpace 3) M₁]
    [IsManifold (𝓡∂ 3) ∞ M₁] [T2Space M₁] [CompactSpace M₁] [ConnectedSpace M₁]
    (_ho₁ : Nonempty (Manifold.Orientation (𝓡∂ 3) M₁))
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace 3) M₂]
    [IsManifold (𝓡∂ 3) ∞ M₂] [T2Space M₂] [CompactSpace M₂] [ConnectedSpace M₂]
    (_ho₂ : Nonempty (Manifold.Orientation (𝓡∂ 3) M₂))
    (φ₁ : ℝ × ℝ → M₁) (hφ₁ : IsBorderedStructure ((𝓡∂ 3).boundary M₁) φ₁)
    (φ₂ : ℝ × ℝ → M₂) (hφ₂ : IsBorderedStructure ((𝓡∂ 3).boundary M₂) φ₂)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (i₁ : M₁ → Y) (i₂ : M₂ → Y) (hi₁ : Topology.IsEmbedding i₁) (hi₂ : Topology.IsEmbedding i₂)
    (hY : Set.range i₁ ∪ Set.range i₂ = Set.univ)
    (H : ℝ × ℝ ≃ₜ ℝ × ℝ) (hH : IsTorusChange H)
    (hglue : ∀ x y, i₁ x = i₂ y ↔ ∃ w, x = φ₁ (H w.swap) ∧ y = φ₂ w) :
    (∃ (r₁ : ℕ) (C₁ : Fin r₁ → DecoratedCurve), IsCurveInvariant φ₁ C₁ ∧
      (∀ c t, φ₁ ((C₁ c).curve t) ∈ puncturedTorus (φ₁ 0)) ∧
      IsReducedCollection C₁ ∧ (∀ c, (C₁ c).IsImage id (C₁ c)) ∧
      (∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K → ∀ (n : ℕ) (N : TypeD (Fin n)),
        IsTorusCFD (φ₁ ∘ K) N → IsTypeDOfCurves N C₁ K) ∧
      ∀ (r : ℕ) (C : Fin r → DecoratedCurve), IsCurveInvariant φ₁ C → IsReducedCollection C →
        ∃ e : Fin r₁ ≃ Fin r, ∀ c, DecoratedCurve.IsEquivalent {C₁ c} {C (e c)}) ∧
    (∃ (r₂ : ℕ) (C₂ : Fin r₂ → DecoratedCurve), IsCurveInvariant φ₂ C₂ ∧
      (∀ c t, φ₂ ((C₂ c).curve t) ∈ puncturedTorus (φ₂ 0)) ∧
      IsReducedCollection C₂ ∧ (∀ c, (C₂ c).IsImage id (C₂ c)) ∧
      (∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K → ∀ (n : ℕ) (N : TypeD (Fin n)),
        IsTorusCFD (φ₂ ∘ K) N → IsTypeDOfCurves N C₂ K) ∧
      ∀ (r : ℕ) (C : Fin r → DecoratedCurve), IsCurveInvariant φ₂ C → IsReducedCollection C →
        ∃ e : Fin r₂ ≃ Fin r, ∀ c, DecoratedCurve.IsEquivalent {C₂ c} {C (e c)}) ∧
    (∀ (r₁ r₂ : ℕ) (C₁ : Fin r₁ → DecoratedCurve) (C₂ : Fin r₂ → DecoratedCurve),
      IsCurveInvariant φ₁ C₁ → IsReducedCollection C₁ →
      IsCurveInvariant φ₂ C₂ → IsReducedCollection C₂ →
        (∃ (D₁ : Fin r₁ → DecoratedCurve) (D₂ : Fin r₂ → DecoratedCurve),
          (∀ c, (C₁ c).IsImage id (D₁ c)) ∧ (∀ c, (C₂ c).IsImage (fun w => H (-w).swap) (D₂ c)) ∧
            IsAdmissiblePair D₁ D₂) ∧
        ∀ (D₁ : Fin r₁ → DecoratedCurve) (D₂ : Fin r₂ → DecoratedCurve),
          ∀ (hD₁ : ∀ c, (C₁ c).IsImage id (D₁ c))
            (hD₂ : ∀ c, (C₂ c).IsImage (fun w => H (-w).swap) (D₂ c)) (h : IsAdmissiblePair D₁ D₂),
              HeegaardFloer.IsHatHomology Y (floerHomology D₁ D₂ h hD₁ hD₂)) ∧
    ∀ (r r' : ℕ) (C : Fin r → DecoratedCurve) (C' : Fin r' → DecoratedCurve),
      (∀ c, ∃ E, (C c).IsImage id E ∧ IsReducedCollection fun _ : Fin 1 => E) →
      (∀ d, ∃ E, (C' d).IsImage id E ∧ IsReducedCollection fun _ : Fin 1 => E) →
      (∀ (D E : Fin r → DecoratedCurve) (D' E' : Fin r' → DecoratedCurve)
        (hD : ∀ c, (C c).IsImage id (D c)) (hD' : ∀ c, (C' c).IsImage id (D' c))
        (hE : ∀ c, (C c).IsImage id (E c)) (hE' : ∀ c, (C' c).IsImage id (E' c))
        (h : IsAdmissiblePair D D') (h' : IsAdmissiblePair E E'),
          Nonempty (floerHomology D D' h hD hD' ≃ₗ[ZMod 2] floerHomology E E' h' hE hE')) ∧
      (∃ (D : Fin r → DecoratedCurve) (D' : Fin r' → DecoratedCurve),
        IsAdmissiblePair D D' ∧ (∀ c, (C c).IsImage id (D c)) ∧ ∀ c, (C' c).IsImage id (D' c)) ∧
      ((∀ c d, ¬ IsFreelyHomotopic (C c).curve (C' d).curve ∧
          ¬ IsFreelyHomotopic (C c).curve fun t => (C' d).curve (-t)) →
        ∃ (D : Fin r → DecoratedCurve) (D' : Fin r' → DecoratedCurve),
          IsAdmissiblePair D D' ∧
          (∀ c, (C c).IsImage id (D c)) ∧ (∀ c, (C' c).IsImage id (D' c)) ∧
          ∀ c d s s' t t', ¬ IsBigon (D c).curve (D' d).curve s s' t t') := by
  have hex : ∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K →
      ∃ (n : ℕ) (N : TypeD (Fin n)), IsCFD ((𝓡∂ 3).boundary M₂) (φ₂ ∘ K) N :=
    fun _ hK => exists_isCFD_comp _ho₂ hφ₂ hK
  have huniq : ∀ (ψ : ℝ × ℝ → M₂) (n n' : ℕ) (N : TypeD (Fin n)) (N' : TypeD (Fin n')),
      IsCFD ((𝓡∂ 3).boundary M₂) ψ N → IsCFD ((𝓡∂ 3).boundary M₂) ψ N' →
        N.IsHomotopyEquivalent N' := fun _ _ _ _ _ h h' => h.isHomotopyEquivalent _ho₂ h'
  have htwist := isHomotopyEquivalent_twist_of_isCFD _ho₂ huniq
  have hext : ∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K → ∀ (n : ℕ) (N : TypeD (Fin n)),
      IsCFD ((𝓡∂ 3).boundary M₂) (φ₂ ∘ K) N → N.IsExtendable :=
    fun _ _ _ _ h => Extend.isExtendable_of_isCFD _ho₂ h
  refine ⟨exists_isCurveInvariant_unique _ho₁ hφ₁, exists_isCurveInvariant_unique _ho₂ hφ₂,
    fun r₁ r₂ C₁ C₂ hC₁ hred₁ hC₂ hred₂ => ?_, fun r r' C C' hC hC' =>
      ⟨fun _ _ _ _ hD hD' hE hE' h h' =>
        CurveFloer.nonempty_floerHomology_equiv_of_isImage hD hD' hE hE' h h', ?_⟩⟩
  · obtain ⟨B₁, hB₁, hCB₁, n₁, N₁, hN₁, hNB₁⟩ :=
      exists_pulledTight_of_isCurveInvariant _ho₁ hC₁ hred₁
    obtain ⟨B₂, hB₂, hCB₂, n₂, N₂, hN₂, hNB₂⟩ :=
      exists_pulledTight_of_isCurveInvariant _ho₂ hC₂ hred₂
    exact exists_isAdmissiblePair_and_isHatHomology_of_pairing hred₁ hB₁ hCB₁ hN₁ hNB₁ hred₂ hB₂
      hCB₂ hN₂ hNB₂ H hH hex (fun _ _ => huniq _) hext htwist
      (isHatHomology_morphismDiff_of_orientation _ho₁ _ho₂ hex (fun _ _ => huniq _) hext htwist
        i₁ i₂ hi₁ hi₂ hY hglue)
  have hprop : ∀ c, ¬ (C c).IsProperPower := fun c =>
    (hC c).elim fun _ h => not_isProperPower_of_isImage h.1 (h.2.1 0)
  have hprop' : ∀ d, ¬ (C' d).IsProperPower := fun d =>
    (hC' d).elim fun _ h => not_isProperPower_of_isImage h.1 (h.2.1 0)
  obtain ⟨D, D', hD, hD', h, -⟩ := CurvePosition.exists_positions C C' isTorusLift_id
    (fun d => (C' d).isImmersed.1) hprop fun d _ hW =>
      CurvePosition.isPrimitive_of_not_isProperPower (hprop' d) hW
  exact ⟨⟨D, D', h, hD, hD'⟩, CurvePosition.exists_bigonFree_positions hprop hprop'⟩

end BorderedFloer

end
