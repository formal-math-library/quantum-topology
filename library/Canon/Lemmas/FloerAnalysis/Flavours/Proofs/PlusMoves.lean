/-
The invariance of the plus homology from equivalences up to each multiplicity.
-/
import Canon.Lemmas.FloerAnalysis.BP.MoveChain
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.TotalGroups
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusRelation
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.ParityZero

/-!
# The plus homology under single moves

Each single move is required to give plus equivalent diagrams: at regular paths of any data the
counts are equivalent up to each multiplicity.  With vanishing parities these give isomorphic
plus homologies, so the inputs of the invariance of the plus homology follow.

## Main definitions

* `FloerAnalysis.FlavourLevels.PlusStepInputs`: this for the four kinds of moves.

## Main results

* `FloerAnalysis.FlavourLevels.k_eq_of_isMove`: moves keep the number of basepoints.
* `FloerAnalysis.FlavourLevels.PlusStepInputs.moveInputs`: the inputs of the chain.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FloerAnalysis.FlavourLevels

/-- The equivalences of the plus differentials under the four kinds of moves. -/
structure PlusStepInputs : Prop where
  /-- Diffeomorphisms, of which change of data and path is a case. -/
  diffeomorphism : ∀ (D D' : PointedDiagram)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface),
    D.k = 1 → D.IsAdmissible → D.IsPointedDiffeomorphism D' e → ArePlusEquivalent D D'
  /-- Isotopies. -/
  isotopy : ∀ D D' : PointedDiagram, D.k = 1 → D.IsAdmissible → D'.IsAdmissible →
    D.IsIsotopic ∅ D' ∅ → ArePlusEquivalent D D'
  /-- Handleslides. -/
  handleslide : ∀ D D' : PointedDiagram, D.k = 1 → D.IsAdmissible → D'.IsAdmissible →
    D.IsHandleslide ∅ D' ∅ → ArePlusEquivalent D D'
  /-- Stabilisations. -/
  stabilisation : ∀ D D' : PointedDiagram, D.k = 1 → D.IsAdmissible → D'.IsAdmissible →
    D.IsStabilisation ∅ D' ∅ → ArePlusEquivalent D D'

/-- A move without further points keeps the number of basepoints. -/
theorem k_eq_of_isMove {D E : PointedDiagram} (h : D.IsMove ∅ E ∅) : E.k = D.k := by
  have hcard : ∀ {D D' : PointedDiagram} {f : D.Surface → D'.Surface},
      InjOn f (range D.w) → f '' range D.w = range D'.w → D'.k = D.k := fun {D D' f} hf he => by
    have h1 : (f '' range D.w).ncard = (range D.w).ncard := hf.ncard_image
    rw [he, ncard_range_of_injective D.w_injective, ncard_range_of_injective D'.w_injective,
      Nat.card_fin, Nat.card_fin] at h1
    exact h1
  rcases h with ⟨e, he, -⟩ | ⟨e, hw, -⟩ | ⟨e, hw, -⟩ |
    ⟨p, a, b, c, f, hp, -, hs, -, -, -, -, -, -, hw, -⟩ |
    ⟨p, a, b, c, f, hp, -, hs, -, -, -, -, -, -, hw, -⟩
  · exact hcard e.injective.injOn he.2.2.2
  · exact hcard e.injective.injOn hw
  · exact hcard e.injective.injOn hw
  all_goals have hsub := f.injOn.mono (s₁ := range _) fun x hx => hs ▸
    fun (hxp : x = p) => hp (hxp ▸ Or.inl (Or.inr hx))
  · exact hcard hsub hw
  · exact (hcard hsub hw).symm

/-- The degeneration parities of generic paths of diagrams with one basepoint vanish, given the
inputs of their computation. -/
theorem holdsForGenericPath_parity_eq_zero (I : MinusParity.SystemInputs) (D : PointedDiagram)
    (hk : D.k = 1) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => ∀ x, Degeneration.parity D.lower D.upper J x = 0 := by
  have : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  obtain ⟨G, hG, hd, hP⟩ := holdsForGenericPath_isPlusRegular A
  exact ⟨G, hG, hd, fun J hJ x => MinusParity.parity_eq_zero I D hk A (hP J hJ).1 (hP J hJ).2 x⟩

/-- **The inputs of the chain of moves of the plus homology**, from the single moves and the
inputs for the vanishing of the parities. -/
theorem PlusStepInputs.moveInputs (I : PlusStepInputs) (hI : MinusParity.SystemInputs) :
    PlusMoveInputs where
  refl D hk hD :=
    (I.diffeomorphism D D (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) hk hD
      (BP.isPointedDiffeomorphism_refl D)).arePlusIsomorphic
        (fun E hEk _ A => holdsForGenericPath_parity_eq_zero hI E hEk A) hk hk hD hD
  move D D' hk hD hD' h := by
    have hk' : D'.k = 1 := (k_eq_of_isMove h).trans hk
    refine ⟨hk', ArePlusEquivalent.arePlusIsomorphic
      (fun E hEk _ A => holdsForGenericPath_parity_eq_zero hI E hEk A) hk hk' hD hD' ?_⟩
    rcases h with ⟨e, he, -⟩ | h | h | h | h
    · exact I.diffeomorphism D D' e hk hD he
    · exact I.isotopy D D' hk hD hD' h
    · exact I.handleslide D D' hk hD hD' h
    · exact I.stabilisation D D' hk hD hD' h
    · exact (I.stabilisation D' D hk' hD' hD h).symm

end FloerAnalysis.FlavourLevels
