/-
The integral of a link with a meridian added.
-/
import Canon.Aarhus.Proofs.RationalSurgery.Chains
import Canon.Aarhus.Proofs.RationalSurgery.HopfMeridian
import Canon.Lemmas.Kontsevich.Combinatorial.Comparison
import Canon.Lemmas.Kontsevich.FramedHump
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Normalized
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Numbers

/-!
# The integral of a link with a meridian added

Every framed link is presented by a diagram, in which a ring can be put round a strand of any
component.  The ring is a meridian and the integral of the new link is the graft of one series on
two circles into that of the old one.  On the unknot this gives the Hopf link, so the series is
that of the Hopf link freed of the integral of the unknot.

## Main results

* `Aarhus.framedLinkIntegral_snoc`: the framing of the last component.
* `Aarhus.exists_hopf_insertion`: the integral of a link with a meridian added.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open ChordDiagram Kontsevich

/-- Grafting a series into the series of the circle without chords gives it back. -/
theorem graft_one (H : Space.Completed ℂ 2) :
    Space.Completed.graft (0 : Fin 1) H 1 = H := by
  funext d
  refine Subtype.ext ?_
  rw [Space.Completed.graft_apply, Finset.sum_eq_single (d, 0)]
  · rw [Space.Completed.one_apply, if_pos rfl, Space.one_eq_of, ← Space.ofWords_of_isCode,
      Space.graft_ofWords_nil]
  · intro q hq hne
    have hq2 : q.2 ≠ 0 := fun e => hne (by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      exact Prod.ext (by omega) e)
    rw [Space.Completed.one_apply, if_neg hq2, map_zero]
  · intro hd
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (Nat.add_zero d)) hd

/-- The framing of the last component joins an exponential to the integral. -/
theorem framedLinkIntegral_snoc {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (f : Fin n → ℤ) (b : ℤ) :
    framedLinkIntegral ⟨L, Fin.snoc f b⟩ = Space.Completed.connectedSum (Fin.last n)
      (framedIntegral.expTheta ((b : ℂ) / 2)) (framedLinkIntegral ⟨L, Fin.snoc f 0⟩) := by
  obtain ⟨D, hD, hDm⟩ := L.exists_isotopic_isMorse
  rw [framedLinkIntegral_eq_finalFramedIntegral ⟨L, Fin.snoc f b⟩ hD hDm,
    framedLinkIntegral_eq_finalFramedIntegral ⟨L, Fin.snoc f 0⟩ hD hDm,
    finalFramedIntegral_eq_foldr_toFramed, finalFramedIntegral_eq_foldr_toFramed,
    ← Space.Completed.foldr_connectedSum_ite (Fin.last n) (framedIntegral.expTheta ((b : ℂ) / 2))
      ((List.finRange (n + 1)).foldr _ _),
    ← Space.Completed.foldr_connectedSum_mul]
  congr 1
  funext c x
  refine congrArg (fun a => Space.Completed.connectedSum c a x) ?_
  refine Fin.lastCases ?_ (fun c => ?_) c
  · simp only [if_true]
    rw [ Fin.snoc_last, Fin.snoc_last, Int.cast_zero, zero_div,
      framedIntegral.expTheta_zero, mul_one]
  · simp only
    rw [if_neg (Fin.castSucc_lt_last c).ne, Fin.snoc_castSucc, Fin.snoc_castSucc, one_mul]

/-- **The integral of a link with a meridian added**, with the series of the Hopf link freed of
that of the unknot.  The picture `hB1` of a diagram with a ring put in is a hypothesis. -/
theorem exists_hopf_insertion
    (hB1 : ∀ {k : ℕ} {D : ParenthesizedDiagram k} {D' : ParenthesizedDiagram (k + 1)} {j p : ℕ}
      {t : FreeMagma Unit}, D.IsRingInsertion j t p D' → ∀ {i : Fin k}, (j, p) ∈ D.walk i →
      ∀ {T : TangleB 0 k}, D.Draws T →
        ∃ (T' : TangleB 0 (k + 1)) (M : Link3 k) (M' : Link3 (k + 1)), D'.Draws T' ∧
          (circleLink3 T).IsotopicB M ∧ M.HasMeridian i M' ∧ M'.IsotopicB (circleLink3 T')) :
    ∃ L₀₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, L₀₀.IsotopicB hopfLink ∧
      ∀ {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (b : ℤ),
        ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.toLink.IsotopicB L' ∧
          ∃ L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1), L'.HasMeridian i L₂ ∧
            framedLinkIntegral ⟨L₂, Fin.snoc L.framing b⟩ =
              Space.Completed.connectedSum (Fin.last n) (framedIntegral.expTheta ((b : ℂ) / 2))
                (Space.Completed.graft i
                  (Space.Completed.connectedSum 0 (Ring.inverse (finalFramedIntegral hump 0))
                    (framedLinkIntegral ⟨L₀₀, fun _ => 0⟩))
                  (framedLinkIntegral L)) := by
  obtain ⟨φ, hφ⟩ := Associator.exists_isDrinfeldAssociator_one
  set Φ := StrandChord.CompletedChordAlgebra.evalChords ℂ 1 φ
  have hΦ : StrandChord.IsAssociator ℂ Φ := StrandChord.isAssociator_evalChords hφ
  have h1 := StrandChord.CompletedChordAlgebra.component_one_evalChords ℂ 1 hφ.component_one
  have hc := StrandChord.CompletedChordAlgebra.isComulSquare_evalChords ℂ 1 hφ.groupLike
  set G := Space.Completed.connectedSum 1
    (Ring.inverse (ParenthesizedDiagram.humpValue Φ))
    (ParenthesizedDiagram.hopfRing.combinatorialIntegral Φ) with hG
  have key : ∀ {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n),
      ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.toLink.IsotopicB L' ∧
        ∃ L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1), L'.HasMeridian i L₂ ∧
          framedLinkIntegral ⟨L₂, Fin.snoc L.framing 0⟩ =
            Space.Completed.graft i G (framedLinkIntegral L) := by
    intro n L i
    obtain ⟨D, hD⟩ := ParenthesizedDiagram.exists_presents L
    obtain ⟨hfr, T, L₁, hT, hL₁, hiso⟩ := hD
    obtain ⟨j, t, p, hs, hi⟩ := D.exists_isRingSite i
    obtain ⟨D', hD'⟩ := hs.exists_isRingInsertion
    obtain ⟨T', M, M', hT', hTM, hmer, hM'⟩ := hB1 hD' hi hT
    have he : L₁ = circleLink3 T := Knot.Link.ext fun c t => by
      rw [hL₁, circleLink3_apply, ofBoxSpace_apply]
      rfl
    refine ⟨M, hiso.trans ((Knot.Link.IsotopicB.of_eq he).trans hTM), M', hmer, ?_⟩
    have hP' : D'.Presents ⟨M', Fin.snoc L.framing 0⟩ := by
      refine ⟨fun c => ?_, T', circleLink3 T', hT', fun c t => ofBoxSpace_apply _, hM'⟩
      refine Fin.lastCases ?_ (fun c => ?_) c
      · rw [hD'.selfWrithe_last]
        exact Fin.snoc_last (α := fun _ => ℤ) _ _
      · rw [hD'.selfWrithe_castSucc, ← hfr]
        exact Fin.snoc_castSucc (α := fun _ => ℤ) _ _ _
    rw [← hP'.normalized_eq_framedLinkIntegral hΦ h1 hc, hD'.normalized_eq_graft Φ hi,
      ParenthesizedDiagram.Presents.normalized_eq_framedLinkIntegral ⟨hfr, T, L₁, hT, hL₁, hiso⟩
        hΦ h1 hc]
  obtain ⟨K, hK, L₂, hmer, hZ⟩ := key ⟨hump, fun _ => 0⟩ (0 : Fin 1)
  set ν := finalFramedIntegral hump 0 with hν
  have hU : framedLinkIntegral (⟨hump, fun _ => 0⟩ :
      Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) = ν :=
    framedLinkIntegral_eq_finalFramedIntegral _ (Knot.Link.IsotopicB.refl _)
      Invariance.isMorse_hump
  have hν1 : Space.Completed.connectedSum (0 : Fin 1) ν 1 = ν := by
    rw [← Space.Completed.mul_eq_connectedSum, mul_one]
  have hsnoc : (Fin.snoc (fun _ : Fin 1 => (0 : ℤ)) 0 : Fin 2 → ℤ) = fun _ => 0 :=
    funext fun c => by fin_cases c <;> rfl
  rw [hU, ← hν1, ← Space.Completed.connectedSum_castSucc_graft,
    graft_one, hsnoc] at hZ
  have hunit : IsUnit ν := by
    rw [hν, finalFramedIntegral_eq_inverse_of_isotopic_unknot hump Invariance.isMorse_hump
      Invariance.unknot_isotopic_hump.symm, ← framedIntegral_hump_zero_eq_toFramed,
      isUnit_ringInverse]
    exact isUnit_framedIntegral_hump
  have hGeq : Space.Completed.connectedSum 0 (Ring.inverse ν)
      (framedLinkIntegral ⟨L₂, fun _ => 0⟩) = G := by
    rw [hZ, show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
      ← Space.Completed.connectedSum_mul, Ring.inverse_mul_cancel _ hunit,
      Space.Completed.connectedSum_one]
  refine ⟨L₂, isotopicB_hopfLink_of_hasMeridian hmer (hK.symm.trans
    Invariance.unknot_isotopic_hump.symm), fun {n} L i b => ?_⟩
  obtain ⟨L', hL', M', hmer', hZ'⟩ := key L i
  exact ⟨L', hL', M', hmer', by rw [framedLinkIntegral_snoc, hZ', hGeq]⟩

end Aarhus

end
