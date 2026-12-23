import Canon.Aarhus.Proofs.RationalSurgery.Chains
import Canon.Aarhus.Proofs.RationalSurgery.HopfMeridian
import Canon.Aarhus.Proofs.RationalSurgery.HopfValue
import Canon.Aarhus.Proofs.RationalSurgery.Insertion
import Canon.Kontsevich.LoopExpansion.Proofs.OpenHopf
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.RingDraws
import Canon.Lemmas.SkeinStructure.LoopExpansion.Rational.Kernel
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.Closed

/-!
# The ring round the planar unknot

For an associator with rational coefficients, a ring round the planar unknot, with the factor of
the unknot put on the ring and the wire opened, is the kernel `Ω(x) · exp X` with `x` symmetrised
onto the ring.  Over `ℂ` this is the value of the Hopf link; the change of coefficients from `ℚ`
is injective.

## Main results

* `SkeinStructure.LoopExpansion.openCircle_circleClass_hopfRing_rat`: the ring round the planar
  unknot, with the wire open.
-/

open scoped Manifold

noncomputable section

namespace SkeinStructure.LoopExpansion

open ChordDiagram Kontsevich Aarhus StrandChord

/-- **The ring round the planar unknot**, with the factor of the unknot put on the ring, is the
Hopf link with that factor taken off the circle of the unknot. -/
theorem exists_connectedSum_hopfRing {Φ : CompletedChordAlgebra ℂ (Fin 3)}
    (hΦ : IsAssociator ℂ Φ)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0)
    (hc : CompletedChordAlgebra.IsComulSquare ℂ Φ) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, L.IsotopicB hopfLink ∧
      Space.Completed.connectedSum 1 (Ring.inverse (ParenthesizedDiagram.humpValue Φ))
          (ParenthesizedDiagram.hopfRing.combinatorialIntegral Φ) =
        Space.Completed.connectedSum 0 (Ring.inverse (finalFramedIntegral hump 0))
          (framedLinkIntegral ⟨L, fun _ => 0⟩) := by
  set K : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 := ⟨hump, fun _ => 0⟩ with hKdef
  set ν := finalFramedIntegral hump 0 with hν
  obtain ⟨D, hD⟩ := ParenthesizedDiagram.exists_presents K
  obtain ⟨hfr, T, L₁, hT, hL₁, hiso⟩ := hD
  obtain ⟨j, t, p, hs, hi⟩ := D.exists_isRingSite (0 : Fin 1)
  obtain ⟨D', hD'⟩ := hs.exists_isRingInsertion
  obtain ⟨T', M, M', hT', hTM, hmer, hM'⟩ := hD'.exists_draws hi hT
  have he : L₁ = circleLink3 T := Knot.Link.ext fun c t => by
    rw [hL₁, circleLink3_apply, ofBoxSpace_apply]
    rfl
  have hP' : D'.Presents ⟨M', fun _ => 0⟩ := by
    refine ⟨fun c => ?_, T', circleLink3 T', hT', fun c t => ofBoxSpace_apply _, hM'⟩
    refine Fin.lastCases ?_ (fun c => ?_) c
    · rw [hD'.selfWrithe_last]
    · rw [hD'.selfWrithe_castSucc, ← hfr]
  have hU : framedLinkIntegral K = ν :=
    framedLinkIntegral_eq_finalFramedIntegral _ (Knot.Link.IsotopicB.refl _)
      Invariance.isMorse_hump
  have hν1 : Space.Completed.connectedSum (0 : Fin 1) ν 1 = ν := by
    rw [← Space.Completed.mul_eq_connectedSum, mul_one]
  have hunit : IsUnit ν := by
    rw [hν, finalFramedIntegral_eq_inverse_of_isotopic_unknot hump Invariance.isMorse_hump
      Invariance.unknot_isotopic_hump.symm, ← framedIntegral_hump_zero_eq_toFramed,
      isUnit_ringInverse]
    exact isUnit_framedIntegral_hump
  have hK : Knot.Link.IsotopicB hump M :=
    hiso.trans ((Knot.Link.IsotopicB.of_eq he).trans hTM)
  refine ⟨M', isotopicB_hopfLink_of_hasMeridian hmer (hK.symm.trans
    Invariance.unknot_isotopic_hump.symm), ?_⟩
  rw [← hP'.normalized_eq_framedLinkIntegral hΦ h1 hc, hD'.normalized_eq_graft Φ hi,
    ParenthesizedDiagram.Presents.normalized_eq_framedLinkIntegral ⟨hfr, T, L₁, hT, hL₁, hiso⟩
      hΦ h1 hc, hU]
  have key : ∀ X : Space.Completed ℂ 2, Space.Completed.graft (0 : Fin 1) X ν =
      Space.Completed.connectedSum 0 ν X := fun X => by
    conv_lhs => rw [← hν1, ← Space.Completed.connectedSum_castSucc_graft, Aarhus.graft_one]
    rfl
  rw [key, ← Space.Completed.connectedSum_mul, Ring.inverse_mul_cancel _ hunit,
    Space.Completed.connectedSum_one]

variable [Fact (∀ s : Fin 2, (![Jacobi.SiteKind.interval, Jacobi.SiteKind.asterisk] :
    Fin 2 → Jacobi.SiteKind) s = Jacobi.SiteKind.interval ∨
  (![Jacobi.SiteKind.interval, Jacobi.SiteKind.asterisk] : Fin 2 → Jacobi.SiteKind) s =
    Jacobi.SiteKind.asterisk)]

local instance : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- **The ring round the planar unknot over `ℚ`**, with the wire open: the kernel, the colour
symmetrised onto the ring. -/
theorem openCircle_circleClass_hopfRing_rat {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hΦ : IsAssociator ℚ Φ)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (hc : CompletedChordAlgebra.IsComulSquare ℂ
      (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ)) (d : ℕ) :
    openCircle ℚ isOpening_wire (circleClass ℚ 2 (Space.Completed.connectedSum 1
        (Ring.inverse (ParenthesizedDiagram.humpValue Φ))
        (ParenthesizedDiagram.hopfRing.combinatorialIntegral Φ) d : Space ℚ 2)) =
      Jacobi.symmetrizationAt ℚ (1 : Fin 2) ![Jacobi.SiteKind.interval, Jacobi.SiteKind.asterisk]
        ![Jacobi.SiteKind.interval, Jacobi.SiteKind.circle] (Or.inr ⟨Or.inl rfl, rfl⟩)
        (fun t ht => by fin_cases t <;> simp_all)
        (GradedCompletion.component _ d (Jacobi.TangleSpace.kernel ℚ
          ![Jacobi.SiteKind.interval, Jacobi.SiteKind.asterisk] 0 1 (by decide) rfl)) := by
  refine baseChange_rat_injective (L := ℂ) _ ?_
  rw [baseChange_symmetrizationAt]
  refine Eq.trans ?_ (congrArg _ (baseChange_component_kernel (L := ℂ)
    (κ := ![Jacobi.SiteKind.interval, Jacobi.SiteKind.asterisk]) 0 1 (by decide) rfl d).symm)
  rw [baseChange_openCircle, baseChange_circleClass, ← Space.Completed.mapCoeff_apply,
    Space.Completed.mapCoeff_connectedSum, Space.Completed.mapCoeff_ringInverse _ _
      (ParenthesizedDiagram.humpValue_apply_zero hΦ.component_zero),
    ParenthesizedDiagram.mapCoeff_humpValue _ hΦ.component_zero,
    ParenthesizedDiagram.mapCoeff_combinatorialIntegral _ _ hΦ.component_zero]
  obtain ⟨L, hL, hG⟩ := exists_connectedSum_hopfRing (hΦ.baseChange (algebraMap ℚ ℂ))
    (by rw [CompletedChordAlgebra.component_baseChange, h1, map_zero]) hc
  rw [hG]
  refine openCircle_circleClass_hopfWire (fun e => ?_) d
  obtain ⟨D, hD, hDm⟩ := L.exists_isotopic_isMorse
  simpa [framedLinkIntegral_eq_finalFramedIntegral ⟨L, _⟩ hD hDm,
    finalFramedIntegral_eq_foldr_toFramed, show List.finRange 2 = [0, 1] from rfl,
    framedIntegral.expTheta_zero, Space.Completed.connectedSum_one]
    using framedLinkIntegral_hopfLink_one_mem_closurePairs hL e

end SkeinStructure.LoopExpansion

end
