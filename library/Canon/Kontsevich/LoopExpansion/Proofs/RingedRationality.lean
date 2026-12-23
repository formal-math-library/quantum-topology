import Canon.Kontsevich.LoopExpansion.Proofs.AxisPresentation
import Canon.Kontsevich.LoopExpansion.Proofs.LinkingPresentation
import Canon.Kontsevich.LoopExpansion.Proofs.RingPresentation
import Canon.Kontsevich.LoopExpansion.Proofs.StrutLinking
import Canon.Kontsevich.LoopExpansion.Proofs.UnknotCase
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.StrutPart

/-!
# Rationality from an unknot among rings

If pairing the rings of an unknot among rings without linking gives the value at framing zero of
a knot, then the higher loop parts of the open integral of the knot are rational over the
Alexander polynomial: the unknot is an axis of the link, and the series round the axis is a
presentation by rings with an equivariant linking matrix.

## Main results

* `SkeinStructure.LoopExpansion.exists_rational_of_ringedPairing`: rationality.
-/

open scoped Manifold
open Jacobi Jacobi.TangleSpace StrandChord GradedCompletion Kontsevich

noncomputable section

namespace SkeinStructure.LoopExpansion

open Beads

/-- The series on the halves begins with the empty diagram. -/
theorem axisHalves_zero {T : Type} [Fintype T] [DecidableEq T] (r : T → Bool)
    {A B : CompletedChordAlgebra ℚ T} (hA : component (ChordAlgebra.degreePart ℚ T) 0 A = 1)
    (hB : component (ChordAlgebra.degreePart ℚ T) 0 B = 1) :
    axisHalves ℚ r A B 0 = TangleSpace.of ℚ _ (TangleDiagram.empty (T × Bool)) := by
  have e : component (ChordAlgebra.degreePart ℚ (T × Bool)) 0
      (CompletedChordAlgebra.pull ℚ (ofHalf false) A *
        CompletedChordAlgebra.pull ℚ (ofHalf true) B) =
      component (ChordAlgebra.degreePart ℚ (T × Bool)) 0 1 := by
    rw [component_zero_mul, CompletedChordAlgebra.component_zero_pull_eq_one ℚ _ hA,
      CompletedChordAlgebra.component_zero_pull_eq_one ℚ _ hB, mul_one]
    simp
  rw [axisHalves, halvesSeries, CompletedChordAlgebra.component_glue, e,
    ← CompletedChordAlgebra.component_glue,
    CompletedChordAlgebra.glue_one (fun _ _ h => (Prod.mk.inj h).1)]
  simp
  rfl

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {w₀ : Fin 1 → ℤ} {D₀ : ParenthesizedDiagram 1} {m : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}
  {L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)}
  {D' : ParenthesizedDiagram (m + 1)}

/-- **Rationality from an unknot among rings**, one ring at least. -/
theorem exists_rational_of_ringedPairing_pos (hK : K.IsMorse) (hD₀ : D₀.Presents ⟨K, w₀⟩)
    (hm : 0 < m) (hD' : D'.Presents L') (hL : (L'.toLink.component 0).IsotopicB Knot.unknot)
    (hlk : ∀ a b, a ≠ b → L'.toLink.linkingNumber a b = 0)
    (hΦ : IsAssociator ℚ Φ) (h1 : component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (hsq : CompletedChordAlgebra.IsComulSquare ℚ Φ)
    (hcs : CompletedChordAlgebra.IsComulSquare ℂ
      (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ))
    {a : Fin m → ℚ} (ha : ∀ i, a i ≠ 0)
    (hpair : ∀ N d, d ≤ N → circlesPairing a N d
        (fun e => circleClass ℚ (m + 1) (zeroFramedValue D' Φ e : ChordDiagram.Space ℚ (m + 1))) =
      circleClass ℚ 1 (zeroFramedValue D₀ Φ d : ChordDiagram.Space ℚ 1))
    {Δ : LaurentPolynomial ℤ}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement Δ) {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ (r : ℕ) (M : Fin r → MarkedOpenDiagram ℂ),
      (∀ i, (M i).IsLoopGraph n) ∧
      (∀ i e, ∃ p : LaurentPolynomial ℚ,
        (M i).series e * LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ))
            (PowerSeries.isUnit_exp ℂ).unit Δ =
          LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℂ))
            (PowerSeries.isUnit_exp ℂ).unit p) ∧
      ∀ d, GradedCompletion.component _ d
          (loopPart ℂ n (GradedCompletion.log (openIntegral K))) =
        ∑ i, ((M i).expand.1 d : OpenSpace ℂ) := by
  obtain ⟨D, hD, T, _, _, c, hc, r, w, A, B, hA0, hB0, hA, hB, hw, hval⟩ :=
    exists_axisSeries hm L'.toLink hL hlk hΦ h1 hsq hcs
  have hDD : zeroFramedValue D Φ = zeroFramedValue D' Φ :=
    zeroFramedValue_eq_of_isotopicB hD hD' (Knot.Link.IsotopicB.refl _) hΦ h1 hcs
  rw [hDD] at hval
  set P := windingBefore r w hc with hPdef
  have hc' := isCutting_componentHalves r hc
  have hy := axisHalves_mem ℚ r A B
  have h0 : axisHalves ℚ r A B 0 = TangleSpace.of ℚ _ (TangleDiagram.empty (T × Bool)) :=
    axisHalves_zero r hA0 hB0
  have hys : IsSplitSquare ℚ (axisHalves ℚ r A B) :=
    isSplitSquare_strandClassHom (isComulSquare_halvesSeries hA hB)
  have hM : ∀ z, PowerSeries.rescale (P z) (PowerSeries.exp ℚ) ∈ Set.range expHom := fun z => by
    obtain ⟨n, hn⟩ := windingBefore_mem r w hc hw z
    rw [hPdef, ← hn]
    exact rescale_intCast_exp_mem_range n
  have hY := connectedTerm_mem ℚ hc' P hy (M := Set.range expHom) ⟨1, map_one _⟩ hM
  have hone : closedSymmetrization ℚ m (castKinds ℚ
      (ringKinds_asterisk (m := m) SiteKind.asterisk).symm
      (component _ 1 (freeSeries ℚ hc' P hy))) =
      circleClass ℚ (m + 1) (zeroFramedValue D' Φ 1 : ChordDiagram.Space ℚ (m + 1)) := by
    refine Eq.trans ?_ (hval 1).symm
    rw [axisSeries]
    refine congrArg (fun x => closedSymmetrization ℚ m (castKinds ℚ _ x)) ?_
    rw [Finset.sum_eq_single (0, 1) (fun q hq hne => ?_) (by simp), component_zero_wheelsElement]
    · rw [union_eq_colourHom_mul ℚ (withColour fun _ : Fin m => SiteKind.asterisk) none rfl,
        map_one, one_mul]
    · obtain ⟨q, q'⟩ := q
      obtain ⟨rfl, rfl⟩ : q = 1 ∧ q' = 0 := by
        simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        simp only [ne_eq, Prod.mk.injEq] at hne
        omega
      rw [component_one_wheelsElement, map_zero, LinearMap.zero_apply]
  have hcount := chordCount_connectedTerm_one_eq_zero hc' P hy hD' hΦ h1 hcs hlk hone h0 hys
  obtain ⟨W, R, hW, hR, hYW⟩ := exists_hermitian_strutExpand (hY 1)
  exact exists_rational_of_linkingPresentation hK ha hW
    (eval_one_eq_zero_of_chordCount hW hR hYW fun i j => hcount (some i) (some j))
    (component_zero_freeSeries ℚ hc' P hy h0) hY
    (component_log_freeSeries ℚ hc' P hy h0 hys) ⟨R, hR, hYW⟩
    (fun N d hN => component_openIntegral_eq_baseChange_ringPairing hD₀ hK hΦ h1 hcs a
      (fun e => (hval e).symm) hpair hN) hΔ hn

/-- Without rings the pairing keeps the series. -/
theorem circlesPairing_fin_zero (a : Fin 0 → ℚ) (N d : ℕ)
    (c : ℕ → TangleSpace ℚ (allCircles (Fin 1))) : circlesPairing a N d c = c d := by
  rw [circlesPairing_apply, Fintype.piFinset_of_isEmpty, Fintype.sum_unique]
  simp only [pairWeight, Finset.univ_eq_empty, Finset.prod_empty, one_smul, Finset.sum_empty,
    add_zero]
  rw [ringsPairing, List.finRange_zero, List.map_nil, LinearMap.comp_apply, ringSteps]
  induction c d using TangleSpace.induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]
  | hof E =>
    refine (restrictSites_of ..).trans ((dif_pos fun l => ?_).trans
      (of_iso (TangleDiagram.Iso.of_same (V := E.V) (L := E.L) rfl
        (fun s => by rw [Subsingleton.elim (α := Fin 1) s 0]) ..)))
    obtain ⟨s, hs⟩ := E.legs_cover l
    exact ⟨0, Subsingleton.elim (α := Fin 1) s 0 ▸ hs⟩

/-- **Rationality from an unknot among rings.** -/
theorem exists_rational_of_ringedPairing {m : ℕ} {D' : ParenthesizedDiagram (m + 1)}
    {L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)}
    (hK : K.IsMorse) (hD₀ : D₀.Presents ⟨K, w₀⟩) (hD' : D'.Presents L')
    (hL : (L'.toLink.component 0).IsotopicB Knot.unknot)
    (hlk : ∀ a b, a ≠ b → L'.toLink.linkingNumber a b = 0)
    (hΦ : IsAssociator ℚ Φ) (h1 : component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (hsq : CompletedChordAlgebra.IsComulSquare ℚ Φ)
    (hcs : CompletedChordAlgebra.IsComulSquare ℂ
      (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ))
    {a : Fin m → ℚ} (ha : ∀ i, a i ≠ 0)
    (hpair : ∀ N d, d ≤ N → circlesPairing a N d
        (fun e => circleClass ℚ (m + 1) (zeroFramedValue D' Φ e : ChordDiagram.Space ℚ (m + 1))) =
      circleClass ℚ 1 (zeroFramedValue D₀ Φ d : ChordDiagram.Space ℚ 1))
    {Δ : LaurentPolynomial ℤ}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement Δ) {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ (r : ℕ) (M : Fin r → MarkedOpenDiagram ℂ),
      (∀ i, (M i).IsLoopGraph n) ∧
      (∀ i e, ∃ p : LaurentPolynomial ℚ,
        (M i).series e * LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ))
            (PowerSeries.isUnit_exp ℂ).unit Δ =
          LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℂ))
            (PowerSeries.isUnit_exp ℂ).unit p) ∧
      ∀ d, GradedCompletion.component _ d
          (loopPart ℂ n (GradedCompletion.log (openIntegral K))) =
        ∑ i, ((M i).expand.1 d : OpenSpace ℂ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  swap
  · exact exists_rational_of_ringedPairing_pos hK hD₀ hm hD' hL hlk hΦ h1 hsq hcs ha hpair hΔ hn
  refine exists_rational_of_wheels hK (fun d => ?_) hΔ hn
  have hO : L'.toLink.IsotopicB hump :=
    (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun j t => by
      rw [Subsingleton.elim (α := Fin 1) j 0]; rfl)).trans
        (hL.trans Invariance.unknot_isotopic_hump)
  obtain ⟨D₁, hD₁⟩ := ParenthesizedDiagram.exists_presents
    (⟨hump, fun _ => 0⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
  have hsame := zeroFramedValue_eq_of_isotopicB hD' hD₁ hO hΦ h1 hcs
  obtain ⟨g, hg⟩ := exists_symmetrizationAt_eq fun d =>
    ofChordSpace ℚ (zeroFramedValue D₁ Φ d : ChordDiagram.Space ℚ 1)
  rw [← component_openIntegral_of_unknot (K := hump) Invariance.isMorse_hump
      Invariance.unknot_isotopic_hump.symm,
    component_openIntegral_eq_baseChange_zeroFramed hD₁ Invariance.isMorse_hump hΦ h1 hcs (hg d),
    component_openIntegral_eq_baseChange_zeroFramed hD₀ hK hΦ h1 hcs]
  rw [hg d, ← knotCircle_circleClass, ← knotCircle_circleClass, ← hpair d d le_rfl,
    circlesPairing_fin_zero, hsame]

end SkeinStructure.LoopExpansion

end
