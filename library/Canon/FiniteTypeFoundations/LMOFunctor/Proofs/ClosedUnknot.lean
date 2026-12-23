import Canon.FiniteTypeFoundations.LMOFunctor.Invariant
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.ClosedValue
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedGaussian
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GroupLike
import Canon.Lemmas.FiniteTypeFoundations.QTangle.OpenSeriesGaussian
import Canon.Kontsevich.Framed
import Canon.Lemmas.Kontsevich.Integral
import Canon.Lemmas.StrandChord.ClosureFramedChord

/-!
# The integrals of the unknots with framing `±1`

The series `U±` of Cheptea, Habiro and Massuyeau is the series of trivalent graphs that becomes,
over the complex numbers, the prenormalised Århus integral of the straight strand with framing
`±1`.

## Main results

* `FiniteTypeFoundations.exists_unknotFactor_eq_ofClosed`.
-/

open scoped Manifold
open StrandChord Jacobi
open StrandChord.CompletedChordAlgebra (IsComulSquare)
open Kontsevich (ParenthesizedDiagram)

noncomputable section

namespace FiniteTypeFoundations

/-- The chord from the strand to itself closes to the diagram with one chord. -/
theorem circleChord_pow {R : Type*} [CommRing R] (d : ℕ) :
    ChordAlgebra.closures R id (fun i : Fin 1 => [i])
        (ChordAlgebra.of R (Fin 1) (StrandChord.Diagram.chord 0 0) ^ d) =
      ChordDiagram.Space.of R (ChordDiagram.OnCircles.mk ![[0, 0]] (by decide)) ^ d := by
  induction d with
  | zero =>
    rw [pow_zero, pow_zero, ChordAlgebra.closures_one R (fun s i => by simp)
      (fun _ => List.nodup_singleton _), ChordDiagram.Space.one_eq_of]
    exact ChordDiagram.Space.ofWords_of_isCode R ChordDiagram.isCode_empty
  | succ d ih =>
    have hs : ∀ s : Fin 1, s ∈ [(0 : Fin 1)] := fun s =>
      List.mem_singleton.2 (Subsingleton.elim _ _)
    rw [pow_succ' (ChordDiagram.Space.of R _), ← ih,
      ChordAlgebra.closures_eq_closure R (o := fun i : Fin 1 => [i]) hs, pow_succ]
    have h := ChordAlgebra.closure_mul_chord_mul (R := R) (List.nodup_singleton (0 : Fin 1)) 0
      (ChordAlgebra.of R (Fin 1) (StrandChord.Diagram.chord 0 0) ^ d) 1
    rwa [mul_one, mul_one] at h

/-- The exponential of a multiple of the chord from the strand to itself closes to the exponential
of the same multiple of the diagram with one chord. -/
theorem circleChords_exp_smul_halfChord (ε : ℂ) :
    circleChords ℂ (GradedCompletion.exp
        (ε • CompletedChordAlgebra.halfChord ℂ (0 : Fin 1) 0)) =
      Kontsevich.framedIntegral.expTheta (ε / 2) := by
  funext d
  apply Subtype.ext
  set c := ChordAlgebra.of ℂ (Fin 1) (StrandChord.Diagram.chord 0 0)
  set H := ε • CompletedChordAlgebra.halfChord ℂ (0 : Fin 1) 0
  set u := CompletedChordAlgebra.ofDiagram ℂ (StrandChord.Diagram.chord (0 : Fin 1) 0)
  have hu : ∀ n d, GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 1)) d (u ^ n) =
      if d = n then c ^ n else 0 := fun n d => by
    rw [← CompletedChordAlgebra.ofDiagram_pow, CompletedChordAlgebra.component_ofDiagram,
      StrandChord.Diagram.degree_chord_pow, map_pow]
  have hH : ∀ n d, GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 1)) d (H ^ n) =
      if d = n then (ε / 2) ^ n • c ^ n else 0 := fun n d => by
    have e : H = (ε / 2) • u := by
      change ε • (algebraMap ℚ ℂ 2⁻¹ • u) = _
      rw [smul_smul, map_inv₀, map_ofNat, div_eq_mul_inv]
    rw [e, smul_pow, map_smul, hu]
    split_ifs <;> simp
  have hglue : ∀ n,
      ChordAlgebra.glue ℂ (fun a : Fin 1 => (a, 0)) (fun _ => true) (c ^ n) = c ^ n := fun n => by
    have hc : CompletedChordAlgebra.glue ℂ (fun a : Fin 1 => (a, 0)) (fun _ => true) u = u := by
      refine GradedCompletion.ext fun d => ?_
      simp only [CompletedChordAlgebra.component_glue, u, CompletedChordAlgebra.component_ofDiagram]
      split_ifs
      · rw [ChordAlgebra.glue_of ℂ (fun _ _ h => (Prod.mk.inj h).1)]
        have hs : (StrandChord.Diagram.chord (0 : Fin 1) 0).glueSign (fun _ => true) = 1 :=
          (Diagram.glueSign_not (fun _ => false) _).trans
            (Diagram.glueSign_eq_one fun _ _ => rfl)
        rw [hs, one_smul]
        congr 1
        decide +kernel
      · rw [map_zero]
    have h := congrArg (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 1)) n)
      (CompletedChordAlgebra.glue_turnAll_pow u n)
    rwa [hc, CompletedChordAlgebra.component_glue, hu, if_pos rfl] at h
  rw [circleChords_apply, CompletedChordAlgebra.component_glue, GradedCompletion.component_exp,
    map_sum, map_sum, Finset.sum_eq_single d]
  · rw [hH, if_pos rfl, map_smul, map_smul, map_smul, map_smul, hglue, circleChord_pow, smul_smul]
    change _ = ((ε / 2) ^ d / (d.factorial : ℂ)) • _
    congr 1
    rw [map_inv₀, map_natCast, div_eq_inv_mul ((ε / 2) ^ d)]
  · intro n _ hne
    rw [hH, if_neg (fun h => hne h.symm), smul_zero, map_zero, map_zero]
  · simp

/-- The modified integral of the framed unknot drawn as the hump. -/
theorem circleChords_framedUnknot {Ψ : CompletedChordAlgebra ℂ (Fin 3)}
    (hΨ : IsAssociator ℂ Ψ) (hc : IsComulSquare ℂ Ψ) (ε : ℤ) :
    circleChords ℂ (nu Ψ * (nu Ψ * GradedCompletion.exp
        ((ε : ℂ) • CompletedChordAlgebra.halfChord ℂ (0 : Fin 1) 0))) =
      LMO.modifiedIntegral (LMO.omega.unknot ε) := by
  change circleChordsHom ℂ _ = _
  rw [map_mul, map_mul]
  change circleChords ℂ (nu Ψ) * (circleChords ℂ (nu Ψ) * circleChords ℂ _) = _
  rw [circleChords_exp_smul_halfChord, circleChords_nu Ψ hΨ.component_zero,
    ParenthesizedDiagram.humpValue_eq_framedIntegral_hump hΨ hc,
    FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse
      (L := LMO.omega.unknot ε) Kontsevich.Invariance.isMorse_hump, LMO.modifiedIntegral.nu,
    Kontsevich.finalFramedIntegral, List.finRange_succ, List.finRange_zero]
  simp only [List.map_nil, List.foldr_cons, List.foldr_nil, LMO.omega.unknot,
    ← ChordDiagram.Space.Completed.mul_eq_connectedSum, Kontsevich.finalIntegral.numMaxima,
    Kontsevich.numCritical_of_height_eq_humpHeight Kontsevich.hump rfl,
    show (4 : ℕ) / 2 = 2 from rfl]
  rw [Kontsevich.framedIntegral_eq_mul Kontsevich.hump (fun _ => ε),
    ← Kontsevich.framedIntegral_hump_zero_eq_toFramed]
  have hu : IsUnit (Kontsevich.framedIntegral Kontsevich.hump 0) :=
    ChordDiagram.Space.Completed.isUnit_of_apply_zero _
      (Kontsevich.framedIntegral_apply_zero Kontsevich.hump 0)
  generalize Kontsevich.framedIntegral Kontsevich.hump 0 = a at hu ⊢
  obtain ⟨a, rfl⟩ := hu
  simp only [Ring.inverse_unit, pow_two, ← mul_assoc]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- **The integral `U±` is the prenormalised Århus integral of the framed unknot**, read among
diagrams with coloured legs. -/
theorem exists_unknotFactor_eq_ofClosed {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ y, unknotFactor Φ ε = JacobiSeries.ofClosed Empty y ∧
      Space.Completed.baseChange (algebraMap ℚ ℂ) y = Aarhus.unknotIntegral ε := by
  set Z := nu Φ * (nu Φ * GradedCompletion.exp
    ((ε : ℚ) • CompletedChordAlgebra.halfChord ℚ (0 : Fin 1) 0))
  set Lam : Matrix (Colour 1) (Colour 1) ℚ := Matrix.of fun _ _ => (ε : ℚ)
  set G : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds 1)) :=
    GradedCompletion.mk _ fun d =>
      ⟨intervalEquiv.symm ((completedChordsToJacobi ℚ (fun _ : Fin 1 => false) Z).1 d),
        intervalEquiv_symm_mem_degreePart ((completedChordsToJacobi ℚ _ Z).2 d)⟩
  have hGd : ∀ d, GradedCompletion.component _ d G =
      intervalEquiv.symm ((completedChordsToJacobi ℚ (fun _ : Fin 1 => false) Z).1 d) :=
    fun d => GradedCompletion.component_mk _ _
  have h0 := hG.component_zero
  have hZ : IsComulSquare ℚ Z :=
    (isComulSquare_nu h0 hG.comul_component).mul ((isComulSquare_nu h0 hG.comul_component).mul (by
      unfold CompletedChordAlgebra.halfChord
      rw [smul_smul]
      exact CompletedChordAlgebra.isComulSquare_exp_smul_chord _ _ _))
  have hopen : openSeries (completedChordsToJacobi ℚ (fun _ : Fin 1 => false) Z) =
      ofOpenSeriesHom 1 G := ofOpenSeries_eq_hom 1 G _ fun d => (hGd d).symm
  have h1 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 1 Z =
      ((ε : ℚ) / 2) • ChordAlgebra.of ℚ (Fin 1) (StrandChord.Diagram.chord 0 0) := by
    have h1' := component_one_of_isAssociator hΦ
    have hn := QTangleDecomposition.component_zero_nu (R := ℚ) Φ h0
    rw [GradedCompletion.component_one_mul_eq_add hn (by
        rw [GradedCompletion.component_zero_mul, hn, one_mul, GradedCompletion.component_zero_exp]),
      GradedCompletion.component_one_mul_eq_add hn (GradedCompletion.component_zero_exp _),
      QTangleDecomposition.component_one_nu Φ h0 h1', zero_add, zero_add, GradedCompletion.component_one_exp, map_smul,
      CompletedChordAlgebra.component_halfChord, if_pos rfl, smul_smul]
    norm_num [div_eq_mul_inv]
  have hgA : IsGaussianAlong Lam (JacobiSeries.recolour ℚ (Sum.inr : Fin 1 → Empty ⊕ Fin 1)
      (openSeries (completedChordsToJacobi ℚ (fun _ : Fin 1 => false) Z))) := by
    refine isGaussianAlong_openSeries hZ (by ext a b; rfl) fun a b => ?_
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    rw [completedChordsToJacobi_apply, h1, map_smul, map_smul, chordsToJacobi_of,
      TangleSpace.chordCount_of]
    have hn : (chordTangle (StrandChord.Diagram.chord (0 : Fin 1) 0)).numLegs =
        TangleSpace.chordFeet (0 : Fin 1) 0 := funext fun x => by
      change (sortByHeight _ x).length = _
      unfold sortByHeight
      rw [List.length_mergeSort, Finset.length_toList]
      revert x
      decide
    have hV : Fintype.card (chordTangle (StrandChord.Diagram.chord (0 : Fin 1) 0)).V = 0 :=
      Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty (Fin 0)))
    rw [hn, if_pos ⟨hV, rfl⟩, Aarhus.strutScalar]
    simp [Lam, div_eq_inv_mul]
  rw [hopen] at hgA
  have hg : IsGaussian Lam G := isGaussian_of_isGaussianAlong hgA
  refine ⟨gaussianIntegral Lam G, ?_, ?_⟩
  · change gaussianIntegralAlong Lam (JacobiSeries.recolour ℚ (Sum.inr : Fin 1 → Empty ⊕ Fin 1)
      (openSeries (completedChordsToJacobi ℚ (fun _ : Fin 1 => false) Z))) = _
    rw [hopen]
    exact gaussianIntegralAlong_ofOpen hg
  have hmat := Aarhus.matrixOf_unknot ε
  have hdet : IsUnit Lam.det := by
    rw [Matrix.det_fin_one, isUnit_iff_ne_zero]
    rcases hε with rfl | rfl <;> norm_num [Lam]
  have hsucc : (Finset.univ : Finset (Fin 1)).toList = List.finRange 1 := by
    rw [Finset.univ_unique, Finset.toList_singleton]
    rfl
  rw [baseChange_gaussianIntegral_eq_preIntegral_of_series (fun _ => false) (y := Z)
    (L := LMO.omega.unknot ε) (T := Aarhus.straightStrand) Kontsevich.Invariance.isMorse_hump ?_
    Aarhus.straightStrand_isMorse Aarhus.straightStrand_closesTo ?_ hdet (fun d => ?_) hg]
  · unfold Aarhus.preIntegral
    rw [hmat]
    rfl
  · have e : CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Z =
        nu (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ) *
          (nu (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) Φ) * GradedCompletion.exp
            ((ε : ℂ) • CompletedChordAlgebra.halfChord ℂ (0 : Fin 1) 0)) := by
      simp only [Z, map_mul, baseChange_nu _ h0]
      congr 2
      rw [CompletedChordAlgebra.baseChange_exp, CompletedChordAlgebra.baseChange_smul, map_intCast,
        CompletedChordAlgebra.baseChange_halfChord]
    rw [e, circleChords_framedUnknot (hΦ.baseChange _) (isComulSquare_baseChange hG)]
  · rw [hmat]
    ext i j
    simp [Lam]
  · have hs : ∀ x : TangleSpace ℚ (skeletonKinds fun _ : Fin 1 => false),
        TangleSpace.closeStrands ℚ (fun _ : Fin 1 => SiteKind.interval)
          (skeletonKinds fun _ : Fin 1 => false) (fun i => Or.inl rfl) x = x := fun x => by
      induction x using TangleSpace.induction_on with
      | h0 => exact map_zero _
      | hadd a b ha hb => exact (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)
      | hsmul r a ha => exact (map_smul _ r a).trans (congrArg (r • ·) ha)
      | hof D => exact TangleSpace.closeStrands_of _ _ _ _ D
    refine (hs _).trans ?_
    rw [hGd]
    refine Eq.trans ?_ (intervalEquiv.apply_symm_apply _)
    simp only [intervalEquiv, LinearEquiv.ofBijective_apply, hsucc]
    rfl

end FiniteTypeFoundations

end
