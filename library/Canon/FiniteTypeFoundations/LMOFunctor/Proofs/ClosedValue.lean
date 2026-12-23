import Canon.Aarhus.Proofs.Assembly.Closings
import Canon.Aarhus.Proofs.ForestClosureChords
import Canon.Aarhus.Proofs.IntegralTruncated
import Canon.Aarhus.Proofs.ReducedClosure
import Canon.Aarhus.Proofs.Truncation
import Canon.Bridge.Proofs.Jacobi.Completed
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.ClosedIota
import Canon.Lemmas.FiniteTypeFoundations.Associator.DegreeOne
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedBaseChange
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedRelabel
import Canon.Lemmas.Kontsevich.Combinatorial.KnizhnikZamolodchikov
import Canon.Lemmas.LMO.RationalSeries

/-!
# The integral of the lift of a closed diagram

Let a closed q-tangle diagram be that of a framed link, and let a rational series of open diagrams
be Gaussian and symmetrise to the value of the diagram with one more `ν` on every component. Its
formal Gaussian integral is, over the complex numbers, the prenormalised Århus integral of every
string link that closes to the link.

## Main results

* `FiniteTypeFoundations.circleChords_withNu_eq_modifiedIntegral`.
* `FiniteTypeFoundations.baseChange_gaussianIntegral_eq_preIntegral`.
-/

open scoped Manifold
open StrandChord Jacobi
open StrandChord.CompletedChordAlgebra (IsComulSquare)

noncomputable section

namespace FiniteTypeFoundations

open Kontsevich (ParenthesizedDiagram)

variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}

/-- The series on circles of a closed diagram with one more `ν` on every component is the modified
integral of a Morse position of its framed link. -/
theorem circleChords_withNu_eq_modifiedIntegral {Ψ : CompletedChordAlgebra ℂ (Fin 3)}
    (hΨ : IsAssociator ℂ Ψ) (hc : IsComulSquare ℂ Ψ) {D : QTangleDecomposition X} (e : X ≃ Fin k)
    {P : ParenthesizedDiagram k} (hl : D.levels = P.slices) (ht : D.top = 1)
    (hw : ∀ i, D.walk (e.symm i) = P.walk i)
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hP : P.Presents L) :
    circleChords ℂ (CompletedChordAlgebra.pull ℂ (fun i => some (e.symm i))
        (D.withNu Ψ fun x => D.numMinima x + 1)) =
      LMO.modifiedIntegral ⟨(Kontsevich.framedLinkIntegral.morsePosition L).1, L.framing⟩ := by
  have h0 := hΨ.component_zero
  rw [QTangleDecomposition.pull_withNu_renamed]
  refine (circleChords_prod_beadOn_mul ℂ _
    (fun i => nu Ψ ^ (D.numMinima (e.symm i) + 1)) _).trans ?_
  rw [circleChords_compositeValue_of_parenthesized (E := D.renamed e) Ψ hl ht (funext hw)]
  refine (List.Perm.foldr_eq' (l₂ := List.finRange k)
    (f := fun i z => ChordDiagram.Space.Completed.connectedSum i
      (circleChords ℂ (nu Ψ ^ (D.numMinima (e.symm i) + 1))) z)
    ((List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map e.injective)
      (List.nodup_finRange k)).2 fun i => by simpa using ⟨e.symm i, e.apply_symm_apply i⟩)
    (fun i _ j _ z => ChordDiagram.Space.Completed.connectedSum_connectedSum_comm j i _ _ z)
      _).trans ?_
  rw [FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse
    (L := ⟨(Kontsevich.framedLinkIntegral.morsePosition L).1, L.framing⟩)
    (Kontsevich.framedLinkIntegral.morsePosition L).2.2]
  change _ = List.foldr _ (Kontsevich.framedLinkIntegral L) _
  rw [← hP.normalized_eq_framedLinkIntegral hΨ (component_one_of_isAssociator hΨ) hc,
    ParenthesizedDiagram.normalizedCombinatorialIntegral,
    ← ChordDiagram.Space.Completed.foldr_connectedSum_mul]
  refine congrArg (fun f => (List.finRange k).foldr f _) (funext fun i => funext fun z => ?_)
  have hpow : circleChords ℂ (nu Ψ ^ (D.numMinima (e.symm i) + 1)) =
      circleChords ℂ (nu Ψ) ^ (D.numMinima (e.symm i) + 1) := map_pow (circleChordsHom ℂ) _ _
  rw [hpow, circleChords_nu Ψ h0, ← QTangleDecomposition.numMinima_renamed,
    numMinima_eq_numMaxima_of_parenthesized (E := D.renamed e) hl (funext hw),
    LMO.modifiedIntegral.nu, ParenthesizedDiagram.humpValue_eq_framedIntegral_hump hΨ hc,
    ← pow_succ']

/-- The extension of the coefficients of the value of `j_n` on a diagram of chords. -/
theorem baseChange_jMap_chordsToJacobi {k : ℕ} (closed : Fin k → Bool) (n : ℕ)
    (x : ChordAlgebra ℚ (Fin k)) :
    Space.baseChange (algebraMap ℚ ℂ) Empty (LMO.jMap ℚ (skeletonKinds closed) (-2 * (n : ℚ)) n
        (skeletonKinds_interval_or_circle closed) (chordsToJacobi ℚ closed x)) =
      LMO.jMap ℂ (skeletonKinds closed) (-2 * (n : ℂ)) n (skeletonKinds_interval_or_circle closed)
        (chordsToJacobi ℂ closed (ChordAlgebra.baseChange (algebraMap ℚ ℂ) x)) := by
  induction x using ChordAlgebra.induction_smul_of with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of r D =>
    rw [ChordAlgebra.baseChange_smul_of, map_smul, map_smul, map_smulₛₗ, map_smul, map_smul]
    refine congrArg _ ?_
    have : IsEmpty (chordTangle D).V := inferInstanceAs (IsEmpty (Fin 0))
    rw [chordsToJacobi_of, chordsToJacobi_of, LMO.jMap_of, LMO.jMap_of]
    set E := chordTangle D
    let pos : E.L → ℕ := fun l => (Fintype.equivFin E.L l).1
    have hp : ∀ l, ∃ l', E.graph.pair (Sum.inr l) = Sum.inr l' := fun l => by
      rcases h : E.graph.pair (Sum.inr l) with ⟨v, -⟩ | l'
      · exact isEmptyElim v
      · exact ⟨l', rfl⟩
    choose q hq using hp
    have hqq : ∀ l, q (q l) = l := fun l =>
      Sum.inr_injective (by rw [← hq, ← hq, E.graph.pair_pair])
    have hpos : Function.Injective pos := Fin.val_injective.comp (Fintype.equivFin E.L).injective
    have hc : ∀ l l', l ≠ l' → (min (pos l) (pos (q l)) = min (pos l') (pos (q l')) ↔
        E.graph.pair (Sum.inr l) = Sum.inr l') := fun l l' hne => by
      rw [hq, Sum.inr.injEq]
      refine ⟨fun h => ?_, fun h => by rw [← h, hqq, min_comm]⟩
      rcases min_choice (pos l) (pos (q l)) with e | e <;>
        rcases min_choice (pos l') (pos (q l')) with e' | e' <;>
        rw [e, e'] at h <;> have := hpos h
      · exact absurd this hne
      · rw [this, hqq]
      · exact this
      · exact absurd (by rw [← hqq l, this, hqq]) hne
    rw [LMO.jValue_eq_code _ n E _ hc _ fun _ => rfl, LMO.jValue_eq_code _ n E _ hc _ fun _ => rfl,
      LMO.baseChange_code, map_mul, map_neg, map_ofNat, map_natCast]

/-- Closing strands does not change `j_n`. -/
theorem jMap_closeStrands {R : Type} [CommRing R] [Algebra ℚ R] {k : ℕ} (closed : Fin k → Bool)
    (δ : R) (n : ℕ) (h : ∀ s, skeletonKinds closed s = SiteKind.interval ∨
      (SiteKind.interval = SiteKind.interval ∧ skeletonKinds closed s = SiteKind.circle))
    (x : TangleSpace R (fun _ : Fin k => SiteKind.interval)) :
    LMO.jMap R (skeletonKinds closed) δ n (skeletonKinds_interval_or_circle closed)
        (TangleSpace.closeStrands R (fun _ : Fin k => SiteKind.interval) (skeletonKinds closed)
          h x) =
      LMO.jMap R (fun _ : Fin k => SiteKind.interval) δ n (fun _ => Or.inl rfl) x := by
  induction x using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D => rw [TangleSpace.closeStrands_of, LMO.jMap_of, LMO.jMap_of]

/-- Classes that agree over `ℚ` agree over `ℂ`. -/
theorem rationalClass_eq_of_mk_eq {n : ℕ} {a b : Space ℚ Empty}
    (h : Space.Truncated.mk ℚ n a = Space.Truncated.mk ℚ n b) :
    LMO.rationalClass n a = LMO.rationalClass n b := by
  rw [← sub_eq_zero, ← map_sub, Space.Truncated.mk_eq_zero_iff] at h
  rw [← sub_eq_zero, ← map_sub, LMO.rationalClass_apply, Space.Truncated.mk_eq_zero_iff]
  exact fun j hj => by rw [← Space.baseChange_vertexProj, h j hj, map_zero]

/-- **The integral of a Gaussian series that symmetrises to a series of chord diagrams.** If the
series closes to the modified integral of a Morse link, the integral is the prenormalised Århus
integral of every string link that closes to the link. -/
theorem baseChange_gaussianIntegral_eq_preIntegral_of_series (closed : Fin k → Bool)
    {y : CompletedChordAlgebra ℚ (Fin k)}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hmorse : L.toLink.IsMorse)
    (hy : circleChords ℂ (CompletedChordAlgebra.baseChange (algebraMap ℚ ℂ) y) =
      LMO.modifiedIntegral L)
    {T : TangleB k 0} (hT : T.IsMorse) (hTL : T.ClosesTo L.toLink)
    {Lam : Matrix (Colour k) (Colour k) ℚ} (hLam : Lam.map (algebraMap ℚ ℂ) = Aarhus.matrixOf L)
    (hdet : IsUnit Lam.det)
    {G' : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds k))}
    (hG' : ∀ d, TangleSpace.closeStrands ℚ (fun _ : Fin k => SiteKind.interval)
        (skeletonKinds closed) (fun i => by cases h : closed i <;> simp [skeletonKinds, h])
        (symmetrization ℚ (List.finRange k) (colourKinds k) (fun _ => SiteKind.interval)
          (List.nodup_finRange k) (fun _ _ => ⟨rfl, rfl⟩)
          (fun t ht => absurd (List.mem_finRange t) ht) (GradedCompletion.component _ d G')) =
      (completedChordsToJacobi ℚ closed y).1 d)
    (hgauss : IsGaussian Lam G') :
    Space.Completed.baseChange (algebraMap ℚ ℂ) (gaussianIntegral Lam G') =
      Aarhus.preIntegral T L := by
  set f := algebraMap ℚ ℂ
  have hterm : ∀ n d, ∃ a : Space ℚ Empty,
      Jacobi.closedValue ℚ k n (GradedCompletion.component _ d G') = Space.Truncated.mk ℚ n a ∧
        LMO.rationalClass n a =
          Space.Truncated.mk ℂ n (LMO.iota ℂ n k (LMO.modifiedIntegral L d)) := by
    intro n d
    refine ⟨LMO.jMap ℚ (skeletonKinds closed) (-2 * (n : ℚ)) n
      (skeletonKinds_interval_or_circle _) ((completedChordsToJacobi ℚ closed y).1 d), ?_, ?_⟩
    · rw [← hG' d, jMap_closeStrands, neg_mul]
      rfl
    · rw [LMO.rationalClass_apply, completedChordsToJacobi_apply, baseChange_jMap_chordsToJacobi,
        ← CompletedChordAlgebra.component_baseChange, ← completedChordsToJacobi_apply,
        jMap_completedChordsToJacobi, hy]
  choose a ha ha' using hterm
  refine GradedCompletion.ext fun n => ?_
  have h := Aarhus.iotaClass_modifiedIntegral_eq (L := L) hmorse
    (Aarhus.isReducedClosure_of_closesTo hT hTL)
    (Aarhus.isGaussian_of_closesTo (fun {_ _ _} => Aarhus.isReducedClosure_of_closesTo) hT hTL)
    (by rw [← hLam, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hdet.map f) n
  have hq := rationalClass_eq_of_mk_eq (n := n)
    (a := ∑ d ∈ Finset.range (n * (k + 1) + 1), a n d)
    (b := (-Lam).det ^ n • ∑ j ∈ Finset.range (n + 1),
      GradedCompletion.component (Space.degreePart ℚ) j (gaussianIntegral Lam G'))
    (by
      rw [map_sum, map_smul, ← Jacobi.sum_closedValue_eq_integral hgauss hdet n]
      exact Finset.sum_congr rfl fun d _ => (ha n d).symm)
  rw [map_sum, Finset.sum_congr rfl fun d _ => ha' n d] at hq
  rw [LMO.omega.iotaClass, map_sum, hq, ← hLam] at h
  have hdetc : (-Lam.map f).det = f (-Lam).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_neg f (map_neg f)]
  rw [LMO.rationalClass_apply, map_smulₛₗ, map_sum, map_smul, map_pow, hdetc] at h
  have h2 := congrArg (LMO.omegaSeries.topPart ℂ n)
    (smul_right_injective _ (pow_ne_zero n ((map_ne_zero f).2
      (by rw [Matrix.det_neg]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet.ne_zero))) h)
  rw [LMO.omegaSeries.topPart_toTruncated, LMO.omegaSeries.topPart_mk, map_sum,
    Finset.sum_eq_single n (fun j _ hj => Space.vertexProj_of_mem_ne ℂ (by omega)
      (Space.baseChange_mem_degreePart f (GradedCompletion.component_mem j _)))
      (by simp), Space.vertexProj_of_mem ℂ _
      (Space.baseChange_mem_degreePart f (GradedCompletion.component_mem n _))] at h2
  rw [Space.Completed.component_baseChange]
  exact h2

/-- **The integral of a lift is the prenormalised Århus integral.** -/
theorem baseChange_gaussianIntegral_eq_preIntegral {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {D : QTangleDecomposition X} (e : X ≃ Fin k)
    {P : ParenthesizedDiagram k} (hl : D.levels = P.slices) (ht : D.top = 1)
    (hw : ∀ i, D.walk (e.symm i) = P.walk i)
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hP : P.Presents L)
    {T : TangleB k 0} (hT : T.IsMorse) (hTL : T.ClosesTo L.toLink)
    {Lam : Matrix (Colour k) (Colour k) ℚ} (hLam : Lam.map (algebraMap ℚ ℂ) = Aarhus.matrixOf L)
    (hdet : IsUnit Lam.det)
    {G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : X => SiteKind.asterisk))}
    (hlift : IsSymmetrizedLift D.closed
      (completedChordsToJacobi ℚ D.closed (D.withNu Φ fun x => D.numMinima x + 1)) G)
    {G' : GradedCompletion (TangleSpace.degreePart ℚ (colourKinds k))}
    (hG' : ∀ d, GradedCompletion.component _ d G' =
      GaussianParts.recolour (κ := fun _ : X => SiteKind.asterisk) (fun _ => rfl) e (G.1 d))
    (hgauss : IsGaussian Lam G') :
    Space.Completed.baseChange (algebraMap ℚ ℂ) (gaussianIntegral Lam G') =
      Aarhus.preIntegral T L := by
  set L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k :=
    ⟨(Kontsevich.framedLinkIntegral.morsePosition L).1, L.framing⟩
  obtain ⟨hiso, hmorse⟩ := (Kontsevich.framedLinkIntegral.morsePosition L).2
  have hmat : Aarhus.matrixOf L' = Aarhus.matrixOf L :=
    congrArg (fun M => M.map (Int.cast : ℤ → ℂ)) (Aarhus.linkingMatrix_eq_of_isotopicB hiso)
  have hpre : Aarhus.preIntegral T L' = Aarhus.preIntegral T L := by
    unfold Aarhus.preIntegral
    rw [hmat]
  rw [← hpre]
  refine baseChange_gaussianIntegral_eq_preIntegral_of_series (fun i => D.closed (e.symm i))
    (L := L') (y := CompletedChordAlgebra.pull ℚ (fun i => some (e.symm i))
      (D.withNu Φ fun x => D.numMinima x + 1)) hmorse ?_ hT
    (Aarhus.closesTo_of_isotopicB hTL hiso) (hLam.trans hmat.symm) hdet (fun d => ?_) hgauss
  · rw [CompletedChordAlgebra.baseChange_pull, baseChange_withNu _ D hΦ.component_zero,
      circleChords_withNu_eq_modifiedIntegral (hΦ.baseChange _) (isComulSquare_baseChange hG) e hl
        ht hw hP]
  · rw [completedChordsToJacobi_rename, ← hlift d, joinSpace_symmetrizeClose, hG']

end FiniteTypeFoundations

end
