/-
The closure of the words of a string picture as the reduced closure of the tangle.
-/
import Canon.Aarhus.Proofs.ClosingPairsParallel
import Canon.Aarhus.Proofs.ClosingPairsWord
import Canon.Aarhus.Proofs.FramingLiftRepresentatives
import Canon.Lemmas.Kontsevich.Milnor.BridgeTerm
import Canon.Lemmas.Kontsevich.Milnor.FormBound
import Canon.Lemmas.Kontsevich.Milnor.IsolatedFeet
import Canon.Lemmas.Kontsevich.Milnor.WordIntegrable
import Canon.Lemmas.Kontsevich.MorseExtension
import Canon.Lemmas.Kontsevich.Plat.Dilate
import Canon.Lemmas.Kontsevich.RationalReduction
import Canon.Lemmas.Kontsevich.Rationality.Final
import Canon.Lemmas.Kontsevich.Wheels.ZigzagDeframe
import Canon.Lemmas.StrandChord.ClosedPlat.NestClosing
import Canon.Lemmas.StrandChord.ClosuresBeads
import Canon.Lemmas.StrandChord.KohnoDrinfeld
import Canon.Lemmas.StrandChord.PlatHump
import Canon.Lemmas.StrandChord.ZigzagUnit

/-!
# The reduced closure of a string link from the words of a picture

Let a string picture present a tangle.  The series of its guarded words, glued along the strings,
times the parallels of the inverse of the zigzag and one zigzag on every strand, closes to a
series of chord diagrams on circles.  If this is the Kontsevich integral of a Morse link with one
maximum more on every component, then the link has the reduced closure of the tangle: the
parallels of the inverse zigzag are those of `ν`, and the zigzags cancel the extra maxima.

## Main results

* `Aarhus.inverse_toFramed_integral_hump`: `ν` is the closure of the inverse zigzag.
* `Aarhus.isReducedClosure_of_closing`: the reduced closure.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi StrandChord StrandChord.ClosedPlat Kontsevich Kontsevich.Milnor
open Kontsevich.stringLinkIntegral
open Kontsevich.checkedStringLinkIntegral Finset MeasureTheory

variable {m : ℕ}

/-- The inverse of the framed integral of the hump is the closure of the inverse zigzag. -/
theorem inverse_toFramed_integral_hump :
    Ring.inverse (framedIntegral.toFramed (integral hump)) =
      circleClosure ℂ (Ring.inverse (zigzag ℂ kzAssociator)) := by
  have hΦ : IsAssociator ℂ kzAssociator := kzAssociator_isAssociator
  have hC := Plat.comb_humpWord hΦ
  rw [show Plat.humpWord = Plat.platWord [((0 : Fin (2 - 1)), true)] from rfl] at hC
  rw [integral_hump_eq_comb hΦ, hC, toFramed_toReduced_circleClosure_zigzag]
  have h1 : circleClosure ℂ (zigzag ℂ kzAssociator) *
      circleClosure ℂ (Ring.inverse (zigzag ℂ kzAssociator)) = 1 := by
    rw [← circleClosure_mul, Ring.mul_inverse_cancel _ (isUnit_zigzag hΦ), circleClosure_one]
  have hu : IsUnit (circleClosure ℂ (zigzag ℂ kzAssociator)) := IsUnit.of_mul_eq_one _ h1
  refine hu.mul_left_cancel ?_
  rw [Ring.mul_inverse_cancel _ hu, h1]

/-- The closure of the zigzag reduces to the integral of the hump. -/
theorem toReduced_circleClosure_zigzag :
    ChordDiagram.Space.Completed.toReduced ℂ 1 (circleClosure ℂ (zigzag ℂ kzAssociator)) =
      integral hump := by
  have hΦ : IsAssociator ℂ kzAssociator := kzAssociator_isAssociator
  have hC := Plat.comb_humpWord hΦ
  rw [show Plat.humpWord = Plat.platWord [((0 : Fin (2 - 1)), true)] from rfl] at hC
  rw [integral_hump_eq_comb hΦ, hC]

/-- **The parallels of `ν` and the cable of the inverse zigzag are pairs.** -/
theorem parallelNu_mem_strandPairs [NeZero m] (d : ℕ) :
    (GradedCompletion.component _ d (parallelNu m),
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) d
        (CompletedChordAlgebra.pull ℂ (fun _ : Fin m => some (0 : Fin 1))
          (Ring.inverse (zigzag ℂ kzAssociator)))) ∈ strandPairs m := by
  rw [CompletedChordAlgebra.component_pull, parallelNu, GradedCompletion.component_mk]
  have h : lineNu d = openLine (ChordAlgebra.closure ℂ [0]
      (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 1)) d
        (Ring.inverse (zigzag ℂ kzAssociator)))) := by
    rw [← circleClosure_apply, ← inverse_toFramed_integral_hump]
    unfold lineNu humpPower
    rw [pow_one]
    rfl
  change (parallelStrands ℂ m (lineNu d), _) ∈ _
  rw [h]
  exact parallel_mem_strandPairs _

/-- The coefficient of a word: its iterated integral if it is guarded. -/
def guardedCoeff (M : StringPicture m) (v : List (Fin M.c × Fin M.c)) : ℂ :=
  open Classical in if M.IsGuarded v.get then M.listIntegral v else 0

/-- The raw term of degree `d` of the words of a picture: the signed guarded integrals times the
chord diagrams of the feet. -/
def guardedTerm (M : StringPicture m) (d : ℕ) :
    TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  Plat.kzScalar ^ d • ∑ w : Fin d → Fin M.c × Fin M.c,
    if ∀ j, (w j).1 < (w j).2 then
      (((Invariance.wordSign M.up w : ℤ) : ℂ) * guardedCoeff M (List.ofFn w)) •
        ofFeet (M.wordFeet w)
    else 0

theorem isGuarded_get_ofFn_iff (M : StringPicture m) {d : ℕ}
    (w : Fin d → Fin M.c × Fin M.c) :
    M.IsGuarded (List.ofFn w).get ↔ M.IsGuarded w := by
  have key : ∀ {n : ℕ} (e : n = d) (u : Fin n → Fin M.c × Fin M.c),
      (∀ i, u i = w (Fin.cast e i)) → (M.IsGuarded u ↔ M.IsGuarded w) := by
    rintro n rfl u hu
    rw [funext hu]
    rfl
  exact key List.length_ofFn _ fun i => List.get_ofFn w i

/-- The words glued along the strings and their raw term are pairs. -/
theorem guardedTerm_mem_strandPairs (M : StringPicture m) (d : ℕ) :
    (guardedTerm M d,
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) d
        (CompletedChordAlgebra.glue ℂ (strandPiece M.strand) M.up
          (Invariance.wordSeries
            (fun q => Plat.kzScalar • Invariance.chordLetter M.c q) (guardedCoeff M))))
      ∈ strandPairs m := by
  classical
  rw [guardedTerm, CompletedChordAlgebra.component_glue, Invariance.component_wordSeries,
    map_sum, Finset.smul_sum, prod_mk_sum]
  refine Submodule.sum_mem _ fun w _ => ?_
  rw [map_smul, Plat.wordProd_smul, map_smul, List.length_ofFn]
  by_cases hw : ∀ j, (w j).1 < (w j).2
  · rw [if_pos hw, smul_smul, smul_smul,
      show Plat.kzScalar ^ d * (((Invariance.wordSign M.up w : ℤ) : ℂ) *
          guardedCoeff M (List.ofFn w)) =
        guardedCoeff M (List.ofFn w) * Plat.kzScalar ^ d *
          ((Invariance.wordSign M.up w : ℤ) : ℂ) by ring, ← smul_smul, ← Prod.smul_mk]
    exact Submodule.smul_mem _ _ (glue_wordProd_mem_strandPairs M w hw)
  · obtain ⟨j, hj⟩ := not_forall.1 hw
    have h0 : Invariance.wordProd (Invariance.chordLetter M.c) (List.ofFn w) = 0 :=
      List.prod_eq_zero (List.mem_map.2 ⟨w j, List.mem_ofFn.2 ⟨j, rfl⟩, by
        rw [Invariance.chordLetter, if_neg hj]
        rfl⟩)
    rw [if_neg hw, h0, map_zero, smul_zero, smul_zero, smul_zero]
    exact (strandPairs m).zero_mem

/-- The raw term of the words deframes to the integral without framing. -/
theorem deframe_guardedTerm {M : StringPicture m} {h : ℝ} {p : Fin m → ℂ} {T : TangleB m 0}
    (hMT : M.Presents T) (hM : M.IsMorseLike h p) (hp : Function.Injective p) (d : ℕ) :
    TangleSpace.deframe ℂ (Set.univ : Set (Fin m)) (guardedTerm M d) = unframedTerm T d := by
  obtain ⟨C, hC, hform⟩ := hM.exists_hasFormBound hp
  have hg : ∀ w : Fin d → Fin M.c × Fin M.c, (∀ j, (w j).1 < (w j).2) →
      deframed (M.wordFeet w) ≠ 0 → M.IsGuarded w := fun w hw hne =>
    StringPicture.isGuarded_of_deframed_wordFeet_ne_zero (fun e he => hM.up_next e he)
      (fun j => (hw j).ne) hne
  rw [hMT.unframedTerm_eq_sum hM.strand_mono hM.strand_surj d fun w hw hne =>
    hM.integrableOn_wordIntegrand hC.le hform w hw (hg w hw hne), guardedTerm, map_smul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
  by_cases hw : ∀ j, (w j).1 < (w j).2
  · rw [if_pos hw, if_pos hw, map_smul, deframe_ofFeet (M.isFeetCode_wordFeet w)]
    by_cases h0 : deframed (M.wordFeet w) = 0
    · rw [h0, smul_zero, smul_zero]
    · rw [guardedCoeff, if_pos ((isGuarded_get_ofFn_iff M w).2 (hg w hw h0)),
        ← Invariance.Picture.wordIntegral_eq_listIntegral]
  · rw [if_neg hw, if_neg hw, map_zero]

/-- **The reduced closure from the words of a picture.**  If the closure of the glued guarded
words of a picture of `T`, times the parallels of the inverse zigzag and a zigzag on every
strand, is the integral of a Morse link with one maximum more on every component, then the link
has the reduced closure of `T`. -/
theorem isReducedClosure_of_closing [NeZero m] {M : StringPicture m} {h : ℝ} {p : Fin m → ℂ}
    {T : TangleB m 0} (hMT : M.Presents T) (hM : M.IsMorseLike h p) (hp : Function.Injective p)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hK : K.IsMorse)
    (hmax : ∀ i, finalIntegral.numMaxima K i = numMaxima T i + 1)
    (hint : ∀ d, (integral K d : ChordDiagram.ReducedSpace ℂ m) =
      ChordDiagram.Space.toReduced ℂ m (ChordAlgebra.closures ℂ (id : Fin m → Fin m)
        (fun i => [i]) (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) d
          (CompletedChordAlgebra.glue ℂ (strandPiece M.strand) M.up
              (Invariance.wordSeries (fun q => Plat.kzScalar • Invariance.chordLetter M.c q)
                (guardedCoeff M)) *
            (CompletedChordAlgebra.pull ℂ (fun _ : Fin m => some (0 : Fin 1))
                (Ring.inverse (zigzag ℂ kzAssociator)) *
              (List.ofFn fun s : Fin m =>
                CompletedChordAlgebra.pull ℂ (beadOn s) (zigzag ℂ kzAssociator)).prod))))) :
    IsReducedClosure T K := by
  set y := CompletedChordAlgebra.glue ℂ (strandPiece M.strand) M.up
    (Invariance.wordSeries (fun q => Plat.kzScalar • Invariance.chordLetter M.c q)
      (guardedCoeff M)) with hy
  set N := CompletedChordAlgebra.pull ℂ (fun _ : Fin m => some (0 : Fin 1))
    (Ring.inverse (zigzag ℂ kzAssociator)) with hN
  obtain ⟨G, hG⟩ := ChordAlgebra.exists_series_closures ℂ (id : Fin m → Fin m)
    (fun i => [i]) (y * N)
  refine IsReducedClosure.of_deframe (fun d => ∑ q ∈ antidiagonal d,
    GradedCompletion.component _ q.1 (parallelNu m) * guardedTerm M q.2) G (fun d => ?_)
    (fun d => ?_) ?_
  · have hswap : (G d : ChordDiagram.Space ℂ m) = ∑ q ∈ antidiagonal d,
        ChordAlgebra.closures ℂ (id : Fin m → Fin m) (fun i => [i])
          (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) q.1 N *
            GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) q.2 y) := by
      rw [hG, GradedCompletion.component_mul, map_sum, ← Finset.Nat.sum_antidiagonal_swap]
      exact Finset.sum_congr rfl fun q _ => ChordAlgebra.closures_mul_comm _ _
    rw [hswap, prod_mk_sum]
    exact Submodule.sum_mem _ fun q _ => closures_mem_closurePairs
      (mul_mem_strandPairs (parallelNu_mem_strandPairs q.1) (guardedTerm_mem_strandPairs M q.2))
  · rw [map_sum, unframedClosing]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [TangleSpace.deframe_mul, deframe_parallelNu, deframe_guardedTerm hMT hM hp]
  · have hbeads : integral K = ChordDiagram.Space.Completed.toReduced ℂ m
        ((List.finRange m).foldr (fun i z => ChordDiagram.Space.Completed.connectedSum i
          (circleClosure ℂ (zigzag ℂ kzAssociator)) z) G) := by
      funext d
      apply Subtype.ext
      rw [hint, ← mul_assoc, List.ofFn_eq_map,
        closures_component_mul_prod_beadOn ℂ (fun s i => by simp)
          (fun i => List.nodup_singleton i) (zigzag ℂ kzAssociator) (List.finRange m) (y * N) G
          hG d]
      rfl
    have hred : ∀ l : List (Fin m), ChordDiagram.Space.Completed.toReduced ℂ m
        (l.foldr (fun i z => ChordDiagram.Space.Completed.connectedSum i
          (circleClosure ℂ (zigzag ℂ kzAssociator)) z) G) =
        l.foldr (fun i z => ChordDiagram.Completed.connectedSum i (integral hump) z)
          (ChordDiagram.Space.Completed.toReduced ℂ m G) := by
      intro l
      induction l with
      | nil => rfl
      | cons i l ih =>
        rw [List.foldr_cons, List.foldr_cons,
          ChordDiagram.Space.Completed.toReduced_connectedSum, ih, toReduced_circleClosure_zigzag]
    rw [finalIntegral_of_isMorse hK, finalIntegral.ofMorse, hbeads, hred,
      ← ChordDiagram.Completed.foldr_connectedSum_mul]
    congr 1
    funext i z
    rw [hmax, pow_succ, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_integral hump), mul_one]

end Aarhus

end
