/-
The words of a string picture, glued along the strings, as chord diagrams on intervals.
-/
import Canon.Aarhus.Proofs.ClosingPairsReads
import Canon.Lemmas.Kontsevich.Invariance.FormsFlat
import Canon.Lemmas.Kontsevich.Invariance.Kappa
import Canon.Lemmas.Kontsevich.Invariance.WordSeries
import Canon.Lemmas.Kontsevich.Milnor.WordFeet
import Canon.Lemmas.StrandChord.ClosedPlat.InsertTangle

/-!
# Words of chords glued along the strings

Gluing the edges of a string picture along its strings carries a word of chords between the
edges to its sign times the chord diagram of its feet.

## Main results

* `Aarhus.glue_wordProd_mem_strandPairs`: the pair of a word.
-/

noncomputable section

namespace Aarhus

open Jacobi StrandChord StrandChord.ClosedPlat Kontsevich Kontsevich.Milnor
open Kontsevich.stringLinkIntegral

variable {m d : ℕ}

/-- The chords of the feet at an edge, in the order of the chords. -/
theorem map_fst_filter_footEdge (M : StringPicture m) (w : Fin d → Fin M.c × Fin M.c)
    (hw : ∀ j, (w j).1 ≠ (w j).2) (e : Fin M.c) :
    ((allFeet d).filter fun f => M.footEdge w f = e).map Prod.fst =
      (List.finRange d).filter fun j => (w j).1 = e ∨ (w j).2 = e := by
  unfold allFeet
  induction List.finRange d with
  | nil => rfl
  | cons j l ih =>
    rw [List.flatMap_cons, List.filter_append, List.map_append, ih]
    by_cases h1 : (w j).1 = e
    · have h2 : ¬ (w j).2 = e := fun h2 => hw j (h1.trans h2.symm)
      simp [StringPicture.footEdge, h1, h2]
    · by_cases h2 : (w j).2 = e <;> simp [StringPicture.footEdge, h1, h2]

/-- **The pair of a word of chords**: the feet of the word along the strings, with its sign, and
the product of its chords glued along the strings. -/
theorem glue_wordProd_mem_strandPairs (M : StringPicture m) (w : Fin d → Fin M.c × Fin M.c)
    (hw : ∀ j, (w j).1 < (w j).2) :
    (((Invariance.wordSign M.up w : ℤ) : ℂ) • ofFeet (M.wordFeet w),
      ChordAlgebra.glue ℂ (strandPiece M.strand) M.up
        (Invariance.wordProd (Invariance.chordLetter M.c) (List.ofFn w))) ∈ strandPairs m := by
  classical
  have hne : ∀ j, (w j).1 ≠ (w j).2 := fun j => (hw j).ne
  set cs : List (Fin d × Fin M.c × Fin M.c) := List.ofFn fun j => (j, w j) with hcs
  have hcsmap : (cs.map fun c => StrandChord.Diagram.chord c.2.1 c.2.2) =
      (List.ofFn w).map fun q => StrandChord.Diagram.chord q.1 q.2 := by
    rw [hcs, List.map_ofFn, List.map_ofFn]
    rfl
  have hfst : cs.map Prod.fst = List.finRange d := by
    rw [hcs, List.map_ofFn]
    exact List.ofFn_id _
  have hcs' : ∀ c ∈ cs, c.2.1 ≠ c.2.2 := by
    intro c hc
    rw [hcs, List.mem_ofFn] at hc
    obtain ⟨j, rfl⟩ := hc
    exact hne j
  obtain ⟨g, -, hg2, hg3⟩ := StrandChord.Diagram.exists_strandLetters_prod_chord cs hcs'
    (hfst ▸ List.nodup_finRange _)
  rw [hfst] at hg2
  set D := ((List.ofFn w).map fun q => StrandChord.Diagram.chord q.1 q.2).prod with hD
  have hletters : ∀ x, D.strandLetters x =
      ((List.finRange d).filter fun j => (w j).1 = x ∨ (w j).2 = x).map g := by
    intro x
    rw [hD, ← hcsmap, hg3 x, ← hfst, List.filter_map]
    congr 2
    refine List.filter_congr fun c hc => ?_
    rw [hcs, List.mem_ofFn] at hc
    obtain ⟨j, rfl⟩ := hc
    rfl
  have hp : Function.Injective (strandPiece M.strand) := strandPiece_injective M.strand
  obtain ⟨F, hF, hglue⟩ := StrandChord.Diagram.strandLetters_glue hp M.up D
  have hprod : Invariance.wordProd (Invariance.chordLetter M.c) (List.ofFn w) =
      ChordAlgebra.of ℂ (Fin M.c) D := by
    rw [hD, map_list_prod, List.map_map]
    unfold Invariance.wordProd
    congr 1
    refine List.map_congr_left fun q hq => ?_
    rw [List.mem_ofFn] at hq
    obtain ⟨j, rfl⟩ := hq
    rw [Invariance.chordLetter, if_pos (hw j), ChordAlgebra.coe_chordPart, one_smul]
    rfl
  rw [hprod, ChordAlgebra.glue_of ℂ hp, hD,
    Invariance.glueSign_prod_chord M.up _ (fun q hq => by
      rw [List.mem_ofFn] at hq
      obtain ⟨j, rfl⟩ := hq
      exact hne j)]
  have hsign : Invariance.wordSign M.up (List.ofFn w).get = Invariance.wordSign M.up w := by
    unfold Invariance.wordSign
    exact Fintype.prod_equiv (finCongr List.length_ofFn) _ _ fun j => by
      simp; rfl
  rw [hsign, ← Int.cast_smul_eq_zsmul ℂ, ← hD, ← Prod.smul_mk]
  refine Submodule.smul_mem _ _ ?_
  have hW := M.isFeetCode_wordFeet w
  rw [ofFeet, dif_pos hW]
  refine Reads.mem_strandPairs ⟨inferInstanceAs (IsEmpty (Fin 0)), fun f => F (g f.1), ?_, ?_⟩
  · intro (l : Fin d × Bool) (l' : Fin d × Bool) (hll : l ≠ l')
    change _ ↔ (Sum.inr (l.1, !l.2) : HalfEdge (Fin 0) (Fin d × Bool)) = Sum.inr l'
    refine Iff.trans ?_ Sum.inr_injective.eq_iff.symm
    have hin : ∀ j : Fin d, g j ∈ D.strandLetters (w j).1 := fun j => by
      rw [hletters]
      exact List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_finRange _, by simp⟩)
    obtain ⟨j, b⟩ := l
    obtain ⟨j', b'⟩ := l'
    constructor
    · intro h
      obtain rfl := hg2 j (List.mem_finRange _) j' (List.mem_finRange _)
        (hF _ _ _ _ (hin j) (hin j') h)
      cases b <;> cases b' <;> first | rfl | exact absurd rfl hll
    · intro h
      have : j = j' := congrArg Prod.fst h
      rw [this]
  · intro i
    have hgl := hglue i ((List.finRange M.c).filter fun e => M.strand e = i)
      (fun a => by simp [strandPiece])
      ((List.pairwise_lt_finRange M.c).filter _ |>.imp fun {a b} h => by
        simp only [strandPiece]
        have := a.isLt
        have := b.isLt
        rw [Fin.lt_def] at h
        omega)
    refine Eq.trans ?_ hgl.symm
    change (M.wordFeet w i).map (fun f => F (g f.1)) = _
    rw [StringPicture.wordFeet, List.map_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun e _ => ?_
    rw [hletters e, ← map_fst_filter_footEdge M w hne e, StringPicture.edgeFeet]
    cases M.up e <;> simp [List.map_map, List.map_reverse, Function.comp_def]

end Aarhus

end
