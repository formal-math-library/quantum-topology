import Canon.FoamCategories.Webster.Proofs.CapBox
import Canon.FoamCategories.Webster.Proofs.CupFirst.Colours
import Canon.FoamCategories.Webster.Proofs.RedStrip.Block

/-!
# The colours of the box of a cup at a gap and of the strands beside it

In an order of the red strands the strands before the maximum of a cup, those of its box and those
after it have colour contents that add up to that of the whole row. An arrangement of the box
inserted at the maximum has the three colour sequences one after the other.

## Main definitions

* `FloerLinks.Webster.CupMiddle.pairColour`: the colours of the two ends.
* `FloerLinks.Webster.CupMiddle.gapLeft`, `FloerLinks.Webster.CupMiddle.gapRight`: the
  contents before and after the maximum.
* `FloerLinks.Webster.CupMiddle.gapMap`: the algebra of the three contents onto the block.

## Main statements

* `FloerLinks.Webster.CupMiddle.orderSeq_insertBox`: an arrangement of the box at the maximum.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupMiddle

open FoamCat.Webster KLR
open KLR.StendhalTriple
open Canon.Stendhal (redContent extParams RedAlgebra redQuotientMap redValue colours colours_append
  redCount Triple toMultiset_redContent)
open FloerLinks.Webster.Stendhal (boxLabels insertBox insertBox_val)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip

variable {I : Type u} {l : ℕ} {lam lam' : Fin (l + 2) → I → ℕ} (π : Equiv.Perm (Fin (l + 2)))

/-- The colours of the two ends of the box in an order. -/
def pairColour (j : Fin (l + 1)) : ℕ ↪ ℕ :=
  (CupFirst.boxColour j).trans (labelPerm π).toEmbedding

variable {j : Fin (l + 1)}

/-- The colours of the two ends. -/
theorem pairColour_of_lt {c : ℕ} (hc : c < 2) : pairColour π j c = labelPerm π ((j : ℕ) + c) := by
  show labelPerm π (if c < 2 then (j : ℕ) + c else _) = _
  rw [if_pos hc]

/-- The two ends keep their weights. -/
theorem redValue_pairColour (h : lam' = lam ∘ ⇑π⁻¹) (c : ℕ) :
    redValue (boxLabels lam' j) c = redValue lam (pairColour π j c) := by
  rw [CupFirst.redValue_boxColour, h, ← redValue_labelPerm]
  rfl

/-- The colours of a line in an order. -/
def colourContent (m : ℕ) (L : List (Option I)) : I ⊕ ℕ →₀ ℕ :=
  ((colours m L).map fun c => Finsupp.single (orderColour I π c) 1).sum

/-- The colours of the content of a line. -/
theorem toMultiset_colourContent (m : ℕ) (L : List (Option I)) :
    Finsupp.toMultiset (colourContent π m L) =
      ((colours m L).map (orderColour I π) : Multiset (I ⊕ ℕ)) := by
  rw [colourContent]
  induction colours m L with
  | nil => simp
  | cons c M ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih, Finsupp.toMultiset_single, one_smul,
      List.map_cons, Multiset.singleton_add, Multiset.cons_coe]

variable {ν : Multiset I}

/-- The content of the strands before a maximum. -/
def gapLeft (x : CapPlace lam' j ν) : I ⊕ ℕ →₀ ℕ :=
  colourContent π 0 (x.triple.word.take (x.pos + j))

/-- The content of the strands after a maximum. -/
def gapRight (x : CapPlace lam' j ν) : I ⊕ ℕ →₀ ℕ :=
  colourContent π (j + 2) (x.triple.word.drop (x.pos + j))

/-- The colour sequence of the strands before a maximum. -/
def leftColours (x : CapPlace lam' j ν) : Canon.KLR.Seq (gapLeft π x) :=
  ⟨(colours 0 (x.triple.word.take (x.pos + j))).map (orderColour I π),
    (toMultiset_colourContent π _ _).symm⟩

/-- The colour sequence of the strands after a maximum. -/
def rightColours (x : CapPlace lam' j ν) : Canon.KLR.Seq (gapRight π x) :=
  ⟨(colours (j + 2) (x.triple.word.drop (x.pos + j))).map (orderColour I π),
    (toMultiset_colourContent π _ _).symm⟩

variable {μ g N : I →₀ ℕ}

/-- An arrangement of the box has its colours between those before and after the maximum. -/
theorem colours_insertBox (x : CapPlace lam' j ν) (hν : Finsupp.toMultiset μ = ν)
    (z : Triple g 2) :
    (colours 0 (insertBox (x.triple.toTriple hν) (x.pos + j) z).1).map (orderColour I π) =
      (leftColours π x).1 ++ ((embedSeq (pairColour π j) g z).1 ++ (rightColours π x).1) := by
  rw [insertBox_val, toTriple_val, List.append_assoc, colours_append, colours_append,
    redCount_take_pos_add, List.map_append, List.map_append, z.redCount_eq, Nat.zero_add,
    embedSeq_val]
  congr 2
  rw [colours_eq_map (CupFirst.boxColour j) z.1 0 j fun c hc => ?_, List.map_map]
  · refine List.map_congr_left fun c _ => ?_
    rcases c with i | c <;> rfl
  · rw [z.redCount_eq] at hc
    show (if 0 + c < 2 then _ else _) = _
    rw [if_pos (by omega), Nat.zero_add]

/-- The three contents make up that of the row. -/
theorem gapContent_eq {c : Multiset I} (x : CapPlace lam' j ν) (hg : Finsupp.toMultiset g = c)
    (hN : Finsupp.toMultiset N = ν + c) :
    gapLeft π x + (embedContent (pairColour π j) g 2 + gapRight π x) = redContent N (l + 2) := by
  classical
  obtain ⟨μ, hν⟩ : ∃ μ : I →₀ ℕ, Finsupp.toMultiset μ = ν :=
    ⟨Multiset.toFinsupp ν, Multiset.toFinsupp_toMultiset ν⟩
  have hinj : ∀ {α : Type u}, Function.Injective (Finsupp.toMultiset : (α →₀ ℕ) → Multiset α) :=
    fun {α} {a b} h => Function.LeftInverse.injective (g := Multiset.toFinsupp)
      Finsupp.toMultiset_toFinsupp h
  obtain rfl : N = μ + g := hinj (by rw [hN, map_add, hν, hg])
  let z : Triple g 2 :=
    ⟨none :: (Finsupp.toMultiset g).toList.map some ++ [none], by
      rw [List.cons_append, ← Multiset.cons_coe, ← Multiset.coe_add, ← Multiset.map_coe,
        Multiset.coe_toList, Multiset.coe_singleton,
        show Multiset.replicate 2 (none : Option I) = {none} + {none} from rfl]
      simp only [← Multiset.singleton_add]
      abel⟩
  refine hinj ?_
  rw [map_add, map_add, ← (orderSeq (μ + g) π (insertBox (x.triple.toTriple hν) (x.pos + j) z)).2,
    orderSeq_val, colours_insertBox π x hν z, ← (leftColours π x).2, ← (rightColours π x).2,
    ← (embedSeq (pairColour π j) g z).2, Multiset.coe_add, Multiset.coe_add]

variable {k : Type v} [Field k] {D : Canon.CartanDatum I} (P : Canon.KLRParameters D k)

variable (g) in
/-- The diagrams of the box on coloured strands. -/
def pairEquiv (h : lam' = lam ∘ ⇑π⁻¹) : RedAlgebra P (boxLabels lam' j) g ≃ₐ[k]
    Canon.KLR.KLRAlgebra (extParams P lam) (embedContent (pairColour π j) g 2) :=
  embedIso P g (redValue_pairColour π h)

variable (lam) in
/-- The diagrams of the three parts, in the block. -/
def gapMap {c : Multiset I} (x : CapPlace lam' j ν) (hg : Finsupp.toMultiset g = c)
    (hN : Finsupp.toMultiset N = ν + c) :
    Canon.KLR.KLRAlgebra (extParams P lam)
        (gapLeft π x + (embedContent (pairColour π j) g 2 + gapRight π x)) →ₐ[k]
      CutBlock P lam N :=
  (blockMap P lam N).comp ((redQuotientMap P lam N).comp
    (Canon.KLR.weightCast (extParams P lam) (gapContent_eq π x hg hN)).toAlgHom)

variable {P}

/-- The value of the map. -/
theorem gapMap_apply {c : Multiset I} (x : CapPlace lam' j ν) (hg : Finsupp.toMultiset g = c)
    (hN : Finsupp.toMultiset N = ν + c) (y : Canon.KLR.KLRAlgebra (extParams P lam)
      (gapLeft π x + (embedContent (pairColour π j) g 2 + gapRight π x))) :
    gapMap lam π P x hg hN y = blockMap P lam N (redQuotientMap P lam N
      (Canon.KLR.weightCast (extParams P lam) (gapContent_eq π x hg hN) y)) := rfl

/-- The map is onto. -/
theorem gapMap_surjective {c : Multiset I} (x : CapPlace lam' j ν)
    (hg : Finsupp.toMultiset g = c) (hN : Finsupp.toMultiset N = ν + c) :
    Function.Surjective (gapMap lam π P x hg hN) :=
  blockMap_surjective.comp ((Ideal.Quotient.mkₐ_surjective k _).comp
    (Canon.KLR.weightCast (extParams P lam) (gapContent_eq π x hg hN)).surjective)

/-- An arrangement of the box at the maximum, in the order. -/
theorem orderSeq_insertBox {c : Multiset I} (x : CapPlace lam' j ν)
    (hν : Finsupp.toMultiset μ = ν) (hg : Finsupp.toMultiset g = c)
    (hN : Finsupp.toMultiset (μ + g) = ν + c) (z : Triple g 2) :
    redQuotientMap P lam (μ + g) (Canon.KLR.e (extParams P lam)
        (orderSeq (μ + g) π (insertBox (x.triple.toTriple hν) (x.pos + j) z))) =
      redQuotientMap P lam (μ + g) (Canon.KLR.weightCast (extParams P lam)
        (gapContent_eq π x hg hN) (Canon.KLR.e _
          ((leftColours π x).append ((embedSeq (pairColour π j) g z).append
            (rightColours π x))))) := by
  rw [Canon.KLR.weightCast_e]
  exact congrArg (fun s => redQuotientMap P lam (μ + g) (Canon.KLR.e (extParams P lam) s))
    (Canon.KLR.Seq.ext (colours_insertBox π x hν z))

end FloerLinks.Webster.CupMiddle

end
