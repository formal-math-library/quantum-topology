/-
The colours beside a box that a red strand passes.
-/
import Canon.FoamCategories.Webster.Proofs.CupMiddle.Colours
import Canon.FoamCategories.Webster.Proofs.RedKLR.Surjective

/-!
# The colours beside a box that a red strand passes

Two transpositions take the red strand behind a pair to its front. In the two orders the pair and
the strands away from it keep their colours, and the colour of the strand moves from the front of
the sequence behind the box to the end of the sequence before it.

## Main statements

* `FloerLinks.Webster.CupMiddle.colours_of_step`: the colours of a step.
-/

noncomputable section

universe u

namespace FloerLinks.Webster.CupMiddle

open FoamCat.Webster KLR
open KLR.StendhalTriple
open Canon.Stendhal (colours redCount redContent colours_append)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip

variable {I : Type u} {l : ℕ} {π π' : Equiv.Perm (Fin (l + 2))}

/-- Orders that agree on the labels of a line give it the same colours. -/
theorem map_orderColour_congr : ∀ (L : List (Option I)) (m : ℕ),
    (∀ c, m ≤ c → c < m + redCount L → labelPerm π c = labelPerm π' c) →
    (colours m L).map (orderColour I π) = (colours m L).map (orderColour I π')
  | [], _, _ => rfl
  | some i :: L, m, h => by
    rw [colours, List.map_cons, List.map_cons,
      map_orderColour_congr L m fun c h₁ h₂ => h c h₁ (by simpa [redCount] using h₂)]
    rfl
  | none :: L, m, h => by
    rw [colours, List.map_cons, List.map_cons, map_orderColour_congr L (m + 1) fun c h₁ h₂ =>
      h c (by omega) (by simp [redCount] at h₂ ⊢; omega)]
    exact congrArg (· :: _) (congrArg Sum.inr (h m le_rfl (by simp [redCount])))

variable {j j' : Fin (l + 1)} {i₁ i₂ : Fin (l + 2 - 1)}

/-- The labels in the order of a step: the strand behind the pair comes first. -/
theorem labelPerm_step (hi₁ : (i₁ : ℕ) = j + 1) (hi₂ : (i₂ : ℕ) = j) (c : ℕ) :
    labelPerm (crossingPerm i₂ * crossingPerm i₁ * 1 : Equiv.Perm (Fin (l + 2))) c =
      if c = j then (j : ℕ) + 2 else if c = j + 1 then (j : ℕ) else
        if c = j + 2 then (j : ℕ) + 1 else c := by
  have := i₁.isLt
  rcases lt_or_ge c (l + 2) with hc | hc
  · obtain ⟨m, rfl⟩ : ∃ m : Fin (l + 2), (m : ℕ) = c := ⟨⟨c, hc⟩, rfl⟩
    rw [labelPerm_val, mul_one, mul_inv_rev, Equiv.Perm.mul_apply, crossingPerm, crossingPerm,
      Equiv.swap_inv, Equiv.swap_inv, Equiv.swap_apply_def, Equiv.swap_apply_def]
    simp only [Fin.ext_iff, KLRAlgebra.lo_val, KLRAlgebra.hi_val]
    split_ifs <;> simp [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at * <;> omega
  · rw [labelPerm_of_le _ hc]
    split_ifs <;> omega

/-- The labels in the order of no permutation. -/
theorem labelPerm_one (c : ℕ) : labelPerm (1 : Equiv.Perm (Fin (l + 2))) c = c := by
  rcases lt_or_ge c (l + 2) with hc | hc
  · exact (labelPerm_val (1 : Equiv.Perm (Fin (l + 2))) ⟨c, hc⟩).trans rfl
  · exact labelPerm_of_le _ hc

variable {lam lam' : Fin (l + 2) → I → ℕ} {ν : Multiset I} {g : I →₀ ℕ}

/-- **The colours of a step**: the pair and the other strands keep theirs, and that of the strand
moves from behind the box to before it. -/
theorem colours_of_step (hi₁ : (i₁ : ℕ) = j + 1) (hi₂ : (i₂ : ℕ) = j) (hj : (j' : ℕ) = j + 1)
    (x : CapPlace lam j ν) (x' : CapPlace lam' j' ν) (hw : x'.triple.word = x.triple.word)
    (hpos : x'.pos = x.pos) (hq : x.triple.word[x.pos + j]? = some none) :
    (∀ c < 2, pairColour (1 : Equiv.Perm (Fin (l + 2))) j c =
      pairColour (crossingPerm i₂ * crossingPerm i₁ * 1) j' c) ∧
    embedContent (pairColour (crossingPerm i₂ * crossingPerm i₁ * 1) j') g 2 =
      embedContent (pairColour (1 : Equiv.Perm (Fin (l + 2))) j) g 2 ∧
    (rightColours 1 x).1 = Sum.inr ((j : ℕ) + 2) ::
      (rightColours (crossingPerm i₂ * crossingPerm i₁ * 1) x').1 ∧
    (leftColours (crossingPerm i₂ * crossingPerm i₁ * 1) x').1 =
      (leftColours 1 x).1 ++ [Sum.inr ((j : ℕ) + 2)] ∧
    gapRight 1 x = Finsupp.single (Sum.inr ((j : ℕ) + 2)) 1 +
      gapRight (crossingPerm i₂ * crossingPerm i₁ * 1) x' ∧
    gapLeft (crossingPerm i₂ * crossingPerm i₁ * 1) x' =
      gapLeft 1 x + Finsupp.single (Sum.inr ((j : ℕ) + 2)) 1 := by
  have hcol : ∀ c < 2, pairColour (1 : Equiv.Perm (Fin (l + 2))) j c =
      pairColour (crossingPerm i₂ * crossingPerm i₁ * 1) j' c := fun c hc => by
    rw [pairColour_of_lt _ hc, pairColour_of_lt _ hc, labelPerm_step hi₁ hi₂, labelPerm_one, hj]
    split_ifs <;> omega
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hq
  have hc := redCount_take_pos_add x
  have hdrop : x.triple.word.drop (x.pos + j) = none :: x.triple.word.drop (x.pos + j + 1) := by
    rw [List.drop_eq_getElem_cons hlt, he]
  have hP : x'.pos + j' = x.pos + j + 1 := by omega
  have hR : (rightColours 1 x).1 = Sum.inr ((j : ℕ) + 2) ::
      (rightColours (crossingPerm i₂ * crossingPerm i₁ * 1) x').1 := by
    show (colours (j + 2) _).map _ = _ :: (colours (j' + 2) _).map _
    rw [hw, hP, hdrop, colours, List.map_cons, hj, map_orderColour_congr _ _ fun c h₁ _ => ?_]
    · exact congrArg (· :: _) (congrArg Sum.inr (labelPerm_one _))
    · rw [labelPerm_step hi₁ hi₂, labelPerm_one]
      split_ifs <;> omega
  have hL : (leftColours (crossingPerm i₂ * crossingPerm i₁ * 1) x').1 =
      (leftColours 1 x).1 ++ [Sum.inr ((j : ℕ) + 2)] := by
    show (colours 0 _).map _ = (colours 0 _).map _ ++ _
    rw [hw, hP, List.take_add_one, hq, Option.toList_some, colours_append, List.map_append, hc,
      Nat.zero_add, map_orderColour_congr (π' := 1) _ _ fun c _ h₂ => ?_]
    · congr 1
      show [Sum.inr (labelPerm _ (j : ℕ))] = _
      rw [labelPerm_step hi₁ hi₂, if_pos rfl]
    · rw [hc] at h₂
      rw [labelPerm_step hi₁ hi₂, labelPerm_one]
      split_ifs <;> omega
  have hinj : Function.Injective (Finsupp.toMultiset : (I ⊕ ℕ →₀ ℕ) → Multiset (I ⊕ ℕ)) := by
    classical
    exact Function.LeftInverse.injective (g := Multiset.toFinsupp) Finsupp.toMultiset_toFinsupp
  refine ⟨hcol, ?_, hR, hL, ?_, ?_⟩
  · rw [embedContent, embedContent]
    refine Finsupp.mapDomain_congr fun d hd => ?_
    rcases d with i | c
    · rfl
    · classical
      have : c < 2 := by
        rw [← Finsupp.toFinset_toMultiset, Multiset.mem_toFinset,
          Canon.Stendhal.toMultiset_redContent] at hd
        simp at hd
        omega
      exact congrArg Sum.inr (hcol c this).symm
  · refine hinj ?_
    rw [map_add, Finsupp.toMultiset_single, one_smul, ← (rightColours 1 x).2,
      ← (rightColours _ x').2, hR, ← Multiset.cons_coe, Multiset.singleton_add]
  · refine hinj ?_
    rw [map_add, Finsupp.toMultiset_single, one_smul, ← (leftColours 1 x).2,
      ← (leftColours _ x').2, hL, ← Multiset.coe_add, Multiset.coe_singleton]

end FloerLinks.Webster.CupMiddle

end
