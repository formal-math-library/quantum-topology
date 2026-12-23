/-
The exchange form of the links of a ciliated graph.
-/
import Canon.Combinatorics.CiliatedLinkGraph
import Canon.Lemmas.ComplementaryLemmas.LatticeGauge.ShiftModel
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Abel

/-!
# The exchange form of the links of a ciliated graph

Let `Γ` be a ciliated graph with finitely many links and `r` a bicharacter of a commutative group
`ι` of labels.  Every vertex at which two links meet contributes a factor to their exchange: for
links `i`, `j` that point to one vertex it is `r(I, J)` if `i` is counted before `j` from the
cilium and `r(J, I)⁻¹` if it is counted after `j`.  `linkForm` is the product of the factors of all
common ends of two edges.  There is a bicharacter `chainForm` of the labellings of the edges that
has these exchange factors.

## Main results

* `ComplementaryLemmas.LatticeGauge.chainForm_chain_comm`: the exchange factor of two links on different
  edges.
* `ComplementaryLemmas.LatticeGauge.linkForm_of_before`, `ComplementaryLemmas.LatticeGauge.linkForm_of_apart`: it
  is `r(I, J)` if `i` comes before `j` at their only common end, to which both point, and `1` if
  they have no common end.
-/

noncomputable section

namespace ComplementaryLemmas.LatticeGauge

open Combinatorics

variable {S L ι P : Type*} [AddCommGroup ι] [AddCommGroup P] (Γ : CiliatedLinkGraph S L)
  (r : ι →+ ι →+ P)

/-- The links `i` and `j` point to one vertex, and `i` is counted before `j` from its cilium. -/
def Before (i j : L) : Prop :=
  ∃ h : Γ.target i = Γ.target j, (Γ.order (Γ.target j)).lt ⟨i, h⟩ ⟨j, rfl⟩

theorem before_iff {x : S} {i j : L} (hi : Γ.target i = x) (hj : Γ.target j = x) :
    Before Γ i j ↔ (Γ.order x).lt ⟨i, hi⟩ ⟨j, hj⟩ := by
  subst hj
  exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩

/-- Of two links that point to one vertex exactly one comes first. -/
theorem before_iff_not_before {i j : L} (hij : i ≠ j) (h : Γ.target i = Γ.target j) :
    Before Γ i j ↔ ¬Before Γ j i := by
  let _ := Γ.order (Γ.target j)
  rw [before_iff Γ h rfl, before_iff Γ rfl h]
  have hne : (⟨i, h⟩ : {k : L // Γ.target k = Γ.target j}) ≠ ⟨j, rfl⟩ :=
    fun h' => hij (congrArg Subtype.val h')
  exact ⟨fun h' => not_lt_of_gt h', fun h' => lt_of_le_of_ne (not_lt.1 h') hne⟩

open Classical in
/-- The factor that a common target contributes to the exchange of two links. -/
def targetForm (i j : L) : ι →+ ι →+ P :=
  if Γ.target i = Γ.target j then if Before Γ i j then r else -r.flip else 0

theorem targetForm_of_before {i j : L} (h : Before Γ i j) : targetForm Γ r i j = r := by
  rw [targetForm, if_pos h.1, if_pos h]

theorem targetForm_of_ne {i j : L} (h : Γ.target i ≠ Γ.target j) : targetForm Γ r i j = 0 :=
  if_neg h

/-- The factors of the two orders of two links are inverse to each other. -/
theorem targetForm_flip {i j : L} (hij : i ≠ j) :
    (targetForm Γ r j i).flip = -targetForm Γ r i j := by
  by_cases h : Γ.target i = Γ.target j
  · by_cases hb : Before Γ i j
    · rw [targetForm_of_before Γ r hb, targetForm, if_pos h.symm,
        if_neg ((before_iff_not_before Γ hij h).1 hb)]
      rfl
    · have hb' : Before Γ j i := not_not.1 fun h' => hb ((before_iff_not_before Γ hij h).2 h')
      rw [targetForm_of_before Γ r hb', targetForm, if_pos h, if_neg hb, neg_neg]
  · rw [targetForm_of_ne Γ r h, targetForm_of_ne Γ r (Ne.symm h), neg_zero]
    rfl

/-- The exchange factor of two links: every common end contributes, read on the orientations that
point to it.  A label on a link is the opposite label on the reversed link. -/
def linkForm (i j : L) : ι →+ ι →+ P :=
  targetForm Γ r i j + targetForm Γ r (Γ.reverse i) (Γ.reverse j) -
    targetForm Γ r (Γ.reverse i) j - targetForm Γ r i (Γ.reverse j)

theorem linkForm_reverse_left (i j : L) : linkForm Γ r (Γ.reverse i) j = -linkForm Γ r i j := by
  rw [linkForm, linkForm, Γ.reverse_reverse]
  abel

theorem linkForm_reverse_right (i j : L) : linkForm Γ r i (Γ.reverse j) = -linkForm Γ r i j := by
  rw [linkForm, linkForm, Γ.reverse_reverse]
  abel

theorem reverse_injective : Function.Injective Γ.reverse :=
  Function.LeftInverse.injective Γ.reverse_reverse

/-- The exchange factors of the two orders of two links on different edges are inverse to each
other. -/
theorem linkForm_flip {i j : L} (hij : i ≠ j) (hij' : i ≠ Γ.reverse j) :
    (linkForm Γ r j i).flip = -linkForm Γ r i j := by
  have h₁ : Γ.reverse i ≠ Γ.reverse j := fun h => hij (reverse_injective Γ h)
  have h₂ : Γ.reverse i ≠ j := fun h => hij' (by rw [← h, Γ.reverse_reverse])
  have hadd : ∀ a b : ι →+ ι →+ P, (a + b).flip = a.flip + b.flip := fun _ _ => rfl
  have hsub : ∀ a b : ι →+ ι →+ P, (a - b).flip = a.flip - b.flip := fun _ _ => rfl
  rw [linkForm, linkForm, hsub, hsub, hadd, targetForm_flip Γ r hij, targetForm_flip Γ r h₁,
    targetForm_flip Γ r hij', targetForm_flip Γ r h₂]
  abel

/-- If two links point to one vertex, which is their only common end, and `i` is counted before `j`
there, their exchange factor is `r`. -/
theorem linkForm_of_before {i j : L} (h : Before Γ i j)
    (hss : Γ.target (Γ.reverse i) ≠ Γ.target (Γ.reverse j))
    (hst : Γ.target (Γ.reverse i) ≠ Γ.target j) (hts : Γ.target i ≠ Γ.target (Γ.reverse j)) :
    linkForm Γ r i j = r := by
  rw [linkForm, targetForm_of_before Γ r h, targetForm_of_ne Γ r hss, targetForm_of_ne Γ r hst,
    targetForm_of_ne Γ r hts, add_zero, sub_zero, sub_zero]

/-- The exchange factor of two links without a common end is trivial. -/
theorem linkForm_of_apart {i j : L} (htt : Γ.target i ≠ Γ.target j)
    (hts : Γ.target i ≠ Γ.target (Γ.reverse j)) (hst : Γ.target (Γ.reverse i) ≠ Γ.target j)
    (hss : Γ.target (Γ.reverse i) ≠ Γ.target (Γ.reverse j)) : linkForm Γ r i j = 0 := by
  rw [linkForm, targetForm_of_ne Γ r htt, targetForm_of_ne Γ r hss, targetForm_of_ne Γ r hst,
    targetForm_of_ne Γ r hts, add_zero, sub_zero, sub_zero]

section Edges

variable [LinearOrder L]

/-- The edges of a graph whose links are ordered, each given by the first of its two links. -/
abbrev Edge : Type _ :=
  {i : L // i < Γ.reverse i}

/-- The edge of a link. -/
def edgeOf (i : L) : Edge Γ :=
  if h : i < Γ.reverse i then ⟨i, h⟩
  else ⟨Γ.reverse i, by
    rw [Γ.reverse_reverse]
    exact lt_of_le_of_ne (not_lt.1 h) (Γ.reverse_ne i)⟩

/-- The sign of a link: `1` if it is the first of the two links on its edge, else `-1`. -/
def linkSign (i : L) : ℤ :=
  if i < Γ.reverse i then 1 else -1

theorem edgeOf_reverse (i : L) : edgeOf Γ (Γ.reverse i) = edgeOf Γ i := by
  by_cases h : i < Γ.reverse i
  · rw [edgeOf, edgeOf, dif_pos h, dif_neg (by rw [Γ.reverse_reverse]; exact not_lt_of_gt h)]
    exact Subtype.ext (Γ.reverse_reverse i)
  · have h' : Γ.reverse i < Γ.reverse (Γ.reverse i) := by
      rw [Γ.reverse_reverse]
      exact lt_of_le_of_ne (not_lt.1 h) (Γ.reverse_ne i)
    rw [edgeOf, edgeOf, dif_neg h, dif_pos h']

theorem linkSign_reverse (i : L) : linkSign Γ (Γ.reverse i) = -linkSign Γ i := by
  by_cases h : i < Γ.reverse i
  · rw [linkSign, linkSign, if_pos h, if_neg (by rw [Γ.reverse_reverse]; exact not_lt_of_gt h)]
  · have h' : Γ.reverse i < Γ.reverse (Γ.reverse i) := by
      rw [Γ.reverse_reverse]
      exact lt_of_le_of_ne (not_lt.1 h) (Γ.reverse_ne i)
    rw [linkSign, linkSign, if_neg h, if_pos h', neg_neg]

/-- Two links have the same edge exactly if they are equal or reverse to each other. -/
theorem edgeOf_eq_iff {i j : L} : edgeOf Γ i = edgeOf Γ j ↔ i = j ∨ i = Γ.reverse j := by
  refine ⟨fun h => ?_, ?_⟩
  · have hi : (edgeOf Γ i : L) = i ∨ (edgeOf Γ i : L) = Γ.reverse i := by
      rw [edgeOf]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hj : (edgeOf Γ j : L) = j ∨ (edgeOf Γ j : L) = Γ.reverse j := by
      rw [edgeOf]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [h] at hi
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact Or.inl (hi.symm.trans hj)
    · exact Or.inr (hi.symm.trans hj)
    · exact Or.inr (by rw [← hj, hi, Γ.reverse_reverse])
    · exact Or.inl (reverse_injective Γ (hi.symm.trans hj))
  · rintro (rfl | rfl)
    · rfl
    · exact edgeOf_reverse Γ j

/-- The labelling of the edges by a link with a label. -/
def chain (i : L) : ι →+ (Edge Γ → ι) :=
  linkSign Γ i • AddMonoidHom.single (fun _ : Edge Γ => ι) (edgeOf Γ i)

theorem chain_apply (i : L) (I : ι) :
    chain Γ i I = linkSign Γ i • Pi.single (edgeOf Γ i) I :=
  rfl

/-- A label on the reversed link is the opposite label. -/
theorem chain_reverse (i : L) (I : ι) : chain Γ (Γ.reverse i) I = chain Γ i (-I) := by
  rw [chain_apply, chain_apply, edgeOf_reverse, linkSign_reverse, Pi.single_neg, neg_smul, smul_neg]

/-- The exchange factor of two links from that of their edges. -/
theorem linkForm_edgeOf (i j : L) :
    linkSign Γ i • linkSign Γ j • linkForm Γ r (edgeOf Γ i) (edgeOf Γ j) = linkForm Γ r i j := by
  rw [linkSign, linkSign, edgeOf, edgeOf]
  split_ifs
  · rw [one_smul, one_smul]
  · rw [linkForm_reverse_right, one_smul, neg_smul, one_smul, neg_neg]
  · rw [linkForm_reverse_left, one_smul, neg_smul, one_smul, neg_neg]
  · rw [linkForm_reverse_left, linkForm_reverse_right, neg_neg, neg_smul, neg_smul, one_smul,
      one_smul, neg_neg]

variable [Fintype L]

/-- The bicharacter of the labellings of the edges in which an edge is exchanged with a later one
with the exchange factor of the two edges. -/
def chainForm : (Edge Γ → ι) →+ (Edge Γ → ι) →+ P :=
  ∑ e : Edge Γ, ∑ f : Edge Γ, if e < f then
    ((linkForm Γ r e f).comp (Pi.evalAddMonoidHom (fun _ : Edge Γ => ι) e)).compl₂
      (Pi.evalAddMonoidHom (fun _ : Edge Γ => ι) f) else 0

theorem chainForm_apply (v w : Edge Γ → ι) :
    chainForm Γ r v w =
      ∑ e : Edge Γ, ∑ f : Edge Γ, if e < f then linkForm Γ r e f (v e) (w f) else 0 := by
  rw [chainForm, AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> rfl

/-- The form of two links with labels. -/
theorem chainForm_chain (i j : L) (I J : ι) :
    chainForm Γ r (chain Γ i I) (chain Γ j J) =
      if edgeOf Γ i < edgeOf Γ j then linkForm Γ r i j I J else 0 := by
  rw [chainForm_apply, Finset.sum_eq_single (edgeOf Γ i), Finset.sum_eq_single (edgeOf Γ j)]
  · split_ifs
    · rw [chain_apply, chain_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_same, map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply, ← linkForm_edgeOf Γ r i j,
        AddMonoidHom.zsmul_apply, AddMonoidHom.zsmul_apply, AddMonoidHom.zsmul_apply,
        AddMonoidHom.zsmul_apply, smul_comm]
    · rfl
  · intro f _ hf
    rw [chain_apply Γ j, Pi.smul_apply, Pi.single_eq_of_ne hf, smul_zero, map_zero, ite_self]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro e _ he
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [chain_apply Γ i, Pi.smul_apply, Pi.single_eq_of_ne he, smul_zero, map_zero,
      AddMonoidHom.zero_apply, ite_self]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The two orders of two links on different edges differ by their exchange factor. -/
theorem chainForm_chain_comm {i j : L} (h : edgeOf Γ i ≠ edgeOf Γ j) (I J : ι) :
    chainForm Γ r (chain Γ i I) (chain Γ j J) =
      linkForm Γ r i j I J + chainForm Γ r (chain Γ j J) (chain Γ i I) := by
  have hij : i ≠ j := fun h' => h (congrArg _ h')
  have hij' : i ≠ Γ.reverse j := fun h' => h ((edgeOf_eq_iff Γ).2 (Or.inr h'))
  rw [chainForm_chain, chainForm_chain]
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [if_pos h', if_neg (not_lt_of_gt h'), add_zero]
  · have hf := DFunLike.congr_fun (DFunLike.congr_fun (linkForm_flip Γ r hij hij') I) J
    rw [AddMonoidHom.flip_apply, AddMonoidHom.neg_apply, AddMonoidHom.neg_apply] at hf
    rw [if_neg (not_lt_of_gt h'), if_pos h', hf, add_neg_cancel]

/-- Labels on one edge have trivial form. -/
theorem chainForm_chain_self (i : L) (I J : ι) :
    chainForm Γ r (chain Γ i I) (chain Γ i J) = 0 := by
  rw [chainForm_chain, if_neg (lt_irrefl _)]

end Edges

end ComplementaryLemmas.LatticeGauge
