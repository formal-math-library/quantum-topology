/-
The rim of a complex that is a surface around each vertex.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Connected
import Canon.Lemmas.Combinatorics.FinePattern.RimSuccessor
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The rim of a combinatorial surface

In a finite complex in which each edge lies in one or two triangles and the link of each vertex is
connected, the edges in one triangle form circles: the link of a vertex is a connected graph of
degrees one and two, so a vertex on such an edge is on two of them.

## Main definitions and results

* `FinePattern.rimGraph`, `FinePattern.linkGraph`.
* `FinePattern.rimGraph_isCycles`.
-/

namespace FinePattern

variable {ι : Type*} [DecidableEq ι]

/-- The triangles of a complex on a pair of vertices. -/
def trianglesAt (K : Set (Finset ι)) (a c : ι) : Set ι :=
  {d | d ≠ a ∧ d ≠ c ∧ ({a, c, d} : Finset ι) ∈ K}

/-- The edges in one triangle. -/
def rimGraph (K : Set (Finset ι)) : SimpleGraph ι where
  Adj a c := a ≠ c ∧ ({a, c} : Finset ι) ∈ K ∧ (trianglesAt K a c).ncard = 1
  symm := ⟨fun a c h => by
    refine ⟨h.1.symm, Finset.pair_comm a c ▸ h.2.1, ?_⟩
    rw [show trianglesAt K c a = trianglesAt K a c from Set.ext fun d => by
      simp only [trianglesAt, Set.mem_ofPred_eq, Finset.insert_comm c a]
      tauto]
    exact h.2.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The link of a vertex, as a graph on the far ends of its edges. -/
def linkGraph (K : Set (Finset ι)) (a : ι) :
    SimpleGraph {c // a ≠ c ∧ ({a, c} : Finset ι) ∈ K} where
  Adj c d := c ≠ d ∧ ({a, c.1, d.1} : Finset ι) ∈ K
  symm := ⟨fun c d h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {K : Set (Finset ι)}

/-- The neighbours in the link are the triangles on the edge. -/
theorem image_neighborSet_linkGraph (hc : IsClosedComplex K) (a : ι)
    (c : {c // a ≠ c ∧ ({a, c} : Finset ι) ∈ K}) :
    Subtype.val '' (linkGraph K a).neighborSet c = trianglesAt K a c.1 := by
  ext d
  constructor
  · rintro ⟨d, ⟨hne, h⟩, rfl⟩
    exact ⟨d.2.1.symm, fun e => hne (Subtype.ext e.symm), h⟩
  · rintro ⟨hda, hdc, h⟩
    have h3 : ({a, c.1, d} : Finset ι).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [c.2.1, hda.symm]), Finset.card_pair hdc.symm]
    exact ⟨⟨d, hda.symm, hc _ h h3 _ (by simp [Finset.insert_subset_iff])
      (Finset.card_pair hda.symm)⟩, ⟨fun e => hdc (congrArg Subtype.val e).symm, h⟩, rfl⟩

/-- **The rim of a combinatorial surface consists of circles.** -/
theorem rimGraph_isCycles [Finite ι] (hc : IsClosedComplex K)
    (hedge : ∀ a c, a ≠ c → ({a, c} : Finset ι) ∈ K →
      1 ≤ (trianglesAt K a c).ncard ∧ (trianglesAt K a c).ncard ≤ 2)
    (hlink : ∀ a, (linkGraph K a).Preconnected) : (rimGraph K).IsCycles := by
  classical
  intro a ha
  obtain ⟨c, hac, hK, hone⟩ := ha
  let G := linkGraph K a
  have := Fintype.ofFinite {c // a ≠ c ∧ ({a, c} : Finset ι) ∈ K}
  have hdeg : ∀ v, G.degree v = (trianglesAt K a v.1).ncard := fun v => by
    rw [← image_neighborSet_linkGraph hc a v, Set.ncard_image_of_injective _ Subtype.val_injective,
      ← SimpleGraph.card_neighborFinset_eq_degree, Set.ncard_eq_toFinset_card']
    rfl
  have hb : ∀ v, 1 ≤ G.degree v ∧ G.degree v ≤ 2 := fun v => hdeg v ▸ hedge a v.1 v.2.1 v.2.2
  set S := Finset.univ.filter fun v => G.degree v = 1
  have hS : ((rimGraph K).neighborSet a).ncard = S.card := by
    rw [← Set.ncard_coe_finset S, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext d
    constructor
    · rintro ⟨hne, hd, h1⟩
      exact ⟨⟨d, hne, hd⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hdeg _).trans h1⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      simp only [S, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and, hdeg] at hv
      exact ⟨v.2.1, v.2.2, hv⟩
  have hcS : (⟨c, hac, hK⟩ : {c // a ≠ c ∧ ({a, c} : Finset ι) ∈ K}) ∈ S := by
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hdeg _).trans hone⟩
  have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨_, hcS⟩
  have hsum : ∑ v, G.degree v + S.card = 2 * Fintype.card {c // a ≠ c ∧ ({a, c} : Finset ι) ∈ K} := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.card_univ, mul_comm,
      ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v _ => ?_
    have := hb v
    split_ifs <;> omega
  have : Nonempty {c // a ≠ c ∧ ({a, c} : Finset ι) ∈ K} := ⟨⟨c, hac, hK⟩⟩
  have htree := (SimpleGraph.Connected.mk (hlink a)).card_vert_le_card_edgeSet_add_one
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at htree
  rw [hS]
  omega

end FinePattern
