/-
Components of a union of finitely many connected pieces.
-/
import Canon.Skein.Diagram.Curve

/-!
# Counting the components of a finite union of connected pieces

## Main results

* `CurveDiagram.ncomp_iUnion_eq_ncard_range`: if finitely many connected pieces carry labels such
  that a piece is away from the closure of every piece with another label, and two pieces with one
  label are linked by a chain of pieces each meeting the next, the union has as many components as
  there are labels.
* `CurveDiagram.ncomp_iUnion_eq_card`: the case of pairwise separated pieces.
-/

open Set Relation

namespace CurveDiagram

variable {X ι κ : Type*} [TopologicalSpace X] [Finite ι]

/-- The components of a finite union of connected pieces are counted by a labelling of the pieces
that separates pieces with different labels and links pieces with equal labels. -/
theorem ncomp_iUnion_eq_ncard_range (A : ι → Set X) (lab : ι → κ)
    (hA : ∀ i, IsConnected (A i))
    (hsep : ∀ i j, lab i ≠ lab j → Disjoint (closure (A i)) (A j))
    (hlink : ∀ i j, lab i = lab j → EqvGen (fun a b => (A a ∩ A b).Nonempty) i j) :
    ncomp (⋃ i, A i) = (range lab).ncard := by
  choose p hp using fun i => (hA i).nonempty
  let comp : ι → ConnectedComponents (⋃ i, A i : Set X) := fun i =>
    ConnectedComponents.mk ⟨p i, mem_iUnion.2 ⟨i, hp i⟩⟩
  have hpiece : ∀ (x : (⋃ i, A i : Set X)) i, (x : X) ∈ A i →
      ConnectedComponents.mk x = comp i := by
    intro x i hx
    have hpre : IsPreconnected ((↑) ⁻¹' A i : Set (⋃ i, A i : Set X)) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (subset_iUnion A i)]
      exact (hA i).isPreconnected
    exact ConnectedComponents.coe_eq_coe'.2 (hpre.subset_connectedComponent (hp i) hx)
  have hmeet : ∀ a b, (A a ∩ A b).Nonempty → comp a = comp b := fun a b ⟨x, ha, hb⟩ =>
    (hpiece ⟨x, mem_iUnion.2 ⟨a, ha⟩⟩ a ha).symm.trans (hpiece _ b hb)
  have hchain : ∀ a b, EqvGen (fun a b => (A a ∩ A b).Nonempty) a b → comp a = comp b := by
    intro a b h
    induction h with
    | rel a b h => exact hmeet a b h
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  have hlab : ∀ a b, lab a = lab b → comp a = comp b := fun a b h => hchain a b (hlink a b h)
  let cls : κ → Set (⋃ i, A i : Set X) := fun k => (↑) ⁻¹' ⋃ i ∈ {i | lab i = k}, closure (A i)
  have hcls : ∀ (x : (⋃ i, A i : Set X)) i, (x : X) ∈ A i → ∀ k, x ∈ cls k ↔ lab i = k := by
    intro x i hi k
    constructor
    · intro hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
      by_contra hne
      exact disjoint_left.1 (hsep j i fun e => hne (e.symm.trans hj)) hxj hi
    · exact fun h => mem_iUnion₂.2 ⟨i, h, subset_closure hi⟩
  have hclosed : ∀ k, IsClosed (cls k) := fun k =>
    ((Set.toFinite _).isClosed_biUnion fun i _ => isClosed_closure).preimage
      continuous_subtype_val
  have hclopen : ∀ k, IsClopen (cls k) := by
    refine fun k => ⟨hclosed k, ?_⟩
    have hco : (cls k)ᶜ = ⋃ i ∈ {i | lab i ≠ k}, cls (lab i) := by
      ext x
      obtain ⟨i, hi⟩ := mem_iUnion.1 x.2
      simp only [mem_compl_iff, hcls x i hi, mem_iUnion, mem_ofPred_eq, exists_prop]
      exact ⟨fun h => ⟨i, h, rfl⟩, fun ⟨j, hj, hij⟩ h => hj (hij.symm.trans h)⟩
    rw [← isClosed_compl_iff, hco]
    exact (Set.toFinite _).isClosed_biUnion fun i _ => hclosed _
  have hsepc : ∀ a b, comp a = comp b → lab a = lab b := by
    intro a b h
    have hb := (hclopen (lab a)).connectedComponent_subset ((hcls _ a (hp a) _).2 rfl)
      (ConnectedComponents.coe_eq_coe'.1 h.symm)
    exact ((hcls _ b (hp b) _).1 hb).symm
  choose sel hsel using fun k : range lab => k.2
  have hbij : Function.Bijective fun k => comp (sel k) := by
    refine ⟨fun k l h => Subtype.ext ?_, fun c => ?_⟩
    · rw [← hsel k, ← hsel l]
      exact hsepc _ _ h
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨i, hi⟩ := mem_iUnion.1 x.2
      exact ⟨⟨lab i, i, rfl⟩, (hlab _ _ (hsel _)).trans (hpiece x i hi).symm⟩
  exact (Nat.card_eq_of_bijective _ hbij).symm.trans (Nat.card_coe_set_eq _)

/-- Finitely many connected pieces, each away from the closures of the others, are the components
of their union. -/
theorem ncomp_iUnion_eq_card (A : ι → Set X) (hA : ∀ i, IsConnected (A i))
    (hsep : Pairwise fun i j => Disjoint (closure (A i)) (A j)) :
    ncomp (⋃ i, A i) = Nat.card ι := by
  rw [ncomp_iUnion_eq_ncard_range A id hA (fun i j h => hsep h)
    (fun i j (h : i = j) => h ▸ .refl i), range_id, ncard_univ]

end CurveDiagram
