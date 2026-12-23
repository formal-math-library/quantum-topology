/-
Khovanov's matrices on disjoint unions and renamed cobordisms.
-/
import Canon.BarNatan.DisjointUnion
import Canon.Lemmas.BarNatan.DisjointUnion
import Canon.Lemmas.BarNatan.KhovanovMatrix
import Canon.Lemmas.BarNatan.LoopIso

/-!
# Matrix entries of disjoint unions

Khovanov's field theory sends a disjoint union of cobordisms to the tensor product of their maps:
between the unions of two pairs of states its entry is the product of the two entries.  Renaming
the loops of the ends renames the states.

## Main results

* `BarNatan.Cobordism.khovanovEntry_disjointUnion`;
* `BarNatan.Cobordism.khovanovEntry_transport`.
-/

namespace BarNatan.Cobordism

open Finset

variable {A A' B B' : Smoothing 0}

/-- Two ports lie on one component exactly when their components are equal. -/
theorem rel_iff_cls {O O' : Smoothing 0} (C : Cobordism O O') (x y : Port O O') :
    C.rel.r x y ↔ C.cls x = C.cls y :=
  ⟨fun h => cls_eq_of_rel C h, fun h => (mem_cls C).1 (h ▸ (mem_cls C).2 (C.rel.refl y))⟩

/-- The component of a port of a disjoint union, as a component of one of the parts. -/
def unionLabel (C : Cobordism A A') (D : Cobordism B B') (x : Port (A.union B) (A'.union B')) :
    Finset (Port A A') ⊕ Finset (Port B B') :=
  Sum.map C.cls D.cls (unionSide A A' B B' x)

theorem image_unionLabel (C : Cobordism A A') (D : Cobordism B B') :
    univ.image (unionLabel C D) = (univ.image C.cls).disjSum (univ.image D.cls) := by
  ext c
  simp only [mem_image, mem_univ, true_and, mem_disjSum]
  constructor
  · rintro ⟨x, rfl⟩
    rcases h : unionSide A A' B B' x with p | p <;> simp [unionLabel, h]
  · rintro (⟨_, ⟨p, rfl⟩, rfl⟩ | ⟨_, ⟨p, rfl⟩, rfl⟩)
    exacts [⟨(unionSide A A' B B').symm (.inl p), by simp [unionLabel]⟩,
      ⟨(unionSide A A' B B').symm (.inr p), by simp [unionLabel]⟩]

/-- **Disjoint unions go to tensor products**, on matrix entries. -/
theorem khovanovEntry_disjointUnion (C : Cobordism A A') (D : Cobordism B B')
    (S : Finset A.Loop) (T : Finset B.Loop) (S' : Finset A'.Loop) (T' : Finset B'.Loop) :
    khovanovEntry (C.disjointUnion D) (S.disjSum T : Finset (A.union B).Loop)
        (S'.disjSum T' : Finset (A'.union B').Loop) =
      C.khovanovEntry S S' * D.khovanovEntry T T' := by
  have hcard : ∀ {α β : Type} (s : Finset α) (t : Finset β) (p : α ⊕ β → Prop)
      [DecidablePred p], #{x ∈ s.disjSum t | p x} =
        #{a ∈ s | p (Sum.inl a)} + #{b ∈ t | p (Sum.inr b)} := fun s t p _ => by
    rw [card_filter, sum_disjSum, ← card_filter, ← card_filter]
  have hcompl : ((S'.disjSum T' : Finset (A'.union B').Loop)ᶜ) = S'ᶜ.disjSum T'ᶜ := by
    ext x
    rcases x with a | b
    · rw [mem_compl, inl_mem_disjSum, inl_mem_disjSum, mem_compl]
    · rw [mem_compl, inr_mem_disjSum, inr_mem_disjSum, mem_compl]
  refine (khovanovEntry_eq_prod_label (C.disjointUnion D) (unionLabel C D)
      (Sum.elim (fun r => r.sup C.genus) (fun r => r.sup D.genus))
      (fun x y => by
        rw [disjointUnion_rel, unionLabel, unionLabel]
        rcases unionSide A A' B B' x with p | p <;> rcases unionSide A A' B B' y with q | q <;>
          simp [rel_iff_cls])
      (fun x => by
        rw [disjointUnion_genus, unionLabel]
        rcases unionSide A A' B B' x with p | p <;> simp [sup_genus_cls])
      (S.disjSum T) (S'.disjSum T')).trans ?_
  rw [khovanovEntry_eq_prod_label C C.cls (fun r => r.sup C.genus) (rel_iff_cls C)
      (fun x => (sup_genus_cls C x).symm),
    khovanovEntry_eq_prod_label D D.cls (fun r => r.sup D.genus) (rel_iff_cls D)
      (fun x => (sup_genus_cls D x).symm),
    image_unionLabel, prod_disjSum]
  have hc : (((C.disjointUnion D).closed).map fun g => markFactor g 0).prod =
      (C.closed.map fun g => markFactor g 0).prod *
        (D.closed.map fun g => markFactor g 0).prod := by
    rw [disjointUnion_closed, Multiset.map_add, Multiset.prod_add]
  rw [hc]
  have h1 : ∀ r : Finset (Port A A'),
      #{l ∈ (S.disjSum T : Finset (A.union B).Loop) |
          unionLabel C D (Sum.inr (Sum.inl l)) = Sum.inl r} +
        #{l ∈ (S'.disjSum T' : Finset (A'.union B').Loop)ᶜ |
          unionLabel C D (Sum.inr (Sum.inr l)) = Sum.inl r} =
      #{l ∈ S | C.cls (Sum.inr (Sum.inl l)) = r} +
        #{l ∈ S'ᶜ | C.cls (Sum.inr (Sum.inr l)) = r} := by
    intro r
    erw [hcompl]
    erw [hcard, hcard]
    simp only [unionLabel, unionSide, Equiv.coe_fn_mk, Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
      reduceCtorEq, filter_false, card_empty, add_zero]
  have h2 : ∀ r : Finset (Port B B'),
      #{l ∈ (S.disjSum T : Finset (A.union B).Loop) |
          unionLabel C D (Sum.inr (Sum.inl l)) = Sum.inr r} +
        #{l ∈ (S'.disjSum T' : Finset (A'.union B').Loop)ᶜ |
          unionLabel C D (Sum.inr (Sum.inr l)) = Sum.inr r} =
      #{l ∈ T | D.cls (Sum.inr (Sum.inl l)) = r} +
        #{l ∈ T'ᶜ | D.cls (Sum.inr (Sum.inr l)) = r} := by
    intro r
    erw [hcompl]
    erw [hcard, hcard]
    simp only [unionLabel, unionSide, Equiv.coe_fn_mk, Sum.map_inl, Sum.map_inr, Sum.inr.injEq,
      reduceCtorEq, filter_false, card_empty, zero_add]
  simp only [h1, h2, Sum.elim_inl, Sum.elim_inr]
  ring

variable {O O' P P' : Smoothing 0}

/-- Renaming the loops of the ends renames the states. -/
theorem khovanovEntry_transport (a : O.Iso P) (b : O'.Iso P') (C : Cobordism O O')
    (S : Finset O.Loop) (S' : Finset O'.Loop) :
    khovanovEntry (C.transport a b) (S.map a.loop.toEmbedding) (S'.map b.loop.toEmbedding) =
      C.khovanovEntry S S' := by
  rw [khovanovEntry_eq_prod_label (C.transport a b) (fun x => C.cls ((portEquiv a b).symm x))
      (fun r => r.sup C.genus)
      (fun x y => (transport_rel a b C x y).trans (rel_iff_cls C _ _))
      (fun x => (transport_genus a b C x).trans (sup_genus_cls C _).symm),
    khovanovEntry_eq_prod_label C C.cls (fun r => r.sup C.genus) (rel_iff_cls C)
      (fun x => (sup_genus_cls C x).symm), transport_closed]
  congr 1
  refine prod_congr ?_ fun c _ => ?_
  · ext c
    simp [(portEquiv a b).symm.surjective.exists]
  · congr 2
    · rw [filter_map, card_map]
      refine congrArg card (filter_congr fun l _ => ?_)
      simp
    · rw [show (S'.map b.loop.toEmbedding)ᶜ = S'ᶜ.map b.loop.toEmbedding from by
        ext l; simp [mem_map_equiv], filter_map, card_map]
      refine congrArg card (filter_congr fun l _ => ?_)
      simp

end BarNatan.Cobordism
