/-
Simplicial maps onto smaller complexes that are made by exchanges.
-/
import Canon.Lemmas.DefectTQFT.PL.RelStep

/-!
# Folds

A map of the vertices folds a complex relative to `P` when its image complex is reached by
exchanges and renamings that leave `P` alone, arranged so that the map tells what becomes of each
simplex: a vertex is exchanged for an edge and moved onto one of its ends, or an exchange is made
on both sides of a fold at faces that the map carries to one another. Folds remember more than
relative chains: along them an orientation goes to its push-forward.

* `DefectTQFT.Folds`: the notion.
* `DefectTQFT.Folds.relChain`: a fold is a relative chain.
* `DefectTQFT.Folds.apply_eq_self`: it fixes `P`.
* `DefectTQFT.Folds.starEdge`: undoing the starring of an edge is a fold.
-/

open Finset Pachner

namespace DefectTQFT

variable {V : Type*} [DecidableEq V]

/-- `f` folds `K` onto `rename f K` relative to `P`. -/
inductive Folds (P : Finset V) : Set (Finset V) → (V → V) → Prop
  /-- A renaming that fixes `P`. -/
  | perm {K : Set (Finset V)} (π : Equiv.Perm V) (hπ : ∀ x ∈ P, π x = x) : Folds P K π
  /-- A vertex exchanged for an edge and moved onto one end of it. -/
  | fold {K : Set (Finset V)} {x v y : V} (hex : IsExchange K {x} {y, v}) (hx : x ∉ P)
      (hy : y ∉ P) (he : exchange K {x} {y, v} = rename (Function.update id x v) K)
      (hins : ∀ s ∈ K, x ∈ s → v ∉ s → y ∉ s → insert y s ∈ K) :
      Folds P K (Function.update id x v)
  /-- An exchange made on both sides of a fold. -/
  | square {K : Set (Finset V)} {f : V → V} {A Q : Finset V} (hex : IsExchange K A Q)
      (hA : ¬A ⊆ P) (hQ : ¬Q ⊆ P) (h : Folds P (exchange K A Q) f)
      (hex' : IsExchange (rename f K) (A.image f) (Q.image f)) (hA' : ¬A.image f ⊆ P)
      (hQ' : ¬Q.image f ⊆ P)
      (he : exchange (rename f K) (A.image f) (Q.image f) = rename f (exchange K A Q)) :
      Folds P K f
  /-- Two folds after one another. -/
  | trans {K : Set (Finset V)} {f g : V → V} (h : Folds P K f) (h' : Folds P (rename f K) g) :
      Folds P K (g ∘ f)
  /-- Only the values at the vertices matter. -/
  | congr {K : Set (Finset V)} {f g : V → V} (h : Folds P K f)
      (hfg : ∀ x ∈ vertexSet K, f x = g x) : Folds P K g

variable {P : Finset V} {K : Set (Finset V)} {f : V → V}

/-- The trivial fold. -/
theorem Folds.refl (P : Finset V) (K : Set (Finset V)) : Folds P K id :=
  .perm (Equiv.refl V) fun _ _ => rfl

/-- A fold fixes `P`. -/
theorem Folds.apply_eq_self (h : Folds P K f) {x : V} (hxP : x ∈ P) (hxK : x ∈ vertexSet K) :
    f x = x := by
  induction h with
  | perm π hπ => exact hπ x hxP
  | fold _ hx => exact Function.update_of_ne (fun e => hx (by rw [← e]; exact hxP)) _ _
  | @square K f A Q hex hA hQ _ _ _ _ _ ih =>
    exact ih ⟨fun hs => hA (hs.trans (singleton_subset_iff.2 hxP)), Or.inl hxK⟩
  | @trans K f g _ _ ih ih' =>
    rw [Function.comp_apply, ih hxK]
    exact ih' ⟨{x}, hxK, by show ({x} : Finset V).image f = {x}; rw [image_singleton, ih hxK]⟩
  | congr _ hfg ih => exact (hfg x hxK).symm.trans (ih hxK)

/-- A fold is a chain of exchanges and renamings relative to `P`. -/
theorem Folds.relChain (h : Folds P K f) (hK : IsFiniteComplex K) :
    RelChain P K (rename f K) := by
  induction h with
  | perm π hπ => exact RelChain.of_rename hK hπ
  | fold hex hx hy he _ =>
    exact he ▸ RelChain.of_exchange hK hex (fun hs => hx (singleton_subset_iff.1 hs))
      fun hs => hy (hs (mem_insert_self _ _))
  | @square K f A Q hex hA hQ _ hex' hA' hQ' he ih =>
    refine (RelChain.of_exchange hK hex hA hQ).trans
      ((ih (hK.exchange hex.nonempty_left Q)).trans (RelChain.symm ?_))
    exact he ▸ RelChain.of_exchange (hK.rename f) hex' hA' hQ'
  | @trans K f g _ _ ih ih' =>
    have := (ih hK).trans (ih' (hK.rename f))
    rwa [rename_rename] at this
  | congr _ hfg ih => exact rename_congr hK hfg ▸ ih hK

/-- Undoing the starring of an edge at a vertex moves the vertex onto an end of the edge. -/
theorem Folds.starEdge (hK : IsFiniteComplex K) {u v w : V} (huv : u ≠ v)
    (he : {u, v} ∈ K) (hw : ∀ t ∈ K, w ∉ t) (hu : u ∉ P) (hwP : w ∉ P) :
    Folds P (exchange K {u, v} {w}) (Function.update id w v) ∧
      rename (Function.update id w v) (exchange K {u, v} {w}) = K := by
  have hex := isExchange_singleton (insert_nonempty _ _) he hw
  have hwu : w ≠ u := fun e => hw _ he (by rw [e]; exact mem_insert_self u _)
  have hwv : w ≠ v := fun e => hw _ he (by rw [e]; exact mem_insert_of_mem (mem_singleton_self v))
  have himg : ∀ s : Finset V, s.image (Function.update id w v) =
      if w ∈ s then insert v (s.erase w) else s := by
    intro s
    ext y
    split_ifs with h <;> simp only [mem_image, mem_insert, mem_erase, Function.update_apply, id_eq]
      <;> grind
  have hren : rename (Function.update id w v) (exchange K {u, v} {w}) = K := by
    ext t
    constructor
    · rintro ⟨s, ⟨-, hs⟩, rfl⟩
      show s.image (Function.update id w v) ∈ K
      rw [himg]
      split_ifs with hws
      · refine hK.mem_of_subset (hs.resolve_left fun h => hw s h hws) ?_
        rw [sdiff_singleton_eq_erase]
        exact insert_subset (mem_union_left _ (mem_insert_of_mem (mem_singleton_self v)))
          subset_union_right
      · refine hs.elim id fun hs => hK.mem_of_subset hs ?_
        rw [sdiff_singleton_eq_erase, erase_eq_of_notMem hws]
        exact subset_union_right
    · intro ht
      by_cases huvt : {u, v} ⊆ t
      · have hvt : v ∈ t := huvt (mem_insert_of_mem (mem_singleton_self v))
        have hwt : w ∉ t.erase v := fun h => hw t ht (mem_of_mem_erase h)
        refine ⟨insert w (t.erase v), ⟨fun hs => ?_, Or.inr ?_⟩, ?_⟩
        · rcases mem_insert.1 (hs (mem_insert_of_mem (mem_singleton_self v))) with h | h
          · exact hwv h.symm
          · exact notMem_erase v t h
        · rw [sdiff_singleton_eq_erase, erase_insert hwt]
          convert ht using 1
          ext y
          simp only [mem_union, mem_insert, mem_singleton, mem_erase]
          grind
        · show (insert w (t.erase v)).image (Function.update id w v) = t
          rw [himg, if_pos (mem_insert_self _ _), erase_insert hwt, insert_erase hvt]
      · exact ⟨t, ⟨huvt, Or.inl ht⟩, (himg t).trans (if_neg (hw t ht))⟩
  refine ⟨Folds.fold (hex.symm hK) hwP hu ?_ fun s hs hws hvs hus => ?_, hren⟩
  · rw [hex.exchange_exchange hK, hren]
  · obtain ⟨-, hm⟩ := hs
    have hm := hm.resolve_left fun h => hw s h hws
    refine ⟨fun hsub => ?_, Or.inr ?_⟩
    · rcases mem_insert.1 (hsub (mem_insert_of_mem (mem_singleton_self v))) with h | h
      · exact huv h.symm
      · exact hvs h
    · rw [sdiff_singleton_eq_erase, erase_insert_of_ne hwu.symm]
      convert hm using 1
      ext y
      simp only [sdiff_singleton_eq_erase, mem_union, mem_insert, mem_singleton, mem_erase]
      grind

end DefectTQFT
