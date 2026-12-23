import Canon.Bridge.Proofs.Stellar.ChainsStar
import Canon.Bridge.Proofs.Stellar.PLHomeomorph

/-!
# Top cycles of linked complexes

Along starrings of edges and renamings with exact carriers the dimension is kept, and the
push-forward along a choice in the carriers stays a bijection from the cycles of the complex to
those of the base.

## Main results

* `Canon.Stellar.Linked.carried_iff`, `Canon.Stellar.Linked.card_le_iff`: what linking keeps.
* `Canon.Stellar.Linked.bijOn_push`: the cycles of a complex linked to the base.
-/

open Set Function

namespace Canon.Stellar

variable {U V : Type*} [DecidableEq U] [DecidableEq V] {car : U → Finset V} {K : Set (Finset V)}
  {A B : Set (Finset U)} {m : ℕ}

omit [DecidableEq V] in
/-- A starred edge changes no dimension. -/
theorem exists_card_eq_starEdge {u v w : U} (hwu : w ≠ u)
    (hw : w ∉ verts A) :
    (∀ s ∈ A, ∃ t ∈ starEdge u v w A, t.card = s.card) ∧
      ∀ s ∈ starEdge u v w A, ∃ t ∈ A, s.card ≤ t.card := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have hws : w ∉ s := fun h => hw ⟨s, hs, h⟩
    by_cases huvs : {u, v} ⊆ s
    · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at huvs
      refine ⟨insert w (s.erase u), ⟨fun h => ?_, ?_⟩, ?_⟩
      · simpa [hwu.symm] using h (Finset.mem_insert_self u {v})
      · rw [if_pos (Finset.mem_insert_self _ _), Finset.erase_insert fun h => hws
          (Finset.mem_of_mem_erase h)]
        convert hs using 1
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        grind
      · rw [Finset.card_insert_of_notMem fun h => hws (Finset.mem_of_mem_erase h),
          Finset.card_erase_add_one huvs.1]
    · exact ⟨s, ⟨huvs, by rwa [if_neg hws]⟩, rfl⟩
  · obtain ⟨hn, hs⟩ := hs
    split_ifs at hs with hws
    · refine ⟨_, hs, ?_⟩
      obtain ⟨x, hx, hxs⟩ := Finset.not_subset.1 hn
      refine le_trans (le_of_eq ?_) (Finset.card_le_card (s := insert x (s.erase w)) ?_)
      · rw [Finset.card_insert_of_notMem fun h => hxs (Finset.mem_of_mem_erase h),
          Finset.card_erase_add_one hws]
      · exact Finset.insert_subset (Finset.mem_union_right _ hx) Finset.subset_union_left
    · exact ⟨s, hs, le_rfl⟩

/-- Linked complexes are carried together. -/
theorem Linked.carried_iff (h : Linked car K A B) : Carried car K A ↔ Carried car K B := by
  induction h with
  | rel A B h => cases h <;> exact iff_of_true ‹_› ‹_›
  | refl A => rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih ih' => exact ih.trans ih'

/-- Linked complexes have the same dimension. -/
theorem Linked.card_le_iff (h : Linked car K A B) (n : ℕ) :
    (∀ M ∈ A, M.card ≤ n) ↔ ∀ M ∈ B, M.card ≤ n := by
  induction h with
  | rel A B h =>
    cases h with
    | edge u v w hA huv hwu hwv hw hcw hc hc' =>
      obtain ⟨h1, h2⟩ := exists_card_eq_starEdge (v := v) hwu hw
      exact ⟨fun h s hs => let ⟨t, ht, hts⟩ := h2 s hs; hts.trans (h t ht),
        fun h s hs => let ⟨t, ht, hts⟩ := h1 s hs; hts.symm.trans_le (h t ht)⟩
    | rename e hA he hcar hc hc' =>
      have hcard : ∀ s ∈ A, (s.image e).card = s.card := fun s hs =>
        Finset.card_image_of_injOn fun x hx y hy => he ⟨s, hs, hx⟩ ⟨s, hs, hy⟩
      exact ⟨fun h _ ⟨s, hs, e'⟩ => e' ▸ (hcard s hs).trans_le (h s hs),
        fun h s hs => hcard s hs ▸ h _ (mem_image_of_mem _ hs)⟩
  | refl A => rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih ih' => exact ih.trans ih'

/-- Linking keeps bijective push-forwards to the cycles of the base. -/
theorem Linked.bijOn_push_iff (h : Linked car K A B) (hK : ∀ M ∈ K, M.card ≤ m + 1) {φ : U → V}
    (hφ : ∀ x, φ x ∈ car x) :
    ((∀ M ∈ A, M.card ≤ m + 1) ∧
      BijOn (push φ) {c : (Fin (m + 1) → U) →₀ ℤ | IsCycle A c} {z | IsCycle K z}) ↔
    ((∀ M ∈ B, M.card ≤ m + 1) ∧
      BijOn (push φ) {c : (Fin (m + 1) → U) →₀ ℤ | IsCycle B c} {z | IsCycle K z}) := by
  induction h with
  | rel A B h =>
    have hd := Linked.card_le_iff (Relation.EqvGen.rel A B h) (m + 1)
    rw [← hd]
    refine and_congr_right fun hdim => ?_
    cases h with
    | edge u v w hA huv hwu hwv hw hcw hc hc' =>
      exact (bijOn_push_starEdge hA hdim huv hwu hwv hw
        (Finset.subset_union_left.trans hcw.ge) hK hc' hφ).symm
    | rename e hA he hcar hc hc' =>
      exact (bijOn_push_image_iff he (fun x hx => (hcar x hx).ge) hK hc' hφ).symm
  | refl A => rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih ih' => exact ih.trans ih'

section Labels

variable {K : AbstractSimplicialComplex V} {A : Set (Finset (Label V))}

/-- A complex linked to the base is carried in it. -/
theorem Linked.carried_of_base (h : Linked carrier (baseFaces K) (labelledFaces K) A) :
    Carried carrier (baseFaces K) A := by
  refine h.carried_iff.1 ?_
  rintro _ ⟨s, hs, rfl⟩
  rw [Finset.image_biUnion]
  exact isLowerSet_baseFaces K
    (Finset.biUnion_subset.2 fun v hv => by simpa [carrier_baseLabel] using hv) hs

/-- Push-forward along a choice in the carriers takes the cycles of a complex linked to the base
bijectively to those of the base. -/
theorem Linked.bijOn_push (h : Linked carrier (baseFaces K) (labelledFaces K) A)
    (hK : ∀ M ∈ baseFaces K, M.card ≤ m + 1) {φ : Label V → V} (hφ : ∀ x, φ x ∈ carrier x) :
    BijOn (push φ) {c : (Fin (m + 1) → Label V) →₀ ℤ | IsCycle A c}
      {z | IsCycle (baseFaces K) z} := by
  refine ((h.bijOn_push_iff hK hφ).1 ⟨?_, ?_⟩).2
  · rintro _ ⟨s, hs, rfl⟩
    exact Finset.card_image_le.trans (hK s hs)
  · have hb := bijOn_push_image (m := m) (A := baseFaces K)
      (baseLabel_injective (V := V)).injOn
    have hid : ∀ z : (Fin (m + 1) → V) →₀ ℤ, push φ (push baseLabel z) = z := fun z => by
      rw [push_push, show φ ∘ baseLabel = id from
        funext fun v => Finset.mem_singleton.1 (carrier_baseLabel v ▸ hφ (baseLabel v)), push_id]
    refine ⟨fun c hc => ?_, fun c hc c' hc' he => ?_, fun z hz => ⟨_, hb.mapsTo hz, hid z⟩⟩
    · obtain ⟨z, hz, rfl⟩ := hb.surjOn hc
      exact (hid z).symm ▸ hz
    · obtain ⟨z, hz, rfl⟩ := hb.surjOn hc
      obtain ⟨z', hz', rfl⟩ := hb.surjOn hc'
      rw [hid, hid] at he
      rw [he]

end Labels

end Canon.Stellar
