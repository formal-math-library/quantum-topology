/-
Links along subdivisions with carriers.
-/
import Canon.Lemmas.DefectTQFT.PL.Staircase
import Canon.Lemmas.SimplicialComplex.Pachner.Sphere

/-!
# Links along subdivisions with carriers

Along starrings of edges and renamings that keep carriers, in complexes in which no face has more
vertices than its carrier, a face with exactly the vertices of a carrier `σ` goes to one, and the
links of these faces are again joined by such steps, with the carriers less `σ`.

* `DefectTQFT.IsNarrow`: no face has more vertices than its carrier.
* `DefectTQFT.IsSpanning`: a face with as many vertices as its carrier.
* `DefectTQFT.CarEquiv.links`: the links of spanning faces along a chain.
-/

open Finset Pachner

namespace DefectTQFT

variable {V : Type*} [DecidableEq V]

/-- No face has more vertices than its carrier. -/
def IsNarrow (car : V → Finset V) (A : Set (Finset V)) : Prop :=
  ∀ t ∈ A, t.card ≤ (t.biUnion car).card

/-- A face whose carrier is `σ`, with as many vertices. -/
def IsSpanning (car : V → Finset V) (σ : Finset V) (A : Set (Finset V)) (X : Finset V) : Prop :=
  X ∈ A ∧ X.biUnion car = σ ∧ X.card = σ.card

/-- The carriers seen from the link of a face carried by `σ`. -/
def linkCarrier (car : V → Finset V) (σ : Finset V) : V → Finset V :=
  fun y => car y \ σ

variable {P σ X : Finset V} {car : V → Finset V} {A A' : Set (Finset V)} {u v w : V}

/-- The carrier of the new vertex stands for those of the two ends. -/
theorem biUnion_pair_union (hcar : car w = car u ∪ car v) {t : Finset V} (hw : w ∈ t) :
    ({u, v} ∪ t \ {w}).biUnion car = t.biUnion car := by
  conv_rhs => rw [← sdiff_union_of_subset (singleton_subset_iff.2 hw)]
  rw [union_biUnion, union_biUnion, biUnion_insert, singleton_biUnion, singleton_biUnion, hcar,
    union_comm]

/-- The face through the new vertex that stands for one through both ends. -/
theorem biUnion_insert_erase (hcar : car w = car u ∪ car v) {t : Finset V} (hu : u ∈ t)
    (hv : v ∈ t) (huv : u ≠ v) : (insert w (t.erase v)).biUnion car = t.biUnion car := by
  have e : t = insert u (insert v ((t.erase v).erase u)) := by grind
  have e' : t.erase v = insert u ((t.erase v).erase u) :=
    (insert_erase (mem_erase.2 ⟨huv, hu⟩)).symm
  conv_rhs => rw [e]
  conv_lhs => rw [e']
  rw [biUnion_insert, biUnion_insert, biUnion_insert, biUnion_insert, hcar]
  ext y
  simp only [mem_union]
  tauto

section Edge

variable (hA : IsFiniteComplex A) (huv : u ≠ v) (hw : ∀ t ∈ A, w ∉ t)
  (hcar : car w = car u ∪ car v)
include hA huv hw hcar

/-- Starring an edge keeps being narrow, both ways. -/
theorem isNarrow_exchange_iff (huvA : {u, v} ∈ A) :
    IsNarrow car (exchange A {u, v} {w}) ↔ IsNarrow car A := by
  have hwu : w ≠ u := fun e => hw _ huvA (by rw [e]; exact mem_insert_self u _)
  have hwv : w ≠ v := fun e => hw _ huvA (by rw [e]; exact mem_insert_of_mem (mem_singleton_self v))
  constructor
  · intro h t ht
    by_cases hs : ({u, v} : Finset V) ⊆ t
    swap
    · exact h t ⟨hs, Or.inl ht⟩
    obtain ⟨hu, hv⟩ : u ∈ t ∧ v ∈ t := by simpa [insert_subset_iff] using hs
    have hm : insert w (t.erase v) ∈ exchange A {u, v} {w} := by
      refine ⟨by simp [insert_subset_iff, Ne.symm hwv], Or.inr (hA.mem_of_subset ht ?_)⟩
      exact union_subset hs fun y hy => by
        simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton] at hy
        tauto
    have := h _ hm
    rw [biUnion_insert_erase hcar hu hv huv,
      card_insert_of_notMem fun hh => hw t ht (mem_of_mem_erase hh), card_erase_of_mem hv] at this
    have := card_pos.2 ⟨v, hv⟩
    omega
  · rintro h t ⟨hnot, ht | ht⟩
    · exact h t ht
    by_cases hwt : w ∈ t
    · have := h _ ht
      rw [biUnion_pair_union hcar hwt] at this
      refine le_trans ?_ this
      have hsub : t \ {w} ⊂ {u, v} ∪ t \ {w} := by
        refine ⟨subset_union_right, fun hh => hnot ?_⟩
        exact (subset_union_left.trans hh).trans sdiff_subset
      have h1 := card_lt_card hsub
      rw [sdiff_singleton_eq_erase, card_erase_of_mem hwt] at h1
      rw [sdiff_singleton_eq_erase]
      omega
    · refine h t (hA.mem_of_subset ht ?_)
      rw [sdiff_singleton_eq_erase, erase_eq_of_notMem hwt]
      exact subset_union_right

/-- A spanning face through both ends goes to one with the same link. -/
theorem isSpanning_split (hX : IsSpanning car σ A X) (hu : u ∈ X) (hv : v ∈ X) :
    IsSpanning car σ (exchange A {u, v} {w}) (insert w (X.erase v)) ∧
      link (exchange A {u, v} {w}) (insert w (X.erase v)) = link A X := by
  obtain ⟨hXA, hσ, hcard⟩ := hX
  have huvX : ({u, v} : Finset V) ⊆ X := insert_subset hu (singleton_subset_iff.2 hv)
  have hwX : w ∉ X := hw X hXA
  have hwv : v ≠ w := fun e => hwX (e ▸ hv)
  have e : {u, v} ∪ insert w (X.erase v) \ {w} = X := by grind
  refine ⟨⟨⟨by simp [insert_subset_iff, hwv], Or.inr (e.symm ▸ hXA)⟩,
    (biUnion_insert_erase hcar hu hv huv).trans hσ, ?_⟩, ?_⟩
  · rw [card_insert_of_notMem fun hh => hwX (mem_of_mem_erase hh), card_erase_of_mem hv, ← hcard]
    have := card_pos.2 ⟨v, hv⟩
    omega
  ext t
  rw [mem_link_exchange_of_subset (isExchange_singleton (insert_nonempty _ _)
    (hA.mem_of_subset hXA huvX) hw) hA (singleton_subset_iff.2 (mem_insert_self w _)), e,
    Pachner.mem_link]
  constructor
  · rintro ⟨hd, hn, hm⟩
    refine ⟨disjoint_left.2 fun y hy hyt => ?_, hm⟩
    obtain rfl | hyv := eq_or_ne y v
    · exact hn (insert_subset (mem_union_left _ (mem_insert_of_mem (mem_erase.2 ⟨huv, hu⟩)))
        (singleton_subset_iff.2 (mem_union_right _ hyt)))
    · exact disjoint_left.1 hd (mem_insert_of_mem (mem_erase.2 ⟨hyv, hy⟩)) hyt
  · rintro ⟨hd, hm⟩
    refine ⟨disjoint_insert_left.2 ⟨fun hwt => hw _ hm (mem_union_right _ hwt),
      hd.mono_left (erase_subset _ _)⟩, fun hs => ?_, hm⟩
    rcases mem_union.1 (hs (mem_insert_of_mem (mem_singleton_self v))) with hh | hh
    · exact (mem_insert.1 hh).elim hwv (notMem_erase v X)
    · exact disjoint_left.1 hd hv hh

/-- A spanning face missing an end keeps its place, and its links are joined. -/
theorem isSpanning_keep (huvA : {u, v} ∈ A) (hAP : ∀ t ∈ A, Disjoint P t) (hwP : w ∉ P)
    (hX : IsSpanning car σ A X) (hnot : ¬{u, v} ⊆ X) :
    IsSpanning car σ (exchange A {u, v} {w}) X ∧
      CarEquiv P (linkCarrier car σ) (link A X) (link (exchange A {u, v} {w}) X) := by
  obtain ⟨hXA, hσ, hcard⟩ := hX
  have hwX : w ∉ X := hw X hXA
  refine ⟨⟨⟨hnot, Or.inl hXA⟩, hσ, hcard⟩, ?_⟩
  have hex := isExchange_singleton (insert_nonempty u {v}) huvA hw
  have hQ : ¬({w} : Finset V) ⊆ X := fun hs => hwX (singleton_subset_iff.1 hs)
  by_cases hm : X ∪ {u, v} ∈ A
  swap
  · rw [link_exchange_of_not_mem hex hA hQ hm]
    exact Relation.EqvGen.refl _
  have hL : IsFiniteComplex (link A X) := hA.link hXA
  have hLP : ∀ t ∈ link A X, Disjoint P t := fun t ht =>
    (hAP _ ht.2).mono_right subset_union_right
  have hwL : ∀ t ∈ link A X, w ∉ t := fun t ht hwt => hw _ ht.2 (mem_union_right _ hwt)
  have hQ' : ({w} : Finset V) \ X = {w} :=
    sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 hwX)
  rw [link_exchange hex hA hQ, hQ']
  have hswap : ∀ a b : V, a ∈ X → b ∉ X → ({u, v} : Finset V) = {a, b} →
      car w = car a ∪ car b →
      CarEquiv P (linkCarrier car σ) (link A X) (exchange (link A X) ({u, v} \ X) {w}) := by
    intro a b ha hb he hc
    have e : ({u, v} : Finset V) \ X = {b} := by
      rw [he, insert_sdiff_of_mem _ ha, sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 hb)]
    have hbA : b ∈ X ∪ {u, v} := mem_union_right _ (he ▸ mem_insert_of_mem (mem_singleton_self b))
    have hbw : b ≠ w := fun h => hw _ hm (h ▸ hbA)
    rw [e, exchange_singleton_singleton hL hwL hbw]
    refine Relation.EqvGen.rel _ _ ⟨hL, hLP, Or.inr ⟨Equiv.swap b w, fun x hx => ?_,
      fun y hy => ?_, rfl⟩⟩
    · exact Equiv.swap_apply_of_ne_of_ne
        (fun h => disjoint_left.1 (hAP _ hm) hx (h ▸ hbA)) fun h => hwP (h ▸ hx)
    · have hyw : y ≠ w := fun h => hwL _ hy (h ▸ mem_singleton_self y)
      obtain rfl | hyb := eq_or_ne y b
      · rw [Equiv.swap_apply_left, linkCarrier, linkCarrier, hc, union_sdiff_distrib,
          sdiff_eq_empty_iff_subset.2 (hσ ▸ subset_biUnion_of_mem car ha), empty_union]
      · rw [Equiv.swap_apply_of_ne_of_ne hyb hyw]
  by_cases hu : u ∈ X
  · exact hswap u v hu (fun hv => hnot (insert_subset hu (singleton_subset_iff.2 hv))) rfl hcar
  by_cases hv : v ∈ X
  · exact hswap v u hv hu (pair_comm u v) (hcar.trans (union_comm _ _))
  have e : ({u, v} : Finset V) \ X = {u, v} :=
    sdiff_eq_self_of_disjoint (by simp [hu, hv])
  rw [e]
  refine Relation.EqvGen.rel _ _ ⟨hL, hLP, Or.inl ⟨u, v, w, huv,
    ⟨by simp [hu, hv], hm⟩, hwL, hwP, ?_, rfl⟩⟩
  rw [linkCarrier, linkCarrier, linkCarrier, hcar, union_sdiff_distrib]

/-- A spanning face after starring comes from one before, with joined links. -/
theorem exists_isSpanning_of_exchange (huvA : {u, v} ∈ A) (hAP : ∀ t ∈ A, Disjoint P t)
    (hwP : w ∉ P) (hn : IsNarrow car A) (hX : IsSpanning car σ (exchange A {u, v} {w}) X) :
    ∃ X₀, IsSpanning car σ A X₀ ∧
      CarEquiv P (linkCarrier car σ) (link A X₀) (link (exchange A {u, v} {w}) X) := by
  obtain ⟨⟨hnot, hm⟩, hσ, hcard⟩ := hX
  by_cases hwX : w ∈ X
  swap
  · have hXA : X ∈ A := hm.elim id fun h => hA.mem_of_subset h (by
      rw [sdiff_singleton_eq_erase, erase_eq_of_notMem hwX]
      exact subset_union_right)
    exact ⟨X, ⟨hXA, hσ, hcard⟩,
      (isSpanning_keep hA huv hw hcar huvA hAP hwP ⟨hXA, hσ, hcard⟩ hnot).2⟩
  have hm' : {u, v} ∪ X \ {w} ∈ A := hm.elim (fun h => absurd hwX (hw X h)) id
  have hcar' := biUnion_pair_union hcar hwX
  have hone : ∀ a b : V, a ≠ b → a ∈ X → b ∉ X → ({u, v} : Finset V) = {a, b} →
      car w = car a ∪ car b →
      ∃ X₀, IsSpanning car σ A X₀ ∧
        CarEquiv P (linkCarrier car σ) (link A X₀) (link (exchange A {u, v} {w}) X) := by
    intro a b hab ha hb he hc
    have haw : a ≠ w := fun h => hw _ huvA (by rw [he, h]; exact mem_insert_self w _)
    have e : {u, v} ∪ X \ {w} = insert b (X.erase w) := by
      rw [he]
      grind
    rw [e] at hm' hcar'
    have hbX : b ∉ X.erase w := fun h => hb (mem_of_mem_erase h)
    have hX₀ : IsSpanning car σ A (insert b (X.erase w)) := by
      refine ⟨hm', hcar'.trans hσ, ?_⟩
      rw [card_insert_of_notMem hbX, card_erase_of_mem hwX, ← hcard]
      have := card_pos.2 ⟨w, hwX⟩
      omega
    refine ⟨_, hX₀, ?_⟩
    obtain ⟨-, hl⟩ := isSpanning_split hA hab hw hc hX₀
      (mem_insert_of_mem (mem_erase.2 ⟨haw, ha⟩)) (mem_insert_self b _)
    rw [erase_insert hbX, insert_erase hwX, ← he] at hl
    rw [hl]
    exact Relation.EqvGen.refl _
  by_cases hu : u ∈ X
  · exact hone u v huv hu (fun hv => hnot (insert_subset hu (singleton_subset_iff.2 hv))) rfl hcar
  by_cases hv : v ∈ X
  · exact hone v u huv.symm hv hu (pair_comm u v) (hcar.trans (union_comm _ _))
  have := hn _ hm'
  rw [hcar', hσ, ← hcard, card_union_of_disjoint (by simp [hu, hv]), card_pair huv,
    sdiff_singleton_eq_erase, card_erase_of_mem hwX] at this
  omega

end Edge

/-- A step keeps being narrow, and joins the links of spanning faces both ways. -/
theorem CarStep.links (h : CarStep P car A A') (σ : Finset V) :
    (IsNarrow car A' ↔ IsNarrow car A) ∧ (IsNarrow car A →
      (∀ X, IsSpanning car σ A X → ∃ X', IsSpanning car σ A' X' ∧
        CarEquiv P (linkCarrier car σ) (link A X) (link A' X')) ∧
      ∀ X', IsSpanning car σ A' X' → ∃ X, IsSpanning car σ A X ∧
        CarEquiv P (linkCarrier car σ) (link A X) (link A' X')) := by
  obtain ⟨hA, hAP, ⟨u, v, w, huv, huvA, hw, hwP, hcar, rfl⟩ | ⟨π, hπ, hcar, rfl⟩⟩ := h
  · refine ⟨isNarrow_exchange_iff hA huv hw hcar huvA, fun hn => ⟨fun X hX => ?_, fun X hX =>
      exists_isSpanning_of_exchange hA huv hw hcar huvA hAP hwP hn hX⟩⟩
    by_cases hs : ({u, v} : Finset V) ⊆ X
    · obtain ⟨hu, hv⟩ : u ∈ X ∧ v ∈ X := by simpa [insert_subset_iff] using hs
      obtain ⟨h1, h2⟩ := isSpanning_split hA huv hw hcar hX hu hv
      exact ⟨_, h1, by rw [h2]; exact Relation.EqvGen.refl _⟩
    · exact ⟨X, isSpanning_keep hA huv hw hcar huvA hAP hwP hX hs⟩
  have hbi : ∀ t ∈ A, (t.image π).biUnion car = t.biUnion car := fun t ht => by
    rw [image_biUnion]
    exact biUnion_congr rfl fun x hx => hcar x (hA.subset_vertexSet ht hx)
  have hcard : ∀ t : Finset V, (t.image π).card = t.card :=
    fun t => card_image_of_injective t π.injective
  have hiff : ∀ X, IsSpanning car σ (rename π A) (X.image π) ↔ IsSpanning car σ A X := by
    intro X
    simp only [IsSpanning, Pachner.rename, (image_injective π.injective).mem_set_image, hcard]
    exact and_congr_right fun hX => by rw [hbi X hX]
  have hlink : ∀ X, IsSpanning car σ A X → CarEquiv P (linkCarrier car σ) (link A X)
      (link (rename π A) (X.image π)) := by
    intro X hX
    rw [link_rename]
    refine Relation.EqvGen.rel _ _ ⟨hA.link hX.1,
      fun t ht => (hAP _ ht.2).mono_right subset_union_right, Or.inr ⟨π, hπ, fun y hy => ?_, rfl⟩⟩
    rw [linkCarrier, linkCarrier, hcar y (hA.mem_of_subset hy.2 subset_union_right)]
  refine ⟨⟨fun h t ht => ?_, fun h => ?_⟩, fun _ => ⟨fun X hX =>
    ⟨_, (hiff X).2 hX, hlink X hX⟩, fun X' hX' => ?_⟩⟩
  · have := h _ ⟨t, ht, rfl⟩
    rwa [hcard, hbi t ht] at this
  · rintro _ ⟨t, ht, rfl⟩
    show (t.image π).card ≤ ((t.image π).biUnion car).card
    rw [hcard, hbi t ht]
    exact h t ht
  · obtain ⟨X, rfl⟩ : ∃ s : Finset V, s.image π = X' :=
      ⟨X'.image π.symm, by rw [image_image, Equiv.self_comp_symm, image_id]⟩
    exact ⟨X, (hiff X).1 hX', hlink X ((hiff X).1 hX')⟩

/-- Linked complexes: both are narrow or neither, and spanning faces match with joined links. -/
theorem CarEquiv.links (h : CarEquiv P car A A') (σ : Finset V) :
    (IsNarrow car A' ↔ IsNarrow car A) ∧ (IsNarrow car A →
      (∀ X, IsSpanning car σ A X → ∃ X', IsSpanning car σ A' X' ∧
        CarEquiv P (linkCarrier car σ) (link A X) (link A' X')) ∧
      ∀ X', IsSpanning car σ A' X' → ∃ X, IsSpanning car σ A X ∧
        CarEquiv P (linkCarrier car σ) (link A X) (link A' X')) := by
  induction h with
  | rel _ _ h => exact h.links σ
  | refl _ =>
    exact ⟨Iff.rfl, fun _ => ⟨fun X hX => ⟨X, hX, Relation.EqvGen.refl _⟩,
      fun X hX => ⟨X, hX, Relation.EqvGen.refl _⟩⟩⟩
  | symm _ _ _ ih =>
    refine ⟨ih.1.symm, fun hn => ?_⟩
    obtain ⟨f, g⟩ := ih.2 (ih.1.1 hn)
    exact ⟨fun X hX => let ⟨Y, hY, hl⟩ := g X hX; ⟨Y, hY, Relation.EqvGen.symm _ _ hl⟩,
      fun X hX => let ⟨Y, hY, hl⟩ := f X hX; ⟨Y, hY, Relation.EqvGen.symm _ _ hl⟩⟩
  | trans _ _ _ _ _ ih ih' =>
    refine ⟨ih'.1.trans ih.1, fun hn => ?_⟩
    obtain ⟨f, g⟩ := ih.2 hn
    obtain ⟨f', g'⟩ := ih'.2 (ih.1.2 hn)
    constructor
    · intro X hX
      obtain ⟨Y, hY, hl⟩ := f X hX
      obtain ⟨Z, hZ, hl'⟩ := f' Y hY
      exact ⟨Z, hZ, Relation.EqvGen.trans _ _ _ hl hl'⟩
    · intro Z hZ
      obtain ⟨Y, hY, hl'⟩ := g' Z hZ
      obtain ⟨X, hX, hl⟩ := g Y hY
      exact ⟨X, hX, Relation.EqvGen.trans _ _ _ hl hl'⟩

end DefectTQFT
