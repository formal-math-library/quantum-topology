/-
Changing a cell without closed boundaries up to a sign.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CutGraft
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface
import Canon.Lemmas.ChainFactorization.CellularUnion.Identifications

/-!
# Moves of cells up to sign

For the generation of the open category the signs do not matter: two cells are alike if their
chains agree up to a sign.  Reordering, renaming and absorptions give alike cells.  A list without
closed boundaries is a surface as soon as the local conditions at its boundaries hold.

## Main statements

* `ChainFactorization.UpToSign`: the chains of two cells agree up to a sign.
* `ChainFactorization.UpToSign.absorb`: a disc with two slots and an edge at it are absorbed.
* `ChainFactorization.CellList.isNodal_of_local`: the local criterion.
-/

universe w u

namespace ChainFactorization

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}

variable (K d) in
/-- The second list is a surface and its chain is that of the first up to a sign. -/
def UpToSign (l l' : CellList α β) : Prop :=
  l'.IsNodal ∧ ∃ s : ℤˣ, chainClass K d l = ((s : ℤ) : K) • chainClass K d l'

namespace UpToSign

variable {l l' l'' : CellList α β}

/-- A surface is alike itself. -/
theorem refl (hl : l.IsNodal) : UpToSign K d l l :=
  ⟨hl, 1, by simp [chains_one_smul]⟩

/-- Alike twice is alike. -/
theorem trans (h : UpToSign K d l l') (h' : UpToSign K d l' l'') : UpToSign K d l l'' := by
  obtain ⟨-, s, hs⟩ := h
  obtain ⟨h'', t, ht⟩ := h'
  exact ⟨h'', s * t, by rw [hs, ht, chains_smul_smul, Units.val_mul, Int.cast_mul]⟩

/-- Being alike is symmetric between surfaces. -/
theorem symm (hl : l.IsNodal) (h : UpToSign K d l l') : UpToSign K d l' l := by
  obtain ⟨-, s, hs⟩ := h
  refine ⟨hl, s, ?_⟩
  rw [hs, chains_smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one, chains_one_smul]

/-- A reordered surface is alike. -/
theorem of_perm (hl : l.IsNodal) (p : l.Perm l') : UpToSign K d l l' := by
  obtain ⟨s, hs⟩ := exists_chainClass_perm (K := K) (d := d) p []
  exact ⟨hl.of_perm p, s, by simpa using hs⟩

/-- A relation with a unit as coefficient gives a cell alike. -/
theorem of_relation {c : ℤˣ} (hl : l.IsNodal) (h : CellRelation d l (c : ℤ) l') :
    UpToSign K d l l' :=
  ⟨h.isNodal hl c.ne_zero, c, chainClass_eq_smul hl (h.degree_eq c.ne_zero) h⟩

/-- A renamed surface is alike. -/
theorem of_rename (hl : l.IsNodal) {f : ℕ → ℕ}
    (hf : ∀ a ∈ l.slots, ∀ b ∈ l.slots, f a = f b → a = b) :
    UpToSign K d l (l.map (CellItem.mapSlots f)) := by
  obtain ⟨τ, hτ⟩ := exists_perm_of_injOn l.slots hf
  have e : l.map (CellItem.mapSlots f) = l.map (CellItem.mapSlots τ) :=
    List.map_congr_left fun x hx => CellItem.mapSlots_congr x
      (fun a ha => (hτ a (CellList.mem_slots.2 ⟨x, hx, ha⟩)).symm)
      fun a ha => (hτ a (hl.end_mem_slots hx ha)).symm
  rw [e]
  exact of_relation (c := 1) hl (by simpa using CellRelation.rename (d := d) l τ)

/-- The orientation of a disc with two slots and the direction of an edge at it do not matter. -/
theorem of_orient {D E : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)} {R : CellList α β} {a b y : ℕ} {la lb : Option L}
    (hl : CellList.IsNodal (D :: E :: R))
    (hD : D = .disc [(a, la), (b, lb)] ∨ D = .disc [(b, lb), (a, la)])
    (hE : E = .edge y a ∨ E = .edge a y) :
    UpToSign K d (D :: E :: R) (.disc [(a, la), (b, lb)] :: .edge y a :: R) := by
  have h₁ : UpToSign K d (D :: E :: R) (.disc [(a, la), (b, lb)] :: E :: R) := by
    rcases hD with rfl | rfl
    · exact refl hl
    · refine of_relation (c := 1) hl ?_
      have := CellRelation.rotate (d := d) (α := α) (β := β) [] (E :: R) (b, lb) [(a, la)]
      simpa [CellItem.rotationSign] using this
  refine h₁.trans ?_
  rcases hE with rfl | rfl
  · exact refl h₁.1
  · exact of_relation h₁.1 (CellRelation.reverse [.disc [(a, la), (b, lb)]] R a y)

/-- **Absorption**: a disc with two slots and an edge from `y` to one of them are absorbed, and the
item at the other slot moves to `y`. -/
theorem absorb {D E x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)} {R : CellList α β} {a b y : ℕ} {la lb : Option L} (hl : l.IsNodal)
    (p : l.Perm (D :: E :: x :: R))
    (hD : D = .disc [(a, la), (b, lb)] ∨ D = .disc [(b, lb), (a, la)])
    (hE : E = .edge y a ∨ E = .edge a y) (hb : b ∈ x.ends) :
    UpToSign K d l (x.mapEnds (fun z => if z = b then y else z) :: R) := by
  have h₁ := of_perm (K := K) (d := d) hl p
  have h₂ := h₁.trans (of_orient h₁.1 hD hE)
  refine h₂.trans ?_
  have hn := h₂.1.nodup_ends
  simp only [List.map_cons, List.flatten_cons, CellItem.ends, List.nil_append, List.cons_append,
    List.nodup_cons, List.mem_cons, List.mem_append, not_or, List.nodup_append] at hn
  have hy : y ≠ b := fun e => hn.1.2.1 (e ▸ hb)
  have hR : R.map (CellItem.mapEnds fun z => if z = b then y else z) = R := by
    refine (List.map_congr_left fun z hz => ?_).trans (List.map_id R)
    have hbz : b ∉ z.ends := fun h => hn.2.2.2.2 b hb b
      (List.mem_flatten.2 ⟨_, List.mem_map_of_mem hz, h⟩) rfl
    cases z <;> simp [CellItem.ends] at hbz <;> simp [CellItem.mapEnds, Ne.symm, hbz, eq_comm]
  have := CellRelation.absorbBivalent (d := d) (α := α) (β := β) [] (x :: R) a b y la lb hy
  simp only [List.nil_append, List.map_cons, hR] at this
  exact of_relation (c := 1) h₂.1 (by simpa using this)

end UpToSign

namespace CellList

open CellItem

variable {l l' : CellList α β}

/-- The branes beside a slot are read from its component alone. -/
theorem labels_eq_of_mem {α' β' : OpenClosedBoundary L} {m : CellList α' β'}
    (hn : l.slots.Nodup) (hn' : m.slots.Nodup)
    {x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    {x' : CellItem L (Fin β'.numClosed) (Fin α'.numClosed) (Fin α'.numOpen) (Fin β'.numOpen)}
    (hx : x ∈ l) (hx' : x' ∈ m) (hw : x'.word = x.word) {a : ℕ} (ha : a ∈ x.word.map Prod.fst) :
    m.labelAfter a = l.labelAfter a ∧ m.labelBefore a = l.labelBefore a := by
  have hafter : ∀ a ∈ x.word.map Prod.fst, m.labelAfter a = l.labelAfter a := fun a ha => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    rw [labelAfter_eq hn hx hz, labelAfter_eq hn' hx' (hw ▸ hz)]
  refine ⟨hafter a ha, ?_⟩
  obtain ⟨a₀, rfl⟩ := (x.word.map Prod.fst).formPerm.surjective a
  have ha₀ : a₀ ∈ x.word.map Prod.fst := (List.formPerm_mem_iff_mem).1 ha
  have e := next_apply_of_mem_word hn hx ha₀
  have e' := next_apply_of_mem_word hn' hx' (show a₀ ∈ x'.word.map Prod.fst by rw [hw]; exact ha₀)
  rw [hw] at e'
  rw [← e, labelBefore_next, e, ← e', labelBefore_next]
  exact hafter a₀ ha₀

/-- The branes beside the slots of a disc are those of neighbours in its word. -/
theorem labels_getElem (hn : l.slots.Nodup)
    {x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    (hx : x ∈ l) {i : ℕ} (hi : i < x.word.length) :
    l.labelAfter (x.word[i]).1 = (x.word[i]).2 ∧
      l.labelBefore (x.word[i]).1 = (x.word[(i + x.word.length - 1) % x.word.length]'(Nat.mod_lt _
        (by omega))).2 := by
  refine ⟨labelAfter_eq hn hx (List.getElem_mem hi), ?_⟩
  set j := (i + x.word.length - 1) % x.word.length with hj
  have hjl : j < x.word.length := Nat.mod_lt _ (by omega)
  have hji : (j + 1) % x.word.length = i := by
    rw [hj, Nat.mod_add_mod, show i + x.word.length - 1 + 1 = i + x.word.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hnw : (x.word.map Prod.fst).Nodup := by
    rw [slots_eq_flatten, List.nodup_flatten] at hn
    exact hn.1 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  have e : l.next (x.word[j]).1 = (x.word[i]).1 := by
    rw [next_apply_of_mem_word hn hx (List.mem_map_of_mem (List.getElem_mem hjl))]
    have h := List.formPerm_apply_getElem _ hnw j (by simpa using hjl)
    simp only [List.getElem_map, List.length_map, hji] at h
    exact h
  rw [← e, labelBefore_next]
  exact labelAfter_eq hn hx (List.getElem_mem hjl)

/-- **The local criterion**: a list without closed boundaries is a surface once each slot has one
edge or boundary, each boundary occurs once, every corner has a brane and the branes fit at the
edges and boundaries. -/
theorem isNodal_of_local (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
    (hn : l.slots.Nodup) (hends : (l.flatMap CellItem.ends).Perm l.slots)
    (hin : ((l.filterMap openInIndex).map Prod.fst).Perm (List.finRange α.numOpen))
    (hout : ((l.filterMap openOutIndex).map Prod.fst).Perm (List.finRange β.numOpen))
    (hdisc : ∀ w, CellItem.disc w ∈ l → w ≠ [])
    (hsome : ∀ z ∈ l.flatMap CellItem.word, z.2 ≠ none)
    (hedge : ∀ a b, CellItem.edge a b ∈ l →
      l.labelAfter a = l.labelBefore b ∧ l.labelAfter b = l.labelBefore a)
    (hi : ∀ o a, CellItem.openIn o a ∈ l →
      l.labelBefore a = some (α.src o) ∧ l.labelAfter a = some (α.tgt o))
    (ho : ∀ o a, CellItem.openOut o a ∈ l →
      l.labelBefore a = some (β.tgt o) ∧ l.labelAfter a = some (β.src o)) : l.IsNodal :=
  ⟨hn, hends, by
    rw [List.eq_nil_iff_forall_not_mem.2 (fun c => (Fin.cast hβ c).elim0 :
        ∀ c, c ∉ List.finRange β.numClosed),
      List.eq_nil_iff_forall_not_mem.2 (fun c => (Fin.cast hβ c).elim0 :
        ∀ c, c ∉ l.filterMap CellItem.annulusIndex)], by
    rw [List.eq_nil_iff_forall_not_mem.2 (fun c => (Fin.cast hα c).elim0 :
        ∀ c, c ∉ List.finRange α.numClosed),
      List.eq_nil_iff_forall_not_mem.2 (fun c => (Fin.cast hα c).elim0 :
        ∀ c, c ∉ (l.filterMap CellItem.closedInIndex).map Prod.fst)], hin, hout, hdisc,
    fun c => (Fin.cast hβ c).elim0, hedge, hi, ho, fun c => (Fin.cast hα c).elim0, fun a ha h => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.1 hz
    exact absurd ((labelAfter_eq hn hx hzx).symm.trans h) (hsome z hz), fun a ha => by
    obtain ⟨c, -⟩ := mem_closedInSlots.1 ha
    exact (Fin.cast hα c).elim0⟩

/-- Without incoming closed boundaries every corner of a surface has a brane. -/
theorem IsNodal.corner_ne_none (hl : l.IsNodal) (hα : α.numClosed = 0) :
    ∀ z ∈ l.flatMap CellItem.word, z.2 ≠ none := fun z hz => by
  obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.1 hz
  rw [← labelAfter_eq hl.nodup_slots hx hzx]
  exact hl.labelAfter_ne_none hα (List.mem_map_of_mem hz)

end CellList

end ChainFactorization
