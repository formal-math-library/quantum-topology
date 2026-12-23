import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Doubled

/-!
# The used components of the full row

Along the link of the full row the used strands with one label make one component, and no other
strand is on it.

## Main definitions

* `Canon.ShadowRow.RowData.keptComp`: the component of a label;
* `Canon.ShadowRow.RowData.keptIndex`: the used components, labels and meridians of used pairs.

## Main results

* `Canon.ShadowRow.RowData.comp_arc`: the component of a used arc;
* `Canon.ShadowRow.RowData.pieces_subset`: the pieces on the components of their strands;
* `Canon.ShadowRow.RowData.isKeptArc_of_comp_eq`: the arcs on the component of a label.
-/

open Function Set

noncomputable section

namespace Canon.ShadowRow.RowData

open CraneYetter Link Link.IsOpenTubeFamily ChainMail
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {ν σ τ : Type} [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ]
  (R : RowData ν σ τ) {K : Link} {tube : Fin K.numComponents → ℝ × ℂ → E}
  {ring : R.FullPair → Fin K.numComponents}
  {comp : (R.FullPair × Bool) × Fin 4 → Fin K.numComponents}

/-- A used strand with the label. -/
def labelSlot (Δ : τ) : σ × Fin 4 := (R.exists_label Δ).choose

omit [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ] in
theorem labelSlot_spec (Δ : τ) :
    (R.labelSlot Δ).2 ∈ R.slots (R.labelSlot Δ).1 ∧ R.label (R.labelSlot Δ) = Δ :=
  (R.exists_label Δ).choose_spec

/-- The component of the strand at a place of a used pair of the first copy. -/
def slotComp (comp : (R.FullPair × Bool) × Fin 4 → Fin K.numComponents) (a : σ × Fin 4) :
    Fin K.numComponents :=
  comp ((.inl (a.1, false), true), a.2)

/-- The component of a label. -/
def keptComp (comp : (R.FullPair × Bool) × Fin 4 → Fin K.numComponents) (Δ : τ) :
    Fin K.numComponents :=
  R.slotComp comp (R.labelSlot Δ)

variable (T : IsPicturedTubes R.fullBlocks R.fullCaps R.fullDir (fun ξ => fullPlaces.idxOf ξ)
  (fun ξ => (R.fullPattern ξ).arcs) R.fullSide K tube ring comp)
include T

/-- Both sides of a pair carry its strands. -/
theorem comp_pairSlot (x : R.FullPair × Bool) (m : Fin 4) :
    comp (x, m) = comp ((x.1, true), (pairSlot x m).2) := by
  obtain ⟨p, _ | _⟩ := x
  swap
  · rfl
  have h25 := twentyFive_le_stepStart R.fullCaps.length
  have hH : archHeight R.fullCaps = stepStart R.fullCaps.length + 16 := rfl
  have hs : archHeight R.fullCaps ∈ strandSpan R.fullCaps := ⟨by linarith, by linarith⟩
  obtain ⟨b, hb⟩ := T.side_tube (p, false) m _ hs 0 (by simp)
  obtain ⟨b', hb'⟩ := T.side_tube (p, true) m.rev _ hs 0 (by simp)
  have e := strandPoint_rev (dir := R.fullDir) R.isPairedRow_full p m.rev
    (s := archHeight R.fullCaps) (by linarith) (by linarith) 0
  rw [Fin.rev_rev, show 2 * archHeight R.fullCaps - archHeight R.fullCaps =
    archHeight R.fullCaps by ring] at e
  exact (sphereTube_eq T.isOpenTubeFamily
    (congrArg toSphereThree (hb.trans (e.trans hb'.symm)))).1

theorem comp_fullSide {ξ : ν} {k : Fin 5} (h : k ∈ R.fingers ξ) (m : Fin 4) :
    comp (R.fullSide (ξ, false) k, m) = R.slotComp comp (pairSlot (R.side ξ k) m) := by
  rw [R.comp_pairSlot T, R.pairSlot_fullSide false h, R.fullSide_of_mem false h]
  rfl

/-- The used strands with one label are on one component. -/
theorem slotComp_eq {a : σ × Fin 4} (ha : a.2 ∈ R.slots a.1) :
    R.slotComp comp a = R.keptComp comp (R.label a) := by
  obtain ⟨hΔ, hl⟩ := R.labelSlot_spec (R.label a)
  have h := R.eqvGen_of_label_eq a (R.labelSlot (R.label a)) ha hΔ hl.symm
  show R.slotComp comp a = R.slotComp comp (R.labelSlot (R.label a))
  clear hΔ hl ha
  generalize R.labelSlot (R.label a) = b at h
  induction h with
  | rel a b hab =>
    obtain ⟨ξ, j, hj, rfl, rfl⟩ := hab
    have hused : j ∈ R.usedArcs ξ := (R.mem_usedArcs_iff ξ j false).2 (hj false)
    have := R.isBlockRow_full.comp_endAt T (ξ, false) j
    simp only [BlockPattern.arcs_endAt, R.endAt_fullPattern_of_kept hused] at this
    rw [R.comp_fullSide T (hj false).1, R.comp_fullSide T (hj true).1] at this
    exact this.symm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- The component of a used arc is that of its label, at either end. -/
theorem comp_arc {ξ : ν} {j : Fin 10} (hj : j ∈ R.usedArcs ξ) (e : Bool) :
    comp (R.fullSide (ξ, false) ((R.pattern ξ).endAt j e).1, ((R.pattern ξ).endAt j e).2) =
      R.keptComp comp (R.arcLabel ξ j) := by
  obtain ⟨hk, hm⟩ := (R.mem_usedArcs_iff ξ j e).1 hj
  rw [R.comp_fullSide T hk, R.slotComp_eq T (a := pairSlot _ _) hm, R.label_endAt hj e]

omit T

/-- The label of a used strand of the first copy, and none at the others. -/
def keptLabel (z : (R.FullPair × Bool) × Fin 4) : Option τ :=
  Sum.elim (fun p => if (pairSlot z.1 z.2).2 ∈ R.keptSlots (.inl p) then
    some (R.label (p.1, (pairSlot z.1 z.2).2)) else none) (fun _ => none) z.1.1

omit [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ] in
theorem keptLabel_fullEnd (ξ : ν × Bool) (j : Fin 10) (d : Bool) :
    R.keptLabel (R.fullEnd ((ξ, j), d)) =
      open Classical in if R.IsKeptArc ξ j then some (R.arcLabel ξ.1 j) else none := by
  obtain ⟨ξ, b⟩ := ξ
  split_ifs with h
  · obtain ⟨rfl, hj⟩ : b = false ∧ j ∈ R.usedArcs ξ := h
    obtain ⟨hk, hm⟩ := (R.mem_usedArcs_iff ξ j d).1 hj
    have hl := R.label_endAt hj d
    simp only [keptLabel, fullEnd, R.fullSide_of_mem false hk]
    exact (if_pos hm).trans (congrArg some hl)
  · have := (R.mem_keptSlots_iff (ξ, b) j d).not.2 h
    generalize R.fullEnd (((ξ, b), j), d) = x at this
    obtain ⟨⟨p | p, e⟩, m⟩ := x <;> simp_all [keptLabel]

include T

variable (hK : R.isBlockRow_full.rowArcs.IsRowLink K)
include hK

/-- Each piece of the row is on the component of its strand, and strands on one component are
linked. -/
theorem pieces_subset :
    (∀ x m, rowStrand R.fullBlocks R.fullCaps x m '' rowInterval R.fullCaps x m ⊆
        range (K.curve (comp (x, m)))) ∧
      (∀ c m, rowArch R.fullCaps (c, true) m '' Ioo (-(3 / 2)) (3 / 2) ⊆
        range (K.curve (comp ((c, true), m)))) ∧
      (∀ a, R.isBlockRow_full.rowArcs.arc a '' Ioo (-1) 2 ⊆
        range (K.curve (comp (R.isBlockRow_full.rowArcs.left a)))) ∧
      ∀ z z', comp z = comp z' → Relation.EqvGen R.isBlockRow_full.rowArcs.Adjacent z z' := by
  let s : Setoid ((R.FullPair × Bool) × Fin 4) :=
    Relation.EqvGen.setoid R.isBlockRow_full.rowArcs.Adjacent
  obtain ⟨c, hleg, harch, harc, -⟩ := RowArcs.IsRowLink.exists_comp R.isPairedRow_full hK
    (Quotient.mk s) Quotient.mk_surjective fun _ _ => Quotient.eq
  have key : ∀ z, comp z = c (.inl (Quotient.mk s z)) := by
    rintro ⟨x, m⟩
    have h25 := twentyFive_le_stepStart R.fullCaps.length
    have hH : archHeight R.fullCaps = stepStart R.fullCaps.length + 16 := rfl
    have hr := (rowRadius_mem (L' := R.fullCaps) x m).2
    obtain ⟨b, hb⟩ := T.side_tube x m 23 ⟨by norm_num, by linarith⟩ 0 (by simp)
    obtain ⟨u, hu⟩ := hleg x m ⟨23, ⟨by norm_num, by linarith⟩, rfl⟩
    rw [strandPoint_zero_of_le x m (by norm_num), onSolidTorus, T.isOpenTubeFamily.core] at hb
    exact (K.eq_imp _ _ _ _ (hb.trans hu.symm)).1
  exact ⟨fun x m => (key (x, m)).symm ▸ hleg x m, fun d m => (key _).symm ▸ harch d m,
    fun a => (key _).symm ▸ harc a, fun z z' h =>
      Quotient.exact (s := s) (Sum.inl.inj (c.injective ((key z).symm.trans (h.trans (key z')))))⟩

/-- Strands on one component have the same label. -/
theorem keptLabel_eq_of_comp_eq {z z' : (R.FullPair × Bool) × Fin 4} (h : comp z = comp z') :
    R.keptLabel z = R.keptLabel z' := by
  have hl := (R.pieces_subset T hK).2.2.2 z z' h
  clear h
  induction hl with
  | rel x y hxy =>
    rcases hxy with ⟨⟨ξ, j⟩, rfl, rfl⟩ | ⟨p, m, rfl, rfl⟩
    · classical
      exact (R.keptLabel_fullEnd ξ j _).trans (R.keptLabel_fullEnd ξ j _).symm
    · simp [keptLabel, pairSlot]
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

theorem keptLabel_eq_some {z : (R.FullPair × Bool) × Fin 4} {Δ : τ}
    (h : comp z = R.keptComp comp Δ) : R.keptLabel z = some Δ := by
  rw [R.keptLabel_eq_of_comp_eq T hK (z' := ((.inl ((R.labelSlot Δ).1, false), true),
    (R.labelSlot Δ).2)) h]
  obtain ⟨hm, hl⟩ := R.labelSlot_spec Δ
  simp [keptLabel, pairSlot, keptSlots, hm, hl]

theorem injective_keptComp : Injective (R.keptComp comp) := fun Δ Δ' h => by
  have h₁ : R.keptLabel ((.inl ((R.labelSlot Δ).1, false), true), (R.labelSlot Δ).2) = some Δ :=
    R.keptLabel_eq_some T hK rfl
  exact Option.some.inj (h₁.symm.trans (R.keptLabel_eq_some T hK h))

/-- Only used arcs with the label are on its component. -/
theorem isKeptArc_of_comp_eq {ξ : ν × Bool} {j : Fin 10} {d : Bool} {Δ : τ}
    (h : comp (R.fullSide ξ ((R.fullPattern ξ).endAt j d).1, ((R.fullPattern ξ).endAt j d).2) =
      R.keptComp comp Δ) : R.IsKeptArc ξ j ∧ R.arcLabel ξ.1 j = Δ := by
  classical
  have hl := R.keptLabel_eq_some T hK h
  have he : R.keptLabel (R.fullSide ξ ((R.fullPattern ξ).endAt j d).1,
      ((R.fullPattern ξ).endAt j d).2) =
        if R.IsKeptArc ξ j then some (R.arcLabel ξ.1 j) else none := R.keptLabel_fullEnd ξ j _
  rw [he] at hl
  split_ifs at hl with hk
  exact ⟨hk, Option.some.inj hl⟩

variable [Fintype τ]

/-- The used components: the labels and the meridians of the used pairs. -/
def keptIndex : Fin (Fintype.card (τ ⊕ σ)) ↪ Fin K.numComponents where
  toFun j := Sum.elim (R.keptComp comp) (fun c => ring (.inl (c, false)))
    ((Fintype.equivFin (τ ⊕ σ)).symm j)
  inj' := by
    refine Injective.comp (fun a b e => ?_) (Fintype.equivFin (τ ⊕ σ)).symm.injective
    obtain Δ | c := a <;> obtain Δ' | c' := b
    · exact congrArg Sum.inl (R.injective_keptComp T hK e)
    · exact absurd ⟨_, e.symm⟩ (T.comp_notMem _)
    · exact absurd ⟨_, e⟩ (T.comp_notMem _)
    · simpa using T.injective_ring e

end Canon.ShadowRow.RowData

end
