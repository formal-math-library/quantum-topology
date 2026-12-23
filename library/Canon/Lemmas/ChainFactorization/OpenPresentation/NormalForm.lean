/-
Cells with a node in front and the discs at it behind.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.Symmetries
import Canon.Lemmas.ChainFactorization.OpenPresentation.Renaming

/-!
# A local change of a cell

A relation that absorbs discs changes the last emissions and the first absorptions of a cell.  The
items concerned are moved to the two ends of the list, and the change is a local change of a
two-phase map.

## Main results

* `CellList.phaseExp_append`: the sign exponent of a concatenation.
* `CellList.value_eq_of_local`: a local change of the phases changes the value by its sign.
-/

universe w u v

namespace ChainFactorization

open UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter UnitalExtendedCalabiYau.Absorber

variable {L : Type u}

namespace CellList

variable {d : ℤ} {W CI OI OO : Type}

/-- The exponent of a concatenation. -/
theorem phaseExp_append (s t : List (CellItem L W CI OI OO)) :
    phaseExp d (s ++ t) =
      phaseExp d s + phaseExp d t + (s.map (CellItem.emitDegree d)).sum * discDegree d t := by
  induction s with
  | nil => simp [phaseExp]
  | cons x s ih =>
    rw [List.cons_append, phaseExp_cons, phaseExp_cons, ih, discDegree_append, List.map_cons,
      List.sum_cons]
    ring

variable {α β : OpenClosedBoundary L}

/-- The degree of a list without closed boundaries is that of its emissions and absorptions. -/
theorem degree_eq_add (hα : α.numClosed = 0) (hβ : β.numClosed = 0) (l : CellList α β) :
    l.degree d = (l.map (CellItem.emitDegree d)).sum + discDegree d l := by
  induction l with
  | nil => simp [CellList.degree, discDegree]
  | cons x l ih =>
    have h := (IsNodal.degree_eq_emitDegree_add (d := d) hα hβ x).1
    simp only [CellList.degree, List.map_cons, List.sum_cons, discDegree_cons] at ih ⊢
    rw [ih, h]
    ring

variable {l l' : CellList α β}

/-- A slot of a list with fewer tags has the same interval in it. -/
theorem IsNodal.intervalAt_eq_of_subset (hl : l.IsNodal) (hα : α.numClosed = 0)
    (hl' : l'.IsNodal) (hsub : l'.slotTags ⊆ l.slotTags) {a : ℕ} (ha : a ∈ l'.slots) :
    l'.intervalAt a = l.intervalAt a := by
  obtain ⟨p, q, hpq, -⟩ := hl'.exists_intervalAt hα ha
  have h := hpq
  rw [intervalAt, Option.map_eq_some_iff] at h
  obtain ⟨t, ht, he⟩ := h
  have hn := List.find?_some ht
  simp only [decide_eq_true_eq] at hn
  have hmem := hsub (List.mem_of_find?_eq_some ht)
  rw [show t = (Sum.inl a, (p, q)) from Prod.ext hn he] at hmem
  rw [hl.intervalAt_of_mem hα hmem, hpq]

/-- The emissions of items that occur in two surfaces with compatible tags are the same. -/
theorem IsNodal.filterMap_emitter_eq {K : Type w} [CommRing K] {dim : ℤ}
    {Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim} (hl : l.IsNodal) (hα : α.numClosed = 0)
    (hl' : l'.IsNodal) (hsub : l'.slotTags ⊆ l.slotTags) {R : CellList α β} (hR : R ⊆ l') :
    R.filterMap (CellItem.emitter Φ l'.intervalAt) =
      R.filterMap (CellItem.emitter Φ l.intervalAt) := by
  refine List.filterMap_congr fun x hx => ?_
  cases x with
  | edge a b =>
    simp only [CellItem.emitter, hl.intervalAt_eq_of_subset hα hl' hsub
      (hl'.end_mem_slots (hR hx) (a := b) (by simp [CellItem.ends]))]
  | openOut o b =>
    simp only [CellItem.emitter, hl.intervalAt_eq_of_subset hα hl' hsub
      (hl'.end_mem_slots (hR hx) (a := b) (by simp [CellItem.ends]))]
  | _ => rfl

variable {K : Type w} [CommRing K] {dim : ℤ} {Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim}
  {D : DiscValues Φ}

/-- The total degrees of the two phases of items of a surface. -/
theorem IsNodal.totalDeg_phases (hl : l.IsNodal) (hα : α.numClosed = 0) :
    ∀ {Q : CellList α β}, Q ⊆ l →
      Absorber.totalDeg (Q.absorbers (discValues Φ)) = discDegree dim Q ∧
        Emitter.totalDeg (Q.filterMap (CellItem.emitter Φ l.intervalAt)) =
          (Q.map (CellItem.emitDegree dim)).sum := by
  intro Q hQ
  induction Q with
  | nil => exact ⟨rfl, rfl⟩
  | cons z Q ih =>
    obtain ⟨i₁, i₂⟩ := ih fun y hy => hQ (List.mem_cons_of_mem _ hy)
    have ha := hl.optDeg_absorber hα (discValues Φ) (hQ List.mem_cons_self)
    have he := hl.optDeg_emitter (Φ := Φ) hα (hQ List.mem_cons_self)
    rw [discDegree_cons, List.map_cons, List.sum_cons, ← i₁, ← i₂, ← ha, ← he, absorbers,
      List.filterMap_cons, List.filterMap_cons]
    constructor
    · cases CellItem.absorber (discValues Φ) z <;> simp [absorbers, optDeg, Absorber.totalDeg]
    · cases CellItem.emitter Φ l.intervalAt z <;> simp [optDeg, Emitter.totalDeg]

/-- A local change of the last emissions and first absorptions changes the value by its sign. -/
theorem value_eq_of_local (hl : l.IsNodal) (hl' : l'.IsNodal) (hα : α.numClosed = 0)
    (hβ : β.numClosed = 0) (hin : l'.inTags = l.inTags) {c c' E : List (CornerEmitter Φ)}
    {A F F' : List (CornerAbsorber Φ)} (he : l.emitters Φ = c ++ E) (he' : l'.emitters Φ = c' ++ E)
    (ha : l.absorbers D = A ++ F) (ha' : l'.absorbers D = A ++ F') {e : ℤ}
    (hloc : ∀ U V, (U ++ emitted c).Perm (V ++ absorbed F) → (U ++ emitted c).Nodup →
      phaseMap c F U V = e.negOnePow • phaseMap c' F' U V) :
    l.value D = ((phaseExp dim l + phaseExp dim l' + e).negOnePow : ℤ) • l'.value D := by
  have h := hl.perm_phase D hα hβ
  have hN := hl.nodup_phase (Φ := Φ) hα
  have h' := hl'.perm_phase D hα hβ
  have hN' := hl'.nodup_phase (Φ := Φ) hα
  rw [he, ha] at h
  rw [he] at hN
  rw [hin, he', ha'] at h'
  rw [hin, he'] at hN'
  have hp : ((l.inTags ++ emitted E) ++ emitted c).Perm
      ((outTags β ++ absorbed A) ++ absorbed F) := by
    simpa [emitted_append, absorbed_append] using h
  have key := phaseMap_local h hN h' hN'
    (hloc _ _ hp (by simpa [emitted_append] using hN))
  have hcast : ∀ (B : List (CornerTag L)) (_ : B = l.inTags)
      (p : openIntervals α = B.map Prod.snd) (x : Φ.obj (openIntervals α)),
      phaseMap (c' ++ E) (A ++ F') B (outTags β) (Φ.perm (IntervalPerm.ofEq p) x) =
        phaseMap (c' ++ E) (A ++ F') l.inTags (outTags β)
          (Φ.perm (IntervalPerm.ofEq l.map_snd_inTags.symm) x) := by
    rintro _ rfl p x
    rfl
  rw [value, value, he, ha, he', ha', key]
  ext x
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.map_smul_of_tower,
    ← Units.smul_def, smul_smul, ← Int.negOnePow_add,
    hcast l'.inTags hin l'.map_snd_inTags.symm x]
  congr 1
  rw [Int.negOnePow_eq_iff]
  exact ⟨-phaseExp dim l', by ring⟩

end CellList

end ChainFactorization
