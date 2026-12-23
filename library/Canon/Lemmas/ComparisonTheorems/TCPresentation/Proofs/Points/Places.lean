import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Push
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Words

/-!
# Places of level diagrams

A *place* of the level diagrams with `m` colours on `{0, …, a}` is a restriction of these diagrams:
some colours, each a subset of the `m` colours, and some indices.  The places form a category, whose
morphisms are the further restrictions.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.Place`: the category of places.
-/

universe w u

noncomputable section

open CategoryTheory CategoryTheory.Limits Canon

namespace ComparisonTheorems.TCPresentation.Points

variable {n n' n'' r r' r'' N N' N'' : ℕ}

/-- The image of a subset under a map of subsets is the union of the images of its elements. -/
theorem toFun_eq_true_iff (φ : ColourMap n' n) (S : Fin n' → Bool) (t : Fin n) :
    φ.toFun S t = true ↔ ∃ t', S t' = true ∧ φ.toFun (singleColour t') t = true := by
  induction S using colour_induction with
  | h₀ E hE =>
    rw [φ.map_empty hE t]
    exact ⟨fun h => Bool.noConfusion h, fun ⟨t', h, _⟩ => Bool.noConfusion (h.symm.trans (hE t'))⟩
  | h₁ t₀ S ht ih =>
    have h := (φ.map_sum (isColourSum_removeColour ht) t).2
    have h' := fun t' => (isColourSum_removeColour ht t').2
    rw [h, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨t', h₁, h₂⟩)
      · exact ⟨t₀, ht, h⟩
      · exact ⟨t', by rw [h', h₁, Bool.or_true], h₂⟩
    · rintro ⟨t', h₁, h₂⟩
      rw [h', Bool.or_eq_true] at h₁
      rcases h₁ with h₁ | h₁
      · obtain rfl : t' = t₀ := by simpa [singleColour] using h₁
        exact .inl h₂
      · exact .inr ⟨t', h₁, h₂⟩

/-- A step between the values of a monotone map at `i` and `j` is between two consecutive values. -/
theorem exists_step (f : Fin (r' + 1) →o Fin (r + 1)) {i j : Fin (r' + 1)} {s : ℕ}
    (h : Fin.val (f i) ≤ s) (h' : s < Fin.val (f j)) : ∃ s' : Fin r',
      Fin.val i ≤ s' ∧ Fin.val s' < j ∧ Fin.val (f s'.castSucc) ≤ s ∧
        s < Fin.val (f s'.succ) := by
  induction j using Fin.induction with
  | zero => exact absurd (h.trans_lt h') (not_lt.2 (Fin.le_def.1 (f.monotone (Fin.zero_le i))))
  | succ b ih =>
    by_cases hb : s < Fin.val (f b.castSucc)
    · obtain ⟨s', h₁, h₂, h₃⟩ := ih hb
      exact ⟨s', h₁, h₂.trans (Nat.lt_succ_self _), h₃⟩
    · refine ⟨b, ?_, Nat.lt_succ_self _, not_lt.1 hb, h'⟩
      by_contra hi
      exact absurd (h.trans_lt h') (not_lt.2 (Fin.le_def.1 (f.monotone
        (Fin.castSucc_lt_iff_succ_le.1 (Fin.lt_def.2 (not_le.1 hi))))))

/-- A cell of a spine uses itself alone. -/
theorem uses_singleColour_iff (e : Fin N ≃ Fin n × Fin r) (q q' : Fin N) :
    Uses e (singleColour (e q').1) (e q').2.castSucc (e q').2.succ q ↔ q = q' := by
  unfold Uses singleColour
  rw [decide_eq_true_eq, Fin.val_castSucc, Fin.val_succ]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact e.injective (Prod.ext h₁ (Fin.ext (by omega)))
  · rintro rfl
    exact ⟨rfl, le_rfl, Nat.lt_succ_self _⟩

/-- The cells of a spine that an image of a place uses are used by the images of the cells that this
place uses. -/
theorem uses_map_iff (e : Fin N ≃ Fin n × Fin r) (e' : Fin N' ≃ Fin n' × Fin r')
    (φ : ColourMap n' n) (f : Fin (r' + 1) →o Fin (r + 1)) (S : Fin n' → Bool)
    (i j : Fin (r' + 1)) (q : Fin N) :
    Uses e (φ.toFun S) (f i) (f j) q ↔ ∃ q', Uses e (φ.toFun (singleColour (e' q').1))
      (f (e' q').2.castSucc) (f (e' q').2.succ) q ∧ Uses e' S i j q' := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨t', ht, ht'⟩ := (toFun_eq_true_iff φ S _).1 h₁
    obtain ⟨s', hs₁, hs₂, hs₃, hs₄⟩ := exists_step f h₂ h₃
    refine ⟨e'.symm (t', s'), ?_, ?_⟩
    · rw [e'.apply_symm_apply]
      exact ⟨ht', hs₃, hs₄⟩
    · unfold Uses
      rw [e'.apply_symm_apply]
      exact ⟨ht, hs₁, hs₂⟩
  · rintro ⟨q', ⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩
    exact ⟨(toFun_eq_true_iff φ S _).2 ⟨_, h₄, h₁⟩,
      (Fin.le_def.1 (f.monotone (Fin.le_def.2 h₅))).trans h₂,
      h₃.trans_le (Fin.le_def.1 (f.monotone (Fin.le_def.2 h₆)))⟩

/-- A *place* of the level diagrams with `m` colours on `{0, …, a}`: some colours, given by subsets
of the `m` colours, some indices, and a numbering of the cells of the spines of the diagrams that
are restricted in this way. -/
structure Place (m a : ℕ) : Type u where
  /-- The number of colours. -/
  colours : ℕ
  /-- The number of steps. -/
  steps : ℕ
  /-- The number of cells of a spine. -/
  size : ℕ
  /-- The subsets. -/
  colourMap : ColourMap colours m
  /-- The indices. -/
  index : Fin (steps + 1) →o Fin (a + 1)
  /-- The numbering of the cells of a spine. -/
  cells : Fin size ≃ Fin colours × Fin steps

namespace Place

variable {m a : ℕ}

/-- A morphism of places is a restriction, with the map that sends a cell of a spine to the cell
whose restriction uses it. -/
@[ext]
structure Hom (p q : Place.{u} m a) : Type where
  /-- The map of subsets. -/
  colourMap : ColourMap q.colours p.colours
  /-- The map of indices. -/
  index : Fin (q.steps + 1) →o Fin (p.steps + 1)
  /-- The map of the cells of a spine. -/
  cellMap : Fin p.size → Option (Fin q.size)
  cellMap_eq_some_iff : ∀ c c', cellMap c = some c' ↔
    Uses p.cells (colourMap.toFun (singleColour (q.cells c').1)) (index (q.cells c').2.castSucc)
      (index (q.cells c').2.succ) c
  comp_colourMap : colourMap.comp p.colourMap = q.colourMap
  comp_index : p.index.comp index = q.index

instance : Category (Place.{u} m a) where
  Hom := Hom
  id p :=
    { colourMap := ColourMap.id _
      index := OrderHom.id
      cellMap := some
      cellMap_eq_some_iff := fun c c' => (Option.some_inj.trans (uses_singleColour_iff _ _ _).symm)
      comp_colourMap := rfl
      comp_index := rfl }
  comp u v :=
    { colourMap := v.colourMap.comp u.colourMap
      index := u.index.comp v.index
      cellMap := fun c => (u.cellMap c).bind v.cellMap
      cellMap_eq_some_iff := fun c c' => Option.bind_eq_some_iff.trans
        ((exists_congr fun d =>
          and_congr (u.cellMap_eq_some_iff c d) (v.cellMap_eq_some_iff d c')).trans
            (uses_map_iff _ _ u.colourMap u.index _ _ _ c).symm)
      comp_colourMap := by rw [← v.comp_colourMap, ← u.comp_colourMap]; rfl
      comp_index := by rw [← v.comp_index, ← u.comp_index]; rfl }
  id_comp u := rfl
  comp_id u := Hom.ext rfl rfl (funext fun c => Option.bind_fun_some (u.cellMap c))
  assoc u v w := Hom.ext rfl rfl (funext fun c => Option.bind_assoc (u.cellMap c) _ _)

end Place

end ComparisonTheorems.TCPresentation.Points
