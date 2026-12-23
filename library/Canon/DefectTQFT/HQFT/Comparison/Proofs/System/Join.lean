/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Union
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.GluedSystem
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedCells

/-!
# Two systems joined along free faces

Two systems carried into one space, meeting only on free faces with the same maps and opposite
signs, make one glued system, of which they are parts.  The second system is glued; the first only
needs to be glued off the seam and to reach a face at the seam from each of its points there.

## Main definitions

* `FieldTheoryResults.RimSystem.IsMatched`: free faces with the same map.
* `FieldTheoryResults.RimSystem.IsMeeting`: open tetrahedra and open faces meet only in matched faces.
* `FieldTheoryResults.RimSystem.IsSeam`: the two systems meet only along matched faces.

## Main results

* `FieldTheoryResults.RimSystem.IsMeeting.exists_union`: the union of two systems that meet so.
* `FieldTheoryResults.RimSystem.IsSeam.exists_join`: the joined system.
* `FieldTheoryResults.RimSystem.isSeam_of_isGlued`: the seam of two glued systems.
-/

open Function Set
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem

variable {W W₁ W₂ : Type} [TopologicalSpace W] [TopologicalSpace W₁] [TopologicalSpace W₂]
  {B₁ : Set W₁} {B₂ : Set W₂} (T₁ : TetraSystem W₁ B₁) (T₂ : TetraSystem W₂ B₂)
  (i₁ : C(W₁, W)) (i₂ : C(W₂, W))

/-- A free face of each system, with one map in the common space. -/
def IsMatched (a : Fin T₁.card × Fin 4) (b : Fin T₂.card × Fin 4) : Prop :=
  T₁.mate a = none ∧ T₂.mate b = none ∧
    ∀ w, i₁ (Orbifold.faceMapping T₁ a w) = i₂ (Orbifold.faceMapping T₂ b w)

/-- **Open tetrahedra and open faces of the two systems meet only in matched faces**. -/
structure IsMeeting : Prop where
  injective₁ : Injective i₁
  injective₂ : Injective i₂
  cover : ∀ w, w ∈ range i₁ ∨ w ∈ range i₂
  outgoing_eq : ∀ a b, IsMatched T₁ T₂ i₁ i₂ a b → T₁.outgoing a = !T₂.outgoing b
  meet₁ : ∀ t y, (Finset.univ.filter fun i => y i = 0).card ≤ 1 →
    i₁ (T₁.cell t y) ∈ range i₂ → ∃ j b, y j = 0 ∧ IsMatched T₁ T₂ i₁ i₂ (t, j) b
  meet₂ : ∀ t y, (Finset.univ.filter fun i => y i = 0).card ≤ 1 →
    i₂ (T₂.cell t y) ∈ range i₁ → ∃ j a, y j = 0 ∧ IsMatched T₁ T₂ i₁ i₂ a (t, j)

/-- **The systems meet only along matched faces**: off the seam the first is glued, at the seam
each of its points reaches a matched face, and the second is glued. -/
structure IsSeam : Prop where
  injective₁ : Injective i₁
  injective₂ : Injective i₂
  cover : ∀ w, w ∈ range i₁ ∨ w ∈ range i₂
  outgoing_eq : ∀ a b, IsMatched T₁ T₂ i₁ i₂ a b → T₁.outgoing a = !T₂.outgoing b
  glued_off : ∀ t y t' y', T₁.cell t y = T₁.cell t' y' → i₁ (T₁.cell t y) ∉ range i₂ →
    EqvGen T₁.Glue (t, y) (t', y')
  reaches : ∀ t y, i₁ (T₁.cell t y) ∈ range i₂ → ∃ a b w, IsMatched T₁ T₂ i₁ i₂ a b ∧
    EqvGen T₁.Glue (t, y) (a.1, stdSimplex.map a.2.succAbove w)
  isGlued₂ : T₂.IsGlued

variable {T₁ T₂ i₁ i₂}

/-- The barycentre of a face has no further zero. -/
theorem card_zero_face_barycenter (j : Fin 4) : (Finset.univ.filter fun i =>
    stdSimplex.map j.succAbove (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) i = 0).card ≤ 1 :=
  Finset.card_le_one.2 fun i hi l hl =>
    (((faceMiddle_eq_zero_iff j i).1 (Finset.mem_filter.1 hi).2).trans
      ((faceMiddle_eq_zero_iff j l).1 (Finset.mem_filter.1 hl).2).symm)

/-- A free face is known by its map. -/
theorem eq_of_faceMapping_eq {V : Type} [TopologicalSpace V] {B : Set V} {T : TetraSystem V B}
    {a a' : Fin T.card × Fin 4} (ha : T.mate a = none)
    (h : Orbifold.faceMapping T a stdSimplex.barycenter =
      Orbifold.faceMapping T a' stdSimplex.barycenter) : a = a' := by
  have only : ∀ {j i : Fin 4},
      stdSimplex.map j.succAbove (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) i = 0 → i = j :=
    fun h => (faceMiddle_eq_zero_iff _ _).1 h
  rcases T.cell_injective _ _ _ _ (card_zero_face_barycenter a.2) h with
    ⟨e₁, e₂⟩ | ⟨j, j', hm, hj, -, -⟩
  · refine Prod.ext e₁ ((only (e₂ ▸ ?_)))
    exact stdSimplex.map_succAbove_apply_self a.2 _
  · obtain rfl := only hj
    rw [ha] at hm
    cases hm

/-- **An open point on a free face is there only.** -/
theorem eq_face_of_cell_eq {V : Type} [TopologicalSpace V] {B : Set V} {T : TetraSystem V B}
    {a : Fin T.card × Fin 4} (ha : T.mate a = none) {t : Fin T.card} {y : stdSimplex ℝ (Fin 4)}
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) {w : stdSimplex ℝ (Fin 3)}
    (h : T.cell t y = T.cell a.1 (stdSimplex.map a.2.succAbove w)) :
    t = a.1 ∧ y = stdSimplex.map a.2.succAbove w := by
  rcases T.cell_injective _ _ _ _ hy h with e | ⟨l, l', hm, hl, -, hi⟩
  · exact e
  have hw : l' = a.2 := by
    by_contra hne
    obtain ⟨i, hi'⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    have h0 := hi i
    rw [hi', show stdSimplex.map a.2.succAbove w a.2 = 0 from
      stdSimplex.map_succAbove_apply_self a.2 w] at h0
    exact Fin.succAbove_ne l i (Finset.card_le_one.1 hy _
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩) l
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩))
  have := T.mate_symm _ _ hm
  rw [hw, show T.mate (a.1, a.2) = none from ha] at this
  cases this

namespace IsMeeting

variable (h : IsMeeting T₁ T₂ i₁ i₂)

include h in
/-- A face is matched with one face only. -/
theorem matched_right_unique {a : Fin T₁.card × Fin 4} {b b' : Fin T₂.card × Fin 4}
    (hb : IsMatched T₁ T₂ i₁ i₂ a b) (hb' : IsMatched T₁ T₂ i₁ i₂ a b') : b = b' :=
  eq_of_faceMapping_eq hb.2.1 (h.injective₂ ((hb.2.2 _).symm.trans (hb'.2.2 _)))

include h in
/-- One face only is matched with a face. -/
theorem matched_left_unique {a a' : Fin T₁.card × Fin 4} {b : Fin T₂.card × Fin 4}
    (ha : IsMatched T₁ T₂ i₁ i₂ a b) (ha' : IsMatched T₁ T₂ i₁ i₂ a' b) : a = a' :=
  eq_of_faceMapping_eq ha.1 (h.injective₁ ((ha.2.2 _).trans (ha'.2.2 _).symm))

include h in
/-- **The union**: a system with both systems as parts, glued in them as before and along the
matched faces. -/
theorem exists_union (B : Set W)
    (hB₁ : ∀ t y, (Finset.univ.filter fun i => y i = 0).card ≤ 1 → (i₁ (T₁.cell t y) ∈ B ↔
      ∃ j, y j = 0 ∧ T₁.mate (t, j) = none ∧ ∀ b, ¬IsMatched T₁ T₂ i₁ i₂ (t, j) b))
    (hB₂ : ∀ t y, (Finset.univ.filter fun i => y i = 0).card ≤ 1 → (i₂ (T₂.cell t y) ∈ B ↔
      ∃ j, y j = 0 ∧ T₂.mate (t, j) = none ∧ ∀ a, ¬IsMatched T₁ T₂ i₁ i₂ a (t, j))) :
    ∃ (U : TetraSystem W B) (e : Fin T₁.card ⊕ Fin T₂.card ≃ Fin U.card),
      IsPart T₁ U i₁ (e ∘ Sum.inl) ∧ IsPart T₂ U i₂ (e ∘ Sum.inr) ∧
      (∀ a b, T₁.mate a = some b → U.mate (e (.inl a.1), a.2) = some (e (.inl b.1), b.2)) ∧
      (∀ a b, T₂.mate a = some b → U.mate (e (.inr a.1), a.2) = some (e (.inr b.1), b.2)) ∧
      (∀ a b, IsMatched T₁ T₂ i₁ i₂ a b →
        U.mate (e (.inl a.1), a.2) = some (e (.inr b.1), b.2)) ∧
      Orbifold.freeFaces U =
        {f | ∃ a, T₁.mate a = none ∧ (∀ b, ¬IsMatched T₁ T₂ i₁ i₂ a b) ∧
          f = i₁ ∘ Orbifold.faceMapping T₁ a} ∪
        {f | ∃ b, T₂.mate b = none ∧ (∀ a, ¬IsMatched T₁ T₂ i₁ i₂ a b) ∧
          f = i₂ ∘ Orbifold.faceMapping T₂ b} := by
  classical
  let e : Fin T₁.card ⊕ Fin T₂.card ≃ Fin (T₁.card + T₂.card) := finSumFinEquiv
  let I := Fin T₁.card ⊕ Fin T₂.card
  -- the gluing
  let M : I × Fin 4 → Option (I × Fin 4) := fun x => match x with
    | (.inl t, j) => if hm : ∃ b, IsMatched T₁ T₂ i₁ i₂ (t, j) b then
        some (.inr hm.choose.1, hm.choose.2) else (T₁.mate (t, j)).map fun b => (.inl b.1, b.2)
    | (.inr t, j) => if hm : ∃ a, IsMatched T₁ T₂ i₁ i₂ a (t, j) then
        some (.inl hm.choose.1, hm.choose.2) else (T₂.mate (t, j)).map fun b => (.inr b.1, b.2)
  have hM₁ : ∀ a b, T₁.mate a = some b → M (.inl a.1, a.2) = some (.inl b.1, b.2) := by
    intro a b hab
    simp only [M]
    rw [dif_neg (fun ⟨c, hc⟩ => by rw [hc.1] at hab; cases hab),
      show T₁.mate (a.1, a.2) = some b from hab]
    rfl
  have hM₂ : ∀ a b, T₂.mate a = some b → M (.inr a.1, a.2) = some (.inr b.1, b.2) := by
    intro a b hab
    simp only [M]
    rw [dif_neg (fun ⟨c, hc⟩ => by rw [hc.2.1] at hab; cases hab),
      show T₂.mate (a.1, a.2) = some b from hab]
    rfl
  have hM₁₂ : ∀ a b, IsMatched T₁ T₂ i₁ i₂ a b →
      M (.inl a.1, a.2) = some (.inr b.1, b.2) ∧ M (.inr b.1, b.2) = some (.inl a.1, a.2) := by
    intro a b hab
    have h₁ : ∃ c, IsMatched T₁ T₂ i₁ i₂ (a.1, a.2) c := ⟨b, hab⟩
    have h₂ : ∃ c, IsMatched T₁ T₂ i₁ i₂ c (b.1, b.2) := ⟨a, hab⟩
    simp only [M]
    rw [dif_pos h₁, dif_pos h₂, h.matched_right_unique h₁.choose_spec hab,
      h.matched_left_unique h₂.choose_spec hab]
    exact ⟨rfl, rfl⟩
  have hcases : ∀ {x y}, M x = some y →
      (∃ a b, T₁.mate a = some b ∧ x = (.inl a.1, a.2) ∧ y = (.inl b.1, b.2)) ∨
      (∃ a b, T₂.mate a = some b ∧ x = (.inr a.1, a.2) ∧ y = (.inr b.1, b.2)) ∨
      ∃ a b, IsMatched T₁ T₂ i₁ i₂ a b ∧
        (x = (.inl a.1, a.2) ∧ y = (.inr b.1, b.2) ∨
          x = (.inr b.1, b.2) ∧ y = (.inl a.1, a.2)) := by
    rintro ⟨t | t, j⟩ y hy <;> simp only [M] at hy <;> split_ifs at hy with hm
    · exact Or.inr (Or.inr ⟨(t, j), _, hm.choose_spec, Or.inl ⟨rfl, (Option.some.inj hy).symm⟩⟩)
    · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact Or.inl ⟨(t, j), b, hb, rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨_, (t, j), hm.choose_spec, Or.inr ⟨rfl, (Option.some.inj hy).symm⟩⟩)
    · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact Or.inr (Or.inl ⟨(t, j), b, hb, rfl, rfl⟩)
  let mate : Fin (T₁.card + T₂.card) × Fin 4 → Option (Fin (T₁.card + T₂.card) × Fin 4) := fun x =>
    (M (e.symm x.1, x.2)).map fun y => (e y.1, y.2)
  have hmate : ∀ {i : I} {j : Fin 4} {i' : I} {j' : Fin 4}, M (i, j) = some (i', j') →
      mate (e i, j) = some (e i', j') := fun {i j i' j'} hij => by
    simp only [mate, Equiv.symm_apply_apply]
    rw [hij]
    rfl
  have hmate' : ∀ {u v}, mate u = some v → ∃ x y, M x = some y ∧ u = (e x.1, x.2) ∧
      v = (e y.1, y.2) := fun {u v} huv => by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 huv
    exact ⟨(e.symm u.1, u.2), y, hy, by simp, rfl⟩
  let cell₀ : I → C(stdSimplex ℝ (Fin 4), W) :=
    Sum.elim (fun t => i₁.comp (T₁.cell t)) fun t => i₂.comp (T₂.cell t)
  let pos₀ : I → Bool := Sum.elim T₁.positive T₂.positive
  let cell := fun t => cell₀ (e.symm t)
  let pos := fun t => pos₀ (e.symm t)
  have hsymm : ∀ u v, mate u = some v → mate v = some u := fun u v huv => by
    obtain ⟨x, y, hxy, rfl, rfl⟩ := hmate' huv
    refine hmate ?_
    rcases hcases hxy with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩ |
      ⟨a, b, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [hM₁ _ _ (T₁.mate_symm _ _ hab), hM₂ _ _ (T₂.mate_symm _ _ hab), (hM₁₂ _ _ hab).2,
      (hM₁₂ _ _ hab).1]
  have hne : ∀ u, mate u ≠ some u := fun u huv => by
    obtain ⟨x, y, hxy, hu, hv⟩ := hmate' huv
    have hxy' : x = y := by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hu.symm.trans hv)
      exact Prod.ext (e.injective h₁) h₂
    rcases hcases hxy with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩ |
      ⟨a, b, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hxy'
      exact T₁.mate_ne a (hab.trans (congrArg some
        (Prod.ext (Sum.inl_injective h₁).symm h₂.symm)))
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hxy'
      exact T₂.mate_ne a (hab.trans (congrArg some
        (Prod.ext (Sum.inr_injective h₁).symm h₂.symm)))
    · exact Sum.inl_ne_inr (Prod.ext_iff.1 hxy').1
    · exact Sum.inr_ne_inl (Prod.ext_iff.1 hxy').1
  have hface : ∀ u v, mate u = some v → ∀ q : stdSimplex ℝ (Fin 3),
      cell u.1 (stdSimplex.map u.2.succAbove q) = cell v.1 (stdSimplex.map v.2.succAbove q) := by
    intro u v huv q
    obtain ⟨x, y, hxy, rfl, rfl⟩ := hmate' huv
    simp only [cell, Equiv.symm_apply_apply]
    rcases hcases hxy with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩ |
      ⟨a, b, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [congrArg i₁ (T₁.cell_face _ _ hab q), congrArg i₂ (T₂.cell_face _ _ hab q),
      hab.2.2 q, (hab.2.2 q).symm]
  have hdir : ∀ u v, mate u = some v →
      (pos u.1 == DualModel.isUpper u.2) = !(pos v.1 == DualModel.isUpper v.2) := by
    intro u v huv
    obtain ⟨x, y, hxy, rfl, rfl⟩ := hmate' huv
    simp only [pos, Equiv.symm_apply_apply]
    rcases hcases hxy with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩ |
      ⟨a, b, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact T₁.direction _ _ hab
    · exact T₂.direction _ _ hab
    · exact h.outgoing_eq _ _ hab
    · have := h.outgoing_eq _ _ hab
      simp only [TetraSystem.outgoing] at this
      simp only [pos₀, Sum.elim_inl, Sum.elim_inr, this, Bool.not_not]
  -- open points are identified by one gluing at most
  have inj : ∀ u v (y y' : stdSimplex ℝ (Fin 4)),
      (Finset.univ.filter fun i => y i = 0).card ≤ 1 → cell u y = cell v y' →
      (u = v ∧ y = y') ∨ ∃ j j', mate (u, j) = some (v, j') ∧ y j = 0 ∧ y' j' = 0 ∧
        ∀ i, y (j.succAbove i) = y' (j'.succAbove i) := by
    intro u v y y' hy heq
    obtain ⟨t | t, rfl⟩ := e.surjective u <;> obtain ⟨t' | t', rfl⟩ := e.surjective v <;>
      simp only [cell, Equiv.symm_apply_apply] at heq
    · exact (T₁.cell_injective t t' y y' hy (h.injective₁ heq)).imp
        (fun ⟨a, b⟩ => ⟨by rw [a], b⟩)
        fun ⟨j, j', hm, hz⟩ => ⟨j, j', hmate (hM₁ _ _ hm), hz⟩
    · obtain ⟨j, b, hj, hab⟩ := h.meet₁ t y hy ⟨_, heq.symm⟩
      obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq j y hj
      have hz : T₂.cell t' y' = T₂.cell b.1 (stdSimplex.map b.2.succAbove q) :=
        h.injective₂ (heq.symm.trans (hab.2.2 q))
      rcases T₂.cell_injective _ _ _ _ (TetraSystem.card_zero_le_one_face hy) hz.symm with
        ⟨rfl, rfl⟩ | ⟨l, l', hm, hl, -, -⟩
      · exact Or.inr ⟨j, b.2, hmate (hM₁₂ _ _ hab).1, hj,
          stdSimplex.map_succAbove_apply_self _ q, fun i =>
            (stdSimplex.map_succAbove_apply j q i).trans
              (stdSimplex.map_succAbove_apply b.2 q i).symm⟩
      · obtain rfl : l = b.2 := Finset.card_le_one.1 (TetraSystem.card_zero_le_one_face hy) l
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩) b.2 (Finset.mem_filter.2
            ⟨Finset.mem_univ _, stdSimplex.map_succAbove_apply_self b.2 q⟩)
        rw [show T₂.mate (b.1, b.2) = none from hab.2.1] at hm
        cases hm
    · obtain ⟨j, a, hj, hab⟩ := h.meet₂ t y hy ⟨_, heq.symm⟩
      obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq j y hj
      have hz : T₁.cell t' y' = T₁.cell a.1 (stdSimplex.map a.2.succAbove q) :=
        h.injective₁ (heq.symm.trans (hab.2.2 q).symm)
      rcases T₁.cell_injective _ _ _ _ (TetraSystem.card_zero_le_one_face hy) hz.symm with
        ⟨rfl, rfl⟩ | ⟨l, l', hm, hl, -, -⟩
      · exact Or.inr ⟨j, a.2, hmate (hM₁₂ _ _ hab).2, hj,
          stdSimplex.map_succAbove_apply_self _ q, fun i =>
            (stdSimplex.map_succAbove_apply j q i).trans
              (stdSimplex.map_succAbove_apply a.2 q i).symm⟩
      · obtain rfl : l = a.2 := Finset.card_le_one.1 (TetraSystem.card_zero_le_one_face hy) l
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩) a.2 (Finset.mem_filter.2
            ⟨Finset.mem_univ _, stdSimplex.map_succAbove_apply_self a.2 q⟩)
        rw [show T₁.mate (a.1, a.2) = none from hab.1] at hm
        cases hm
    · exact (T₂.cell_injective t t' y y' hy (h.injective₂ heq)).imp
        (fun ⟨a, b⟩ => ⟨by rw [a], b⟩)
        fun ⟨j, j', hm, hz⟩ => ⟨j, j', hmate (hM₂ _ _ hm), hz⟩
  have hnone₁ : ∀ t j, mate (e (.inl t), j) = none ↔
      T₁.mate (t, j) = none ∧ ∀ b, ¬IsMatched T₁ T₂ i₁ i₂ (t, j) b := fun t j => by
    simp only [mate, Equiv.symm_apply_apply, Option.map_eq_none_iff, M]
    split_ifs with hm
    · simp only [false_iff, not_and, not_forall, not_not]
      exact fun _ => hm
    · simp only [Option.map_eq_none_iff]
      exact ⟨fun h => ⟨h, not_exists.1 hm⟩, fun h => h.1⟩
  have hnone₂ : ∀ t j, mate (e (.inr t), j) = none ↔
      T₂.mate (t, j) = none ∧ ∀ a, ¬IsMatched T₁ T₂ i₁ i₂ a (t, j) := fun t j => by
    simp only [mate, Equiv.symm_apply_apply, Option.map_eq_none_iff, M]
    split_ifs with hm
    · simp only [false_iff, not_and, not_forall, not_not]
      exact fun _ => hm
    · simp only [Option.map_eq_none_iff]
      exact ⟨fun h => ⟨h, not_exists.1 hm⟩, fun h => h.1⟩
  have hsurj : ∀ w, ∃ t y, cell t y = w := fun w => by
    rcases h.cover w with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨t, y, rfl⟩ := T₁.cell_surjective x
      exact ⟨e (.inl t), y, by simp [cell, cell₀]⟩
    · obtain ⟨t, y, rfl⟩ := T₂.cell_surjective x
      exact ⟨e (.inr t), y, by simp [cell, cell₀]⟩
  have hbd : ∀ u y, (Finset.univ.filter fun i => y i = 0).card ≤ 1 →
      (cell u y ∈ B ↔ ∃ j, y j = 0 ∧ mate (u, j) = none) := fun u y hy => by
    obtain ⟨t | t, rfl⟩ := e.surjective u <;> simp only [cell, Equiv.symm_apply_apply]
    · exact (hB₁ t y hy).trans (exists_congr fun j => and_congr_right fun _ => (hnone₁ t j).symm)
    · exact (hB₂ t y hy).trans (exists_congr fun j => and_congr_right fun _ => (hnone₂ t j).symm)
  let U : TetraSystem W B :=
    { card := T₁.card + T₂.card
      cell := cell
      positive := pos
      mate := mate
      mate_symm := hsymm
      mate_ne := hne
      cell_face := hface
      direction := hdir
      cell_injective := inj
      cell_surjective := hsurj
      mem_boundary := hbd }
  refine ⟨U, e, ⟨h.injective₁, fun t y => ?_, fun t => ?_⟩, ⟨h.injective₂, fun t y => ?_,
    fun t => ?_⟩, fun a b hab => hmate (hM₁ a b hab), fun a b hab => hmate (hM₂ a b hab),
    fun a b hab => hmate (hM₁₂ a b hab).1, ?_⟩
  · show cell₀ (e.symm (e _)) y = _
    rw [e.symm_apply_apply]; rfl
  · show pos₀ (e.symm (e _)) = _
    rw [e.symm_apply_apply]; rfl
  · show cell₀ (e.symm (e _)) y = _
    rw [e.symm_apply_apply]; rfl
  · show pos₀ (e.symm (e _)) = _
    rw [e.symm_apply_apply]; rfl
  refine Set.ext fun f => ⟨?_, ?_⟩
  · rintro ⟨⟨u, j⟩, hu, rfl⟩
    obtain ⟨t | t, rfl⟩ := e.surjective u
    · obtain ⟨h₁, h₂⟩ := (hnone₁ t j).1 hu
      exact Or.inl ⟨(t, j), h₁, h₂, funext fun w => by
        show cell₀ (e.symm (e _)) _ = _
        rw [e.symm_apply_apply]; rfl⟩
    · obtain ⟨h₁, h₂⟩ := (hnone₂ t j).1 hu
      exact Or.inr ⟨(t, j), h₁, h₂, funext fun w => by
        show cell₀ (e.symm (e _)) _ = _
        rw [e.symm_apply_apply]; rfl⟩
  · rintro (⟨a, h₁, h₂, rfl⟩ | ⟨a, h₁, h₂, rfl⟩)
    · exact ⟨(e (.inl a.1), a.2), (hnone₁ a.1 a.2).2 ⟨h₁, h₂⟩, funext fun w => by
        show cell₀ (e.symm (e _)) _ = _
        rw [e.symm_apply_apply]; rfl⟩
    · exact ⟨(e (.inr a.1), a.2), (hnone₂ a.1 a.2).2 ⟨h₁, h₂⟩, funext fun w => by
        show cell₀ (e.symm (e _)) _ = _
        rw [e.symm_apply_apply]; rfl⟩

end IsMeeting

namespace IsSeam

variable (h : IsSeam T₁ T₂ i₁ i₂)

include h in
/-- A seam is a meeting in matched faces. -/
theorem isMeeting : IsMeeting T₁ T₂ i₁ i₂ where
  injective₁ := h.injective₁
  injective₂ := h.injective₂
  cover := h.cover
  outgoing_eq := h.outgoing_eq
  meet₁ t y hy hr := by
    obtain ⟨a, b, w, hab, hw⟩ := h.reaches t y hr
    obtain ⟨rfl, rfl⟩ := eq_face_of_cell_eq hab.1 hy (eq_of_eqvGen_cell hw)
    exact ⟨a.2, b, stdSimplex.map_succAbove_apply_self _ w, hab⟩
  meet₂ t y hy := fun ⟨x, hx⟩ => by
    obtain ⟨s, v, rfl⟩ := T₁.cell_surjective x
    obtain ⟨a, b, w, hab, hw⟩ := h.reaches s v ⟨_, hx.symm⟩
    obtain ⟨rfl, rfl⟩ := eq_face_of_cell_eq hab.2.1 hy (h.injective₂
      (hx.symm.trans ((congrArg i₁ (eq_of_eqvGen_cell hw)).trans (hab.2.2 w))))
    exact ⟨b.2, a, stdSimplex.map_succAbove_apply_self _ w, hab⟩

include h in
/-- **The joined system**: a glued system with both systems as parts, glued in them as before and
along the matched faces. -/
theorem exists_join (B : Set W)
    (hB₁ : ∀ t y, (Finset.univ.filter fun i => y i = 0).card ≤ 1 → (i₁ (T₁.cell t y) ∈ B ↔
      ∃ j, y j = 0 ∧ T₁.mate (t, j) = none ∧ ∀ b, ¬IsMatched T₁ T₂ i₁ i₂ (t, j) b))
    (hB₂ : ∀ t y, (Finset.univ.filter fun i => y i = 0).card ≤ 1 → (i₂ (T₂.cell t y) ∈ B ↔
      ∃ j, y j = 0 ∧ T₂.mate (t, j) = none ∧ ∀ a, ¬IsMatched T₁ T₂ i₁ i₂ a (t, j))) :
    ∃ (U : TetraSystem W B) (e : Fin T₁.card ⊕ Fin T₂.card ≃ Fin U.card),
      IsPart T₁ U i₁ (e ∘ Sum.inl) ∧ IsPart T₂ U i₂ (e ∘ Sum.inr) ∧ U.IsGlued ∧
      (∀ a b, T₁.mate a = some b → U.mate (e (.inl a.1), a.2) = some (e (.inl b.1), b.2)) ∧
      (∀ a b, T₂.mate a = some b → U.mate (e (.inr a.1), a.2) = some (e (.inr b.1), b.2)) ∧
      (∀ a b, IsMatched T₁ T₂ i₁ i₂ a b →
        U.mate (e (.inl a.1), a.2) = some (e (.inr b.1), b.2)) ∧
      Orbifold.freeFaces U =
        {f | ∃ a, T₁.mate a = none ∧ (∀ b, ¬IsMatched T₁ T₂ i₁ i₂ a b) ∧
          f = i₁ ∘ Orbifold.faceMapping T₁ a} ∪
        {f | ∃ b, T₂.mate b = none ∧ (∀ a, ¬IsMatched T₁ T₂ i₁ i₂ a b) ∧
          f = i₂ ∘ Orbifold.faceMapping T₂ b} := by
  obtain ⟨U, e, h₁, h₂, m₁, m₂, m₁₂, hfree⟩ := h.isMeeting.exists_union B hB₁ hB₂
  refine ⟨U, e, h₁, h₂, ?_, m₁, m₂, m₁₂, hfree⟩
  have lift₁ : ∀ {x x'}, EqvGen T₁.Glue x x' →
      EqvGen U.Glue (e (.inl x.1), x.2) (e (.inl x'.1), x'.2) := fun {x x'} hx => by
    induction hx with
    | rel a b hab =>
      obtain ⟨j, j', q, hm, ha, hb⟩ := hab
      exact EqvGen.rel _ _ ⟨j, j', q, m₁ _ _ hm, ha, hb⟩
    | refl a => exact EqvGen.refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'
  have lift₂ : ∀ {x x'}, EqvGen T₂.Glue x x' →
      EqvGen U.Glue (e (.inr x.1), x.2) (e (.inr x'.1), x'.2) := fun {x x'} hx => by
    induction hx with
    | rel a b hab =>
      obtain ⟨j, j', q, hm, ha, hb⟩ := hab
      exact EqvGen.rel _ _ ⟨j, j', q, m₂ _ _ hm, ha, hb⟩
    | refl a => exact EqvGen.refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'
  have cross : ∀ t y t' y', i₁ (T₁.cell t y) = i₂ (T₂.cell t' y') →
      EqvGen U.Glue (e (.inl t), y) (e (.inr t'), y') := fun t y t' y' hyy => by
    obtain ⟨a, b, w, hab, hw⟩ := h.reaches t y ⟨_, hyy.symm⟩
    have hz : T₂.cell b.1 (stdSimplex.map b.2.succAbove w) = T₂.cell t' y' := h.injective₂ <| by
      rw [← hyy, show i₂ (T₂.cell b.1 _) = i₁ (T₁.cell a.1 _) from (hab.2.2 w).symm]
      exact congrArg i₁ (eq_of_eqvGen_cell hw).symm
    exact (lift₁ hw).trans _ _ _ ((EqvGen.rel _ _
      ⟨a.2, b.2, w, m₁₂ _ _ hab, rfl, rfl⟩).trans _ _ _
        (lift₂ (h.isGlued₂ (b.1, _) (t', y') hz)))
  rintro ⟨u, y⟩ ⟨u', y'⟩ heq
  obtain ⟨t | t, rfl⟩ := e.surjective u <;> obtain ⟨t' | t', rfl⟩ := e.surjective u'
  · replace heq : i₁ (T₁.cell t y) = i₁ (T₁.cell t' y') :=
      (h₁.cell_eq t y).symm.trans (heq.trans (h₁.cell_eq t' y'))
    by_cases hr : i₁ (T₁.cell t y) ∈ range i₂
    · obtain ⟨z, hz⟩ := hr
      obtain ⟨s, v, rfl⟩ := T₂.cell_surjective z
      exact (cross t y s v hz.symm).trans _ _ _
        (cross t' y' s v (heq.symm.trans hz.symm)).symm
    · exact lift₁ (h.glued_off t y t' y' (h.injective₁ heq) hr)
  · exact cross t y t' y' ((h₁.cell_eq t y).symm.trans (heq.trans (h₂.cell_eq t' y')))
  · exact (cross t' y' t y
      ((h₁.cell_eq t' y').symm.trans (heq.symm.trans (h₂.cell_eq t y)))).symm
  · exact lift₂ (h.isGlued₂ (t, y) (t', y') (h.injective₂
      ((h₂.cell_eq t y).symm.trans (heq.trans (h₂.cell_eq t' y')))))

end IsSeam

/-- **Two glued systems meeting only on matched faces** form a seam. -/
theorem isSeam_of_isGlued (h₁ : Injective i₁) (h₂ : Injective i₂)
    (hcover : ∀ w, w ∈ range i₁ ∨ w ∈ range i₂)
    (hout : ∀ a b, IsMatched T₁ T₂ i₁ i₂ a b → T₁.outgoing a = !T₂.outgoing b)
    (hmeet : ∀ x z, i₁ x = i₂ z →
      ∃ a b w, IsMatched T₁ T₂ i₁ i₂ a b ∧ Orbifold.faceMapping T₁ a w = x)
    (hT₁ : T₁.IsGlued) (hT₂ : T₂.IsGlued) : IsSeam T₁ T₂ i₁ i₂ where
  injective₁ := h₁
  injective₂ := h₂
  cover := hcover
  outgoing_eq := hout
  glued_off _ _ _ _ h _ := hT₁ (_, _) (_, _) h
  reaches t y := fun ⟨z, hz⟩ => by
    obtain ⟨a, b, w, hab, hw⟩ := hmeet _ z hz.symm
    exact ⟨a, b, w, hab, hT₁ (t, y) (a.1, _) hw.symm⟩
  isGlued₂ := hT₂

end FieldTheoryResults.RimSystem

end
