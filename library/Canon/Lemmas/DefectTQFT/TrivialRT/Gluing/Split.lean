/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.Disjoint
import Canon.Lemmas.DefectTQFT.TrivialRT.Congr

/-!
# Complexes made of two parts

A complex is split into two subcomplexes if they cover it and share no simplex that is top in
its stratum.  The simplices of surfaces and lines of the whole are then those of the parts, with
the same sheets around them, and choices on the parts give choices on the whole.

## Main definitions

* `DefectTQFT.IsSplitComplex A B K`: the complex `K` is split into `A` and `B`.
* `DefectTQFT.IsSplitComplex.glue`: the choices on `K` given by choices on the parts.

## Main results

* `DefectTQFT.IsSplitComplex.surfaceCell_bijective`, `lineCell_bijective`, `flag_bijective`,
  `incidence_bijective`: the cells and places of indices of the whole.
* `DefectTQFT.IsSplitComplex.surfaceJoined_of_notMem`: sheets away from the second part.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

/-- Joining within a surface is symmetric. -/
theorem SurfaceJoined.symm {k : Type u} [Field k] {P : Type (u + 1)} {c : ℕ}
    {K : StratifiedComplex (trivialRTLabels k P) c} {s : Finset ℕ} {t t' : SurfaceCell K}
    (h : SurfaceJoined K s t t') : SurfaceJoined K s t' t := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨f, σ, hs, h₁, h₂, hc, hf⟩ := hbc
    exact ih.head ⟨f, σ, hs, h₂, h₁, hc, hf⟩

namespace StratifiedComplex.Iso

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P P' Q Q' : StratifiedComplex L c}

/-- An isomorphism read between equal complexes. -/
def ofEq (Φ : P.Iso Q) (hP : P' = P) (hQ : Q' = Q) : P'.Iso Q' := by
  subst hP hQ
  exact Φ

theorem mapsTo_ofEq {Φ : P.Iso Q} {hP : P' = P} {hQ : Q' = Q} {s t : Finset ℕ} :
    (Φ.ofEq hP hQ).MapsTo s t ↔ Φ.MapsTo s t := by
  subst hP hQ
  rfl

theorem germMapsTo_ofEq {Φ : P.Iso Q} {hP : P' = P} {hQ : Q' = Q} {u : ℕ} {s t : Finset ℕ} :
    (Φ.ofEq hP hQ).GermMapsTo u s t ↔ Φ.GermMapsTo u s t := by
  subst hP hQ
  rfl

end StratifiedComplex.Iso

variable {k : Type u} [Field k] {A B K : StratifiedComplex (trivialRTLabel k) 0}

/-- The complex `K` is covered by the subcomplexes `A` and `B`, which share no top simplex. -/
structure IsSplitComplex (A B K : StratifiedComplex (trivialRTLabel k) 0) : Prop where
  sub_left : Sub A K
  sub_right : Sub B K
  cover : K.faces ⊆ A.faces ∪ B.faces
  not_isTop : ∀ s ∈ A.faces, s ∈ B.faces → ¬ K.IsTop s

namespace IsSplitComplex

theorem symm (h : IsSplitComplex A B K) : IsSplitComplex B A K :=
  ⟨h.sub_right, h.sub_left, h.cover.trans (Set.union_comm _ _).subset,
    fun s hB hA => h.not_isTop s hA hB⟩

variable (h : IsSplitComplex A B K)

/-- A triangle of a surface of the first part in the whole. -/
def surfaceCell (t : SurfaceCell A) : SurfaceCell K :=
  SurfaceCell.mk t.cell t.label ((h.sub_left.label_eq _ t.mem_faces).trans t.label_eq) t.card_eq

/-- An edge of a line of the first part in the whole. -/
def lineCell (e : LineCell A) : LineCell K :=
  LineCell.mk e.cell e.label ((h.sub_left.label_eq _ e.mem_faces).trans e.label_eq) e.card_eq

theorem exists_surfaceCell (t : SurfaceCell K) (ht : t.cell ∈ A.faces) :
    ∃ t₀, h.surfaceCell t₀ = t :=
  ⟨SurfaceCell.mk t.cell t.label ((h.sub_left.label_eq _ ht).symm.trans t.label_eq) t.card_eq,
    SurfaceCell.ext_cell rfl⟩

theorem exists_lineCell (e : LineCell K) (he : e.cell ∈ A.faces) : ∃ e₀, h.lineCell e₀ = e :=
  ⟨LineCell.mk e.cell e.label ((h.sub_left.label_eq _ he).symm.trans e.label_eq) e.card_eq,
    LineCell.ext_cell rfl⟩

theorem surfaceCell_injective : Function.Injective h.surfaceCell := fun _ _ he =>
  SurfaceCell.ext_cell (show _ = _ from congrArg (fun t : SurfaceCell K => t.cell) he)

theorem lineCell_injective : Function.Injective h.lineCell := fun _ _ he =>
  LineCell.ext_cell (show _ = _ from congrArg (fun t : LineCell K => t.cell) he)

include h in
theorem surfaceCell_notMem (t : SurfaceCell A) : t.cell ∉ B.faces := fun hB =>
  h.not_isTop _ t.mem_faces hB (h.surfaceCell t).isTop

include h in
theorem lineCell_notMem (e : LineCell A) : e.cell ∉ B.faces := fun hB =>
  h.not_isTop _ e.mem_faces hB (h.lineCell e).isTop

/-- The triangles of surfaces are those of the two parts. -/
theorem surfaceCell_bijective :
    Function.Bijective (Sum.elim h.surfaceCell h.symm.surfaceCell) := by
  refine ⟨Function.Injective.sumElim h.surfaceCell_injective h.symm.surfaceCell_injective
    fun a b he => h.surfaceCell_notMem a ?_, fun t => ?_⟩
  · rw [show a.cell = b.cell from congrArg (fun t : SurfaceCell K => t.cell) he]
    exact b.mem_faces
  · rcases h.cover t.mem_faces with ht | ht
    · obtain ⟨t₀, rfl⟩ := h.exists_surfaceCell t ht
      exact ⟨.inl t₀, rfl⟩
    · obtain ⟨t₀, rfl⟩ := h.symm.exists_surfaceCell t ht
      exact ⟨.inr t₀, rfl⟩

/-- The edges of lines are those of the two parts. -/
theorem lineCell_bijective : Function.Bijective (Sum.elim h.lineCell h.symm.lineCell) := by
  refine ⟨Function.Injective.sumElim h.lineCell_injective h.symm.lineCell_injective
    fun a b he => h.lineCell_notMem a ?_, fun e => ?_⟩
  · rw [show a.cell = b.cell from congrArg (fun t : LineCell K => t.cell) he]
    exact b.mem_faces
  · rcases h.cover e.mem_faces with he | he
    · obtain ⟨e₀, rfl⟩ := h.exists_lineCell e he
      exact ⟨.inl e₀, rfl⟩
    · obtain ⟨e₀, rfl⟩ := h.symm.exists_lineCell e he
      exact ⟨.inr e₀, rfl⟩

/-- A flag of the first part in the whole. -/
def flag (a : Flag A) : Flag K :=
  ⟨h.surfaceCell a.1, a.2.1, a.2.2⟩

/-- An edge of a line of the first part and a vertex of it in the whole. -/
def incidence (i : Incidence A) : Incidence K :=
  ⟨h.lineCell i.1, i.2.1, i.2.2⟩

/-- The flags are those of the two parts. -/
theorem flag_bijective : Function.Bijective (Sum.elim h.flag h.symm.flag) := by
  refine ⟨fun x y he => ?_, fun a => ?_⟩
  · have ht := congrArg Sigma.fst he
    have hv := congrArg (fun a : Flag K => a.2.1) he
    rcases x with ⟨t, e, hte⟩ | ⟨t, e, hte⟩ <;> rcases y with ⟨s, g, hsg⟩ | ⟨s, g, hsg⟩ <;>
      simp only [Sum.elim_inl, Sum.elim_inr, flag] at ht hv
    · obtain rfl := h.surfaceCell_injective ht; subst hv; rfl
    · exact absurd (h.surfaceCell_bijective.1 (a₁ := .inl t) (a₂ := .inr s) ht) (by simp)
    · exact absurd (h.surfaceCell_bijective.1 (a₁ := .inr t) (a₂ := .inl s) ht) (by simp)
    · obtain rfl := h.symm.surfaceCell_injective ht; subst hv; rfl
  · obtain ⟨t, e, he⟩ := a
    obtain ⟨t | t, rfl⟩ := h.surfaceCell_bijective.2 t
    · exact ⟨.inl ⟨t, e, he⟩, rfl⟩
    · exact ⟨.inr ⟨t, e, he⟩, rfl⟩

/-- The ends of edges of lines are those of the two parts. -/
theorem incidence_bijective : Function.Bijective (Sum.elim h.incidence h.symm.incidence) := by
  refine ⟨fun x y he => ?_, fun a => ?_⟩
  · have ht := congrArg Sigma.fst he
    have hv := congrArg (fun a : Incidence K => a.2.1) he
    rcases x with ⟨t, e, hte⟩ | ⟨t, e, hte⟩ <;> rcases y with ⟨s, g, hsg⟩ | ⟨s, g, hsg⟩ <;>
      simp only [Sum.elim_inl, Sum.elim_inr, incidence] at ht hv
    · obtain rfl := h.lineCell_injective ht; subst hv; rfl
    · exact absurd (h.lineCell_bijective.1 (a₁ := .inl t) (a₂ := .inr s) ht) (by simp)
    · exact absurd (h.lineCell_bijective.1 (a₁ := .inr t) (a₂ := .inl s) ht) (by simp)
    · obtain rfl := h.symm.lineCell_injective ht; subst hv; rfl
  · obtain ⟨t, e, he⟩ := a
    obtain ⟨t | t, rfl⟩ := h.lineCell_bijective.2 t
    · exact ⟨.inl ⟨t, e, he⟩, rfl⟩
    · exact ⟨.inr ⟨t, e, he⟩, rfl⟩

include h in
/-- A simplex of the whole with a face outside of the second part is in the first. -/
theorem mem_left {s t : Finset ℕ} (hs : s ∈ K.faces) (hts : t ⊆ s) (hne : t.Nonempty)
    (ht : t ∉ B.faces) : s ∈ A.faces :=
  (h.cover hs).resolve_right fun hB => ht (B.isSome_of_subset hB hts hne)

/-- The sheets at an edge of a line of the first part are those it has there. -/
theorem sheet_bijective (e : LineCell A) :
    Function.Bijective fun t : {t : SurfaceCell A // e.cell ⊆ t.cell} =>
      (⟨h.surfaceCell t.1, t.2⟩ : {t : SurfaceCell K // (h.lineCell e).cell ⊆ t.cell}) := by
  refine ⟨fun t t' he => Subtype.ext (h.surfaceCell_injective (congrArg Subtype.val he)),
    fun ⟨t, ht⟩ => ?_⟩
  obtain ⟨t₀, rfl⟩ := h.exists_surfaceCell t (h.mem_left t.mem_faces ht
    (nonempty_of_mem_faces e.mem_faces) (h.lineCell_notMem e))
  exact ⟨⟨t₀, ht⟩, rfl⟩

/-- The sheets at an edge of a line of the first part. -/
def sheetEquiv (e : LineCell A) : {t : SurfaceCell A // e.cell ⊆ t.cell} ≃
    {t : SurfaceCell K // (h.lineCell e).cell ⊆ t.cell} :=
  Equiv.ofBijective _ (h.sheet_bijective e)

theorem sheetSign_surfaceCell (e : LineCell A) (t : SurfaceCell A) :
    sheetSign (h.lineCell e) (h.surfaceCell t) = sheetSign e t := by
  unfold sheetSign
  rw [show K.orient (h.lineCell e).cell = A.orient e.cell from
      h.sub_left.orient_eq _ e.isTop,
    show K.orient (h.surfaceCell t).cell = A.orient t.cell from
      h.sub_left.orient_eq _ t.isTop]
  rfl

theorem isTurn_of_lineCell {e : LineCell A} {p q : ℕ} (hpq : IsTurn (h.lineCell e) p q) :
    IsTurn e p q := by
  obtain ⟨hne, hp, hq, hsome, hsign⟩ := hpq
  change p ∉ e.cell at hp
  change q ∉ e.cell at hq
  change (K.label (insert p (insert q e.cell))).isSome at hsome
  have hA : insert p (insert q e.cell) ∈ A.faces := h.mem_left hsome
    ((subset_insert q e.cell).trans (subset_insert p _)) (nonempty_of_mem_faces e.mem_faces)
    (h.lineCell_notMem e)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hA
  have hc : (insert p (insert q e.cell)).card = 4 := by
    rw [card_insert_of_notMem (by simp [hne, hp]), card_insert_of_notMem hq,
      show e.cell.card = 2 from e.card_eq]
  have htop : A.IsTop (insert p (insert q e.cell)) := ⟨x, hx, by
    have := A.card_le hx; have := x.1.is_le; omega⟩
  refine ⟨hne, hp, hq, hA, ?_⟩
  rwa [← h.sub_left.orient_eq _ e.isTop, ← h.sub_left.orient_eq _ htop]

theorem isNextSheet_of_lineCell {e : LineCell A} {t t' : SurfaceCell A}
    (hn : IsNextSheet (h.lineCell e) (h.surfaceCell t) (h.surfaceCell t')) :
    IsNextSheet e t t' := by
  obtain ⟨ht, ht', p, q, r, hp, hq, hpath, hturn⟩ := hn
  refine ⟨ht, ht', p, q, r, hp, hq, ?_, h.isTurn_of_lineCell hturn⟩
  clear hturn
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    exact ih.tail ⟨h.isTurn_of_lineCell hab.1, fun s hs => hab.2 (h.surfaceCell s) hs⟩

/-- A numbering of the sheets in the first part as one in the whole. -/
def marking {e : LineCell A} (m : Marking e) : Marking (h.lineCell e) :=
  ⟨(h.sheetEquiv e).symm.trans m.number, fun t => by
    obtain ⟨t, rfl⟩ := (h.sheetEquiv e).surjective t
    change e.label.sheet (m.number ((h.sheetEquiv e).symm (h.sheetEquiv e t))) = _
    rw [Equiv.symm_apply_apply]
    refine (m.sheet_eq t).trans ?_
    rw [← h.sheetSign_surfaceCell e t.1]
    rfl, fun t t' hn => by
    obtain ⟨t, rfl⟩ := (h.sheetEquiv e).surjective t
    obtain ⟨t', rfl⟩ := (h.sheetEquiv e).surjective t'
    change m.number ((h.sheetEquiv e).symm (h.sheetEquiv e t')) =
      finRotate _ (m.number ((h.sheetEquiv e).symm (h.sheetEquiv e t)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact m.next_eq t t' (h.isNextSheet_of_lineCell hn)⟩

theorem marking_number {e : LineCell A} (m : Marking e)
    (t : {t : SurfaceCell A // e.cell ⊆ t.cell}) :
    (h.marking m).number ⟨h.surfaceCell t.1, t.2⟩ = m.number t :=
  congrArg m.number ((h.sheetEquiv e).symm_apply_apply t)

/-- Near a vertex outside of the second part the sheets are those of the first. -/
theorem surfaceJoined_of_notMem {v : ℕ} (hv : v ∉ B.vertices) {t : SurfaceCell A}
    {t' : SurfaceCell K} (hvt : v ∈ t.cell) (hj : SurfaceJoined K {v} (h.surfaceCell t) t') :
    ∃ t₁, h.surfaceCell t₁ = t' ∧ v ∈ t₁.cell ∧ SurfaceJoined A {v} t t₁ := by
  induction hj with
  | refl => exact ⟨t, rfl, hvt, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨t₁, rfl, -, hj⟩ := ih
    obtain ⟨f, σ, hvf, hfb, hfc, hfcard, hf⟩ := hbc
    have hvc : v ∈ c.cell := hfc (singleton_subset_iff.1 hvf)
    obtain ⟨t₂, rfl⟩ := h.exists_surfaceCell c
      (h.mem_left c.mem_faces (singleton_subset_iff.2 hvc) (singleton_nonempty v) hv)
    refine ⟨t₂, rfl, hvc, hj.tail ⟨f, σ, hvf, hfb, hfc, hfcard, ?_⟩⟩
    rw [← h.sub_left.label_eq f (A.isSome_of_subset t₁.mem_faces hfb
      ⟨v, singleton_subset_iff.1 hvf⟩), hf]

include h in
/-- At a vertex outside of the second part the link is that in the first. -/
theorem link_eq {v : ℕ} (hv : v ∉ B.vertices) : K.link v = A.link v := by
  have hins : ∀ u, K.label (insert v u) = A.label (insert v u) := fun u => by
    by_cases hA : insert v u ∈ A.faces
    · exact h.sub_left.label_eq _ hA
    · rw [Option.not_isSome_iff_eq_none.1 (show ¬ (A.label (insert v u)).isSome from hA),
        Option.not_isSome_iff_eq_none.1 (show ¬ (K.label (insert v u)).isSome from fun hK => hA
          (h.mem_left hK (singleton_subset_iff.2 (mem_insert_self v u)) (singleton_nonempty v) hv))]
  refine ext_of_isTop (fun u => ?_) fun u hu => ?_
  · change (if _ then none else _) = if _ then none else _
    rw [hins]
  · obtain ⟨hvu, hne, huK⟩ := mem_faces_link.1 hu.mem_faces
    have huA : insert v u ∈ A.faces :=
      h.mem_left huK (singleton_subset_iff.2 (mem_insert_self v u)) (singleton_nonempty v) hv
    have hA : (A.link v).IsTop u := ((h.sub_left.link v).isTop_iff
      (mem_faces_link.2 ⟨hvu, hne, huA⟩)).1 hu
    exact (h.sub_left.link v).orient_eq u hA

include h in
/-- A point is in one part only. -/
theorem pointVertex_notMem {v : ℕ} {x : PointLabel k} (hv : A.label {v} = some ⟨0, x⟩) :
    v ∉ B.vertices := fun hB => h.not_isTop {v} (mem_faces.2 (by rw [hv]; rfl)) hB
  ⟨⟨0, x⟩, (h.sub_left.label_eq _ (mem_faces.2 (by rw [hv]; rfl))).trans hv,
    by rw [card_singleton]; rfl⟩

/-- The identification of the link of a point of the first part. -/
def pointIso {v : ℕ} {x : PointLabel k} (hv : A.label {v} = some ⟨0, x⟩)
    (Φ : (A.link v).Iso (x.linkModel (A.orient {v}))) :
    (K.link v).Iso (x.linkModel (K.orient {v})) :=
  Φ.ofEq (h.link_eq (h.pointVertex_notMem hv)) (congrArg x.linkModel
    (h.sub_left.orient_eq _ ⟨⟨0, x⟩, hv, by rw [card_singleton]; rfl⟩))

open Classical in
/-- The choices on the whole given by choices on the parts: at a vertex inside a surface that
lies in both parts the triangle of the first is taken. -/
def glue (cA : GraphChoices A) (cB : GraphChoices B) : GraphChoices K :=
  (fun e => if he : e.cell ∈ A.faces then
      (h.exists_lineCell e he).choose_spec ▸ h.marking (cA.marking (h.exists_lineCell e he).choose)
    else
      (h.symm.exists_lineCell e ((h.cover e.mem_faces).resolve_left he)).choose_spec ▸
        h.symm.marking (cB.marking
          (h.symm.exists_lineCell e ((h.cover e.mem_faces).resolve_left he)).choose),
    fun e => if he : e.cell ∈ A.faces then cA.turn (h.exists_lineCell e he).choose
      else cB.turn (h.symm.exists_lineCell e ((h.cover e.mem_faces).resolve_left he)).choose,
    fun z => if hz : {z.1.1} ∈ A.faces then
        h.surfaceCell (cA.anchor ⟨z.1, (h.sub_left.label_eq _ hz).symm.trans z.2⟩)
      else h.symm.surfaceCell (cB.anchor ⟨z.1, (h.sub_right.label_eq _
        ((h.cover (mem_faces.2 (by rw [z.2]; rfl))).resolve_left hz)).symm.trans z.2⟩),
    fun z => if hz : {z.1.1} ∈ A.faces then
        h.pointIso ((h.sub_left.label_eq _ hz).symm.trans z.2)
          (cA.pointIso ⟨z.1, (h.sub_left.label_eq _ hz).symm.trans z.2⟩)
      else
        h.symm.pointIso ((h.sub_right.label_eq _
            ((h.cover (mem_faces.2 (by rw [z.2]; rfl))).resolve_left hz)).symm.trans z.2)
          (cB.pointIso ⟨z.1, (h.sub_right.label_eq _
            ((h.cover (mem_faces.2 (by rw [z.2]; rfl))).resolve_left hz)).symm.trans z.2⟩))

variable {cA : GraphChoices A} {cB : GraphChoices B}

theorem glue_number (e : LineCell A) (t : {t : SurfaceCell A // e.cell ⊆ t.cell}) :
    ((h.glue cA cB).marking (h.lineCell e)).number ⟨h.surfaceCell t.1, t.2⟩ =
      (cA.marking e).number t := by
  have he : (h.lineCell e).cell ∈ A.faces := e.mem_faces
  have key : ∀ (e' : LineCell A) (hh : h.lineCell e' = h.lineCell e),
      ((hh ▸ h.marking (cA.marking e') : Marking (h.lineCell e))).number
          ⟨h.surfaceCell t.1, t.2⟩ = (cA.marking e).number t := by
    intro e' hh
    obtain rfl := h.lineCell_injective hh
    exact h.marking_number _ t
  simp only [glue, GraphChoices.marking, dif_pos he]
  exact key _ _

theorem glue_number_right (e : LineCell B) (t : {t : SurfaceCell B // e.cell ⊆ t.cell}) :
    ((h.glue cA cB).marking (h.symm.lineCell e)).number ⟨h.symm.surfaceCell t.1, t.2⟩ =
      (cB.marking e).number t := by
  have he : (h.symm.lineCell e).cell ∉ A.faces := h.symm.lineCell_notMem e
  have key : ∀ (e' : LineCell B) (hh : h.symm.lineCell e' = h.symm.lineCell e),
      ((hh ▸ h.symm.marking (cB.marking e') : Marking (h.symm.lineCell e))).number
          ⟨h.symm.surfaceCell t.1, t.2⟩ = (cB.marking e).number t := by
    intro e' hh
    obtain rfl := h.symm.lineCell_injective hh
    exact h.symm.marking_number _ t
  simp only [glue, GraphChoices.marking, dif_neg he]
  exact key _ _

theorem glue_turn (e : LineCell A) : (h.glue cA cB).turn (h.lineCell e) = cA.turn e := by
  have he : (h.lineCell e).cell ∈ A.faces := e.mem_faces
  simp only [glue, GraphChoices.turn, dif_pos he]
  rw [h.lineCell_injective (h.exists_lineCell _ he).choose_spec]

theorem glue_turn_right (e : LineCell B) :
    (h.glue cA cB).turn (h.symm.lineCell e) = cB.turn e := by
  have he : (h.symm.lineCell e).cell ∉ A.faces := h.symm.lineCell_notMem e
  simp only [glue, GraphChoices.turn, dif_neg he]
  rw [h.symm.lineCell_injective (h.symm.exists_lineCell _
    ((h.cover (h.symm.lineCell e).mem_faces).resolve_left he)).choose_spec]

/-- A vertex inside a surface of the first part in the whole. -/
def surfaceVertex (z : SurfaceVertex A) : SurfaceVertex K :=
  ⟨z.1, (h.sub_left.label_eq _ (mem_faces.2 (by rw [z.2]; rfl))).trans z.2⟩

/-- A point of the first part in the whole. -/
def pointVertex (z : PointVertex A) : PointVertex K :=
  ⟨z.1, (h.sub_left.label_eq _ (mem_faces.2 (by rw [z.2]; rfl))).trans z.2⟩

theorem glue_anchor (z : SurfaceVertex A) :
    (h.glue cA cB).anchor (h.surfaceVertex z) = h.surfaceCell (cA.anchor z) := by
  have hz : {z.1.1} ∈ A.faces := mem_faces.2 (by rw [z.2]; rfl)
  simp only [glue, GraphChoices.anchor, surfaceVertex, dif_pos hz]

theorem glue_anchor_right (z : SurfaceVertex B) (hz : z.1.1 ∉ A.vertices) :
    (h.glue cA cB).anchor (h.symm.surfaceVertex z) = h.symm.surfaceCell (cB.anchor z) := by
  have hz' : {z.1.1} ∉ A.faces := hz
  simp only [glue, GraphChoices.anchor, surfaceVertex, dif_neg hz']

theorem glue_mapsTo (z : PointVertex A) {s t : Finset ℕ} :
    ((h.glue cA cB).pointIso (h.pointVertex z)).MapsTo s t ↔ (cA.pointIso z).MapsTo s t := by
  have hz : {z.1.1} ∈ A.faces := mem_faces.2 (by rw [z.2]; rfl)
  simp only [glue, GraphChoices.pointIso, pointVertex, dif_pos hz, IsSplitComplex.pointIso]
  exact StratifiedComplex.Iso.mapsTo_ofEq

theorem glue_germMapsTo (z : PointVertex A) {u : ℕ} {s t : Finset ℕ} :
    ((h.glue cA cB).pointIso (h.pointVertex z)).GermMapsTo u s t ↔
      (cA.pointIso z).GermMapsTo u s t := by
  have hz : {z.1.1} ∈ A.faces := mem_faces.2 (by rw [z.2]; rfl)
  simp only [glue, GraphChoices.pointIso, pointVertex, dif_pos hz, IsSplitComplex.pointIso]
  exact StratifiedComplex.Iso.germMapsTo_ofEq

theorem glue_mapsTo_right (z : PointVertex B) {s t : Finset ℕ} :
    ((h.glue cA cB).pointIso (h.symm.pointVertex z)).MapsTo s t ↔
      (cB.pointIso z).MapsTo s t := by
  have hz : {z.1.1} ∉ A.faces := h.symm.pointVertex_notMem z.2
  simp only [glue, GraphChoices.pointIso, pointVertex, dif_neg hz, IsSplitComplex.pointIso]
  exact StratifiedComplex.Iso.mapsTo_ofEq

theorem glue_germMapsTo_right (z : PointVertex B) {u : ℕ} {s t : Finset ℕ} :
    ((h.glue cA cB).pointIso (h.symm.pointVertex z)).GermMapsTo u s t ↔
      (cB.pointIso z).GermMapsTo u s t := by
  have hz : {z.1.1} ∉ A.faces := h.symm.pointVertex_notMem z.2
  simp only [glue, GraphChoices.pointIso, pointVertex, dif_neg hz, IsSplitComplex.pointIso]
  exact StratifiedComplex.Iso.germMapsTo_ofEq

end IsSplitComplex

end DefectTQFT

end
