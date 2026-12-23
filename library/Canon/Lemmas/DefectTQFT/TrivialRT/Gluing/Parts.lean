/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.TrivialRT
import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.DefectTQFT.Bord.SphereCone
import Canon.Lemmas.DefectTQFT.TrivialRT.Congr

/-!
# Parts of a decorated surface

If a surface contains the image of another under a map of vertices, with the same labels, the
signs of the renumbering and no simplex at an image vertex that is not an image, then points of
lines, edges of surfaces at them, their signs and their order agree, so numberings of the
sheets move along.  A renumbering is of this kind, and so are the parts of a disjoint union.

## Main definitions

* `DefectTQFT.IsPartAlong P Q f`: `f` carries `P` onto a union of components of `Q`.
* `DefectTQFT.IsPartAlong.markingMap`: a numbering of sheets moved along.

## Main results

* `DefectTQFT.isPartAlong_map`: a surface is a part of a renumbering of it, along the renumbering.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k] {P Q : StratifiedComplex (trivialRTLabel k) 1} {f : ℕ → ℕ}

/-- The image of `P` under `f` is a part of `Q`. -/
structure IsPartAlong (P Q : StratifiedComplex (trivialRTLabel k) 1) (f : ℕ → ℕ) : Prop where
  injOn : Set.InjOn f P.vertices
  label_image : ∀ s ∈ P.faces, Q.label (s.image f) = P.label s
  orient_image : ∀ s, P.IsTop s → Q.orient (s.image f) = P.orient s * relabelSign f s
  exists_preimage : ∀ t ∈ Q.faces, ∀ v ∈ P.vertices, f v ∈ t → ∃ s ∈ P.faces, s.image f = t

/-- A renumbered surface is the image of the surface. -/
theorem isPartAlong_map (hf : Set.InjOn f P.vertices) : IsPartAlong P (P.map f) f where
  injOn := hf
  label_image _ hs := label_map_image hf (subset_vertexFinset hs)
  orient_image _ hs := (orient_map_image hf hs).2
  exists_preimage _ ht _ _ _ := exists_of_mem_faces_map ht

namespace IsPartAlong

variable (h : IsPartAlong P Q f)

include h in
theorem image_inj {s t : Finset ℕ} (hs : (s : Set ℕ) ⊆ P.vertices) (ht : (t : Set ℕ) ⊆ P.vertices)
    (e : s.image f = t.image f) : s = t :=
  coe_injective ((h.injOn.image_eq_image_iff hs ht).1 (by rw [← coe_image, e, coe_image]))

include h in
theorem card_image {s : Finset ℕ} (hs : s ∈ P.faces) : (s.image f).card = s.card :=
  card_image_of_injOn (h.injOn.mono (coe_subset_vertices hs))

/-- An edge of a surface of `P` in `Q`. -/
def surfaceCell (t : SurfaceCell P) : SurfaceCell Q :=
  SurfaceCell.mk (t.cell.image f) t.label ((h.label_image _ t.mem_faces).trans t.label_eq)
    ((congrArg (· + 1) (h.card_image t.mem_faces)).trans t.card_eq)

/-- A point of a line of `P` in `Q`. -/
def lineCell (p : LineCell P) : LineCell Q :=
  LineCell.mk (p.cell.image f) p.label ((h.label_image _ p.mem_faces).trans p.label_eq)
    ((congrArg (· + 1) (h.card_image p.mem_faces)).trans p.card_eq)

theorem surfaceCell_injective : Function.Injective h.surfaceCell := fun t t' e =>
  SurfaceCell.ext_cell (h.image_inj (coe_subset_vertices t.mem_faces)
    (coe_subset_vertices t'.mem_faces) (congrArg (fun t : SurfaceCell Q => t.cell) e))

theorem lineCell_injective : Function.Injective h.lineCell := fun t t' e =>
  LineCell.ext_cell (h.image_inj (coe_subset_vertices t.mem_faces)
    (coe_subset_vertices t'.mem_faces) (congrArg (fun t : LineCell Q => t.cell) e))

theorem exists_surfaceCell (t : SurfaceCell Q) {v : ℕ} (hv : v ∈ P.vertices)
    (hvt : f v ∈ t.cell) : ∃ t₀, h.surfaceCell t₀ = t := by
  obtain ⟨s, hs, e⟩ := h.exists_preimage _ t.mem_faces v hv hvt
  exact ⟨SurfaceCell.mk s t.label ((h.label_image s hs).symm.trans (e ▸ t.label_eq))
    ((congrArg (· + 1) ((h.card_image hs).symm.trans (congrArg card e))).trans t.card_eq),
    SurfaceCell.ext_cell e⟩

theorem exists_lineCell (p : LineCell Q) {v : ℕ} (hv : v ∈ P.vertices) (hvp : f v ∈ p.cell) :
    ∃ p₀, h.lineCell p₀ = p := by
  obtain ⟨s, hs, e⟩ := h.exists_preimage _ p.mem_faces v hv hvp
  exact ⟨LineCell.mk s p.label ((h.label_image s hs).symm.trans (e ▸ p.label_eq))
    ((congrArg (· + 1) ((h.card_image hs).symm.trans (congrArg card e))).trans p.card_eq),
    LineCell.ext_cell e⟩

theorem exists_cell_eq_singleton (p : LineCell P) : ∃ v ∈ P.vertices, p.cell = {v} := by
  obtain ⟨v, hv⟩ := card_eq_one.1 (show p.cell.card = 1 by have := p.card_eq; omega)
  exact ⟨v, mem_vertices_of_mem p.mem_faces (hv ▸ mem_singleton_self v), hv⟩

/-- The sheets at a point of a line of `P` are those it has in `Q`. -/
theorem sheet_bijective (p : LineCell P) :
    Function.Bijective fun t : {t : SurfaceCell P // p.cell ⊆ t.cell} =>
      (⟨h.surfaceCell t.1, image_subset_image t.2⟩ :
        {t : SurfaceCell Q // (h.lineCell p).cell ⊆ t.cell}) := by
  refine ⟨fun t t' e => Subtype.ext (h.surfaceCell_injective (congrArg Subtype.val e)),
    fun ⟨t, ht⟩ => ?_⟩
  obtain ⟨v, hv, hpv⟩ := exists_cell_eq_singleton p
  have hvt : f v ∈ t.cell := ht (mem_image_of_mem f (hpv ▸ mem_singleton_self v))
  obtain ⟨t₀, rfl⟩ := h.exists_surfaceCell t hv hvt
  obtain ⟨w, hw, hwv⟩ := mem_image.1 hvt
  refine ⟨⟨t₀, ?_⟩, rfl⟩
  rw [hpv, singleton_subset_iff, ← h.injOn (mem_vertices_of_mem t₀.mem_faces hw) hv hwv]
  exact hw

/-- The sheets at a point of a line of `P`, moved along. -/
def sheetEquiv (p : LineCell P) : {t : SurfaceCell P // p.cell ⊆ t.cell} ≃
    {t : SurfaceCell Q // (h.lineCell p).cell ⊆ t.cell} :=
  Equiv.ofBijective _ (h.sheet_bijective p)

omit h in
theorem relabelSign_singleton (f : ℕ → ℕ) (v : ℕ) : relabelSign f {v} = 1 := by
  simp [relabelSign, filter_singleton]

include h in
/-- The change of the sign of an edge under the renumbering. -/
theorem relabelSign_pair {v w : ℕ} (hv : v ∈ P.vertices) (hw : w ∈ P.vertices) (hne : w ≠ v) :
    relabelSign f (insert w {v}) * shuffleSign {f v} {f w} = shuffleSign {v} {w} := by
  have hinj : Set.InjOn f ((insert w {v} : Finset ℕ) : Set ℕ) := h.injOn.mono (by
    simp [Set.insert_subset_iff, hv, hw])
  have := relabelSign_insert (f := f) (v := w) (u := {v}) (by simpa using hne) hinj
  simpa [relabelSign_singleton] using this

theorem sheetSign_surfaceCell (p : LineCell P) (t : SurfaceCell P) (ht : p.cell ⊆ t.cell) :
    sheetSign (h.lineCell p) (h.surfaceCell t) = sheetSign p t := by
  obtain ⟨v, hv, hpv⟩ := exists_cell_eq_singleton p
  obtain ⟨w, hw⟩ := card_eq_one.1 (show (t.cell \ p.cell).card = 1 by
    rw [card_sdiff_of_subset ht]; have := t.card_eq; have := p.card_eq; omega)
  obtain ⟨hwt, hwp⟩ := mem_sdiff.1 (hw ▸ mem_singleton_self w : w ∈ t.cell \ p.cell)
  have hwv : w ≠ v := fun e => hwp (by rw [hpv, e]; exact mem_singleton_self v)
  have hwV := mem_vertices_of_mem t.mem_faces hwt
  have ht' : t.cell = insert w {v} := by
    rw [← hpv, insert_eq, ← hw, sdiff_union_of_subset ht]
  have hfne : f w ≠ f v := fun e => hwv (h.injOn hwV hv e)
  have hd : t.cell.image f \ p.cell.image f = {f w} := by
    rw [ht', hpv, image_insert, image_singleton, insert_sdiff_of_notMem _ (by simpa using hfne),
      sdiff_self]
    rfl
  simp only [sheetSign, lineCell, surfaceCell, LineCell.cell_mk, SurfaceCell.cell_mk]
  rw [h.orient_image _ ⟨_, p.label_eq, p.card_eq⟩, h.orient_image _ ⟨_, t.label_eq, t.card_eq⟩, hd,
    hw,
    hpv, image_singleton, relabelSign_singleton, mul_one, ← ht'.symm,
    ← h.relabelSign_pair hv hwV hwv, ← ht']
  simp only [mul_assoc]

include h in
/-- The change of the sign of a turn under the renumbering. -/
theorem relabelSign_turn {v a b : ℕ} (hv : v ∈ P.vertices) (ha : a ∈ P.vertices)
    (hb : b ∈ P.vertices) (hab : a ≠ b) (hav : a ≠ v) (hbv : b ≠ v) :
    relabelSign f (insert a (insert b {v})) * shuffleSign {f v} {f a, f b} *
      (if f a < f b then 1 else -1) = shuffleSign {v} {a, b} * if a < b then 1 else -1 := by
  have hε : ∀ {x y : ℕ}, x ≠ y →
      (if x < y then (1 : ℤˣ) else -1) = -shuffleSign {y} {x} := by
    intro x y hxy
    simp only [shuffleSign, singleton_product_singleton, filter_singleton]
    rcases lt_or_gt_of_ne hxy with h' | h' <;> simp [h', h'.not_gt]
  have hf : ∀ {x y : ℕ}, x ∈ P.vertices → y ∈ P.vertices → x ≠ y → f x ≠ f y :=
    fun hx hy hxy e => hxy (h.injOn hx hy e)
  have hinj : Set.InjOn f ((insert a (insert b {v}) : Finset ℕ) : Set ℕ) := h.injOn.mono (by
    simp [Set.insert_subset_iff, hv, ha, hb])
  have h1 := relabelSign_insert (f := f) (v := a) (u := insert b {v}) (by simp [hab, hav]) hinj
  rw [image_insert, image_singleton, insert_eq (f b), insert_eq b,
    shuffleSign_union_left (s := ({f b} : Finset ℕ)) (by simp [hf hb hv hbv]),
    shuffleSign_union_left (s := ({b} : Finset ℕ)) (by simp [hbv]), ← insert_eq] at h1
  rw [hε (hf ha hb hab), hε hab, shuffleSign_insert_right (by simp [hf ha hb hab]),
    shuffleSign_insert_right (by simp [hab]), ← h.relabelSign_pair hv hb hbv]
  rcases Int.units_eq_one_or (shuffleSign {f v} {f b}) with e | e <;>
    rcases Int.units_eq_one_or (relabelSign f (insert b {v})) with e' | e' <;>
    rcases Int.units_eq_one_or (shuffleSign {f v} {f a}) with e'' | e'' <;>
    rcases Int.units_eq_one_or (shuffleSign {f b} {f a}) with e''' | e''' <;>
    simp_all [mul_comm, neg_eq_iff_eq_neg]

/-- A turn in `Q` at a point of `P` comes from one in `P`. -/
theorem exists_isTurn {p : LineCell P} {a b : ℕ} (hab : IsTurn (h.lineCell p) a b) :
    ∃ a₀ b₀, a₀ ∈ P.vertices ∧ b₀ ∈ P.vertices ∧ f a₀ = a ∧ f b₀ = b ∧ IsTurn p a₀ b₀ := by
  obtain ⟨v, hv, hpv⟩ := exists_cell_eq_singleton p
  have hc : (h.lineCell p).cell = {f v} := by
    show p.cell.image f = _
    rw [hpv, image_singleton]
  obtain ⟨hne, ha, hb, hsome, hsign⟩ := hab
  rw [hc] at ha hb hsome hsign
  obtain ⟨s, hs, e⟩ := h.exists_preimage _ hsome v hv (by simp)
  obtain ⟨a₀, ha₀, rfl⟩ := mem_image.1 (e.symm ▸ mem_insert_self a _ : a ∈ s.image f)
  obtain ⟨b₀, hb₀, rfl⟩ :=
    mem_image.1 (e.symm ▸ mem_insert_of_mem (mem_insert_self b _) : b ∈ s.image f)
  have haV := mem_vertices_of_mem hs ha₀
  have hbV := mem_vertices_of_mem hs hb₀
  have hab₀ : a₀ ≠ b₀ := fun e => hne (congrArg f e)
  have hav : a₀ ≠ v := fun e => ha (by rw [e]; exact mem_singleton_self _)
  have hbv : b₀ ≠ v := fun e => hb (by rw [e]; exact mem_singleton_self _)
  have hsv : s = insert a₀ (insert b₀ {v}) := by
    refine h.image_inj (coe_subset_vertices hs) (by simp [Set.insert_subset_iff, haV, hbV, hv]) ?_
    rw [e, image_insert, image_insert, image_singleton]
  subst hsv
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  have htop : P.IsTop (insert a₀ (insert b₀ {v})) := ⟨x, hx, by
    have h3 : (insert a₀ (insert b₀ ({v} : Finset ℕ))).card = 3 :=
      card_eq_three.2 ⟨a₀, b₀, v, hab₀, hav, hbv, rfl⟩
    have := P.card_le hx
    have := x.1.is_le
    omega⟩
  refine ⟨a₀, b₀, haV, hbV, rfl, rfl, hab₀, by simp [hpv, hav], by simp [hpv, hbv],
    by rw [hpv]; exact hs, ?_⟩
  rw [← e, ← image_singleton (f := f), h.orient_image _ htop,
    h.orient_image _ ⟨_, hpv ▸ p.label_eq, hpv ▸ p.card_eq⟩, image_singleton,
    relabelSign_singleton, mul_one] at hsign
  have key := h.relabelSign_turn hv haV hbV hab₀ hav hbv
  rw [hpv]
  refine Eq.trans ?_ hsign
  simp only [mul_assoc] at key ⊢
  rw [key]

theorem isNextSheet_of_surfaceCell {p : LineCell P} {t t' : SurfaceCell P}
    (ht : p.cell ⊆ t.cell) (ht' : p.cell ⊆ t'.cell)
    (hn : IsNextSheet (h.lineCell p) (h.surfaceCell t) (h.surfaceCell t')) :
    IsNextSheet p t t' := by
  obtain ⟨-, -, a, b, r, ha, hb, hpath, hturn⟩ := hn
  obtain ⟨r₀, b₀, hr₀, hb₀, rfl, rfl, hturn₀⟩ := h.exists_isTurn hturn
  have hins : ∀ x ∈ P.vertices, ∀ s : SurfaceCell P,
      insert (f x) (p.cell.image f) = s.cell.image f → insert x p.cell = s.cell := by
    intro x hx s e
    refine h.image_inj ?_ (coe_subset_vertices s.mem_faces) (by rw [image_insert]; exact e)
    rw [coe_insert, Set.insert_subset_iff]
    exact ⟨hx, coe_subset_vertices p.mem_faces⟩
  obtain ⟨a₀, ha₀, rfl⟩ := mem_image.1
    (show a ∈ t.cell.image f from
      (show insert a (p.cell.image f) = t.cell.image f from ha) ▸ mem_insert_self a _)
  have ha₀V := mem_vertices_of_mem t.mem_faces ha₀
  refine ⟨ht, ht', a₀, b₀, r₀, hins a₀ ha₀V t ha, hins b₀ hb₀ t' hb, ?_, hturn₀⟩
  have key : ∀ x, Relation.ReflTransGen
      (fun a b => IsTurn (h.lineCell p) a b ∧
        ∀ s : SurfaceCell Q, s.cell ≠ insert b (h.lineCell p).cell) (f a₀) x →
      ∃ x₀ ∈ P.vertices, f x₀ = x ∧ Relation.ReflTransGen
        (fun a b => IsTurn p a b ∧ ∀ s : SurfaceCell P, s.cell ≠ insert b p.cell) a₀ x₀ := by
    intro x hx
    induction hx with
    | refl => exact ⟨a₀, ha₀V, rfl, Relation.ReflTransGen.refl⟩
    | tail _ hstep ih =>
      obtain ⟨y₀, hy₀, rfl, hy⟩ := ih
      obtain ⟨c₀, d₀, hc₀, hd₀, hc, rfl, hturn'⟩ := h.exists_isTurn hstep.1
      obtain rfl := h.injOn hc₀ hy₀ hc
      exact ⟨d₀, hd₀, rfl, hy.tail ⟨hturn', fun s hs => hstep.2 (h.surfaceCell s)
        ((congrArg (Finset.image f) hs).trans (image_insert _ _ _))⟩⟩
  obtain ⟨x₀, hx₀, e, hx⟩ := key _ hpath
  rwa [← h.injOn hx₀ hr₀ e]

/-- A numbering of the sheets moved along. -/
def markingMap {p : LineCell P} (m : Marking p) : Marking (h.lineCell p) :=
  ⟨(h.sheetEquiv p).symm.trans m.number, fun t => by
    obtain ⟨t, rfl⟩ := (h.sheetEquiv p).surjective t
    change p.label.sheet (m.number ((h.sheetEquiv p).symm (h.sheetEquiv p t))) = _
    rw [Equiv.symm_apply_apply]
    refine (m.sheet_eq t).trans ?_
    rw [← h.sheetSign_surfaceCell p t.1 t.2]
    rfl, fun t t' hn => by
    obtain ⟨t, rfl⟩ := (h.sheetEquiv p).surjective t
    obtain ⟨t', rfl⟩ := (h.sheetEquiv p).surjective t'
    change m.number ((h.sheetEquiv p).symm (h.sheetEquiv p t')) =
      finRotate _ (m.number ((h.sheetEquiv p).symm (h.sheetEquiv p t)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact m.next_eq t t' (h.isNextSheet_of_surfaceCell t.2 t'.2 hn)⟩

/-- The numbering in the surface of a sheet of the part is that in the part. -/
theorem number_markingMap {p : LineCell P} (m : Marking p)
    (t : {t : SurfaceCell P // p.cell ⊆ t.cell})
    (t' : {t : SurfaceCell Q // (h.lineCell p).cell ⊆ t.cell})
    (ht : t'.1.cell = t.1.cell.image f) :
    (h.markingMap m).number t' = m.number t := by
  obtain rfl : t' = h.sheetEquiv p t := Subtype.ext (SurfaceCell.ext_cell ht)
  exact congrArg m.number ((h.sheetEquiv p).symm_apply_apply t)

end IsPartAlong

end DefectTQFT

end
