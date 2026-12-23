/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.Map
import Canon.Lemmas.DefectTQFT.TrivialRT.Coordinates
import Canon.Lemmas.DefectTQFT.TrivialRT.SlotSum

/-!
# Renamings of the strata of dimension at most two

A renaming of vertices may carry the simplices of surfaces, lines and points of one decorated
complex onto those of another, with labels and orientations; then their cells correspond.

## Main definitions

* `DefectTQFT.SameStrata K K' f`: the renaming `f` carries these strata onto each other.
* `DefectTQFT.SameStrata.Corresponds`: the decorations correspond along it.

## Main results

* `DefectTQFT.SameStrata.surfaceMap_bijective`, `DefectTQFT.SameStrata.lineMap_bijective`: the
  cells correspond.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k]

theorem SurfaceCell.isTop {A : StratifiedComplex (trivialRTLabel k) 0} (t : SurfaceCell A) :
    A.IsTop t.cell :=
  ⟨_, t.label_eq, t.card_eq⟩

theorem LineCell.isTop {A : StratifiedComplex (trivialRTLabel k) 0} (e : LineCell A) :
    A.IsTop e.cell :=
  ⟨_, e.label_eq, e.card_eq⟩

/-- There are finitely many vertices inside surfaces. -/
instance finite_surfaceVertex {A : StratifiedComplex (trivialRTLabel k) 0} :
    Finite (SurfaceVertex A) :=
  haveI : Finite {s // (A.label s).isSome} := A.finite_faces.to_subtype
  Finite.of_injective (fun z : SurfaceVertex A => (⟨{z.1.1}, by simp [z.2]⟩ :
    {s // (A.label s).isSome})) fun ⟨⟨v, x⟩, hz⟩ ⟨⟨v', x'⟩, hz'⟩ h => by
      obtain rfl : v = v' := singleton_injective (congrArg Subtype.val h)
      cases hz.symm.trans hz'
      rfl

theorem image_erase_of_mem {g : ℕ → ℕ} {s : Finset ℕ} {v : ℕ} (hg : Set.InjOn g s) (hv : v ∈ s) :
    (s.erase v).image g = (s.image g).erase (g v) := by
  ext a
  simp only [mem_image, mem_erase]
  constructor
  · rintro ⟨b, ⟨hb, hbs⟩, rfl⟩
    exact ⟨fun hh => hb (hg hbs hv hh), b, hbs, rfl⟩
  · rintro ⟨hne, b, hb, rfl⟩
    exact ⟨b, ⟨fun hh => hne (hh ▸ rfl), hb⟩, rfl⟩

/-- The renaming `f` carries the simplices of surfaces, lines and points of `K` onto those of
`K'`, with labels and orientations. -/
structure SameStrata (K K' : StratifiedComplex (trivialRTLabel k) 0) (f : ℕ → ℕ) : Prop where
  injOn : Set.InjOn f K.vertices
  label_image : ∀ s i x, i ≠ 3 → K.label s = some ⟨i, x⟩ → K'.label (s.image f) = some ⟨i, x⟩
  exists_preimage : ∀ s' i x, i ≠ 3 → K'.label s' = some ⟨i, x⟩ →
    ∃ s, K.label s = some ⟨i, x⟩ ∧ s.image f = s'
  orient_image : ∀ s i x, i ≠ 3 → K.label s = some ⟨i, x⟩ → s.card = (i : ℕ) + 1 →
    K'.orient (s.image f) = K.orient s * relabelSign f s

variable {K K' : StratifiedComplex (trivialRTLabel k) 0} {f : ℕ → ℕ}

theorem SurfaceCell.mem_faces {c : ℕ} {O : StratifiedComplex (trivialRTLabel k) c}
    (t : SurfaceCell O) : t.cell ∈ O.faces :=
  StratifiedComplex.mem_faces.2 (by rw [t.label_eq]; rfl)

theorem LineCell.mem_faces {c : ℕ} {O : StratifiedComplex (trivialRTLabel k) c}
    (e : LineCell O) : e.cell ∈ O.faces :=
  StratifiedComplex.mem_faces.2 (by rw [e.label_eq]; rfl)

namespace SameStrata

open GraphChoices

variable (h : SameStrata K K' f)

include h in
theorem card_image {s : Finset ℕ} (hs : s ∈ K.faces) : (s.image f).card = s.card :=
  card_image_of_injOn (h.injOn.mono fun _ hv => StratifiedComplex.mem_vertices_of_mem hs hv)

include h in
theorem subset_iff {s t : Finset ℕ} (hs : (s : Set ℕ) ⊆ K.vertices) (ht : t ∈ K.faces) :
    s.image f ⊆ t.image f ↔ s ⊆ t :=
  ⟨fun hst v hv => by
    obtain ⟨w, hw, hwv⟩ := mem_image.1 (hst (mem_image_of_mem f hv))
    exact h.injOn (StratifiedComplex.mem_vertices_of_mem ht hw) (hs hv) hwv ▸ hw,
    image_subset_image⟩

/-- The triangle of a surface in the second complex. -/
def surfaceMap (t : SurfaceCell K) : SurfaceCell K' :=
  SurfaceCell.mk (t.cell.image f) t.label (h.label_image _ 2 _ (by decide) t.label_eq)
    (by rw [h.card_image t.mem_faces]; exact t.card_eq)

/-- The edge of a line in the second complex. -/
def lineMap (e : LineCell K) : LineCell K' :=
  LineCell.mk (e.cell.image f) e.label (h.label_image _ 1 _ (by decide) e.label_eq)
    (by rw [h.card_image e.mem_faces]; exact e.card_eq)

theorem surfaceMap_bijective : Function.Bijective h.surfaceMap := by
  refine ⟨fun t t' he => SurfaceCell.ext_cell ?_, fun t' => ?_⟩
  · have he' : t.cell.image f = t'.cell.image f := congrArg SurfaceCell.cell he
    exact subset_antisymm
      ((h.subset_iff (fun v hv => StratifiedComplex.mem_vertices_of_mem t.mem_faces hv)
        t'.mem_faces).1 he'.subset)
      ((h.subset_iff (fun v hv => StratifiedComplex.mem_vertices_of_mem t'.mem_faces hv)
        t.mem_faces).1 he'.symm.subset)
  · obtain ⟨s, hs, hst⟩ := h.exists_preimage _ 2 _ (by decide) t'.label_eq
    refine ⟨SurfaceCell.mk s t'.label hs ?_, SurfaceCell.ext_cell hst⟩
    rw [← h.card_image (s := s) (StratifiedComplex.mem_faces.2 (by rw [hs]; rfl)), hst]
    exact t'.card_eq

theorem lineMap_bijective : Function.Bijective h.lineMap := by
  refine ⟨fun e e' he => LineCell.ext_cell ?_, fun e' => ?_⟩
  · have he' : e.cell.image f = e'.cell.image f := congrArg LineCell.cell he
    exact subset_antisymm
      ((h.subset_iff (fun v hv => StratifiedComplex.mem_vertices_of_mem e.mem_faces hv)
        e'.mem_faces).1 he'.subset)
      ((h.subset_iff (fun v hv => StratifiedComplex.mem_vertices_of_mem e'.mem_faces hv)
        e.mem_faces).1 he'.symm.subset)
  · obtain ⟨s, hs, hst⟩ := h.exists_preimage _ 1 _ (by decide) e'.label_eq
    refine ⟨LineCell.mk s e'.label hs ?_, LineCell.ext_cell hst⟩
    rw [← h.card_image (s := s) (StratifiedComplex.mem_faces.2 (by rw [hs]; rfl)), hst]
    exact e'.card_eq

variable {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ}

theorem isHead_map (e : LineCell K) {v : ℕ} (hv : v ∈ e.cell) :
    IsHead (h.lineMap e) (f v) ↔ IsHead e v := by
  have hc : e.cell.card = 2 := e.card_eq
  obtain ⟨a, b, hab, he⟩ := card_eq_two.1 hc
  have hfab : f a ≠ f b := fun hh => hab (h.injOn
    (StratifiedComplex.mem_vertices_of_mem e.mem_faces (by simp [he]))
    (StratifiedComplex.mem_vertices_of_mem e.mem_faces (by simp [he])) hh)
  have ho : K'.orient (h.lineMap e).cell = K.orient e.cell * relabelSign f e.cell :=
    h.orient_image _ 1 _ (by decide) e.label_eq hc
  have hs : relabelSign f e.cell = if (a < b ↔ f a < f b) then 1 else -1 := by
    rw [he]
    rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hfab with h2 | h2 <;>
      simp [relabelSign, filter_insert, filter_singleton, h1, h2, h1.not_gt, h2.not_gt,
        Finset.product_eq_biUnion, biUnion_insert]
  rcases Int.units_eq_one_or (K.orient e.cell) with ho' | ho' <;>
    rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hfab with h2 | h2 <;>
    rcases mem_insert.1 (he ▸ hv : v ∈ ({a, b} : Finset ℕ)) with hva | hva <;>
    first
      | (subst hva
         simp_all [IsHead, lineMap, h1.le, h2.le, h1.not_ge, h2.not_ge, h1.not_gt, h2.not_gt])
      | (obtain rfl := mem_singleton.1 hva
         simp_all [IsHead, lineMap, h1.le, h2.le, h1.not_ge, h2.not_ge, h1.not_gt, h2.not_gt])

/-- The listing of the vertices of the image of a triangle is a permutation of that of the
triangle, with the sorting sign. -/
theorem exists_perm_triangle (t : SurfaceCell K) :
    ∃ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = relabelSign f t.cell ∧
      ∀ i, (h.surfaceMap t).cell.orderEmbOfFin (h.surfaceMap t).card_eq i =
        f (t.cell.orderEmbOfFin t.card_eq (σ i)) := by
  have h3 : t.cell.card = 3 := t.card_eq
  have hinj : Set.InjOn f t.cell :=
    h.injOn.mono fun v hv => StratifiedComplex.mem_vertices_of_mem t.mem_faces hv
  have h3' : (t.cell.image f).card = 3 := (h.card_image t.mem_faces).trans h3
  have hex : ∀ i, ∃ j, (t.cell.image f).orderEmbOfFin h3' j = f (t.cell.orderEmbOfFin h3 i) :=
    fun i => Set.mem_range.1 (by
      rw [range_orderEmbOfFin]
      exact mem_image_of_mem f (orderEmbOfFin_mem _ _ i))
  choose e he using hex
  have hinj' : Function.Injective e := fun a b hab => (t.cell.orderEmbOfFin h3).injective
    (hinj (orderEmbOfFin_mem _ _ a) (orderEmbOfFin_mem _ _ b) (by rw [← he, ← he, hab]))
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective e (Finite.injective_iff_bijective.1 hinj')
  refine ⟨σ⁻¹, ?_, fun i => ?_⟩
  · rw [Equiv.Perm.sign_inv, sign_eq_neg_one_pow_card_inversions, relabelSign]
    congr 1
    refine card_bij (fun p _ => (t.cell.orderEmbOfFin h3 p.1, t.cell.orderEmbOfFin h3 p.2))
      (fun p hp => ?_) (fun p _ q _ hpq => by simpa [Prod.ext_iff] using hpq) fun p hp => ?_
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
      refine mem_filter.2 ⟨mem_product.2 ⟨orderEmbOfFin_mem _ _ _, orderEmbOfFin_mem _ _ _⟩,
        (t.cell.orderEmbOfFin h3).lt_iff_lt.2 h1, ?_⟩
      rw [← he, ← he]
      exact ((t.cell.image f).orderEmbOfFin h3').lt_iff_lt.2 h2
    · obtain ⟨hpq, h1, h2⟩ := mem_filter.1 hp
      obtain ⟨ha, hb⟩ := mem_product.1 hpq
      obtain ⟨a, ha'⟩ : ∃ a, t.cell.orderEmbOfFin h3 a = p.1 :=
        Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact ha)
      obtain ⟨b, hb'⟩ : ∃ b, t.cell.orderEmbOfFin h3 b = p.2 :=
        Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hb)
      refine ⟨(a, b), mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, Prod.ext ha' hb'⟩
      · rw [← (t.cell.orderEmbOfFin h3).lt_iff_lt]
        simpa [ha', hb'] using h1
      · refine ((t.cell.image f).orderEmbOfFin h3').lt_iff_lt.1 ?_
        rw [show σ b = e b from rfl, show σ a = e a from rfl, he, he, ha', hb']
        exact h2
  · refine ((he (σ⁻¹ i)).symm.trans ?_).symm
    rw [show e (σ⁻¹ i) = i from σ.apply_symm_apply i]
    rfl

variable (d : GraphChoices K) (d' : GraphChoices K')

/-- The image of a vertex inside a surface. -/
def surfaceVertexMap (z : SurfaceVertex K) : SurfaceVertex K' :=
  ⟨(f z.1.1, z.1.2), (image_singleton f z.1.1) ▸ h.label_image _ 2 _ (by decide) z.2⟩

/-- The image of a point. -/
def pointVertexMap (z : PointVertex K) : PointVertex K' :=
  ⟨(f z.1.1, z.1.2), (image_singleton f z.1.1) ▸ h.label_image _ 0 _ (by decide) z.2⟩

theorem labelVertexMap_bijective {i : Fin 4} (hi : i ≠ 3) :
    Function.Bijective fun z : {p : ℕ × trivialRTLabel k i // K.label {p.1} = some ⟨i, p.2⟩} =>
      (⟨(f z.1.1, z.1.2), (image_singleton f z.1.1) ▸ h.label_image _ i _ hi z.2⟩ :
        {p : ℕ × trivialRTLabel k i // K'.label {p.1} = some ⟨i, p.2⟩}) := by
  refine ⟨fun ⟨⟨v, x⟩, hz⟩ ⟨⟨v', x'⟩, hz'⟩ hh => ?_, fun ⟨⟨v', x⟩, hz'⟩ => ?_⟩
  · simp only [Subtype.mk.injEq, Prod.mk.injEq] at hh
    have hv : ∀ {v x}, K.label {v} = some ⟨i, x⟩ → v ∈ K.vertices := fun {v x} hz =>
      StratifiedComplex.mem_faces.2 (by rw [hz]; rfl)
    obtain rfl := h.injOn (hv hz) (hv hz') hh.1
    obtain rfl := hh.2
    rfl
  · obtain ⟨s, hs, hsv⟩ := h.exists_preimage _ i _ hi hz'
    have hsf : s ∈ K.faces := StratifiedComplex.mem_faces.2 (by rw [hs]; rfl)
    obtain ⟨v, rfl⟩ : ∃ v, s = {v} := card_eq_one.1 (by
      rw [← h.card_image hsf, hsv, card_singleton])
    rw [image_singleton, singleton_inj] at hsv
    exact ⟨⟨(v, x), hs⟩, Subtype.ext (Prod.ext hsv rfl)⟩

theorem surfaceVertexMap_bijective : Function.Bijective h.surfaceVertexMap :=
  h.labelVertexMap_bijective (i := 2) (by decide)

theorem pointVertexMap_bijective : Function.Bijective h.pointVertexMap :=
  h.labelVertexMap_bijective (i := 0) (by decide)

/-- The decorations correspond under the renaming. -/
structure Corresponds : Prop where
  number : ∀ (e : LineCell K) (t : {t : SurfaceCell K // e.cell ⊆ t.cell}),
    ((d'.marking (h.lineMap e)).number ⟨h.surfaceMap t.1, image_subset_image t.2⟩ : ℕ) =
      (d.marking e).number t
  turn : ∀ (e : LineCell K), ∀ v ∈ e.cell, d'.turn (h.lineMap e) (f v) = d.turn e v
  anchor : ∀ z, d'.anchor (h.surfaceVertexMap z) = h.surfaceMap (d.anchor z)
  mapsTo : ∀ (z : PointVertex K) (s : Finset ℕ), s ⊆ K.vertexFinset →
    ∀ p : Finset ℕ,
      (d'.pointIso (h.pointVertexMap z)).MapsTo (s.image f) p ↔ (d.pointIso z).MapsTo s p

variable {d d'} (hd : h.Corresponds d d')
  (hM : ∀ s ∈ M.faces, s.image fi ∈ K.faces) (hN : ∀ s ∈ N.faces, s.image fo ∈ K.faces)

theorem eulerPow_comm (σ : SurfaceLabel k) (n : ℤ) (a : σ.carrier) :
    eulerPow σ n * a = a * eulerPow σ n :=
  (Subalgebra.mem_center_iff.1
    ((σ.euler ^ n : (Subalgebra.center k σ.carrier)ˣ) : Subalgebra.center k σ.carrier).2 a).symm

variable (a : ∀ a : Flag K', Fin a.1.label.rank)
  (x : ∀ i : Incidence K', Fin i.1.label.rank)

/-- An edge inside a surface with its two triangles, ordered by their third vertices. -/
abbrev EdgePair (K : StratifiedComplex (trivialRTLabel k) 0) :=
  {q : SurfaceCell K × SurfaceCell K × Finset ℕ //
    q.2.2.card = 2 ∧ q.2.2 ⊆ q.1.cell ∧ q.2.2 ⊆ q.2.1.cell ∧
      (∃ σ, K.label q.2.2 = some ⟨2, σ⟩) ∧
      (q.1.cell \ q.2.2).sum id < (q.2.1.cell \ q.2.2).sum id}

/-- A triangle is determined by an edge of it and the third vertex. -/
theorem cell_eq_of_sum_sdiff_eq {t t' : SurfaceCell K} {e : Finset ℕ} (he : e.card = 2)
    (ht : e ⊆ t.cell) (ht' : e ⊆ t'.cell)
    (hsum : (t.cell \ e).sum id = (t'.cell \ e).sum id) : t = t' := by
  obtain ⟨c, hc⟩ : ∃ c, t.cell \ e = {c} := card_eq_one.1 (by
    rw [card_sdiff_of_subset ht, he, show t.cell.card = 3 from t.card_eq])
  obtain ⟨c', hc'⟩ : ∃ c', t'.cell \ e = {c'} := card_eq_one.1 (by
    rw [card_sdiff_of_subset ht', he, show t'.cell.card = 3 from t'.card_eq])
  rw [hc, hc', sum_singleton, sum_singleton] at hsum
  refine SurfaceCell.ext_cell ?_
  rw [← union_sdiff_of_subset ht, ← union_sdiff_of_subset ht', hc, hc']
  exact congrArg (fun a => e ∪ {a}) hsum

end SameStrata

end DefectTQFT
