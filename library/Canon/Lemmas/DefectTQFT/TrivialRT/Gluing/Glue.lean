/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.EndLines

/-!
# Decorations glued along a common end

If a complex is split into two parts that share the image of a surface, an outgoing end of the
first and an incoming one of the second, decorations of the parts that mark this surface equally
give a decoration of the whole.

## Main definitions

* `DefectTQFT.IsGluing A B K M C P fi g fo`: the complex `K` is `A` and `B` glued along `C`.

## Main results

* `DefectTQFT.IsGluing.exists_decoration`: the glued choices are a decoration.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k]

/-- A decoration does not see the end maps off the vertices of the ends. -/
theorem Decoration.exists_congr {K : StratifiedComplex (trivialRTLabel k) 0}
    {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo fi' fo' : ℕ → ℕ}
    {μ : ObjectMarking M} {ν : ObjectMarking N} (d : Decoration K fi fo μ ν)
    (hi : Set.EqOn fi fi' M.vertices) (ho : Set.EqOn fo fo' N.vertices) :
    ∃ d' : Decoration K fi' fo' μ ν, d'.1 = d.1 := by
  have key : ∀ {O : StratifiedComplex (trivialRTLabel k) 1} {g g' : ℕ → ℕ},
      Set.EqOn g g' O.vertices → ∀ s ∈ O.faces, s.image g = s.image g' := fun hg s hs =>
    image_congr fun v hv => hg (mem_vertices_of_mem hs hv)
  refine ⟨⟨d.1, d.turn_isSymmetry, d.anchor_mem, fun v x hv hi' ho' => ?_, fun e p v t t₀ t₁ hp =>
    ?_, fun e p v t t₀ t₁ hp => ?_, d.2.2.2.2.2.2⟩, rfl⟩
  · refine d.2.2.2.1 v x hv ?_ ?_
    · rintro ⟨s, hs, hsv⟩
      exact hi' ⟨s, hs, (key hi s hs).symm.trans hsv⟩
    · rintro ⟨s, hs, hsv⟩
      exact ho' ⟨s, hs, (key ho s hs).symm.trans hsv⟩
  · rw [← key hi _ p.mem_faces] at hp
    rw [← key hi _ (SurfaceCell.mem_faces t₀.1)]
    exact d.2.2.2.2.1 e p v t t₀ t₁ hp
  · rw [← key ho _ p.mem_faces] at hp
    rw [← key ho _ (SurfaceCell.mem_faces t₀.1)]
    exact d.2.2.2.2.2.1 e p v t t₀ t₁ hp

/-- The complex `K` is split into `A` and `B`, which share the image under `g` of the surface `C`:
the outgoing end of `A`, whose incoming one is `M`, and the incoming end of `B`, whose outgoing
one is `P`. -/
structure IsGluing (A B K : StratifiedComplex (trivialRTLabel k) 0)
    (M C P : StratifiedComplex (trivialRTLabel k) 1) (fi g fo : ℕ → ℕ) : Prop
    extends IsSplitComplex A B K where
  exists_common : ∀ s ∈ A.faces, s ∈ B.faces → ∃ t ∈ C.faces, t.image g = s
  label_mid_left : ∀ t ∈ C.faces, A.label (t.image g) = C.label t
  label_mid_right : ∀ t ∈ C.faces, B.label (t.image g) = C.label t
  injOn_mid : Set.InjOn g C.vertices
  in_mem : ∀ v ∈ M.vertices, fi v ∈ A.vertices ∧ fi v ∉ B.vertices
  out_mem : ∀ v ∈ P.vertices, fo v ∈ B.vertices ∧ fo v ∉ A.vertices
  cone_left : ∀ v ∈ C.vertices, EquivalentRel (C.link v).faces
    (A.link (g v), g) (C.endCone v 1, (· + 1))
  cone_right : ∀ v ∈ C.vertices, EquivalentRel (C.link v).faces
    (B.link (g v), g) (C.endCone v (-1), (· + 1))
  exists_edge : ∀ (a : ℕ) (σ : SurfaceLabel k), C.label {a} = some ⟨2, σ⟩ →
    ∃ w, w ≠ a ∧ C.label {a, w} = some ⟨2, σ⟩

namespace IsGluing

variable {A B K : StratifiedComplex (trivialRTLabel k) 0}
  {M C P : StratifiedComplex (trivialRTLabel k) 1} {fi g fo : ℕ → ℕ}
  (h : IsGluing A B K M C P fi g fo) {μ : ObjectMarking M} {ν : ObjectMarking C}
  {π : ObjectMarking P} (d : Decoration A fi g μ ν) (d' : Decoration B g fo ν π)

include h in
/-- A simplex of both parts at a vertex of the common surface comes from one there. -/
theorem exists_common_at {v a : ℕ} (ha : a ∈ C.vertices) (hav : g a = v) {s : Finset ℕ}
    (hvs : v ∈ s) (hA : s ∈ A.faces) (hB : s ∈ B.faces) :
    ∃ t ∈ C.faces, t.image g = s ∧ a ∈ t ∧ t.card = s.card := by
  obtain ⟨t, ht, rfl⟩ := h.exists_common s hA hB
  obtain ⟨b, hb, hbv⟩ := mem_image.1 hvs
  refine ⟨t, ht, rfl, ?_, (card_image_of_injOn (h.injOn_mid.mono fun w hw =>
    mem_vertices_of_mem ht hw)).symm⟩
  rwa [← h.injOn_mid (mem_vertices_of_mem ht hb) ha (hbv.trans hav.symm)]

include h in
/-- A vertex of both parts is one of the common surface. -/
theorem exists_of_mem_both {v : ℕ} (hA : v ∈ A.vertices) (hB : v ∈ B.vertices) :
    ∃ a ∈ C.vertices, g a = v := by
  obtain ⟨t, ht, htv⟩ := h.exists_common {v} hA hB
  obtain ⟨a, ha⟩ := nonempty_of_mem_faces ht
  exact ⟨a, mem_vertices_of_mem ht ha, mem_singleton.1 (htv ▸ mem_image_of_mem g ha)⟩

include h in
theorem mid_mem {a : ℕ} (ha : a ∈ C.vertices) : g a ∈ A.vertices ∧ g a ∈ B.vertices := by
  have key : ∀ X : StratifiedComplex (trivialRTLabel k) 0,
      X.label (({a} : Finset ℕ).image g) = C.label {a} → g a ∈ X.vertices := fun X hX =>
    mem_faces.2 (by rw [← image_singleton g a, hX]; exact ha)
  exact ⟨key A (h.label_mid_left _ ha), key B (h.label_mid_right _ ha)⟩

/-- The glued choices. -/
abbrev choices : GraphChoices K := h.toIsSplitComplex.glue d.1 d'.1

/-- The triangle `t` of the whole reaches, within its part near the vertex `v`, the triangle of
the edge `s` of the common surface. -/
def Reaches (v : ℕ) (t : SurfaceCell K) (s : SurfaceCell C) : Prop :=
  (∃ t₀ t₁ : SurfaceCell A, h.surfaceCell t₀ = t ∧ SurfaceJoined A {v} t₀ t₁ ∧
      s.cell.image g ⊆ t₁.cell) ∨
    ∃ t₀ t₁ : SurfaceCell B, h.symm.surfaceCell t₀ = t ∧ SurfaceJoined B {v} t₀ t₁ ∧
      s.cell.image g ⊆ t₁.cell

include d d' in
theorem Reaches.eq {p : LineCell C} {a : ℕ} (hp : p.cell = {a}) {t : SurfaceCell K}
    {s s' : {t : SurfaceCell C // p.cell ⊆ t.cell}} (hs : h.Reaches (g a) t s.1)
    (hs' : h.Reaches (g a) t s'.1) : s = s' := by
  rcases hs with ⟨t₀, t₁, rfl, hj, hsub⟩ | ⟨t₀, t₁, rfl, hj, hsub⟩ <;>
    rcases hs' with ⟨t₀', t₁', ht', hj', hsub'⟩ | ⟨t₀', t₁', ht', hj', hsub'⟩
  · obtain rfl := h.surfaceCell_injective ht'
    exact eq_of_joined_of_end h.cone_left h.exists_edge d.1 d.2.2.2.2.2.1 hp hsub hsub'
      (hj.symm.trans hj')
  · exact absurd (h.surfaceCell_bijective.1 (a₁ := .inl t₀) (a₂ := .inr t₀') ht'.symm) (by simp)
  · exact absurd (h.surfaceCell_bijective.1 (a₁ := .inl t₀') (a₂ := .inr t₀) ht') (by simp)
  · obtain rfl := h.symm.surfaceCell_injective ht'
    exact eq_of_joined_of_end h.cone_right h.exists_edge d'.1 d'.2.2.2.2.1 hp hsub hsub'
      (hj.symm.trans hj')

include d d' in
/-- Triangles joined near a point of the common surface reach the same edge of it. -/
theorem Reaches.of_joined {p : LineCell C} {a : ℕ} (hp : p.cell = {a}) {t t' : SurfaceCell K}
    (hj : SurfaceJoined K {g a} t t') {s : {t : SurfaceCell C // p.cell ⊆ t.cell}}
    (hs : h.Reaches (g a) t s.1) : h.Reaches (g a) t' s.1 := by
  induction hj with
  | refl => exact hs
  | @tail b c _ hbc ih =>
    obtain ⟨f, σ, hvf, hfb, hfc, hfc2, hf⟩ := hbc
    have hfne : f.Nonempty := ⟨g a, singleton_subset_iff.1 hvf⟩
    have haC : a ∈ C.vertices := mem_vertices_of_mem p.mem_faces (hp ▸ mem_singleton_self a)
    have common : ∀ t₀ : SurfaceCell A, ∀ t₁ : SurfaceCell B, f ⊆ t₀.cell → f ⊆ t₁.cell →
        ∃ s' : {t : SurfaceCell C // p.cell ⊆ t.cell}, s'.1.cell.image g = f := by
      intro t₀ t₁ h₀ h₁
      have hfA := A.isSome_of_subset t₀.mem_faces h₀ hfne
      obtain ⟨r, hr, hrf, har, hrc⟩ := h.exists_common_at haC rfl (singleton_subset_iff.1 hvf) hfA
        (B.isSome_of_subset t₁.mem_faces h₁ hfne)
      refine ⟨⟨SurfaceCell.mk r σ ?_ (by omega), hp ▸ singleton_subset_iff.2 har⟩, hrf⟩
      rw [← h.label_mid_left r hr, hrf, ← h.sub_left.label_eq f hfA, hf]
    rcases ih with ⟨t₀, t₁, rfl, hj, hsub⟩ | ⟨t₀, t₁, rfl, hj, hsub⟩
    · obtain ⟨c₀ | c₀, rfl⟩ := h.surfaceCell_bijective.2 c
      · refine Or.inl ⟨c₀, t₁, rfl, Relation.ReflTransGen.head ⟨f, σ, hvf, hfc, hfb, hfc2, ?_⟩ hj,
          hsub⟩
        rw [← h.sub_left.label_eq f (A.isSome_of_subset t₀.mem_faces hfb hfne), hf]
      · obtain ⟨s', hs'⟩ := common t₀ c₀ hfb hfc
        obtain rfl : s' = s := Reaches.eq h d d' hp
          (Or.inl ⟨t₀, t₀, rfl, Relation.ReflTransGen.refl, hs'.symm ▸ hfb⟩)
          (Or.inl ⟨t₀, t₁, rfl, hj, hsub⟩)
        exact Or.inr ⟨c₀, c₀, rfl, Relation.ReflTransGen.refl, hs'.symm ▸ hfc⟩
    · obtain ⟨c₀ | c₀, rfl⟩ := h.surfaceCell_bijective.2 c
      · obtain ⟨s', hs'⟩ := common c₀ t₀ hfc hfb
        obtain rfl : s' = s := Reaches.eq h d d' hp
          (Or.inr ⟨t₀, t₀, rfl, Relation.ReflTransGen.refl, hs'.symm ▸ hfb⟩)
          (Or.inr ⟨t₀, t₁, rfl, hj, hsub⟩)
        exact Or.inl ⟨c₀, c₀, rfl, Relation.ReflTransGen.refl, hs'.symm ▸ hfc⟩
      · refine Or.inr ⟨c₀, t₁, rfl, Relation.ReflTransGen.head ⟨f, σ, hvf, hfc, hfb, hfc2, ?_⟩ hj,
          hsub⟩
        rw [← h.sub_right.label_eq f (B.isSome_of_subset t₀.mem_faces hfb hfne), hf]

include d d' in
/-- At a point of the common surface a sheet has the number of the one that it reaches. -/
theorem exists_reaches {p : LineCell C} {a : ℕ} (hp : p.cell = {a}) (e : LineCell K)
    (hae : g a ∈ e.cell) (t : {t : SurfaceCell K // e.cell ⊆ t.cell}) :
    ∃ s : {t : SurfaceCell C // p.cell ⊆ t.cell}, h.Reaches (g a) t.1 s.1 ∧
      (((finRotate _ ^ (h.choices d d').turn e (g a))
        (((h.choices d d').marking e).number t)) : ℕ) = (ν p).number s := by
  obtain ⟨e₀ | e₀, rfl⟩ := h.lineCell_bijective.2 e
  · obtain ⟨t₀, rfl⟩ := (h.sheetEquiv e₀).surjective t
    obtain ⟨s, t₁, hj, hsub, hval⟩ := exists_turn_eq_of_end h.cone_left h.exists_edge d.1
      d.2.2.2.2.2.1 hp e₀ hae t₀
    refine ⟨s, Or.inl ⟨t₀.1, t₁, rfl, hj, hsub⟩, Eq.trans ?_ hval⟩
    change (((finRotate _ ^ (h.choices d d').turn (h.lineCell e₀) (g a))
      (((h.choices d d').marking (h.lineCell e₀)).number ⟨h.surfaceCell t₀.1, t₀.2⟩)) : ℕ) = _
    rw [IsSplitComplex.glue_number, IsSplitComplex.glue_turn]
    rfl
  · obtain ⟨t₀, rfl⟩ := (h.symm.sheetEquiv e₀).surjective t
    obtain ⟨s, t₁, hj, hsub, hval⟩ := exists_turn_eq_of_end h.cone_right h.exists_edge d'.1
      d'.2.2.2.2.1 hp e₀ hae t₀
    refine ⟨s, Or.inr ⟨t₀.1, t₁, rfl, hj, hsub⟩, Eq.trans ?_ hval⟩
    change (((finRotate _ ^ (h.choices d d').turn (h.symm.lineCell e₀) (g a))
      (((h.choices d d').marking (h.symm.lineCell e₀)).number
        ⟨h.symm.surfaceCell t₀.1, t₀.2⟩)) : ℕ) = _
    rw [IsSplitComplex.glue_number_right, IsSplitComplex.glue_turn_right]
    rfl

end IsGluing

namespace IsSplitComplex

variable {A B K : StratifiedComplex (trivialRTLabel k) 0} (h : IsSplitComplex A B K)
  {cA : GraphChoices A} {cB : GraphChoices B}

/-- Away from the second part the glued choices number the sheets as those of the first. -/
theorem exists_turn_of_notMem {v : ℕ} (hv : v ∉ B.vertices) (e : LineCell K) (hve : v ∈ e.cell)
    (t : {t : SurfaceCell K // e.cell ⊆ t.cell}) :
    ∃ (e₀ : LineCell A) (t₀ : {t : SurfaceCell A // e₀.cell ⊆ t.cell}),
      h.lineCell e₀ = e ∧ h.surfaceCell t₀.1 = t.1 ∧
      (((finRotate _ ^ (h.glue cA cB).turn e v) (((h.glue cA cB).marking e).number t)) : ℕ) =
        ((finRotate _ ^ cA.turn e₀ v) ((cA.marking e₀).number t₀)) := by
  obtain ⟨e₀, rfl⟩ := h.exists_lineCell e
    (h.mem_left e.mem_faces (singleton_subset_iff.2 hve) (singleton_nonempty v) hv)
  obtain ⟨t₀, rfl⟩ := (h.sheetEquiv e₀).surjective t
  refine ⟨e₀, t₀, rfl, rfl, ?_⟩
  change (((finRotate _ ^ (h.glue cA cB).turn (h.lineCell e₀) v)
    (((h.glue cA cB).marking (h.lineCell e₀)).number ⟨h.surfaceCell t₀.1, t₀.2⟩)) : ℕ) = _
  rw [IsSplitComplex.glue_number, IsSplitComplex.glue_turn]
  rfl

/-- The same, with the parts exchanged. -/
theorem exists_turn_of_notMem_right {v : ℕ} (hv : v ∉ A.vertices) (e : LineCell K)
    (hve : v ∈ e.cell) (t : {t : SurfaceCell K // e.cell ⊆ t.cell}) :
    ∃ (e₀ : LineCell B) (t₀ : {t : SurfaceCell B // e₀.cell ⊆ t.cell}),
      h.symm.lineCell e₀ = e ∧ h.symm.surfaceCell t₀.1 = t.1 ∧
      (((finRotate _ ^ (h.glue cA cB).turn e v) (((h.glue cA cB).marking e).number t)) : ℕ) =
        ((finRotate _ ^ cB.turn e₀ v) ((cB.marking e₀).number t₀)) := by
  obtain ⟨e₀, rfl⟩ := h.symm.exists_lineCell e
    (h.symm.mem_left e.mem_faces (singleton_subset_iff.2 hve) (singleton_nonempty v) hv)
  obtain ⟨t₀, rfl⟩ := (h.symm.sheetEquiv e₀).surjective t
  refine ⟨e₀, t₀, rfl, rfl, ?_⟩
  change (((finRotate _ ^ (h.glue cA cB).turn (h.symm.lineCell e₀) v)
    (((h.glue cA cB).marking (h.symm.lineCell e₀)).number
      ⟨h.symm.surfaceCell t₀.1, t₀.2⟩)) : ℕ) = _
  rw [IsSplitComplex.glue_number_right, IsSplitComplex.glue_turn_right]
  rfl

/-- The glued choices keep the lists at the rotations. -/
theorem glue_turn_isSymmetry (hA : ∀ e : LineCell A, ∀ v ∈ e.cell, e.label.IsSymmetry (cA.turn e v))
    (hB : ∀ e : LineCell B, ∀ v ∈ e.cell, e.label.IsSymmetry (cB.turn e v)) (e : LineCell K) (v : ℕ)
    (hv : v ∈ e.cell) : e.label.IsSymmetry ((h.glue cA cB).turn e v) := by
  obtain ⟨e₀ | e₀, rfl⟩ := h.lineCell_bijective.2 e
  · simp only [Sum.elim_inl, IsSplitComplex.glue_turn]
    exact hA e₀ v hv
  · simp only [Sum.elim_inr, IsSplitComplex.glue_turn_right]
    exact hB e₀ v hv

/-- The glued choices anchor vertices inside surfaces at triangles there. -/
theorem glue_anchor_mem
    (hA : ∀ z : SurfaceVertex A, z.1.1 ∈ (cA.anchor z).cell ∧ (cA.anchor z).label = z.1.2)
    (hB : ∀ z : SurfaceVertex B, z.1.1 ∈ (cB.anchor z).cell ∧ (cB.anchor z).label = z.1.2)
    (z : SurfaceVertex K) :
    z.1.1 ∈ ((h.glue cA cB).anchor z).cell ∧ ((h.glue cA cB).anchor z).label = z.1.2 := by
  by_cases hz : {z.1.1} ∈ A.faces
  · simp only [GraphChoices.anchor, glue, dif_pos hz]
    exact hA _
  · simp only [GraphChoices.anchor, glue, dif_neg hz]
    exact hB _

/-- The glued choices number the sheets at the points as their labels do. -/
theorem glue_turn_point
    (hA : ∀ (z : PointVertex A) (e : LineCell A) (p : LineCell z.1.2.sphere)
      (t : {t : SurfaceCell A // e.cell ⊆ t.cell})
      (t₀ : {t : SurfaceCell z.1.2.sphere // p.cell ⊆ t.cell}) (u : ℕ),
        e.cell = {z.1.1, u} → (cA.pointIso z).MapsTo {u} p.cell →
        (cA.pointIso z).GermMapsTo u (t.1.cell.erase z.1.1) t₀.1.cell →
        (((finRotate _ ^ cA.turn e z.1.1) ((cA.marking e).number t)) : ℕ) =
          (z.1.2.marking p).number t₀)
    (hB : ∀ (z : PointVertex B) (e : LineCell B) (p : LineCell z.1.2.sphere)
      (t : {t : SurfaceCell B // e.cell ⊆ t.cell})
      (t₀ : {t : SurfaceCell z.1.2.sphere // p.cell ⊆ t.cell}) (u : ℕ),
        e.cell = {z.1.1, u} → (cB.pointIso z).MapsTo {u} p.cell →
        (cB.pointIso z).GermMapsTo u (t.1.cell.erase z.1.1) t₀.1.cell →
        (((finRotate _ ^ cB.turn e z.1.1) ((cB.marking e).number t)) : ℕ) =
          (z.1.2.marking p).number t₀)
    (z : PointVertex K) (e : LineCell K) (p : LineCell z.1.2.sphere)
    (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
    (t₀ : {t : SurfaceCell z.1.2.sphere // p.cell ⊆ t.cell}) (u : ℕ) (he : e.cell = {z.1.1, u})
    (hu : ((h.glue cA cB).pointIso z).MapsTo {u} p.cell)
    (ht : ((h.glue cA cB).pointIso z).GermMapsTo u (t.1.cell.erase z.1.1) t₀.1.cell) :
    (((finRotate _ ^ (h.glue cA cB).turn e z.1.1) (((h.glue cA cB).marking e).number t)) : ℕ) =
      (z.1.2.marking p).number t₀ := by
  have hze : z.1.1 ∈ e.cell := by simp [he]
  have hzK : {z.1.1} ∈ K.faces := mem_faces.2 (by rw [z.2]; rfl)
  by_cases hz : {z.1.1} ∈ A.faces
  · have hzA : A.label {z.1.1} = some ⟨0, z.1.2⟩ := (h.sub_left.label_eq _ hz).symm.trans z.2
    obtain ⟨e₀, t', hee, htt, hval⟩ := h.exists_turn_of_notMem (cA := cA) (cB := cB)
      (h.pointVertex_notMem hzA) e hze t
    subst hee
    rw [← htt] at ht
    exact hval.trans (hA ⟨z.1, hzA⟩ e₀ p t' t₀ u he
      ((h.glue_mapsTo (cA := cA) (cB := cB) ⟨z.1, hzA⟩).1 hu)
      ((h.glue_germMapsTo (cA := cA) (cB := cB) ⟨z.1, hzA⟩).1 ht))
  · have hzB : B.label {z.1.1} = some ⟨0, z.1.2⟩ :=
      (h.sub_right.label_eq _ ((h.cover hzK).resolve_left hz)).symm.trans z.2
    obtain ⟨e₀, t', hee, htt, hval⟩ := h.exists_turn_of_notMem_right (cA := cA) (cB := cB)
      hz e hze t
    subst hee
    rw [← htt] at ht
    exact hval.trans (hB ⟨z.1, hzB⟩ e₀ p t' t₀ u he
      ((h.glue_mapsTo_right (cA := cA) (cB := cB) ⟨z.1, hzB⟩).1 hu)
      ((h.glue_germMapsTo_right (cA := cA) (cB := cB) ⟨z.1, hzB⟩).1 ht))

/-- At a vertex outside of the second part the glued choices agree on joined sheets. -/
theorem glue_turn_line {v : ℕ} (hv : v ∉ B.vertices)
    (hA : ∀ (e e' : LineCell A) (t : {t : SurfaceCell A // e.cell ⊆ t.cell})
      (t' : {t : SurfaceCell A // e'.cell ⊆ t.cell}), v ∈ e.cell → v ∈ e'.cell →
        SurfaceJoined A {v} t.1 t'.1 →
        (((finRotate _ ^ cA.turn e v) ((cA.marking e).number t)) : ℕ) =
          ((finRotate _ ^ cA.turn e' v) ((cA.marking e').number t')))
    (e e' : LineCell K) (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
    (t' : {t : SurfaceCell K // e'.cell ⊆ t.cell}) (he : v ∈ e.cell) (he' : v ∈ e'.cell)
    (hj : SurfaceJoined K {v} t.1 t'.1) :
    (((finRotate _ ^ (h.glue cA cB).turn e v) (((h.glue cA cB).marking e).number t)) : ℕ) =
      ((finRotate _ ^ (h.glue cA cB).turn e' v) (((h.glue cA cB).marking e').number t')) := by
  obtain ⟨e₀, t₀, rfl, htt, hval⟩ := h.exists_turn_of_notMem (cA := cA) (cB := cB) hv e he t
  obtain ⟨e₀', t₀', rfl, htt', hval'⟩ := h.exists_turn_of_notMem (cA := cA) (cB := cB) hv e' he' t'
  rw [← htt] at hj
  obtain ⟨t₁, ht₁, -, hj'⟩ := h.surfaceJoined_of_notMem hv (t₀.2 he) hj
  obtain rfl := h.surfaceCell_injective (ht₁.trans htt'.symm)
  exact hval.trans ((hA e₀ e₀' t₀ t₀' he he' hj').trans hval'.symm)

end IsSplitComplex

namespace IsGluing

variable {A B K : StratifiedComplex (trivialRTLabel k) 0}
  {M C P : StratifiedComplex (trivialRTLabel k) 1} {fi g fo : ℕ → ℕ}
  (h : IsGluing A B K M C P fi g fo) {μ : ObjectMarking M} {ν : ObjectMarking C}
  {π : ObjectMarking P}

/-- The glued choices of two decorations are a decoration of the whole. -/
theorem exists_decoration (d : Decoration A fi g μ ν) (d' : Decoration B g fo ν π) :
    ∃ dU : Decoration K fi fo μ π, dU.1 = h.choices d d' := by
  have notIn : ∀ {v : ℕ}, v ∉ B.vertices →
      {v} ∉ (·.image g) '' C.faces ∧ {v} ∉ (·.image fo) '' P.faces := fun {v} hv => by
    refine ⟨?_, ?_⟩ <;> rintro ⟨s, hs, hsv⟩ <;> obtain ⟨a, ha⟩ := nonempty_of_mem_faces hs <;>
      simp only at hsv
    · exact hv (mem_singleton.1 (hsv ▸ mem_image_of_mem g ha) ▸
        (h.mid_mem (mem_vertices_of_mem hs ha)).2)
    · exact hv (mem_singleton.1 (hsv ▸ mem_image_of_mem fo ha) ▸
        (h.out_mem a (mem_vertices_of_mem hs ha)).1)
  have notOut : ∀ {v : ℕ}, v ∉ A.vertices →
      {v} ∉ (·.image g) '' C.faces ∧ {v} ∉ (·.image fi) '' M.faces := fun {v} hv => by
    refine ⟨?_, ?_⟩ <;> rintro ⟨s, hs, hsv⟩ <;> obtain ⟨a, ha⟩ := nonempty_of_mem_faces hs <;>
      simp only at hsv
    · exact hv (mem_singleton.1 (hsv ▸ mem_image_of_mem g ha) ▸
        (h.mid_mem (mem_vertices_of_mem hs ha)).1)
    · exact hv (mem_singleton.1 (hsv ▸ mem_image_of_mem fi ha) ▸
        (h.in_mem a (mem_vertices_of_mem hs ha)).1)
  refine ⟨⟨h.choices d d', h.glue_turn_isSymmetry d.turn_isSymmetry d'.turn_isSymmetry,
    h.glue_anchor_mem d.anchor_mem d'.anchor_mem, fun v x hv hi ho e e' t t' he he' hj => ?_,
    fun e p v t t₀ t₁ hp he hj ht => ?_, fun e p v t t₀ t₁ hp he hj ht => ?_,
    h.glue_turn_point d.2.2.2.2.2.2 d'.2.2.2.2.2.2⟩, rfl⟩
  · by_cases hA : v ∈ A.vertices
    swap
    · have hvB : v ∈ B.vertices := (h.cover (mem_faces.2 (by rw [hv]; rfl))).resolve_left hA
      obtain ⟨e₀, t₀, rfl, htt, hval⟩ :=
        h.exists_turn_of_notMem_right (cA := d.1) (cB := d'.1) hA e he t
      obtain ⟨e₀', t₀', rfl, htt', hval'⟩ :=
        h.exists_turn_of_notMem_right (cA := d.1) (cB := d'.1) hA e' he' t'
      rw [← htt] at hj
      obtain ⟨t₁, ht₁, -, hj'⟩ := h.symm.surfaceJoined_of_notMem hA (t₀.2 he) hj
      obtain rfl := h.symm.surfaceCell_injective (ht₁.trans htt'.symm)
      exact hval.trans ((d'.2.2.2.1 v x ((h.sub_right.label_eq _ hvB).symm.trans hv)
        (notOut hA).1 ho e₀ e₀' t₀ t₀' he he' hj').trans hval'.symm)
    by_cases hB : v ∈ B.vertices
    swap
    · exact h.glue_turn_line hB (fun e e' t t' he he' hj => d.2.2.2.1 v x
        ((h.sub_left.label_eq _ hA).symm.trans hv) hi (notIn hB).1 e e' t t' he he' hj)
        e e' t t' he he' hj
    obtain ⟨a, ha, rfl⟩ := h.exists_of_mem_both hA hB
    have hax : C.label {a} = some ⟨1, x⟩ := by
      rw [← h.label_mid_left _ ha, image_singleton, ← h.sub_left.label_eq _ hA, hv]
    let p : LineCell C := LineCell.mk {a} x hax (by rw [card_singleton])
    obtain ⟨s, hs, hval⟩ := h.exists_reaches d d' (p := p) rfl e he t
    obtain ⟨s', hs', hval'⟩ := h.exists_reaches d d' (p := p) rfl e' he' t'
    obtain rfl := Reaches.eq h d d' (p := p) rfl (Reaches.of_joined h d d' rfl hj hs) hs'
    exact hval.trans hval'.symm
  · obtain ⟨a, ha⟩ := nonempty_of_mem_faces p.mem_faces
    obtain rfl : fi a = v := mem_singleton.1 (hp ▸ mem_image_of_mem fi ha)
    have hB := (h.in_mem a (mem_vertices_of_mem p.mem_faces ha)).2
    obtain ⟨e₀, t', rfl, htt, hval⟩ := h.exists_turn_of_notMem (cA := d.1) (cB := d'.1) hB e he t
    rw [← htt] at hj
    obtain ⟨t₁', rfl, -, hj'⟩ := h.surfaceJoined_of_notMem hB (t'.2 he) hj
    exact hval.trans (d.2.2.2.2.1 e₀ p _ t' t₀ t₁' hp he hj' ht)
  · obtain ⟨a, ha⟩ := nonempty_of_mem_faces p.mem_faces
    obtain rfl : fo a = v := mem_singleton.1 (hp ▸ mem_image_of_mem fo ha)
    have hA := (h.out_mem a (mem_vertices_of_mem p.mem_faces ha)).2
    obtain ⟨e₀, t', rfl, htt, hval⟩ :=
      h.exists_turn_of_notMem_right (cA := d.1) (cB := d'.1) hA e he t
    rw [← htt] at hj
    obtain ⟨t₁', rfl, -, hj'⟩ := h.symm.surfaceJoined_of_notMem hA (t'.2 he) hj
    exact hval.trans (d'.2.2.2.2.2.1 e₀ p _ t' t₀ t₁' hp he hj' ht)

end IsGluing

end DefectTQFT

end
