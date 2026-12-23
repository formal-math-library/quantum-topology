/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.TensorEndParts

/-!
# Colourings of disjoint unions along renumberings

Agreement of markings and colourings composes, is inherited by a disjoint union from its parts,
and whether a marking of a disjoint union restricts to given markings of the parts does not depend
on the colourings.

## Main results

* `DefectTQFT.AgreeAlong.comp`: agreement composes;
* `DefectTQFT.RestrictsToParts.agreeAlong`: agreement on the parts gives agreement on the union;
* `DefectTQFT.RestrictsToParts.exists_equiv`: colourings of the union are pairs for any marking
  that restricts to the parts.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k]

section Agree

variable {M N P : StratifiedComplex (trivialRTLabel k) 1} {f g : ℕ → ℕ} {μ : ObjectMarking M}
  {ρ : ObjectMarking N} {π : ObjectMarking P} {a : ObjectColouring M} {c : ObjectColouring N}
  {d : ObjectColouring P}

/-- A marking and colouring agree with themselves. -/
theorem agreeAlong_id (μ : ObjectMarking M) (a : ObjectColouring M) : AgreeAlong id μ a μ a := by
  refine ⟨fun s s' h => ?_, fun p p' h => ?_⟩
  · obtain rfl : s' = s := SurfaceCell.ext_cell (h.trans image_id)
    rfl
  · obtain rfl : p' = p := LineCell.ext_cell (h.trans image_id)
    refine ⟨rfl, fun t t' ht => ?_⟩
    obtain rfl : t' = t := Subtype.ext (SurfaceCell.ext_cell (ht.trans image_id))
    rfl

/-- Agreement composes along a part. -/
theorem AgreeAlong.comp (hf : IsPartAlong M N f) (h₁ : AgreeAlong f μ a ρ c)
    (h₂ : AgreeAlong g ρ c π d) : AgreeAlong (g ∘ f) μ a π d := by
  refine ⟨fun s s' h => ?_, fun p p' h => ?_⟩
  · exact (h₂.1 (hf.surfaceCell s) s' (h.trans image_image.symm)).trans (h₁.1 s _ rfl)
  · have h' : p'.cell = (hf.lineCell p).cell.image g := h.trans image_image.symm
    refine ⟨(h₂.2 _ p' h').1.trans (h₁.2 p _ rfl).1, fun t t' ht => ?_⟩
    have hsub : (hf.lineCell p).cell ⊆ (hf.surfaceCell t.1).cell := image_subset_image t.2
    exact ((h₂.2 _ p' h').2 ⟨hf.surfaceCell t.1, hsub⟩ t' (ht.trans image_image.symm)).trans
      ((h₁.2 p _ rfl).2 t _ rfl)

/-- Agreement sees the renumbering only on the vertices. -/
theorem AgreeAlong.congr (h : AgreeAlong f μ a ρ c) (hfg : Set.EqOn f g M.vertices) :
    AgreeAlong g μ a ρ c := by
  have key : ∀ {s : Finset ℕ}, s ∈ M.faces → s.image f = s.image g := fun {s} hs =>
    image_congr fun v hv => hfg (mem_vertices_of_mem hs hv)
  refine ⟨fun s s' hs => h.1 s s' (hs.trans (key s.mem_faces).symm), fun p p' hp => ?_⟩
  obtain ⟨h₁, h₂⟩ := h.2 p p' (hp.trans (key p.mem_faces).symm)
  exact ⟨h₁, fun t t' ht => h₂ t t' (ht.trans (key t.1.mem_faces).symm)⟩

end Agree

variable {X Y : DefectObj (trivialRTData k)} {P : StratifiedComplex (trivialRTLabel k) 1}
  {f : ℕ → ℕ} {μ : ObjectMarking X.complex} {ν : ObjectMarking Y.complex}
  {ρ : ObjectMarking (X.tensor Y).complex} {a : ObjectColouring X.complex}
  {b : ObjectColouring Y.complex} {c : ObjectColouring (X.tensor Y).complex}
  {π : ObjectMarking P} {d : ObjectColouring P}

/-- The sheets at a point of a part lie in that part. -/
theorem exists_sheet_left {p : LineCell X.complex}
    (t : {t : SurfaceCell (X.tensor Y).complex //
      ((isPartAlong_tensor_left X Y).lineCell p).cell ⊆ t.cell}) :
    ∃ t₀ : {t : SurfaceCell X.complex // p.cell ⊆ t.cell},
      t.1.cell = t₀.1.cell.image (2 * ·) := by
  obtain ⟨i, hi⟩ := surfaceCell_tensor_bijective.2 t.1
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces p.mem_faces
  have hcell : t.1.cell = (Sum.elim (isPartAlong_tensor_left X Y).surfaceCell
      (isPartAlong_tensor_right X Y).surfaceCell i).cell := congrArg (·.cell) hi.symm
  rcases i with t₀ | t₀
  · refine ⟨⟨t₀, fun w hw => ?_⟩, hcell⟩
    obtain ⟨w', hw', he⟩ := mem_image.1
      (show 2 * w ∈ t₀.cell.image (2 * ·) from hcell.subset (t.2 (mem_image_of_mem _ hw)))
    exact (show w' = w by omega) ▸ hw'
  · obtain ⟨w', -, he⟩ := mem_image.1
      (show 2 * v ∈ t₀.cell.image (2 * · + 1) from hcell.subset (t.2 (mem_image_of_mem _ hv)))
    omega

/-- The sheets at a point of a part lie in that part. -/
theorem exists_sheet_right {p : LineCell Y.complex}
    (t : {t : SurfaceCell (X.tensor Y).complex //
      ((isPartAlong_tensor_right X Y).lineCell p).cell ⊆ t.cell}) :
    ∃ t₀ : {t : SurfaceCell Y.complex // p.cell ⊆ t.cell},
      t.1.cell = t₀.1.cell.image (2 * · + 1) := by
  obtain ⟨i, hi⟩ := surfaceCell_tensor_bijective.2 t.1
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces p.mem_faces
  have hcell : t.1.cell = (Sum.elim (isPartAlong_tensor_left X Y).surfaceCell
      (isPartAlong_tensor_right X Y).surfaceCell i).cell := congrArg (·.cell) hi.symm
  rcases i with t₀ | t₀
  · obtain ⟨w', -, he⟩ := mem_image.1
      (show 2 * v + 1 ∈ t₀.cell.image (2 * ·) from hcell.subset (t.2 (mem_image_of_mem _ hv)))
    omega
  · refine ⟨⟨t₀, fun w hw => ?_⟩, hcell⟩
    obtain ⟨w', hw', he⟩ := mem_image.1
      (show 2 * w + 1 ∈ t₀.cell.image (2 * · + 1) from
        hcell.subset (t.2 (mem_image_of_mem _ hw)))
    exact (show w' = w by omega) ▸ hw'

/-- Agreement on the parts gives agreement on the disjoint union. -/
theorem RestrictsToParts.agreeAlong (h : RestrictsToParts X Y μ ν ρ a b c)
    (hX : AgreeAlong (f ∘ (2 * ·)) μ a π d) (hY : AgreeAlong (f ∘ (2 * · + 1)) ν b π d) :
    AgreeAlong f ρ c π d := by
  refine ⟨fun s s' hs => ?_, fun p p' hp => ?_⟩
  · obtain ⟨s₀ | s₀, rfl⟩ := surfaceCell_tensor_bijective.2 s
    · exact (hX.1 s₀ s' (hs.trans image_image)).trans (h.1.1 s₀ _ rfl).symm
    · exact (hY.1 s₀ s' (hs.trans image_image)).trans (h.2.1 s₀ _ rfl).symm
  · obtain ⟨p₀ | p₀, rfl⟩ := lineCell_tensor_bijective.2 p
    · obtain ⟨e₁, e₂⟩ := hX.2 p₀ p' (hp.trans image_image)
      refine ⟨e₁.trans (h.1.2 p₀ _ rfl).1.symm, fun t t' ht => ?_⟩
      obtain ⟨t₀, ht₀⟩ := exists_sheet_left t
      rw [(h.1.2 p₀ _ rfl).2 t₀ t ht₀, e₂ t₀ t' (by rw [ht, ht₀, image_image])]
    · obtain ⟨e₁, e₂⟩ := hY.2 p₀ p' (hp.trans image_image)
      refine ⟨e₁.trans (h.2.2 p₀ _ rfl).1.symm, fun t t' ht => ?_⟩
      obtain ⟨t₀, ht₀⟩ := exists_sheet_right t
      rw [(h.2.2 p₀ _ rfl).2 t₀ t ht₀, e₂ t₀ t' (by rw [ht, ht₀, image_image])]

/-- Colourings of a disjoint union are pairs, for any marking that restricts to the parts. -/
theorem RestrictsToParts.exists_equiv (h : RestrictsToParts X Y μ ν ρ a b c) :
    ∃ e : ObjectColouring X.complex × ObjectColouring Y.complex ≃
        ObjectColouring (X.tensor Y).complex,
      ∀ a b c, RestrictsToParts X Y μ ν ρ a b c ↔ e (a, b) = c := by
  obtain ⟨ρ₀, e, he⟩ := exists_restrictsToParts μ ν
  have h₀ : RestrictsToParts X Y μ ν ρ₀ a b (e (a, b)) := (he _ _ _).2 rfl
  refine ⟨e, fun a' b' c' => Iff.trans ⟨fun h' => ?_, fun h' => ?_⟩ (he a' b' c')⟩
  · exact ⟨⟨h'.1.1, fun p p' hp => ⟨(h'.1.2 p p' hp).1, (h₀.1.2 p p' hp).2⟩⟩,
      ⟨h'.2.1, fun p p' hp => ⟨(h'.2.2 p p' hp).1, (h₀.2.2 p p' hp).2⟩⟩⟩
  · exact ⟨⟨h'.1.1, fun p p' hp => ⟨(h'.1.2 p p' hp).1, (h.1.2 p p' hp).2⟩⟩,
      ⟨h'.2.1, fun p p' hp => ⟨(h'.2.2 p p' hp).1, (h.2.2 p p' hp).2⟩⟩⟩

end DefectTQFT

end
