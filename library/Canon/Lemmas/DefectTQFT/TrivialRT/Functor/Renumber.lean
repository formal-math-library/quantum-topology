/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.Parts

/-!
# Markings and colourings along a renumbering

Markings and colourings of a surface move along a renumbering of its vertices.

## Main results

* `DefectTQFT.exists_agreeAlong`: markings and colourings move along a renumbering.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k]

/-- **Markings and colourings move along a renumbering.** -/
theorem exists_agreeAlong {X Y : DefectObj (trivialRTData k)} {f : ℕ → ℕ}
    (hf : Set.InjOn f X.complex.vertices) (hY : Y.complex = X.complex.map f)
    (μ : ObjectMarking X.complex) :
    ∃ (ν : ObjectMarking Y.complex) (e : ObjectColouring X.complex ≃ ObjectColouring Y.complex),
      ∀ b b', AgreeAlong f μ b ν b' ↔ e b = b' := by
  have h : IsPartAlong X.complex Y.complex f := hY ▸ isPartAlong_map hf
  have hs : ∀ t, ∃ t₀, h.surfaceCell t₀ = t := fun t => by
    obtain ⟨s, hs, e⟩ := exists_of_mem_faces_map
      (show t.cell ∈ (X.complex.map f).faces by rw [← hY]; exact t.mem_faces)
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
    exact h.exists_surfaceCell t (mem_vertices_of_mem hs hv) (e ▸ mem_image_of_mem f hv)
  have hl : ∀ p, ∃ p₀, h.lineCell p₀ = p := fun p => by
    obtain ⟨s, hs, e⟩ := exists_of_mem_faces_map
      (show p.cell ∈ (X.complex.map f).faces by rw [← hY]; exact p.mem_faces)
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
    exact h.exists_lineCell p (mem_vertices_of_mem hs hv) (e ▸ mem_image_of_mem f hv)
  have hν : ∀ p', ∃ n : Marking p', ∀ p : LineCell X.complex, p'.cell = p.cell.image f →
      ∀ (t : {t : SurfaceCell X.complex // p.cell ⊆ t.cell})
        (t' : {t : SurfaceCell Y.complex // p'.cell ⊆ t.cell}), t'.1.cell = t.1.cell.image f →
        (n.number t' : ℕ) = (μ p).number t := by
    intro p'
    obtain ⟨p₀, rfl⟩ := hl p'
    refine ⟨h.markingMap (μ p₀), fun p hp t t' ht => ?_⟩
    obtain rfl : p₀ = p := h.lineCell_injective (LineCell.ext_cell hp)
    rw [h.number_markingMap (μ p₀) t t' ht]
  choose ν hν using hν
  let g : ObjectColouring Y.complex → ObjectColouring X.complex := fun b' =>
    (fun s => b'.1 (h.surfaceCell s), fun p => b'.2 (h.lineCell p))
  have hg : Function.Bijective g := by
    refine ⟨fun b b' e => Prod.ext (funext fun s => ?_) (funext fun p => ?_), fun b => ?_⟩
    · obtain ⟨s, rfl⟩ := hs s
      exact congrFun (congrArg Prod.fst e) s
    · obtain ⟨p, rfl⟩ := hl p
      exact congrFun (congrArg Prod.snd e) p
    · have h1 : ∀ t, ∃ i : Fin t.label.rank, ∀ s, h.surfaceCell s = t → (i : ℕ) = b.1 s :=
        fun t => by
          obtain ⟨s₀, rfl⟩ := hs t
          exact ⟨b.1 s₀, fun s e => by rw [h.surfaceCell_injective e]⟩
      have h2 : ∀ t, ∃ i : Fin t.label.rank, ∀ p, h.lineCell p = t → (i : ℕ) = b.2 p :=
        fun t => by
          obtain ⟨p₀, rfl⟩ := hl t
          exact ⟨b.2 p₀, fun p e => by rw [h.lineCell_injective e]⟩
      choose b₁ hb₁ using h1
      choose b₂ hb₂ using h2
      exact ⟨(b₁, b₂), Prod.ext (funext fun s => Fin.ext (hb₁ _ s rfl))
        (funext fun p => Fin.ext (hb₂ _ p rfl))⟩
  refine ⟨ν, (Equiv.ofBijective g hg).symm, fun b b' => ?_⟩
  rw [Equiv.symm_apply_eq]
  constructor
  · rintro ⟨hA, hB⟩
    exact Prod.ext (funext fun s => Fin.ext (hA s (h.surfaceCell s) rfl).symm)
      (funext fun p => Fin.ext (hB p (h.lineCell p) rfl).1.symm)
  · rintro rfl
    refine ⟨fun s s' e => ?_, fun p p' e => ⟨?_, hν p' p e⟩⟩
    · obtain rfl : s' = h.surfaceCell s := SurfaceCell.ext_cell e
      rfl
    · obtain rfl : p' = h.lineCell p := LineCell.ext_cell e
      rfl

end DefectTQFT

end
