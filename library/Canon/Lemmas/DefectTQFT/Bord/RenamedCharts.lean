/-
Subdivisions with other names for their vertices.
-/
import Canon.Lemmas.DefectTQFT.Bord.LinearCofaces
import Canon.Lemmas.DefectTQFT.Bord.Map
import Canon.Lemmas.DefectTQFT.Bord.SubdividedEdges

/-!
# Subdivisions with other names for their vertices

## Main results

* `DefectTQFT.StratifiedComplex.IsLinearChart.exists_map`: the vertices of a subdivision can have
  other names.
* `DefectTQFT.StratifiedComplex.IsLinearChart.exists_perm`: the old vertices can keep their names.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex.IsLinearChart

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {R P : StratifiedComplex L c}
  {g : ℕ → ℕ → ℝ} {h : R.Space ≃ₜ P.Space} (H : IsLinearChart R P g h)
include H

/-- A subdivision with other names for its vertices. -/
theorem exists_map (f : Equiv.Perm ℕ) : ∃ h', IsLinearChart (R.map f) P (g ∘ f.symm) h' := by
  have hf := f.injective.injOn (s := R.vertices)
  obtain ⟨e, he⟩ := exists_iso_map R hf
  refine ⟨e.toHomeomorph.symm.trans h, fun x => ?_, fun x => ?_,
    fun s t k hs ht hsT htT h₀ hne => ?_⟩
  · obtain ⟨x, rfl⟩ := e.toHomeomorph.surjective x
    rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, H.eval,
      show e.toHomeomorph x = pushPoint hf x from Subtype.ext (he x), evalAt_pushPoint hf,
      Function.comp_assoc, f.symm_comp_self, Function.comp_id]
  · obtain ⟨x, rfl⟩ := e.toHomeomorph.surjective x
    rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, H.labelAt_eq, e.labelAt_eq]
  · obtain ⟨s, hs', -, rfl, hc, ho⟩ := exists_of_isTop_map hf hsT
    have hd := det_of_relabel (f.injective.injOn (s := s)) (hc.trans hs) hs
      fun p l => g (f.symm p) (t.orderEmbOfFin ht l)
    simp only [f.symm_apply_apply] at hd
    have hne' := mul_ne_zero (Int.cast_ne_zero.2 (relabelSign f s).ne_zero) hne
    refine (H.orient_pos s t k (hc.trans hs) ht hs' htT (fun j l hl => ?_)
      (hd ▸ hne' :)).trans_eq ?_
    · obtain ⟨i, hi⟩ := Set.mem_range.1 ((range_orderEmbOfFin (s.image f) hs).symm ▸
        mem_coe.2 (mem_image_of_mem f (orderEmbOfFin_mem s (hc.trans hs) j)))
      simpa [hi] using h₀ i l hl
    · rw [frameDet, hd, ho, Units.val_mul, Int.cast_mul]
      simp only [frameDet, Function.comp_apply]
      ring

/-- There is a vertex over every old one. -/
theorem exists_eq_single {v : ℕ} (hv : v ∈ P.vertices) : ∃ a ∈ R.vertices, g a = Pi.single v 1 := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hv)
  obtain ⟨r, hr, hc, hrv⟩ := H.exists_imageSimplex_eq hx
  obtain ⟨a, rfl⟩ := card_eq_one.1 (hc.trans (card_singleton v))
  have ha : {a} ∈ R.faces := mem_faces.2 (by rw [hr]; rfl)
  exact ⟨a, ha, eq_single_of_support_eq (H.mem_points ha) (by simpa [imageSimplex] using hrv)⟩

/-- In a subdivision the old vertices can keep their names. -/
theorem exists_perm : ∃ (f : Equiv.Perm ℕ) (g' : ℕ → ℕ → ℝ) (h' : (R.map f).Space ≃ₜ P.Space),
    IsLinearChart (R.map f) P g' h' ∧
      ∀ v ∈ P.vertices, v ∈ (R.map f).vertices ∧ g' v = Pi.single v 1 := by
  choose a ha hg using fun v : P.vertexFinset => H.exists_eq_single (mem_vertexFinset.1 v.2)
  have hinj : Function.Injective a := fun v u h => Subtype.ext (by
    by_contra hne
    simpa [hg, hne] using congrFun (congrArg g h) v)
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_extending_pair a Subtype.val hinj Subtype.val_injective
  obtain ⟨h', H'⟩ := H.exists_map f
  refine ⟨f, _, h', H', fun v hv => ?_⟩
  have h₁ := hf ⟨v, mem_vertexFinset.2 hv⟩
  rw [Function.comp_apply, f.symm_apply_eq.2 h₁.symm, hg, vertices_map f.injective.injOn]
  exact ⟨⟨_, ha _, h₁⟩, rfl⟩

end DefectTQFT.StratifiedComplex.IsLinearChart

end
