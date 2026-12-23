/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoCofaces

/-!
# Isomorphisms are linear on subdivisions

A homeomorphism of the realisations of two complexes is an isomorphism exactly when a subdivision of
the source is also one of the target: the homeomorphism is then linear on each of its simplices.

## Main results

* `DefectTQFT.StratifiedComplex.exists_iso_iff_exists_linearCharts`.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q R : StratifiedComplex L c}

/-- A homeomorphism that is linear on simplices and keeps strata and orientations is an
isomorphism. -/
theorem IsLinearChart.exists_iso {g : ℕ → ℕ → ℝ} {h : R.Space ≃ₜ P.Space}
    (H : IsLinearChart R P g h) : ∃ e : Iso R P, e.toHomeomorph = h := by
  let std : ℕ → ℕ → ℝ := fun k => Pi.single k 1
  have hg : Function.Injective (evalAt R g) := fun x y hxy =>
    h.injective (Subtype.ext (by rw [H.eval, H.eval, hxy]))
  have hstd : Function.Injective (evalAt P std) := fun x y hxy =>
    Subtype.ext ((evalAt_single x).symm.trans (hxy.trans (evalAt_single y)))
  have hrange : Set.range (evalAt R g) = Set.range (evalAt P std) := Set.ext fun z =>
    ⟨fun ⟨x, hx⟩ => ⟨h x, by rw [evalAt_single, H.eval, hx]⟩, fun ⟨y, hy⟩ =>
      ⟨h.symm y, by rw [← H.eval, h.apply_symm_apply, ← evalAt_single, hy]⟩⟩
  have heq : ∀ x y, evalAt R g x = evalAt P std y → y = h x := fun x y hxy =>
    Subtype.ext ((evalAt_single y).symm.trans (hxy.symm.trans (H.eval x).symm))
  refine ⟨isoOfEmbeddings R P g std hg hstd hrange
    (fun x y hxy => heq x y hxy ▸ H.labelAt_eq x)
    (fun s t k hs ht M hsT htT hM _ hMs => ?_), Homeomorph.ext fun x =>
      heq x _ (evalAt_isoOfEmbeddings R P g std hg hstd _ _ _ x).symm⟩
  have hval : ∀ i l, std (t.orderEmbOfFin ht i) l = ∑ j, M i j * g (s.orderEmbOfFin hs j) l :=
    fun i l => by
      rw [hMs, Finset.sum_apply]
      rfl
  have hdet : M.det * frameDet t ht (fun j => g (s.orderEmbOfFin hs j)) = 1 := by
    rw [frameDet, ← Matrix.det_mul, ← Matrix.det_one (n := Fin k)]
    refine congrArg Matrix.det (Matrix.ext fun i j => (hval i _).symm.trans ?_)
    simp [std, Pi.single_apply, Matrix.one_apply, eq_comm]
  have h0 : ∀ j, ∀ l ∉ t, g (s.orderEmbOfFin hs j) l = 0 := fun j l hl => congrFun
    (Matrix.eq_zero_of_mulVec_eq_zero (v := fun j => g (s.orderEmbOfFin hs j) l) hM
      (funext fun i => (hval i l).symm.trans (Pi.single_eq_of_ne
        (ne_of_mem_of_not_mem (Finset.orderEmbOfFin_mem t ht i) hl).symm _))) j
  have h := H.orient_pos s t k hs ht hsT htT h0 (right_ne_zero_of_mul_eq_one hdet)
  refine pos_of_mul_pos_left (b := frameDet t ht (fun j => g (s.orderEmbOfFin hs j)) ^ 2) ?_
    (sq_nonneg _)
  rwa [sq, mul_assoc, ← mul_assoc M.det, hdet, one_mul]

/-- **Isomorphisms are piecewise linear.**  A homeomorphism of the realisations is an isomorphism
exactly when some complex subdivides the source, with its strata and orientations, so that the
homeomorphism is linear on each of its simplices and makes it a subdivision of the target. -/
theorem exists_iso_iff_exists_linearCharts {h : P.Space ≃ₜ Q.Space} :
    (∃ e : Iso P Q, e.toHomeomorph = h) ↔
      ∃ (R : StratifiedComplex L c) (g g' : ℕ → ℕ → ℝ) (C : R.Space ≃ₜ P.Space),
        IsLinearChart R P g C ∧ IsLinearChart R Q g' (C.trans h) := by
  refine ⟨fun ⟨e, he⟩ => he ▸ e.exists_linearCharts, fun ⟨R, g, g', C, H, H'⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := H.exists_iso
  obtain ⟨b, hb⟩ := H'.exists_iso
  exact ⟨a.symm.trans b, Homeomorph.ext fun x => by simp [Iso.trans, Iso.symm, hb]⟩

end DefectTQFT.StratifiedComplex
