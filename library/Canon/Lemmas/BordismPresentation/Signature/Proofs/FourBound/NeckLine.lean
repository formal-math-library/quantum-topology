/-
The coordinates of a neck as changes of coordinates on the line.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Neck
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleEnds
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Line

/-!
# Coordinates on a neck

The two coordinates of the line of two glued stages are increasing changes of coordinates, the
first below `3` and the second above `0`, each onto the line.

## Main results

* `BordismPresentation.Signature.IsEndProfile.exists_neckLine`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

noncomputable section

namespace BordismPresentation.Signature

/-- An orientation-preserving local diffeomorphism of the line. -/
def IsLineChange (f : ℝ → ℝ) (u : ℝ) : Prop :=
  IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ f u ∧ lineOrientation.PreservesAt lineOrientation f u

/-- A function with positive derivative is a change of coordinates. -/
theorem isLineChange_of_deriv_pos {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {t : ℝ}
    (hd : 0 < deriv f t) : IsLineChange f t :=
  ⟨isLocalDiffeomorphAt_of_deriv_pos hf hd,
    Orientation.preservesAt_ofModel_of_hasDerivAt_pos
      (hf.differentiable (by simp) t).hasDerivAt hd _⟩

/-- A function is a change of coordinates where it is one after a change of coordinates. -/
theorem IsLineChange.of_comp {f U : ℝ → ℝ} {t : ℝ} (hU : IsLineChange U t)
    (h : IsLineChange (f ∘ U) t) : IsLineChange f (U t) := by
  have hd := isLocalDiffeomorphAt_of_comp_right hU.1 h.1
  exact ⟨hd, Orientation.PreservesAt.of_comp_right hU.2 h.2 (hd.mdifferentiableAt (by simp))
    (hU.1.mdifferentiableAt (by simp))⟩

/-- A function that is a translation near a point is a change of coordinates. -/
theorem isLineChange_of_eventuallyEq {f : ℝ → ℝ} {u c : ℝ} (h : f =ᶠ[𝓝 u] (· + c)) :
    IsLineChange f u := by
  obtain ⟨h1, h2⟩ := isLineChange_of_deriv_pos (f := (· + c)) (t := u)
    (contDiff_id.add contDiff_const) (by simp)
  exact ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq h1 h.symm, h2.congr_of_eventuallyEq h.symm⟩

namespace IsEndProfile

variable {ρ : ℝ → ℝ} (hρ : IsEndProfile ρ)

include hρ

/-- **Coordinates on a neck**: the glued line, with both coordinates increasing changes of
coordinates onto the line. -/
theorem exists_neckLine : ∃ (φ φ' U : ℝ → ℝ),
    range U = Ioo 0 3 ∧ (∀ t, φ (U t) = ρ t) ∧ (∀ t, φ' (U t) = -ρ (-t)) ∧
    (∀ u, u < ρ (-1) → φ u = u) ∧ (∀ u, 3 - ρ (-1) < u → φ' u = u - 3) ∧
    BijOn φ (Iio 3) univ ∧ BijOn φ' (Ioi 0) univ ∧
    (∀ u < 3, IsLineChange φ u) ∧ ∀ u > 0, IsLineChange φ' u := by
  obtain ⟨φ, φ', U, ⟨hU, hUd, hUr⟩, h1, h2, h3, h4⟩ := hρ.exists_neck
  have he := hρ.pos (-1)
  have he1 := hρ.le_one (show (-1 : ℝ) ≤ 1 by norm_num)
  have hlt : ∀ t, 0 < U t ∧ U t < 3 := fun t => hUr.subset (mem_range_self t)
  have hm : StrictMono U := strictMono_of_deriv_pos hUd
  have hmem : ∀ u, 0 < u → u < 3 → ∃ t, U t = u := fun u h h' => hUr.ge ⟨h, h'⟩
  have hφ : ∀ u < 3, (u < ρ (-1)) ∨ ∃ t, U t = u := fun u hu =>
    (lt_or_ge u (ρ (-1))).imp_right fun h => hmem u (by linarith) hu
  have hφ' : ∀ u > 0, (3 - ρ (-1) < u) ∨ ∃ t, U t = u := fun u hu =>
    (lt_or_ge (3 - ρ (-1)) u).imp_right fun h => hmem u hu (by linarith)
  have hmono : StrictMonoOn φ (Iio 3) := fun u hu v hv huv => by
    rcases le_or_gt u 0 with h | h
    · rw [h3 u (by linarith)]
      rcases hφ v hv with h' | ⟨t, rfl⟩
      · rwa [h3 v h']
      · rw [h1]
        linarith [hρ.pos t]
    · obtain ⟨t, rfl⟩ := hmem u h hu
      obtain ⟨t', rfl⟩ := hmem v (h.trans huv) hv
      rw [h1, h1]
      exact hρ.strictMono (hm.lt_iff_lt.1 huv)
  have hmono' : StrictMonoOn φ' (Ioi 0) := fun u hu v hv huv => by
    rcases le_or_gt 3 v with h | h
    · rw [h4 v (by linarith)]
      rcases hφ' u hu with h' | ⟨t, rfl⟩
      · rw [h4 u h']
        linarith
      · rw [h2]
        linarith [hρ.pos (-t)]
    · obtain ⟨t, rfl⟩ := hmem v hv h
      obtain ⟨t', rfl⟩ := hmem u hu (huv.trans h)
      rw [h2, h2, neg_lt_neg_iff]
      exact hρ.strictMono (neg_lt_neg (hm.lt_iff_lt.1 huv))
  refine ⟨φ, φ', U, hUr, h1, h2, h3, h4, ⟨mapsTo_univ _ _, hmono.injOn, fun v _ => ?_⟩,
    ⟨mapsTo_univ _ _, hmono'.injOn, fun v _ => ?_⟩, fun u hu => ?_, fun u hu => ?_⟩
  · rcases le_or_gt v 0 with h | h
    · exact ⟨v, show v < 3 by linarith, h3 v (by linarith)⟩
    · obtain ⟨t, rfl⟩ := hρ.range_eq.ge h
      exact ⟨U t, (hlt t).2, h1 t⟩
  · rcases le_or_gt 0 v with h | h
    · exact ⟨v + 3, show (0 : ℝ) < v + 3 by linarith, by rw [h4 _ (by linarith)]; ring⟩
    · obtain ⟨t, ht⟩ := hρ.range_eq.ge (show (0 : ℝ) < -v by linarith)
      exact ⟨U (-t), (hlt _).1, by rw [h2, neg_neg, ht, neg_neg]⟩
  · rcases hφ u hu with h | ⟨t, rfl⟩
    · refine isLineChange_of_eventuallyEq (c := 0) ?_
      filter_upwards [Iio_mem_nhds h] with v hv
      rw [h3 v hv, add_zero]
    · refine (isLineChange_of_deriv_pos hU (hUd t)).of_comp ?_
      rw [show φ ∘ U = ρ from funext h1]
      exact isLineChange_of_deriv_pos hρ.contDiff (hρ.deriv_pos t)
  · rcases hφ' u hu with h | ⟨t, rfl⟩
    · refine isLineChange_of_eventuallyEq (c := -3) ?_
      filter_upwards [Ioi_mem_nhds h] with v hv
      rw [h4 v hv, sub_eq_add_neg]
    · refine (isLineChange_of_deriv_pos hU (hUd t)).of_comp ?_
      rw [show φ' ∘ U = fun t => -ρ (-t) from funext h2]
      refine isLineChange_of_deriv_pos (hρ.contDiff.comp contDiff_neg).neg ?_
      show 0 < deriv (fun s => -ρ (-s)) t
      rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
      exact hρ.deriv_pos _

end IsEndProfile

end BordismPresentation.Signature
