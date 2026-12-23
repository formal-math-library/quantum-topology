import Canon.Lemmas.CobordismProgram.Fold.SmallFunction
import Canon.Lemmas.Tangle.Higher.Colimit.Family

/-!
# Smooth widths over boxes

A width that is continuous and positive on a family of boxes has below it a smooth width, defined
on the ambient space of times and parameters, that is positive on an open neighbourhood of the
boxes.

## Main definitions

* `CobordismSingularities.Reduction.simplexRetraction l`: the affine retraction of the ambient
  space onto the extended simplex.
* `CobordismSingularities.Reduction.boxNhd I`: the open neighbourhood of the boxes in the ambient
  space.

## Main results

* `CobordismSingularities.Reduction.exists_smooth_width`: the smooth width.
-/

open Set
open scoped Topology ContDiff

namespace CobordismSingularities.Reduction

open HigherBord

variable {d l : ℕ} {k : Fin d → ℕ}

/-- The coordinates of the retraction sum to one. -/
theorem sum_simplexRetraction (x : Fin (l + 1) → ℝ) :
    ∑ i, (x i + (1 - ∑ j, x j) / ((l : ℝ) + 1)) = 1 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- The affine retraction of `ℝ^(l+1)` onto the extended simplex along the diagonal. -/
noncomputable def simplexRetraction (l : ℕ) (x : Fin (l + 1) → ℝ) : ExtSimplex l :=
  ⟨fun i => x i + (1 - ∑ j, x j) / ((l : ℝ) + 1), sum_simplexRetraction x⟩

/-- The retraction fixes the extended simplex. -/
theorem simplexRetraction_coe (s : ExtSimplex l) : simplexRetraction l s.1 = s :=
  Subtype.ext <| funext fun i => by
    show s.1 i + (1 - ∑ j, s.1 j) / ((l : ℝ) + 1) = s.1 i
    rw [s.2, sub_self, zero_div, add_zero]

/-- The retraction is continuous. -/
theorem continuous_simplexRetraction : Continuous (simplexRetraction l) :=
  Continuous.subtype_mk (continuous_pi fun i => (continuous_apply i).add
    ((continuous_const.sub (continuous_finsetSum _ fun j _ => continuous_apply j)).div_const _)) _

/-- The times and parameters of the ambient space that the retraction puts into the boxes. -/
def boxNhd (I : ∀ i : Fin d, IntSimplex (k i) l) : Set ((Fin d → ℝ) × (Fin (l + 1) → ℝ)) :=
  {q | (q.1, simplexRetraction l q.2) ∈ boxFamily I}

variable {I : ∀ i : Fin d, IntSimplex (k i) l}

/-- The neighbourhood of the boxes is open. -/
theorem isOpen_boxNhd (I : ∀ i : Fin d, IntSimplex (k i) l) : IsOpen (boxNhd I) :=
  (isOpen_boxes I).preimage
    (continuous_fst.prodMk (continuous_simplexRetraction.comp continuous_snd))

/-- On the extended simplex the neighbourhood of the boxes is the family of boxes. -/
theorem mem_boxNhd_coe (q : (Fin d → ℝ) × ExtSimplex l) :
    (q.1, q.2.1) ∈ boxNhd I ↔ q ∈ boxFamily I := by
  show (q.1, simplexRetraction l q.2.1) ∈ boxFamily I ↔ _
  rw [simplexRetraction_coe]

/-- Below a width that is continuous and positive on the boxes there is a smooth function of
times and parameters that is positive, and at most one, on the neighbourhood of the boxes. -/
theorem exists_smooth_width (I : ∀ i : Fin d, IntSimplex (k i) l)
    {ε : (Fin d → ℝ) × ExtSimplex l → ℝ} (hε : ContinuousOn ε (boxFamily I))
    (hpos : ∀ q ∈ boxFamily I, 0 < ε q) :
    ∃ δ : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ δ ∧
      (∀ q ∈ boxNhd I, 0 < δ q ∧ δ q ≤ 1) ∧
        ∀ q ∈ boxFamily I, δ (q.1, q.2.1) ≤ ε q := by
  have hc : ContinuousOn
      (fun q : (Fin d → ℝ) × (Fin (l + 1) → ℝ) => min 1 (ε (q.1, simplexRetraction l q.2)))
      (boxNhd I) :=
    continuousOn_const.inf (hε.comp
      (continuous_fst.prodMk (continuous_simplexRetraction.comp continuous_snd)).continuousOn
      fun _ hq => hq)
  obtain ⟨δ, hδ, hδpos, hδle⟩ := CobordismProgram.Fold.exists_contDiff_small (isOpen_boxNhd I) hc
    fun q hq => lt_min one_pos (hpos _ hq)
  refine ⟨δ, hδ, fun q hq => ⟨hδpos q hq, (hδle q hq).1.trans (min_le_left _ _)⟩, fun q hq => ?_⟩
  have h := ((hδle _ ((mem_boxNhd_coe q).2 hq)).1).trans (min_le_right _ _)
  rwa [simplexRetraction_coe] at h

end CobordismSingularities.Reduction
