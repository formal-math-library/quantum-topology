/-
Planar algebras: the tangles whose first strings are vertical lines.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Untouched
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangleClasses

/-!
# Tangles whose first strings are straight

In a general planar algebra Jones considers the algebra `P_{j,k}`, which is spanned by the tangles
in which the first `j` marked points on the upper edge of the standard box are joined to those on
the lower edge by vertical lines.

## Main results

* `Checks.BoxTangle.toSubmodule_straight`: `PlanarAlgebraB.Presentation.straight` is the algebra
  `P_{j,k}`.

## See more

* V. F. R. Jones, *Planar algebras, I*, Definition 1.21.
-/

open Set Metric PlanarAlgebra FurtherNotions.PlanarIsotopy PlanarAlgebraB.Presentation
open ShadedPlanar (discs Slice)
open Checks.LabelledTangle

universe u v w

namespace Checks.BoxTangle

variable {L : ℕ → Type u} {j k : ℕ}

/-- The first `j` strings of a labelled planar tangle are vertical lines. -/
def HasLines (j : ℕ) (T : LabelledBoxTangle L k) : Prop :=
  ∀ n < j, ∀ y ∈ Icc (0 : ℝ) 1, (⟨(n : ℝ) + 1, y⟩ : ℂ) ∈ T.strings

/-- A tangle whose first `j` strings are vertical lines is isotopic to a drawing of slices that do
not touch them. -/
theorem exists_isDrawnAs_of_hasLines [IsEmpty (L 0)] (T : LabelledBoxTangle L k) (hj : j ≤ k)
    (hT : HasLines j T) :
    ∃ w T', PlanarAlgebraB.Valid false k w k ∧ (∀ p < j, straight.passWord w p = some p) ∧
      T.Isotopic T' ∧ IsDrawnAs T' w := by
  obtain ⟨u, v, ρ, S, T', hS, hl, hx, h⟩ :=
    (hasPositiveBoxes_of_isEmpty T).exists_isDrawnAs_down hj hT
  obtain ⟨δ, -, hD⟩ := hS.exists_height
  refine ⟨_, T', hx, fun p hp => ?_, h⟩
  have h1 := passWord_down hD (hl p hp)
  rwa [ncard_inter_Iio (B := abscissas k) (fun _ => Iff.rfl) (hp.trans_le hj).le] at h1

/-- Slices that do not touch the first `j` strings have a drawing in which these strings are
vertical lines. -/
theorem exists_hasLines_isDrawnAs {w : List (PlanarAlgebraB.Slice L)}
    (hw : PlanarAlgebraB.Valid false k w k) (hjk : j ≤ k)
    (hj : ∀ p < j, straight.passWord w p = some p) :
    ∃ T : LabelledBoxTangle L k, HasLines j T ∧ IsDrawnAs T w := by
  obtain ⟨n, f, x, rfl, hxd, hxm⟩ := exists_label_eq w
  obtain ⟨v, l, S, hS, hl⟩ := exists_isUprightBoxDrawing_lines hw hxd hxm hjk hj
  obtain ⟨T, c, hT, hc⟩ := hS.exists_consistsOf hw hxm
  refine ⟨T, fun n hn y hy => ?_, hT.isDrawnAs hS hc hxd hxm⟩
  obtain ⟨h1, h2⟩ := hl n hn y
  rw [hT.1]
  have h3 : (n : ℝ) + 1 ≤ k := by exact_mod_cast hn.trans_le hjk
  refine ⟨⟨h1, ⟨by simp only; positivity, by simp only; linarith⟩, hy⟩, fun i => ?_⟩
  rintro ⟨z, hz, h4⟩
  refine h2 i ?_
  have h5 := norm_sub_centre_le (interior_subset hz)
  have h6 := hS.pos i
  rw [← h4, hc i z (interior_subset hz), mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg h6.le]
  exact mul_le_mul_of_nonneg_left (by linarith [(f i).1.cast_nonneg (α := ℝ)]) h6.le

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- **The algebra `P_{j,k}`** is spanned by the images of the tangles whose first `j` marked points
are joined by vertical lines. -/
theorem toSubmodule_straight [IsEmpty (L 0)] (Φ : PlanarAlgebraB.Presentation K L P incl)
    (hjk : j ≤ k) : Subalgebra.toSubmodule (Φ.straight j k) = Submodule.span K
      {y | ∃ (w : List (PlanarAlgebraB.Slice L)) (hw : PlanarAlgebraB.Valid false k w k)
        (T : LabelledBoxTangle L k), HasLines j T ∧ (∃ T', T.Isotopic T' ∧ IsDrawnAs T' w) ∧
          Φ.toFun k (MonoidAlgebra.of K _ (PlanarAlgebraB.TangleB.ofWord w hw)) = y} := by
  let M : Submonoid (P k) :=
    { carrier := {y | ∃ (w : List (PlanarAlgebraB.Slice L)) (hw : PlanarAlgebraB.Valid false k w k),
        (∀ p < j, straight.passWord w p = some p) ∧
          Φ.toFun k (MonoidAlgebra.of K _ (PlanarAlgebraB.TangleB.ofWord w hw)) = y}
      one_mem' := ⟨[], rfl, fun _ _ => rfl, by
        rw [← map_one (Φ.toFun k), ← map_one (MonoidAlgebra.of K _)]
        rfl⟩
      mul_mem' := by
        rintro _ _ ⟨w, hw, h, rfl⟩ ⟨w', hw', h', rfl⟩
        refine ⟨w ++ w', hw.append hw', fun p hp => ?_, ?_⟩
        · rw [PlanarAlgebra.passWord_append, h p hp, Option.bind_some, h' p hp]
        · rw [← map_mul, ← map_mul]
          rfl }
  have h : Φ.straight j k = Algebra.adjoin K (M : Set (P k)) := rfl
  rw [h, Algebra.adjoin_eq_span, Submonoid.closure_eq]
  congr 1
  ext y
  constructor
  · rintro ⟨w, hw, h1, h2⟩
    obtain ⟨T, h3, h4⟩ := exists_hasLines_isDrawnAs hw hjk h1
    exact ⟨w, hw, T, h3, ⟨T, .refl T, h4⟩, h2⟩
  · rintro ⟨w, hw, T, h1, ⟨T', h2, h3⟩, h4⟩
    obtain ⟨w', T'', hw', h5, h6, h7⟩ := exists_isDrawnAs_of_hasLines T hjk h1
    refine ⟨w', hw', h5, ?_⟩
    rw [← h4, (ofWord_eq_iff_isotopic hw' hw h7 h3).2 (h6.symm.trans h2)]

end Checks.BoxTangle
