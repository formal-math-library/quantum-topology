import Canon.Lemmas.CobordismLow.CurveRotation
import Canon.Lemmas.CobordismLow.SeamWinding

/-!
# Turning parts of the source before a 2-bordism

The cylinder on a framed 1-bordism between empty manifolds can be turned through `k` turns with a
weight, depending on the time alone, which is an integer on the curve. Composed below a 2-bordism
it adds `k` times the weight to the turning along every vertical line of a band. This clears the
turnings along seams.

## Main definitions

* `CobordismLow.FramedBordism.partRotation`: the weighted turning of the cylinder.

## Main results

* `CobordismLow.FramedBordism.seamWinding_partRotation`: its turning along seams.
-/

open Set Filter Topology
open scoped ContDiff Real

noncomputable section

namespace CobordismLow

open FramedSurface

/-- The angle of `k` turns between the heights `0` and `1`, weighted by a function of the time. -/
def weightedTurn (w : ℝ → ℝ) (k : ℤ) (q : SurfaceSpace) : ℝ :=
  w q.2.1 * FramedBordism.rotationAngle k q

/-- A weighted angle of turning is smooth. -/
theorem contDiff_weightedTurn {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (k : ℤ) :
    ContDiff ℝ ∞ (weightedTurn w k) :=
  (hw.comp (contDiff_fst.comp contDiff_snd)).mul (FramedBordism.contDiff_rotationAngle k)

namespace FramedBordism

variable {X Y : FramedPoints}

/-- A function of the time that is an integer on the curve of `M`. -/
def IsIntegralWeight (M : FramedBordism X Y) (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ w ∧ ∀ q ∈ M.toSurface.carrier, ∃ n : ℤ, w q.2.1 = n

/-- Where the height is at most `0` or at least `1` a weighted angle is a whole turn. -/
theorem IsIntegralWeight.isWholeTurn {M : FramedBordism X Y} {w : ℝ → ℝ}
    (h : M.IsIntegralWeight w) (k : ℤ) {q : SurfaceSpace} (hq : q ∈ M.toSurface.carrier)
    (h01 : q.1 ≤ 0 ∨ 1 ≤ q.1) : IsWholeTurn (weightedTurn w k q) := by
  obtain ⟨n, hn⟩ := h.2 q hq
  rcases h01 with h0 | h1
  · rw [weightedTurn, rotationAngle_of_nonpos h0, mul_zero]
    exact isWholeTurn_zero
  · exact ⟨n * k, by rw [weightedTurn, rotationAngle_of_one_le h1, hn]; push_cast; ring⟩

/-- The cylinder on a bordism between empty manifolds turned through `k` turns with an integral
weight. -/
def partRotation (M : FramedBordism X Y) (hX : X.carrier = ∅) (hY : Y.carrier = ∅) {w : ℝ → ℝ}
    (h : M.IsIntegralWeight w) (k : ℤ) : FramedTwoBordism M M :=
  M.turning (weightedTurn w k) (contDiff_weightedTurn h.1 k).contDiffOn
    (let ⟨a, b, ha, he⟩ := M.exists_ends_empty hX hY;
      ⟨a, b, ha, fun q hq hab ↦ absurd hab (he q hq)⟩)
    ⟨0, agreeOn_turningSurface_self _ fun _ hq hqc ↦
      h.isWholeTurn k hqc (Or.inl (le_of_lt hq))⟩
    ⟨1, agreeOn_turningSurface_self _ fun _ hq hqc ↦
      h.isWholeTurn k hqc (Or.inr (le_of_lt hq))⟩

end FramedBordism

namespace FramedBordism

variable {X Y : FramedPoints}

/-- On a band of times in which a height-invariant surface is `M`, the weighted turning of the
cylinder on `M` is a band which turns along each line by the weight times the number of turns. -/
theorem seamWinding_partRotation (M : FramedBordism X Y) (hX : X.carrier = ∅)
    (hY : Y.carrier = ∅) {w : ℝ → ℝ} (hw : M.IsIntegralWeight w) (k : ℤ) {A : FramedSurface}
    {J : Set ℝ} (hA : A.IsHeightInvariant) (hJ : IsOpen J)
    (hMA : AgreeOn {q | q.2.1 ∈ J} M.toSurface A) :
    IsSeamBand A (M.partRotation hX hY hw k).toSurface J 0 1 ∧
      ∀ x : ℝ × Ambient, ((0 : ℝ), x) ∈ A.carrier → x.1 ∈ J →
        seamWinding A (M.partRotation hX hY hw k).toSurface 0 1 x = k * w x.1 := by
  refine ⟨⟨hA, hJ, fun q hq ↦ (hMA q hq).1, one_pos, fun q hq hqJ hqs ↦ ?_⟩, fun x hx hxJ ↦ ?_⟩
  · change recombine (rotation2 (weightedTurn w k q)) (M.toSurface.frame q) = _
    have h01 : q.1 ≤ 0 ∨ 1 ≤ q.1 := by
      simpa only [mem_Ioo, not_and_or, not_lt] using hqs
    rw [(hw.isWholeTurn k ((hMA q hqJ).1.2 hq) h01).rotation2_eq, recombine_one2, (hMA q hqJ).2]
  · rw [seamWinding_of_rotation (χ := fun s ↦ weightedTurn w k ((s, x) : SurfaceSpace))
      ((contDiff_weightedTurn hw.1 k).continuous.comp (Continuous.prodMk_left x))
      (fun s ↦ (hA.mem_iff s ((0 : ℝ), x)).1 hx) fun s ↦ by
        change recombine (rotation2 _) (M.toSurface.frame (s, x)) = _
        rw [(hMA ((s, x) : SurfaceSpace) hxJ).2]]
    simp only [weightedTurn, rotationAngle_of_nonpos (le_refl (((0 : ℝ), x) : SurfaceSpace).1),
      rotationAngle_of_one_le (le_refl (((1 : ℝ), x) : SurfaceSpace).1)]
    field_simp
    ring

end FramedBordism

end CobordismLow
