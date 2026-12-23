/-
The column chart across an interval.
-/
import Canon.DefectTQFT.FRS.Cut
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Column

/-!
# The column chart across an interval

Around the middle of an interval collar `f` the sideways coordinate `u` of a column runs along
the interval and the height `v` against the second coordinate, so that the chart is positive for
the clockwise collar.

## Main results

* `DefectTQFT.FRS.IsIntervalCollar.exists_stripChart`: the chart.
-/

open CategoryTheory Filter
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {r : ℝ} {M N : Mod C A}

omit [RightRigidCategory C] in
/-- **The column chart across an interval**, `(u, v) ↦ f (a (u - 1/2), -b (v - 1/2))`, with all
the points which this takes into the open disc and the strip in its domain. -/
theorem IsIntervalCollar.exists_stripChart (hf : IsIntervalCollar X f r M N) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hin : (a / 2) ^ 2 + (3 * b / 2) ^ 2 < 1) (hbr : 3 * b / 2 < r) :
    ∃ Γ : ColumnChart X,
      (∀ q : ℝ × ℝ, Γ q = f (a * (q.1 - 1 / 2), -(b * (q.2 - 1 / 2)))) ∧
      ∀ q : ℝ × ℝ, (a * (q.1 - 1 / 2)) ^ 2 + (b * (q.2 - 1 / 2)) ^ 2 < 1 →
        |b * (q.2 - 1 / 2)| < r → q ∈ Γ.dom := by
  set F : ℝ × ℝ → ℝ × ℝ := fun q => (a * (q.1 - 1 / 2), -(b * (q.2 - 1 / 2)))
  set O : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1} ∩ {p | |p.2| < r}
  have hOo : IsOpen O := (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)
  have hOs : O ⊆ discStrip r := fun p hp => ⟨le_of_lt (a := p.1 ^ 2 + p.2 ^ 2) hp.1, hp.2⟩
  have hF : ContDiff ℝ ∞ F := by fun_prop
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (-(b • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hL : ∀ q, HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) F q L := fun q =>
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const (1 / 2 : ℝ)).const_mul a).prodMk
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub_const (1 / 2 : ℝ)).const_mul b).neg
      ).hasMFDerivAt
  have hsm : ∀ p ∈ O, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f p := fun p hp =>
    hf.contMDiffOn.contMDiffAt (mem_of_superset (hOo.mem_nhds hp) hOs)
  refine ⟨{
    toFun := f ∘ F
    dom := F ⁻¹' O
    isOpen_dom := hOo.preimage hF.continuous
    rect_subset := fun q hq => ?_
    contMDiffOn := fun q hq =>
      ((hsm _ hq).comp q hF.contMDiff.contMDiffAt).contMDiffWithinAt
    injOn := fun q hq q' hq' h => ?_
    mapsTo_interior := fun q hq => ?_
    positive := fun q hq => ?_ }, fun _ => rfl, fun q h1 h2 => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    have hx : |a * (q.1 - 1 / 2)| ≤ a / 2 := by
      rw [abs_mul, abs_of_pos ha]
      nlinarith [abs_le.2 (show -(1 / 2) ≤ q.1 - 1 / 2 ∧ q.1 - 1 / 2 ≤ 1 / 2 from
        ⟨by linarith, by linarith⟩)]
    have hz : |-(b * (q.2 - 1 / 2))| ≤ 3 * b / 2 := by
      rw [abs_neg, abs_mul, abs_of_pos hb]
      nlinarith [abs_le.2 (show -(3 / 2) ≤ q.2 - 1 / 2 ∧ q.2 - 1 / 2 ≤ 3 / 2 from
        ⟨by linarith, by linarith⟩)]
    refine ⟨?_, hz.trans_lt hbr⟩
    exact lt_of_le_of_lt (add_le_add (sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2)
      (sq_le_sq' (abs_le.1 hz).1 (abs_le.1 hz).2)) hin
  · obtain ⟨e1, e2⟩ := Prod.mk.inj (hf.injOn (hOs hq) (hOs hq') h)
    exact Prod.ext (by linarith [mul_left_cancel₀ ha.ne' e1])
      (by linarith [mul_left_cancel₀ hb.ne' (neg_injective e2)])
  · rw [← ModelWithCorners.compl_boundary]
    exact fun hb' => (show (F q).1 ^ 2 + (F q).2 ^ 2 < 1 from hq.1).ne
      ((hf.boundary _ (hOs hq)).1 hb')
  · have hd : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (f ∘ F) q v =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (discStrip r) (F q) (L v) := fun v => by
      rw [mfderivWithin_of_mem_nhds (mem_of_superset (hOo.mem_nhds hq) hOs),
        ((((hsm _ hq).mdifferentiableAt (by simp)).hasMFDerivAt.comp q (hL q))).mfderiv]
      rfl
    refine (congrArg₂ (IsPositivePair X.orientation ((f ∘ F) q)) (hd ((1 : ℝ), (0 : ℝ)))
      (hd ((0 : ℝ), (1 : ℝ)))).mpr (hf.positive _ (hOs hq) _ _ ?_)
    simp [L]
    exact mul_pos ha hb
  · refine ⟨?_, ?_⟩
    · show (a * (q.1 - 1 / 2)) ^ 2 + (-(b * (q.2 - 1 / 2))) ^ 2 < 1
      rwa [neg_sq]
    · show |-(b * (q.2 - 1 / 2))| < r
      rwa [abs_neg]

end DefectTQFT.FRS

end
