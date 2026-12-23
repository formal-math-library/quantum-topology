import Canon.Lemmas.HigherFusion.Ribbon.EndsClass

/-!
# Rescaling the speeds of straightened ends

A family between straightened configurations whose tangent field is multiplied by a positive
function of the height that is constant next to each face is one between the configurations with
the speeds multiplied by these constants, and it has the same class.

## Main definitions

* `HigherFusion.Ribbon.PointConfig.rescale`, `HigherFusion.Ribbon.Straightening.rescale`: speeds
  multiplied by a positive number.

## Main results

* `HigherFusion.Ribbon.Straightening.word_rescale`.
* `HigherFusion.Ribbon.IsEndsClass.rescale`: the class does not change.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {m n : ℕ}

/-- The configuration with its speeds multiplied by a positive number. -/
def PointConfig.rescale (P : PointConfig m) {c : ℝ} (hc : 0 < c) : PointConfig m where
  point := P.point
  frame := P.frame
  speed i := c * P.speed i
  point_injective := P.point_injective
  point_mem := P.point_mem
  frame_ne := P.frame_ne
  speed_ne i := mul_ne_zero hc.ne' (P.speed_ne i)

/-- The straightening of the rescaled configuration by the same motion. -/
def Straightening.rescale {P : PointConfig m} (S : Straightening P) {c : ℝ} (hc : 0 < c) :
    Straightening (P.rescale hc) where
  moves :=
    { point := S.moves.point
      frame := S.moves.frame
      speed := fun i u => c * S.moves.speed i u
      point_contDiff := S.moves.point_contDiff
      frame_continuous := S.moves.frame_continuous
      speed_continuous := fun i => continuous_const.mul (S.moves.speed_continuous i)
      frame_ne := S.moves.frame_ne
      speed_ne := fun i u => mul_ne_zero hc.ne' (S.moves.speed_ne i u)
      point_injective := S.moves.point_injective
      point_mem := S.moves.point_mem }
  base := S.base
  speed_eq i u := congrArg (c * ·) (S.speed_eq i u)
  still := S.still
  fixed := S.fixed
  standard := S.standard

/-- Rescaling keeps the word. -/
theorem Straightening.word_rescale {P : PointConfig m} (S : Straightening P) {c : ℝ}
    (hc : 0 < c) : (S.rescale hc).word = S.word := by
  have h : ∀ i, decide ((P.rescale hc).speed i < 0) = decide (P.speed i < 0) := fun i =>
    decide_eq_decide.2 ⟨fun h => by
      by_contra h'
      exact h.not_ge (mul_nonneg hc.le (not_lt.1 h')), mul_neg_of_pos_of_neg hc⟩
  simp only [word, h]
  rfl

variable {P₀ : PointConfig m} {P₁ : PointConfig n} {M : Set (EuclideanThree × ℝ)}
  {v ν : EuclideanThree × ℝ → EuclideanThree}

/-- Multiplying the tangent field by a positive function of the height rescales the ends. -/
theorem IsEnded.rescale (hM : IsEnded M v ν P₀ P₁) {g : ℝ → ℝ} (hg : Continuous g)
    (hpos : ∀ h, 0 < g h) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (h₀ : ∀ h ≤ 1 / 4, g h = c₀) (h₁ : ∀ h, 3 / 4 ≤ h → g h = c₁) :
    IsEnded M (fun y => g (height y.1) • v y) ν (P₀.rescale hc₀) (P₁.rescale hc₁) := by
  refine ⟨⟨hM.family, hM.inside, ⟨?_, fun y hy => ⟨smul_ne_zero (hpos _).ne'
      (hM.tangent.2 y hy).1, fun c G hG => ?_⟩⟩, hM.continuous, fun y hy t => ?_⟩, ?_, ?_⟩
  · exact (hg.comp (height.continuous.comp continuous_fst)).continuousOn.smul hM.tangent.1
  · rw [show ((g (height y.1) • v y, 0) : EuclideanThree × ℝ) = g (height y.1) • (v y, 0) by simp,
      map_smul, (hM.tangent.2 y hy).2 c G hG, smul_zero]
  · rw [smul_smul]
    exact hM.normal y hy _
  · refine ⟨hM.along₀.1, fun y hy hh i hi => ?_⟩
    obtain ⟨e, e'⟩ := hM.along₀.2 y hy hh i hi
    refine ⟨?_, e'⟩
    simp only [e, smul_smul, h₀ _ hh.2.le]
    rfl
  · refine ⟨hM.along₁.1, fun y hy hh i hi => ?_⟩
    obtain ⟨e, e'⟩ := hM.along₁.2 y hy hh i hi
    refine ⟨?_, e'⟩
    simp only [e, smul_smul, h₁ _ hh.1.le]
    rfl

/-- Rescaled moving points have rescaled velocities. -/
theorem Straightening.velocity_rescale {P : PointConfig m} (S : Straightening P) {c : ℝ}
    (hc : 0 < c) {τ : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (i : Fin m) (q : ℝ × ℝ) :
    ((S.rescale hc).moves.comap τ hτ).velocity i q = c • (S.moves.comap τ hτ).velocity i q := by
  simp only [EndMoves.velocity, smul_smul]
  rfl

/-- **Rescaling keeps the class.** -/
theorem IsEndsClass.rescale {S₀ : Straightening P₀} {S₁ : Straightening P₁} {u : ℝ}
    {f : FramedHom S₀.word S₁.word} (hf : IsEndsClass M v ν S₀ S₁ u f) {g : ℝ → ℝ}
    (hg : Continuous g) (hpos : ∀ h, 0 < g h) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (h₀ : ∀ h ≤ 1 / 4, g h = c₀) (h₁ : ∀ h, 3 / 4 ≤ h → g h = c₁)
    {f' : FramedHom (S₀.rescale hc₀).word (S₁.rescale hc₁).word} (e : HEq f' f) :
    IsEndsClass M (fun y => g (height y.1) • v y) ν (S₀.rescale hc₀) (S₁.rescale hc₁) u f' := by
  have hC : IsCollared M v ν S₀.bottom S₁.top :=
    hf.1.isCollared _ isBottomFn_standard _ isTopFn_standard S₀ S₁
  refine ⟨hf.1.rescale hg hpos hc₀ hc₁ h₀ h₁, ?_⟩
  have key : ∀ {a b : List Bool} {g' : FramedHom a b}, a = S₀.word → b = S₁.word → HEq g' f →
      IsCurveClass (slice (collared M S₀.bottom S₁.top) u) 1 1
        (fun x => collaredField S₀.bottom S₁.top v S₀.bottom.velocity S₁.top.velocity (x, u))
        (fun x => collaredField S₀.bottom S₁.top ν S₀.bottom.normalVector S₁.top.normalVector
          (x, u)) g' := by
    rintro a b g' rfl rfl he
    obtain rfl := eq_of_heq he
    exact hf.2
  refine (key (S₀.word_rescale hc₀) (S₁.word_rescale hc₁) e).congr_mod
    ((hC.isBoxFamily.toIsCurveFamily).isTangentField_slice hC.isFibreField u) ?_
    (fun x hx _ => ⟨g (height x), hpos _, ?_⟩) fun x hx _ => ⟨0, ?_⟩
  · rfl
  · have hfield : ∀ {p : ℕ} {P : PointConfig p} (S : Straightening P) {c : ℝ} (hc : 0 < c)
        {τ : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (y : EuclideanThree × ℝ),
        ((S.rescale hc).moves.comap τ hτ).field
            ((S.rescale hc).moves.comap τ hτ).velocity y =
          c • (S.moves.comap τ hτ).field (S.moves.comap τ hτ).velocity y := by
      intro p P S c hc τ hτ y
      simp only [EndMoves.field, Finset.smul_sum, smul_ite, smul_zero, S.velocity_rescale hc hτ]
      rfl
    simp only [collaredField]
    split_ifs with a b
    · rw [h₀ _ (by linarith), Straightening.bottom, Straightening.bottom]
      exact hfield S₀ hc₀ _ (x, u)
    · rw [h₁ _ (by linarith), Straightening.top, Straightening.top]
      exact hfield S₁ hc₁ _ (x, u)
    · rfl
  · rw [zero_smul, add_zero]
    rfl

end HigherFusion.Ribbon

end
