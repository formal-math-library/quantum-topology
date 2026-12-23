/-
The colours of a level at which the upper bridge of a hole is cut.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.LevelChains
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.PairColours

/-!
# Colours at a cut bridge

Where a surface does not meet the middle of a slab above the axis, a colour with two loops at the
slab may be pushed to the ends of the slab there, so only the loop of the lower bridge remains.
The levels up to the step of a hole are such surfaces.

## Main results

* `FusionFieldTheory.Handles.homotopic_pairColour_comp_of_cut`: **the loop of a cut bridge.**
* `FusionFieldTheory.Handles.Tower.LevelChains.classPullback_pairColour_of_cut`: **at a level up to
  the step of the hole only the lower loop is seen.**
-/

open Bundle Set FiniteGauge FiniteGauge.PrincipalBundleB Manifold3
open Surface.StandardModel
open scoped unitInterval Manifold

noncomputable section

namespace FusionFieldTheory.Handles

variable {g : ℕ} {a : ℝ} {B : Type} [TopologicalSpace B] {b : B} {S : Type} [TopologicalSpace S]

/-- **The loop of a cut bridge may be constant.** On a space over the domain that avoids the middle
of a slab above the axis, the colour with two loops is homotopic to that without the upper one. -/
theorem homotopic_pairColour_comp_of_cut (ha : 0 < a) (har : a < radius g)
    (L : Fin g → Path b b) (i : Fin g) (p m : Path b b) (f : C(S, planarDomain g))
    (hf : ∀ x, (f x : ℂ).re = centre g i → (f x : ℂ).im ≤ 0) :
    ((pairColourMap ha har L i p m).comp f).Homotopic
      ((pairColourMap ha har L i (Path.refl b) m).comp f) := by
  let τ : S → ℝ := fun x => max 0 (a - |(f x : ℂ).re - centre g i|)
  let φ : S → ℝ := fun x => if (f x : ℂ).re ≤ centre g i
    then (if (f x : ℂ).im ≤ 0 then 0 else -τ x) else (if (f x : ℂ).im ≤ 0 then 0 else τ x)
  have hre : Continuous fun x => (f x : ℂ).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp f.continuous)
  have him : Continuous fun x => (f x : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp f.continuous)
  have hτ : Continuous τ := continuous_const.max (continuous_const.sub (hre.sub continuous_const).abs)
  have hoff : ∀ x, (f x : ℂ).im = 0 → τ x = 0 := fun x hx => max_eq_left <| sub_nonpos.2 <|
    le_of_not_ge fun h => planarDomain_subset_slitPlane har (f x).2 i h hx
  have hφ : Continuous φ := by
    refine continuous_if_le hre continuous_const
      (continuous_if_le him continuous_const continuous_const.continuousOn hτ.neg.continuousOn
        fun x hx => by simp [hoff x hx]).continuousOn
      (continuous_if_le him continuous_const continuous_const.continuousOn hτ.continuousOn
        fun x hx => (hoff x hx).symm).continuousOn fun x hx => ?_
    rw [if_pos (hf x hx), if_pos (hf x hx)]
  let move : I × S → ℂ := fun z => (f z.2 : ℂ) + ((z.1 : ℝ) * φ z.2 : ℝ)
  have hmove : Continuous move := (continuous_subtype_val.comp (f.continuous.comp continuous_snd)).add
    (Complex.continuous_ofReal.comp ((continuous_subtype_val.comp continuous_fst).mul
      (hφ.comp continuous_snd)))
  have hlow : ∀ x, (f x : ℂ).im ≤ 0 → φ x = 0 := fun x hx => by simp [φ, hx]
  have hmem : ∀ z, move z ∈ slitPlane g a := fun z => by
    by_cases h : (f z.2 : ℂ).im ≤ 0
    · simpa [move, hlow _ h] using planarDomain_subset_slitPlane har (f z.2).2
    · intro j _
      simpa [move] using (not_le.1 h).ne'
  refine ⟨{
    toFun := fun z => pairColour a L i p m (move z)
    continuous_toFun := (continuousOn_pairColour ha har L i p m).comp_continuous hmove hmem
    map_zero_left := fun x => by simp [move, pairColourMap]
    map_one_left := fun x => ?_ }⟩
  change pairColour a L i p m (move (1, x)) = pairColour a L i (Path.refl b) m (f x : ℂ)
  have hm : move (1, x) = (f x : ℂ) + ((φ x : ℝ) : ℂ) := by simp [move]
  rw [hm]
  rcases le_or_gt (f x : ℂ).re (centre g i - a) with h₀ | h₀
  · have hz : φ x = 0 := by
      have : τ x = 0 := max_eq_left (by
        rw [abs_of_nonpos (by linarith)]
        linarith)
      simp [φ, this]
    rw [hz, Complex.ofReal_zero, add_zero, pairColour_of_le h₀, pairColour_of_le h₀]
  by_cases h : (f x : ℂ).im ≤ 0
  · rw [hlow _ h, Complex.ofReal_zero, add_zero]
    simp [pairColour, slabGlue, h₀.not_ge, not_lt.2 h]
  have hright : pairColour a L i (Path.refl b) m (f x : ℂ) = b := by
    simp [pairColour, slabGlue, h₀.not_ge, not_le.1 h]
  rw [hright]
  rcases le_or_gt (centre g i + a) (f x : ℂ).re with h₁ | h₁
  · have hz : φ x = 0 := by
      have : τ x = 0 := max_eq_left (by
        rw [abs_of_nonneg (by linarith)]
        linarith)
      simp [φ, this]
    rw [hz, Complex.ofReal_zero, add_zero, pairColour_of_ge ha h₁]
  rcases le_or_gt (f x : ℂ).re (centre g i) with hc | hc
  · have hz : φ x = centre g i - a - (f x : ℂ).re := by
      simp only [φ, τ, if_pos hc, if_neg h, abs_of_nonpos (sub_nonpos.2 hc)]
      rw [max_eq_right (by linarith)]
      ring
    have hr : ((f x : ℂ) + ((φ x : ℝ) : ℂ)).re = centre g i - a := by simp [hz]
    rw [pairColour_of_le hr.le, planarColour_at_start ha har L hr]
  · have hz : φ x = centre g i + a - (f x : ℂ).re := by
      simp only [φ, τ, if_neg hc.not_ge, if_neg h, abs_of_pos (sub_pos.2 hc)]
      rw [max_eq_right (by linarith)]
      ring
    exact pairColour_of_ge ha (by simp [hz])

namespace Tower.LevelChains

open HigherBord Stabilise

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {hΦ : IsStabilisingIso Φ} {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {ρ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
  {M : SlabMargins ρ lam c η} {G : Type} [Group G]

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- **At a level up to the step of a hole only the lower loop is seen.** -/
theorem classPullback_pairColour_of_cut (T : LevelChains φ φ' hΦ M) (ha : 0 < a)
    (har : a < radius g) (L : Fin g → Path b b) (i : Fin g) (p m : Path b b) (l : Fin (g + 1))
    (hl : (l : ℕ) ≤ ρ i) (K : BundleClass G B) :
    classPullback ((pairHandleColour ha har L i p m).comp (T.inHandlebody l)) K =
      classPullback ((pairHandleColour ha har L i (Path.refl b) m).comp (T.inHandlebody l)) K := by
  have : LocallyPathConnectedSpace (T.S l).carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (T.S l).carrier
  refine classPullback_eq_of_homotopic (homotopic_pairColour_comp_of_cut ha har L i p m
    ((handleShadow g).comp (T.inHandlebody l)) fun x hx => M.cut i l _ hl hx ?_) K
  exact ((T.range_eq l).le (mem_range_self x)).trans (T.succ_eq l) |>.le

end Tower.LevelChains

end FusionFieldTheory.Handles
