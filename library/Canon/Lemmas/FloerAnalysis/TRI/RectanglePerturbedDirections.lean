/-
The space of perturbed families over rectangles has directions of perturbation.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSetting
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Directions in the spaces of perturbed families

In the families changed for heights in `(l, u)` near the segment from the centre to `1` every pair
of a cut off on a disc in the region and a field zero near the diagonal is a direction, after the
cut off is multiplied by one in the height.  The region reaches the circle at the point `1` of
every rectangle of these heights (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.nonempty_rectangleDirections`: the directions.
* `FloerAnalysis.rectangleCore_reach`: the region reaches the circle.
-/

open Set Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

variable {l u : ℝ}

/-- The region is open. -/
theorem isOpen_rectangleCore (l u : ℝ) : IsOpen (rectangleCore l u) :=
  isOpen_Ioo.prod ((isOpen_lt (f := fun z : ℂ => |z.im|) (by fun_prop) continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_re))

/-- **The region reaches the circle** at the heights in `(l, u)`. -/
theorem rectangleCore_reach {h : ℝ} (hh : h ∈ Ioo l u) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ q ∈ closure {q | q ∈ ball (0 : ℂ) 1 ∧ (h, q) ∈ rectangleCore l u} := by
  refine ⟨1, norm_one, ?_⟩
  have hsub : (fun t : ℝ => (t : ℂ)) '' Ico 0 1 ⊆
      {q | q ∈ ball (0 : ℂ) 1 ∧ (h, q) ∈ rectangleCore l u} := by
    rintro _ ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨by simpa [abs_of_nonneg h0] using h1, hh, by simp,
      by simp only [Complex.ofReal_re]; linarith⟩
  refine closure_mono hsub (image_closure_subset_closure_image Complex.continuous_ofReal
    ⟨1, ?_, Complex.ofReal_one⟩)
  rw [closure_Ico zero_ne_one]
  exact right_mem_Icc.2 zero_le_one

universe uS

variable {S : Type uS} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {J₀ : RectangleFields S d}

/-- A cut off on the disc in the region at one height is that of a direction there. -/
theorem exists_rectangleDirection (h : ℝ) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψI : ∀ w, ψ w ∈ Icc (0 : ℝ) 1) (hψc : HasCompactSupport ψ)
    (hψO : tsupport ψ ⊆ {w | w ∈ ball (0 : ℂ) 1 ∧ (h, w) ∈ rectangleCore l u})
    {Y : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hY : ∀ x₀, ContDiffOn ℝ ∞ (PathCoefficients.coefficients Y x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))
    (hYV : ∀ x ∈ V, Y 0 x = 0) :
    ∃ y : RectangleDirection V l u,
      (∀ w ∈ ball (0 : ℂ) 1, y.1.1 (h, w) = ψ w) ∧ y.1.2 = Y := by
  by_cases hh : h ∈ Ioo l u
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_Ioo h hh
    let β : ContDiffBump h := ⟨r / 4, r / 2, by linarith, by linarith⟩
    have hsupp : Function.support (fun q : ℝ × ℂ => β q.1 * ψ q.2) ⊆
        closedBall h (r / 2) ×ˢ tsupport ψ := fun q hq =>
      ⟨ball_subset_closedBall (β.support_eq.subset (left_ne_zero_of_mul hq)),
        subset_tsupport ψ (right_ne_zero_of_mul hq)⟩
    have hclosed : IsClosed (closedBall h (r / 2) ×ˢ tsupport ψ) :=
      isClosed_closedBall.prod (isClosed_tsupport ψ)
    refine ⟨⟨(fun q => β q.1 * ψ q.2, Y), (β.contDiff.comp contDiff_fst).mul (hψ.comp contDiff_snd),
      fun q => ⟨mul_nonneg β.nonneg (hψI q.2).1, mul_le_one₀ β.le_one (hψI q.2).1 (hψI q.2).2⟩,
      HasCompactSupport.of_support_subset_isCompact ((isCompact_closedBall h (r / 2)).prod hψc)
        hsupp,
      (closure_minimal hsupp hclosed).trans fun q hq =>
        ⟨hball (closedBall_subset_ball (half_lt_self hr) hq.1), (hψO hq.2).2.2⟩, hY, hYV⟩,
      fun w _ => ?_, rfl⟩
    show β h * ψ w = ψ w
    rw [β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le), one_mul]
  · have hψ0 : ψ = 0 := tsupport_eq_empty_iff.1
      (eq_empty_of_forall_notMem fun w hw => hh (hψO hw).2.1)
    exact ⟨⟨(0, Y), contDiff_const, fun _ => ⟨le_rfl, zero_le_one⟩, HasCompactSupport.zero,
      by simp, hY, hYV⟩, fun w _ => by simp [hψ0], rfl⟩

variable [CompactSpace S]
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {σ : ℝ → ℝ}

/-- **The directions in the space of perturbed families.** -/
theorem nonempty_rectangleDirections (hJ₀ : IsRectangleFamily V g P σ J₀) (hl : 0 < l)
    (hlu : l ≤ u) (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w) :
    Nonempty (RectangleDirections.{uS, uS, uS} V g P ![fun _ => 0, fun _ => 0, σ, fun _ => 0]
      (fun J : PerturbedSpace V g J₀ l u => extendFamily J₀ J.1) (rectangleCore l u)) := by
  choose U F hU h0 hF0 hFc hsm hder using fun (J : PerturbedSpace V g J₀ l u) (m : ℕ)
    (y : Fin m → RectangleDirection V l u) =>
      exists_perturbedRectangleFamily hJ₀ hl hlu hV hdiag hg J y
  refine ⟨{ Direction := RectangleDirection V l u
            cutoff := fun y => y.1.1
            field := fun y => y.1.2
            family := fun J {m} y => F J m y
            family_zero := fun J {m} y => hF0 J m y
            continuousAt_family := fun J {m} y => hFc J m y
            smooth := fun J {m} y => ⟨U J m y, hU J m y, h0 J m y,
              fun r _ => (isRectangleFamily_extendFamily hJ₀ hl _).moved, hsm J m y, fun a b ha => ?_⟩
            hasDerivAt := fun J {m} y x₀ q hq r => hder J m y x₀ q hq r
            exists_direction := fun h ψ Y hψ hψI hψc hψO hY hYV =>
              exists_rectangleDirection h hψ hψI hψc hψO hY hYV }⟩
  -- near the vertices nothing is changed
  obtain ⟨ε, hε, hc⟩ := hJ₀.corners a b ha
  refine ⟨min ε (1 / 20), lt_min hε (by norm_num), fun r _ t ht k w hw hz => ?_⟩
  have hout : (t, w) ∉ rectangleCore l u := fun hcore =>
    notMem_bodyDisc_of_near (rectangleCorner_left t k).1 (rectangleCorner_left t k).2
      (hz.trans_le (min_le_right _ _))
      ⟨hw.2.1, hcore.2.1.le.trans (by norm_num), by linarith [hcore.2.2]⟩
  simp only [extendFamily_eq_of_notMem _ hout]
  rw [movedAbscissa_eq_rectangleAbscissa σ hw]
  exact hc t ht k w hw (hz.trans_le (min_le_left _ _))

end FloerAnalysis
