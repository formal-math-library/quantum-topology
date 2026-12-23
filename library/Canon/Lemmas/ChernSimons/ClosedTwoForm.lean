/-
Closed two-forms on the space of connections and the exterior derivative.
-/
import Canon.ChernSimons.Classical.ConnectionSpace
import Canon.Lemmas.ChernSimons.Variations
import Canon.Lemmas.FurtherTheory.Faithful.Locus.SymplecticForm

/-!
# Closed two-forms on the space of connections and the exterior derivative

## Main result

* `ChernSimons.SurfaceBundle.isClosedTwoForm_iff_extDeriv`
-/

open FurtherTheory.Faithful
open scoped Manifold ContDiff

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {P : SurfaceBundle I G}

/-- **Closed two-forms on the space of connections** are the alternating fields that pull back
along every smooth family of connections to a smooth differential form with exterior derivative
zero. -/
theorem isClosedTwoForm_iff_extDeriv
    {Ω : P.Connection → P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ} :
    P.IsClosedTwoForm Ω ↔ (∀ A a, Ω A a a = 0) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (γ : V → P.Connection) (d : V → V → P.Variation),
        P.IsSmoothFamily γ → (∀ v u, P.HasVariation γ v u (d v u)) →
          ∃ η : V → V [⋀^Fin 2]→L[ℝ] ℝ, ContDiff ℝ ∞ η ∧ extDeriv η = 0 ∧
            ∀ v x y, η v ![x, y] = Ω (γ v) (d v x) (d v y) := by
  refine and_congr_right fun h => forall₄_congr fun V _ _ _ => forall₂_congr fun γ d =>
    forall₂_congr fun hγ hd => ⟨fun ⟨hs, hc⟩ => ?_, fun ⟨η, hη, h0, he⟩ => ?_⟩
  · obtain ⟨d', hd', -⟩ := exists_hasVariation hγ
    obtain rfl : d = fun v u => d' v u := funext₂ fun v u => (hd v u).unique (hd' v u)
    have hskew (A) : ∀ a b, Ω A a b = -Ω A b a := fun a b => by
      have := h A (a + b)
      simp only [map_add, LinearMap.add_apply, h, zero_add, add_zero] at this
      exact eq_neg_of_add_eq_zero_right this
    choose η he using fun v => exists_twoForm ((Ω (γ v)).compl₁₂ (d' v) (d' v)) fun _ _ => hskew ..
    have hη : ContDiff ℝ ∞ η := contDiff_iff_contDiffAt.2 fun v => contDiffAt_twoForm fun x y => by
      simp only [he]
      exact (hs x y).contDiffAt
    refine ⟨η, hη, funext fun v => ContinuousAlternatingMap.ext fun u => ?_, he⟩
    rw [extDeriv_twoForm_apply (hη.differentiable (by simp) v)]
    simp only [he]
    exact hc v _ _ _
  · simp only [← he]
    refine ⟨fun x y => (ContinuousAlternatingMap.apply ℝ V ℝ ![x, y]).contDiff.comp hη,
      fun v x y z => ?_⟩
    exact (extDeriv_twoForm_apply (hη.differentiable (by simp) v) ![x, y, z]).symm.trans
      (congrArg (fun α => α v ![x, y, z]) h0)

end ChernSimons.SurfaceBundle
