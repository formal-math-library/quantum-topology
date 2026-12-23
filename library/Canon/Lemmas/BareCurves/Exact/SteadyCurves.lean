/-
Steady curves are compact.
-/
import Canon.Lemmas.BareCurves.Exact.ConstantLimit
import Canon.Lemmas.BareCurves.Exact.CurveScale
import Canon.Lemmas.BareCurves.Exact.SheetSystem

/-!
# Steady curves are compact

## Main result

* `BareCurves.SheetSystem.exists_isSteady`: steady curves have steady limits.
-/

open AlgebraicTopology Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.SheetSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : ℝ → EndoField E X} {L : Set X} {m₀ : ℕ}
  {Λ : Family σ J J₀ L} {D : Labels σ J L Λ.number (Fin m₀ → ℝ)} {S : SheetSystem Λ D}
  {R₀ : Fin m₀ → EndoField E X} {μ : ℝ → ∀ u : BareMap L, Measure u.carrier}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)} {n : ℤ} {ε η δ : ℝ} {K : Set X}
  (h : Λ.IsNear R₀ D δ) (hR : IsSmallTemplate σ J L S.template S.bound δ)
  (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t)) (hδ : 0 ≤ δ)
  (hδ' : δ ≤ 1 / 100) (hε : 20 * δ ≤ ε) (hK : IsCompact K) (hε' : IsCurveScale σ J 𝒜 n K ε)
  (hμ : HasLimits σ J μ) (hμ' : ∀ t (u : BareMap L), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
    (∀ p, 0 ≤ areaDensity (σ t) u p) → IsAreaMeasure u (σ t) (μ t u))

include h hR hJ hσ hδ hδ' hε hK hε' hμ hμ'

/-- **Steady curves have steady limits.** -/
theorem exists_isSteady {ι : Type 1} (l : Ultrafilter ι) {τ : ι → ℝ} {u : ι → BareMap L}
    [∀ x, Nonempty (u x).carrier] {k : ι → Fin Λ.number} {s : ι → ℝ}
    {g : ∀ x, Fin S.number → (u x).carrier → ℝ}
    (hu : ∀ x, S.IsSteady R₀ μ 𝒜 n ε η (τ x) (u x) (k x) (s x) (g x)) :
    ∃ t v P ψ k₀ s₀ g₀, S.IsSteady R₀ μ 𝒜 n ε η t v k₀ s₀ g₀ ∧
      IsCurveLimit σ J ε l τ u (fun x p => Λ.mixedBranch R₀ D S.template (τ x) (u x) (k x) (s x)
        (fun e => S.β e ((u x).toFun p) * g x e p) p) t v P ψ := by
  obtain ⟨t, ht, v, P, ψ, hv⟩ := hε'.exists_isCurveLimit l τ u _ fun x => (hu x).isNearCurve
  have hb : Tendsto (fun x => (τ x, (⟨u x, ψ x⟩ : Σ v' : BareMap L, v.carrier → v'.carrier))) l
    (𝓝 t ×ˢ nearly (σ t) (J t) v P) := hv.tendsto
  have hb' := tendsto_snd.comp hb
  obtain ⟨k₀, hk⟩ := h.isLabelledBy.exists_isBranchLimit (hσ t) hb k
  obtain ⟨s₀, -, hs₀⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map s)
    (tendsto_principal.2 (.of_forall fun x => (hu x).mem_Icc))
  have hu' (x) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (u x).toFun := (hu x).isNearCurve.isHolomorphic.1
  choose g₀ hg₀B hg₀ hgg using fun e => exists_limit_of_eventually_eq l
    (hb'.mono_right inf_le_left) (S.isWindowSystem.isWeight e).continuous_left
    (fun p hp => le_trans (by norm_num)
      ((S.isWindowSystem.isWindow e t v P hb'.neBot).boundary p hp))
    (fun x => (hu x).abs_le e) (fun x => (hu x).eventually_eq e)
  refine ⟨t, v, P, ψ, k₀, s₀, g₀, isSteady_of_isCurveLimit h hR hJ hσ hδ hδ' hε hμ
    (fun x => (hu x).mem_Icc) (fun x e => (S.contMDiff_mul (hu' x) e
      ((hu x).eventually_eq e)).continuous) (fun x e p => S.abs_mul_le e _ ((hu x).abs_le e p))
    (fun x => (hu x).isNearCurve) (fun x => (hu x).sqDist_le) hK
    (fun x => hε'.mem (hu x).isNearCurve) (fun x => ⟨_, hμ' _ _ (hu' x) ((hε'.isNearlyHolomorphic
      (hu x).isNearCurve).areaDensity_nonneg (hJ _) (hσ _))⟩) ht hv hk hs₀ hg₀B hg₀
    fun O hO hPO r hr => ?_, hv⟩
  filter_upwards [eventually_all.2 fun e => hgg e (-63 / 16) (by norm_num) O hO hPO r hr,
    eventually_all.2 fun e =>
    hb.eventually (Sheets.eventually_isNear (S.isWindowSystem.isWeight e).continuous_left hO hPO
      (by norm_num : (0 : ℝ) < 1 / 16))] with x h1 h2 p hp e
  refine or_iff_not_imp_left.2 fun h3 => ?_
  have h4 := S.isWindowSystem.le e _ h3
  rw [S.eq_one e _ h4, one_mul]
  refine h1 e p hp ?_
  have h5 : -(1 / 16) ≤ S.a e ((u x).toFun (ψ x p)) - S.a e (v.toFun p) :=
    (abs_le.1 ((h2 e).abs_sub_le p hp)).1
  linarith

end BareCurves.SheetSystem
