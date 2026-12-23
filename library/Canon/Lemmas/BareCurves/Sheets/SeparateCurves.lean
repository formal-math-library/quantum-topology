/-
Functions that are continuous along nearly holomorphic maps separate curves.
-/
import Canon.Lemmas.BareCurves.AreaLimit
import Canon.Lemmas.BareCurves.Sheets.DoubleWindows
import Canon.Lemmas.BareCurves.Sheets.SameIntegrals
import Canon.Lemmas.BareCurves.Sheets.StableIntegral

/-!
# Continuous functions separate curves

The integrals of functions of the values of a curve and of Green's functions, over finitely many
points of the curve, are continuous along nearly holomorphic maps, and they determine the curve.

## Main result

* `BareCurves.Sheets.exists_tendsto_ne`: such functions separate curves that are not isomorphic.
-/

open Filter Function Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The values of a continuous function depend continuously on the map. -/
theorem isStable_comp {L : Set X} {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
    {b : X → ℝ} (hb : Continuous b) :
    IsStable σ J fun _ (v : BareMap L) p _ => b (v.toFun p) := by
  refine ⟨fun _ v => hb.comp (v.continuous_toFun.comp continuous_fst), fun t u P => ?_,
    fun t u P O hO hP ε hε => ?_⟩
  · obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hb.comp u.continuous_toFun).continuousOn
    refine ⟨B + 1, (eventually_isNear hb isOpen_univ (subset_univ _) one_pos).mono
      fun q hq x _ => ?_⟩
    obtain ⟨p, -, hp⟩ := hq.exists_abs_sub_le x (by simp)
    have h1 : |b (u.toFun p)| ≤ B := hB p (mem_univ p)
    have h2 := abs_sub_abs_le_abs_sub (b (q.2.1.toFun x)) (b (u.toFun p))
    simp only [comp_apply] at hp
    linarith
  · exact (eventually_isNear hb hO hP hε).mono fun q hq p hp _ _ => hq.abs_sub_le p hp

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- **Functions that are continuous along nearly holomorphic maps separate curves** that are not
isomorphic: also curves with the same image, and curves that meet the threefold in circles. -/
theorem exists_tendsto_ne (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {t : ℝ}
    {u v : BareMap (range i)} (hu : IsNearlyHolomorphic (σ t) (J t) u)
    (hv : IsNearlyHolomorphic (σ t) (J t) v)
    (hu' : ∀ p ∈ (𝓡∂ 2).interior u.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) u.toFun q))
    (hv' : ∀ p ∈ (𝓡∂ 2).interior v.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) v.toFun q))
    (h : ¬ u.IsIsomorphic v) :
    ∃ G : ℝ → BareMap (range i) → ℝ, (∀ s (v : BareMap (range i)) P,
      Tendsto (fun q => G q.1 q.2.1) (𝓝 s ×ˢ nearly (σ s) (J s) v P) (𝓝 (G s v))) ∧
        G t u ≠ G t v := by
  have hJ' (t) : IsAlmostComplexStructure (J t) := by
    obtain ⟨O, hO, h, -⟩ := hJ t
    exact h t (mem_of_mem_nhds hO)
  obtain ⟨μ, hμ, hμ'⟩ := exists_areaMeasures hw hJ hσ hσ' hi hc
  obtain ⟨m, a, κ, ha, hκ, hwin⟩ := exists_windows hw hJ' hσ hi hc
    ((isCompact_range u.continuous_toFun).union (isCompact_range v.continuous_toFun))
  have hμ₁ {v : BareMap (range i)} (hv : IsNearlyHolomorphic (σ t) (J t) v) :
      IsAreaMeasure v (σ t) (μ t v) := hμ' t v hv.1 (hv.areaDensity_nonneg (hJ' t) (hσ t))
  have hw₁ {v : BareMap (range i)} (hv : IsNearlyHolomorphic (σ t) (J t) v) (l) :=
    hwin l t v ∅ (neBot_nearly hv)
  let Λ : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let k : Fin (Module.finrank ℝ V + m) → ℝ → ∀ v : BareMap (range i), v.carrier → v.carrier → ℝ :=
    Fin.addCases (fun b _ v p _ => Λ (w (v.toFun p)) b) fun l _ => doubleKernel (a l) (κ l)
  have hk (l) : IsStable σ J (k l) := by
    refine Fin.addCases (fun b => ?_) (fun l => ?_) l
    · simpa only [k, Fin.addCases_left] using isStable_comp (b := fun x => Λ (w x) b)
        ((continuous_apply b).comp (Λ.continuous.comp hw.contMDiff.continuous))
    · simpa only [k, Fin.addCases_right] using isStable_doubleKernel (ha l) (hwin l)
  by_contra! hG
  obtain ⟨e, he, heu, -⟩ := exists_isomorphism_of_forall_pointIntegral_eq hw (hJ' t) (hσ t) ha
    (fun p => hκ _ (.inl ⟨p, rfl⟩)) (fun p => hκ _ (.inr ⟨p, rfl⟩)) hu hv hu' hv' (hw₁ hu) (hw₁ hv)
    (hμ₁ hu) (hμ₁ hv) (N := 0) (f := 0) (g := 0) continuous_const continuous_const fun n Φ hΦ => by
      let Ψ (y : Fin n → Fin n → Fin (Module.finrank ℝ V + m) → ℝ) : ℝ :=
        Φ fun i => (Λ.symm fun b => y i i (Fin.castAdd m b), 0, fun j l => y i j (Fin.natAdd _ l))
      have hΨ : Continuous Ψ := by fun_prop
      have h1 := hG (fun s v => pointIntegral (μ s v) n fun p => Ψ fun i j l => k l s v (p i) (p j))
        fun s v P => tendsto_pointIntegral hμ hk n hΨ s v P
      have h2 (v : BareMap (range i)) (p : Fin n → v.carrier) :
          (Ψ fun i j l => k l t v (p i) (p j)) = Φ fun i => (w (v.toFun (p i)), 0,
            fun j l => doubleKernel (a l) (κ l) v (p i) (p j)) := by
        simp [Ψ, k]
      simp only [h2] at h1
      exact h1
  exact h ⟨e, he, heu⟩

end BareCurves.Sheets
