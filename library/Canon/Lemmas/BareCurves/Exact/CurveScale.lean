/-
Small distances for which the curves near a path of almost complex structures are compact.
-/
import Canon.Lemmas.BareCurves.CurveLimits
import Canon.Lemmas.BareCurves.HolomorphicArea

/-!
# Curves at a small distance

Curves near a path of almost complex structures have all properties that we need if they are near
enough.

## Main definition

* `BareCurves.IsCurveScale`: distances that are small enough.

## Main results

* `BareCurves.exists_forall_isCurveScale`: they exist.
* `BareCurves.IsCurveScale.isOpenPosMeasure`: areas of curves are positive on open sets.
-/

open AlgebraicTopology Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **The distance `ε` is small**: curves for structures within `ε` of the path are nearly
holomorphic maps to `K`, they have limits, and the forms tame these structures. -/
structure IsCurveScale (σ : ℝ → SymplecticForm 𝓘(ℝ, E) X) (J : ℝ → EndoField E X) {L : Set X}
    (𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)) (n : ℤ) (K : Set X) (ε : ℝ) :
    Prop where
  pos : 0 < ε
  isNearlyHolomorphic : ∀ {t u J'}, IsNearCurve σ J 𝒜 n ε t u J' →
    IsNearlyHolomorphic (σ t) (J t) u
  mem : ∀ {t u J'}, IsNearCurve σ J 𝒜 n ε t u J' → ∀ p, u.toFun p ∈ K
  apply_pos : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → ∀ x ∈ K,
    ∀ A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x, IsWithin (σ t) (J t) ε x A (J t x) →
      ∀ v ≠ 0, 0 < (σ t).toFun x ![v, A v]
  exists_isCurveLimit : ∀ {α : Type 1} (l : Ultrafilter α) (s : α → ℝ) (u : α → BareMap L)
    [∀ k, Nonempty (u k).carrier] (J' : ∀ k, (u k).carrier → EndoField E X),
    (∀ k, IsNearCurve σ J 𝒜 n ε (s k) (u k) (J' k)) →
      ∃ t ∈ Icc (0 : ℝ) 1, ∃ v P ψ, IsCurveLimit σ J ε l s u J' t v P ψ

variable [FiniteDimensional ℝ E]

/-- **The areas of curves** are positive on open sets. -/
theorem IsCurveScale.isOpenPosMeasure [T2Space X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
    {J : ℝ → EndoField E X} {L : Set X}
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)} {n : ℤ} {K : Set X} {ε : ℝ}
    (h : IsCurveScale σ J 𝒜 n K ε) {t : ℝ} {u : BareMap L} {J' : u.carrier → EndoField E X}
    (hu : IsNearCurve σ J 𝒜 n ε t u J') (hJ' : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun q : u.carrier × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J' q.1 q.2)) {μ : Measure u.carrier} (hμ : IsAreaMeasure u (σ t) μ) :
    μ.IsOpenPosMeasure :=
  ⟨fun _ hO hO' => (measure_pos_of_isHolomorphic
    (fun p v => congrArg (· v) (hu.comp_self p (u.toFun p)))
    (hJ'.comp (contMDiff_id.prodMk hu.isHolomorphic.1)) hu.isHolomorphic
    (fun p v hv => h.apply_pos hu.mem_Icc _ (h.mem hu p) _ (hu.isWithin p) v hv) hμ hO hO').ne'⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {i : M → X} {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
  {a ε₀ : ℝ} {w : X → V}

/-- **Small distances exist.** -/
theorem exists_forall_isCurveScale (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) (hK : IsCompact K)
    (hε₀ : 0 < ε₀) (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁, IsCurveScale σ J 𝒜 n K ε := by
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_forall_isNearlyHolomorphic_of_isNearCurve (L := range i) hJ hσ hσ'
    hK hε₀ hA
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_forall_exists_isCurveLimit hw hJ hσ hσ' hi hc hK hε₀ hA
  obtain ⟨δ₃, hδ₃, h3⟩ : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      ∀ A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
        IsWithin (σ t) (J t) δ x A (J t x) → ∀ v ≠ 0, 0 < (σ t).toFun x ![v, A v] := by
    refine isCompact_Icc.induction_on (s := Icc (0 : ℝ) 1) (p := fun S => ∃ δ > 0, ∀ t ∈ S, ∀ x ∈ K,
      ∀ A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
        IsWithin (σ t) (J t) δ x A (J t x) → ∀ v ≠ 0, 0 < (σ t).toFun x ![v, A v])
      ⟨1, one_pos, by simp⟩ (fun S S' hSS ⟨ε, hε, h⟩ => ⟨ε, hε, fun t ht => h t (hSS ht)⟩) ?_
      fun t₀ _ => ?_
    · rintro S S' ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
      have h0 := (lt_min hε hε').le
      exact ⟨min ε ε', lt_min hε hε', fun t ht x hx A hA => ht.elim
        (fun ht => h t ht x hx A (isWithin_mono (hσ t) h0 (min_le_left _ _) hA))
          fun ht => h' t ht x hx A (isWithin_mono (hσ t) h0 (min_le_right _ _) hA)⟩
    · obtain ⟨ε, hε, N, hN, ht₀, hNK⟩ := hσ'.exists_nearby (hJ t₀) hσ hK one_pos
      refine ⟨N, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds ht₀), ε, hε, fun t ht x hx A hA v hv => ?_⟩
      have h3 := (((hNK t ht x hx).1 A hA).2.2 t ht).2 v
      linarith [hσ t x v hv]
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, fun ε hε => ?_⟩
  have h4 := hε.2.trans (min_le_left _ _)
  have h5 := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h6 := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hε.1, fun hu => (h1 _ _ _ (hu.mono hσ hε.1.le h4)).1, fun hu =>
    (h1 _ _ _ (hu.mono hσ hε.1.le h4)).2, fun ht x hx A hA => h3 _ ht x hx A
      (isWithin_mono (hσ _) hε.1.le h6 hA), fun l s u _ J' hu => ?_⟩
  obtain ⟨t, ht, v, P, ψ, hv, -⟩ := h2 l s u J' fun k => (hu k).mono hσ hε.1.le h5
  exact ⟨t, ht, v, P, ψ, hv.mono hσ hε.1.le h5⟩

end BareCurves
