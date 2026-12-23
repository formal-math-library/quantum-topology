/-
Holomorphic curves near a given one, for a family of structures with parameters.
-/
import Canon.Lemmas.BareCurves.NearCurveMaps
import Canon.Lemmas.BareCurves.NearlyHolomorphic

/-!
# Curves near a given one

Let the almost complex structure depend smoothly on parameters.  The holomorphic curves near a clean
curve, for parameters near the given ones, have the same domain and are nearly holomorphic, and the
limits of holomorphic curves are holomorphic.

## Main results

* `BareCurves.exists_forall_eventually_isNearlyHolomorphic`: nearby curves are nearly holomorphic.
* `BareCurves.eventually_isHolomorphic_of_approach`: limits are holomorphic.
* `BareCurves.eventually_nonempty_diffeomorph`: nearby curves have the same domain.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The bare maps near `u` have their values near those of `u`. -/
theorem eventually_forall_approach {T : Type*} {X : Type} [TopologicalSpace T] [TopologicalSpace X]
    {L : Set X} {t : T} {u : BareMap L} {R : T × X → Prop}
    (h : ∀ p, ∀ᶠ q in 𝓝 (t, u.toFun p), R q) (A : Finset u.carrier) :
    ∀ᶠ q in 𝓝 t ×ˢ u.exactApproach A, ∀ y, R (q.1, q.2.1.toFun y) := by
  have h1 : ∀ᶠ q in 𝓝ˢ ({t} ×ˢ range u.toFun), R q := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro ⟨_, _⟩ ⟨rfl, p, rfl⟩
    exact h p
  obtain ⟨N, U, hN, hU, htN, huU, hNU⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_range u.continuous_toFun) (isOpen_interior (s := {q | R q}))
    (subset_interior_iff_mem_nhdsSet.2 h1)
  have h2 : {q : Σ v : BareMap L, u.carrier → v.carrier | ∀ y, q.1.toFun y ∈ U} ∈
      u.exactApproach A := by
    refine mem_of_superset (mem_iInf_of_mem univ (mem_iInf_of_mem ⟨isOpen_univ, subset_univ _⟩
      (mem_iInf_of_mem (univ ×ˢ U) (mem_iInf_of_mem ⟨isOpen_univ.prod hU, fun p =>
        ⟨mem_univ _, huU (mem_range_self p)⟩⟩ (mem_principal_self _))))) fun q hq y => ?_
    by_cases hy : y ∈ q.2 '' univᶜ
    · simp at hy
    · obtain ⟨p, -, hp⟩ := hq.2.2 y hy
      exact hp.2
  exact mem_of_superset (prod_mem_prod (hN.mem_nhds (htN rfl)) h2) fun q hq y =>
    interior_subset (hNU ⟨hq.1, hq.2 y⟩)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

section Nearly

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X} {K : Set X} {L : Set X}

/-- The curves near `u` are nearly holomorphic at all times near `t`, if the structure for which
`u` is holomorphic is near `J t`. -/
theorem exists_forall_eventually_isNearlyHolomorphic (hJ : ∀ t, IsSmoothFamily J t)
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J) (hK : IsCompact K) :
    ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      (J' : P → EndoField E X) (e : P), IsSmoothFamily J' e → ∀ u : BareMap L,
        (∀ p, u.toFun p ∈ K) →
        (∀ p, IsWithin (σ t) (J t) ε (u.toFun p) (J' e (u.toFun p)) (J t (u.toFun p))) →
          ∀ A, ∀ᶠ q in 𝓝 (t, e) ×ˢ u.exactApproach A, q.2.1.IsHolomorphic (fun _ => J' q.1.2) →
            IsNearlyHolomorphic (σ q.1.1) (J q.1.1) q.2.1 := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  obtain ⟨K', hK', hKK⟩ := exists_compact_superset hK
  choose ε hε N hN htN h using fun t₀ => hσ'.exists_nearby (hJ t₀) hσ hK' one_pos
  obtain ⟨s, -, hs⟩ := isCompact_Icc.elim_nhds_subcover N (s := Icc (0 : ℝ) 1)
    fun t _ => (hN t).mem_nhds (htN t)
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ s, r ≤ ε t := (s.eventually_all).2 fun t _ =>
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hε t))
  obtain ⟨r, hr, hr'⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨r / 2, half_pos hr', fun t ht P _ _ J' e hJ' u hu hw A => ?_⟩
  obtain ⟨t₀, ht₀, htt⟩ := mem_iUnion₂.1 (hs ht)
  obtain ⟨O, hO, hJ₀, hJO⟩ := hJ'
  have h2 : ∀ᶠ q in 𝓝 (t, e) ×ˢ u.exactApproach A, ∀ y, q.1.1 ∈ N t₀ ∧ q.2.1.toFun y ∈ K' ∧
      IsWithin (σ t) (J t) r (q.2.1.toFun y) (J' q.1.2 (q.2.1.toFun y)) (J t (q.2.1.toFun y)) :=
    eventually_forall_approach (R := fun q : (ℝ × P) × X => q.1.1 ∈ N t₀ ∧ q.2 ∈ K' ∧
      IsWithin (σ t) (J t) r q.2 (J' q.1.2 q.2) (J t q.2)) (fun p => by
      have h2 := eventually_isWithin_two_mul (hJ t).isAlmostComplexStructure (hσ t)
        (q₀ := (e, u.toFun p)) (hJO.contMDiffAt (prod_mem_nhds hO univ_mem)) (half_pos hr') (hw p)
      rw [mul_div_cancel₀ _ two_ne_zero] at h2
      have h3 : Continuous fun q : (ℝ × P) × X => (q.1.2, q.2) := by fun_prop
      have h4 : Continuous fun q : (ℝ × P) × X => q.1.1 := by fun_prop
      exact ((h4.tendsto ((t, e), u.toFun p)).eventually ((hN t₀).mem_nhds htt)).and
        ((continuous_snd.continuousAt.eventually (mem_interior_iff_mem_nhds.1 (hKK (hu p)))).and
          ((h3.tendsto ((t, e), u.toFun p)).eventually h2))) A
  have h3 : ∀ᶠ q in 𝓝 (t, e) ×ˢ u.exactApproach A, q.1.2 ∈ O :=
    tendsto_fst.eventually ((continuous_snd.tendsto (t, e)).eventually hO)
  filter_upwards [h2, h3] with q hq hqO hol
  exact isNearlyHolomorphic_of_forall hol (fun _ => (hJ₀ _ hqO).comp_self _) fun y =>
    ((h t₀ t htt _ (hq y).2.1).1 _
      (isWithin_mono (hσ _) (le_of_lt hr') (hr t₀ ht₀) (hq y).2.2)).2.2 _ (hq y).1

end Nearly

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {σ : SymplecticForm 𝓘(ℝ, E) X} {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {J' : P → EndoField E X} {e₀ : P}
  (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hJ : IsSmoothFamily J' e₀) (hσ : σ.IsTamed (J' e₀))
  {u : BareMap (range i)} (A : Finset u.carrier)
include hi hJ hσ

/-- A map near which there are holomorphic curves is holomorphic. -/
theorem eventually_isHolomorphic_of_approach :
    ∀ᶠ q in 𝓝 e₀ ×ˢ u.exactApproach A, q.2.1.IsHolomorphic (fun _ => J' q.1) →
      u.IsHolomorphic fun _ => J' e₀ := by
  by_contra h
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  obtain ⟨K, hK, huK⟩ := exists_compact_superset (isCompact_range u.continuous_toFun)
  have hJ₀ := hJ.isAlmostComplexStructure
  obtain ⟨ε, hε, hlim⟩ := isHolomorphic_of_tendsto hJ₀ hσ hi (isCompact_range u.continuous_toFun)
  have hJ' : ∀ᶠ e in 𝓝 e₀, IsAlmostComplexStructure (J' e) := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact mem_of_superset hO hO'
  have hKu : ∀ᶠ q in 𝓝 e₀ ×ˢ u.exactApproach A, ∀ y, q.2.1.toFun y ∈ K :=
    eventually_forall_approach (R := fun q : P × X => q.2 ∈ K) (fun p => continuous_snd.continuousAt
      (mem_interior_iff_mem_nhds.1 (huK (mem_range_self p)))) A
  have h1 {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ q in 𝓝 e₀ ×ˢ u.exactApproach A, ∀ y,
      IsWithin σ (J' e₀) δ (q.2.1.toFun y) (J' q.1 (q.2.1.toFun y)) (J' e₀ (q.2.1.toFun y)) := by
    filter_upwards [hKu, tendsto_fst.eventually (hJ.eventually_isWithin hσ hK hδ)] with q h2 h3 y
    exact h3 _ (h2 y)
  let G := {q : P × Σ v : BareMap (range i), u.carrier → v.carrier |
    q.2.1.IsHolomorphic (fun _ => J' q.1) ∧ IsAlmostComplexStructure (J' q.1) ∧ ∀ y,
      IsWithin σ (J' e₀) ε (q.2.1.toFun y) (J' q.1 (q.2.1.toFun y)) (J' e₀ (q.2.1.toFun y))}
  have hne : (comap (Subtype.val : G → _) (𝓝 e₀ ×ˢ u.exactApproach A)).NeBot := by
    refine comap_neBot fun s hs => ?_
    by_contra! h2
    refine h ?_
    filter_upwards [hs, tendsto_fst.eventually hJ', h1 hε] with q h3 h4 h5 h6
    exact (h2 ⟨q, h6, h4, h5⟩ h3).elim
  have h2 := hlim (comap (Subtype.val : G → _) (𝓝 e₀ ×ˢ u.exactApproach A)) (fun q => q.1.2.1)
    (fun q _ => J' q.1.1) (fun q _ => q.2.2.1.comp_self) (fun q => q.2.2.2) (fun q => q.2.1) u A
    (fun q => q.1.2.2) (tendsto_snd.comp tendsto_comap) mem_range_self (fun _ => J' e₀)
    (fun _ => hJ₀.comp_self) (hJ₀.contMDiff.comp contMDiff_snd) fun O _ _ δ hδ =>
      (tendsto_comap.eventually (h1 hδ)).mono fun q hq p _ => hq _
  exact h (.of_forall fun _ _ => h2)

/-- The holomorphic curves near a clean one have its domain. -/
theorem eventually_nonempty_diffeomorph [T2Space X] (hc : IsClosed (range i))
    (hu : u.IsHolomorphic fun _ => J' e₀) (hu' : IsClean E u) :
    ∀ᶠ q in 𝓝 e₀ ×ˢ u.exactApproach A, q.2.1.IsHolomorphic (fun _ => J' q.1) →
      Nonempty (u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.1.carrier) := by
  let l : Filter (P × Σ v : BareMap (range i), u.carrier → v.carrier) :=
    (𝓝 e₀ ×ˢ u.exactApproach A) ⊓ 𝓟 {q | q.2.1.IsHolomorphic fun _ => J' q.1}
  have hl : Tendsto Prod.fst l (𝓝 e₀) := tendsto_fst.mono_left inf_le_left
  have hJ' : ∀ᶠ e in 𝓝 e₀, IsAlmostComplexStructure (J' e) := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact mem_of_superset hO hO'
  refine eventually_inf_principal.1 ((exists_diffeomorph_of_approach (l := l)
    (J' := fun q => J' q.1) (v := Prod.snd) hi hc hJ'.self_of_nhds hσ hu hu' (hl.eventually hJ')
    (hJ.tendsto_structureAt hl) (hJ.exists_lipschitzOnWith hl) (tendsto_snd.mono_left inf_le_left)
    (mem_inf_of_right (mem_principal_self _)) univ_mem).mono fun q ⟨e, _⟩ => ⟨e⟩)

end BareCurves
