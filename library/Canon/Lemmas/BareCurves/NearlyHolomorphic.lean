/-
Lemmas only: the holomorphic maps near a given one are nearly holomorphic.
-/
import Canon.Lemmas.BareCurves.NodeSum
import Canon.Lemmas.BareCurves.SolvedBranches

/-!
# Nearly holomorphic maps

A map that is holomorphic for a structure near `J` is nearly holomorphic for `J`.  So the
holomorphic maps near a given one, and the solutions of small perturbations, are near it also in the
sense of `BareCurves.nearbyAt`.

## Main results

* `BareCurves.eventually_isWithin_of_lt`: to be close to `J` is an open condition.
* `BareCurves.eventually_forall_around`: the values of the maps near a given one.
* `BareCurves.exists_forall_isNearlyHolomorphic`: the holomorphic maps near a given one.
* `BareCurves.exists_forall_near_le`: the solutions near a given one.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The bare maps near `u` have their values near those of `u`. -/
theorem eventually_forall_around {X : Type} [TopologicalSpace X] {L : Set X} {t : ℝ} {u : BareMap L}
    {R : ℝ × X → Prop} (h : ∀ p, ∀ᶠ q in 𝓝 (t, u.toFun p), R q) :
    ∀ᶠ q in around t u, ∀ y, R (q.1, q.2.toFun y) := by
  have h1 : ∀ᶠ q in 𝓝ˢ ({t} ×ˢ range u.toFun), R q := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro ⟨_, _⟩ ⟨rfl, p, rfl⟩
    exact h p
  obtain ⟨N, U, hN, hU, htN, huU, hNU⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_range u.continuous_toFun) (isOpen_interior (s := {q | R q}))
    (subset_interior_iff_mem_nhdsSet.2 h1)
  refine mem_iSup.2 fun P => mem_map.2 ?_
  have h2 : {q : Σ v : BareMap L, u.carrier → v.carrier | ∀ y, q.1.toFun y ∈ U} ∈
      u.exactApproach P := by
    refine mem_of_superset (mem_iInf_of_mem univ (mem_iInf_of_mem ⟨isOpen_univ, subset_univ _⟩
      (mem_iInf_of_mem (univ ×ˢ U) (mem_iInf_of_mem ⟨isOpen_univ.prod hU, fun p =>
        ⟨mem_univ _, huU (mem_range_self p)⟩⟩ (mem_principal_self _))))) fun q hq y => ?_
    by_cases hy : y ∈ q.2 '' univᶜ
    · simp at hy
    · obtain ⟨p, -, hp⟩ := hq.2.2 y hy
      exact hp.2
  exact mem_of_superset (prod_mem_prod (hN.mem_nhds (htN rfl)) h2) fun q hq y =>
    interior_subset (hNU ⟨hq.1, hq.2 y⟩)

/-- The quadratic form of a two-form and two endomorphisms, on multiples. -/
private theorem apply_smul_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E [⋀^Fin 2]→L[ℝ] ℝ) (A B : E →L[ℝ] E) (c : ℝ) (w : E) :
    f ![B (c • w), A (B (c • w))] = c ^ 2 * f ![B w, A (B w)] := by
  rw [map_smul, map_smul, smul_apply_two, apply_two_swap, smul_apply_two, apply_two_swap]
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A smooth family of endomorphisms that is close to `J` at a point is so nearby. -/
theorem eventually_isWithin_of_lt {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) {A : P → EndoField E X} {q₀ : P × X}
    (hA : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (A q.1 q.2)) q₀) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : ε < δ)
    (h : IsWithin σ J ε q₀.2 (A q₀.1 q₀.2) (J q₀.2)) :
    ∀ᶠ q in 𝓝 q₀, IsWithin σ J δ q.2 (A q.1 q.2) (J q.2) := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) q₀.2
  have he := e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) q₀.2)
  let V (r : (P × X) × E) : TangentSpace 𝓘(ℝ, E) r.1.2 := e.symmL ℝ r.1.2 r.2
  have hV (b : E) : ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun r : (P × X) × E => Bundle.TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) r.1.2 (V r))
        (q₀, b) := by
    have h1 := (e.contMDiffOn_symm (IB := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt
      (x := (q₀.2, b)) (e.open_target.mem_nhds (by
        rw [e.mem_target]
        exact mem_of_mem_nhds he))
    have h2 : ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun r : (P × X) × E => (r.1.2, r.2)) (q₀, b) :=
      (contMDiffAt_fst.snd).prodMk contMDiffAt_snd
    refine (h1.comp_of_eq h2 rfl).congr_of_eventuallyEq ?_
    have h3 : ∀ᶠ r : (P × X) × E in 𝓝 (q₀, b), r.1.2 ∈ e.baseSet :=
      (continuous_snd.comp continuous_fst).continuousAt.eventually he
    filter_upwards [h3] with r hr
    exact (congrArg (Bundle.TotalSpace.mk _) (e.symmL_apply hr r.2)).trans (e.mk_symm hr r.2)
  have hJs (b : E) : ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun r : (P × X) × E => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) r.1.2
        (J r.1.2)) (q₀, b) :=
    (hJ.contMDiff.comp (contMDiff_snd.comp contMDiff_fst)) (q₀, b)
  have hAs (b : E) : ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun r : (P × X) × E => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) r.1.2
        (A r.1.1 r.1.2)) (q₀, b) :=
    hA.comp (q₀, b) contMDiffAt_fst
  have hF (b : E) : ContinuousAt (fun r : (P × X) × E => σ.toFun r.1.2
      ![(A r.1.1 r.1.2 - J r.1.2) (V r), J r.1.2 ((A r.1.1 r.1.2 - J r.1.2) (V r))]) (q₀, b) := by
    have h1 := (hAs b).clm_bundle_apply (hV b)
    have h2 := (hJs b).clm_bundle_apply (hV b)
    have h3 := (hJs b).clm_bundle_apply h1
    have h4 := (hJs b).clm_bundle_apply h2
    refine ((((continuousAt_apply (σ := σ) h1.continuousAt h3.continuousAt).sub
      (continuousAt_apply (σ := σ) h1.continuousAt h4.continuousAt)).sub
      (continuousAt_apply (σ := σ) h2.continuousAt h3.continuousAt)).add
      (continuousAt_apply (σ := σ) h2.continuousAt h4.continuousAt)).congr (.of_forall fun r => ?_)
    exact (apply_two_sub (E := E) (σ.toFun r.1.2) (J r.1.2) _ _).symm
  have hG (b : E) : ContinuousAt (fun r : (P × X) × E => σ.toFun r.1.2 ![V r, J r.1.2 (V r)])
      (q₀, b) :=
    continuousAt_apply (hV b).continuousAt ((hJs b).clm_bundle_apply (hV b)).continuousAt
  have h1 : ∀ᶠ q in 𝓝 q₀, ∀ b ∈ Metric.sphere (0 : E) 1, σ.toFun q.2
      ![(A q.1 q.2 - J q.2) (V (q, b)), J q.2 ((A q.1 q.2 - J q.2) (V (q, b)))] <
        δ ^ 2 * σ.toFun q.2 ![V (q, b), J q.2 (V (q, b))] := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun b hb => ?_
    refine (hF b).eventually_lt ((hG b).const_mul _) ?_
    have h2 : V (q₀, b) ≠ 0 := fun h0 => by
      have h3 := e.continuousLinearMapAt_symmL (R := ℝ) (mem_of_mem_nhds he) b
      have h4 : b = 0 := h3.symm.trans ((congrArg _ h0).trans (map_zero _))
      simp [h4] at hb
    exact (h (V (q₀, b))).trans_lt (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hδ hε two_ne_zero)
      (hσ _ _ h2))
  filter_upwards [h1, continuous_snd.continuousAt.eventually he] with q hq hqe v
  let b := e.continuousLinearMapAt ℝ q.2 v
  have hv : e.symmL ℝ q.2 b = v := e.symmL_continuousLinearMapAt hqe v
  rcases eq_or_ne b 0 with hb | hb
  · obtain rfl : v = 0 := by rw [← hv, hb, map_zero]
    have h2 (B : E →L[ℝ] E) := apply_smul_smul (E := E) (σ.toFun q.2) (J q.2) B 0 0
    simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h2
    exact ((h2 (A q.1 q.2 - J q.2)).trans (mul_zero _).symm).trans_le
      (congrArg _ (h2 (.id ℝ E)).symm).le
  have h2 := hq (‖b‖⁻¹ • b) (by simp [norm_smul, hb])
  have h3 : V (q, ‖b‖⁻¹ • b) = ‖b‖⁻¹ • v := (map_smul _ _ _).trans (congrArg _ hv)
  rw [h3] at h2
  have h4 := apply_smul_smul (E := E) (σ.toFun q.2) (J q.2) (A q.1 q.2 - J q.2) ‖b‖⁻¹ v
  have h5 := apply_smul_smul (E := E) (σ.toFun q.2) (J q.2) (.id ℝ E) ‖b‖⁻¹ v
  have h6 := (h4.symm.trans_lt h2).trans_eq (congrArg _ h5)
  rw [mul_left_comm] at h6
  exact (lt_of_mul_lt_mul_left h6 (sq_nonneg _)).le

/-- The same with twice the distance. -/
theorem eventually_isWithin_two_mul {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) {A : P → EndoField E X} {q₀ : P × X}
    (hA : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (A q.1 q.2)) q₀) {ε : ℝ} (hε : 0 < ε)
    (h : IsWithin σ J ε q₀.2 (A q₀.1 q₀.2) (J q₀.2)) :
    ∀ᶠ q in 𝓝 q₀, IsWithin σ J (2 * ε) q.2 (A q.1 q.2) (J q.2) :=
  eventually_isWithin_of_lt hJ hσ hA hε.le (by linarith) h

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X} {K : Set X}

/-- Structures that are close to `J s` are close to `J t` at all times `s` near `t`, with one bound
for all times `t` in the unit interval. -/
theorem exists_forall_eventually_isWithin (hJ : ∀ t, IsSmoothFamily J t)
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J) (hK : IsCompact K) :
    ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝 t, ∀ x ∈ K,
      ∀ A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
        IsWithin (σ s) (J s) ε x A (J s x) → IsWithin (σ t) (J t) (1 / 2) x A (J t x) ∧
          ∀ v, (σ t).toFun x ![v, J t x v] ≤ 4 * (σ t).toFun x ![v, A v] := by
  choose ε hε N hN htN h using fun t₀ => hσ'.exists_nearby (hJ t₀) hσ hK one_pos
  obtain ⟨s, -, hs⟩ := isCompact_Icc.elim_nhds_subcover N (s := Icc (0 : ℝ) 1)
    fun t _ => (hN t).mem_nhds (htN t)
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ s, r ≤ ε t := (s.eventually_all).2 fun t _ =>
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hε t))
  obtain ⟨r, hr, hr'⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨r, hr', fun t ht => ?_⟩
  obtain ⟨t₀, ht₀, htt⟩ := mem_iUnion₂.1 (hs ht)
  filter_upwards [(hN t₀).mem_nhds htt] with s' hs' x hx A hA
  exact ((h t₀ s' hs' x hx).1 A (isWithin_mono (hσ _) (le_of_lt hr') (hr t₀ ht₀) hA)).2.2 t htt

variable {L : Set X}

omit [FiniteDimensional ℝ E] in
/-- A map that is holomorphic for a structure near `J` is nearly holomorphic. -/
theorem isNearlyHolomorphic_of_forall {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    {u : BareMap L} {A : u.carrier → EndoField E X} (hu : u.IsHolomorphic A)
    (hA : ∀ p, (A p (u.toFun p)).comp (A p (u.toFun p)) =
      -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (u.toFun p)))
    (h : ∀ p, IsWithin σ J (1 / 2) (u.toFun p) (A p (u.toFun p)) (J (u.toFun p)) ∧
      ∀ v, σ.toFun (u.toFun p) ![v, J (u.toFun p) v] ≤
        4 * σ.toFun (u.toFun p) ![v, A p (u.toFun p) v]) : IsNearlyHolomorphic σ J u := by
  refine isNearlyHolomorphic_of_isHolomorphic hu hA fun p b => ?_
  have h1 := (h p).1 b
  rw [sub_apply] at h1
  exact ⟨by linarith, (h p).2 b⟩

/-- The holomorphic maps near `u` are nearly holomorphic. -/
theorem exists_forall_isNearlyHolomorphic (hJ : ∀ t, IsSmoothFamily J t)
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J) (hK : IsCompact K) :
    ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ J' : ℝ → EndoField E X, IsSmoothFamily J' t →
      ∀ u : BareMap L, (∀ p, u.toFun p ∈ K) →
        (∀ p, IsWithin (σ t) (J t) ε (u.toFun p) (J' t (u.toFun p)) (J t (u.toFun p))) →
          ∀ᶠ q in around t u, q.2.IsHolomorphic (fun _ => J' q.1) →
            IsNearlyHolomorphic (σ t) (J t) q.2 := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  obtain ⟨K', hK', hKK⟩ := exists_compact_superset hK
  obtain ⟨ε, hε, h⟩ := exists_forall_eventually_isWithin hJ hσ hσ' hK'
  refine ⟨ε / 2, half_pos hε, fun t ht J' hJ' u hu hw => ?_⟩
  obtain ⟨O, hO, hJ₀, hJO⟩ := hJ'
  have h1 : ∀ᶠ q in around t u, ∀ y, q.2.toFun y ∈ K' ∧ IsWithin (σ t) (J t) ε (q.2.toFun y)
      (J' q.1 (q.2.toFun y)) (J t (q.2.toFun y)) ∧ (J' q.1 (q.2.toFun y)).comp
        (J' q.1 (q.2.toFun y)) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (q.2.toFun y)) :=
    eventually_forall_around (R := fun q => q.2 ∈ K' ∧ IsWithin (σ t) (J t) ε q.2 (J' q.1 q.2)
      (J t q.2) ∧ (J' q.1 q.2).comp (J' q.1 q.2) =
        -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) q.2)) fun p => by
      have h2 := eventually_isWithin_two_mul (hJ t).isAlmostComplexStructure (hσ t)
        (q₀ := (t, u.toFun p)) (hJO.contMDiffAt (prod_mem_nhds hO univ_mem)) (half_pos hε) (hw p)
      rw [mul_div_cancel₀ _ two_ne_zero] at h2
      have h3 : ∀ᶠ q : ℝ × X in 𝓝 (t, u.toFun p), q.1 ∈ O :=
        continuous_fst.continuousAt.preimage_mem_nhds hO
      exact (continuous_snd.continuousAt.eventually (mem_interior_iff_mem_nhds.1
        (hKK (hu p)))).and (h2.and (h3.mono fun q hq => (hJ₀ q.1 hq).comp_self q.2))
  filter_upwards [h1] with q hq hol
  exact isNearlyHolomorphic_of_forall hol (fun y => (hq y).2.2) fun y =>
    (h t ht).self_of_nhds _ (hq y).1 _ (hq y).2.1

variable {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ _) 2)} {n : ℤ} {a ε₀ : ℝ}

/-- The solutions near `u` are nearly holomorphic. -/
theorem exists_forall_near_le (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hσ' : IsContinuousFamily σ J) (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ L),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, near (Γ.solutions 𝒜 n) t u ≤ nearbyAt σ J t u := by
  obtain ⟨ε, hε, h⟩ := exists_forall_eventually_isWithin hJ hσ hσ' hK
  refine ⟨min ε ε₀, lt_min hε hε₀, fun J₀ Γ hΓ t ht u => ?_⟩
  rw [nearbyAt_eq]
  refine le_inf (inf_le_left.trans (iSup_mono fun P => map_mono
    (Filter.prod_mono nhdsWithin_le_nhds le_rfl))) (le_principal_iff.2 ?_)
  refine eventually_inf_principal.2 (mem_iSup.2 fun P => mem_map.2 ?_)
  have h1 : ∀ᶠ s in 𝓝[Icc 0 1] t, s ∈ Icc (0 : ℝ) 1 := self_mem_nhdsWithin
  filter_upwards [tendsto_fst.eventually (h1.and (nhdsWithin_le_nhds (h t ht)))] with q hq
  rintro ⟨⟨k, hk⟩, hq'⟩
  have hw (p x) := hΓ q.1 hq.1 q.2.1 k p x
  have hq'' := (hA q.1 hq.1 q.2.1 _ (fun p => isWithin_mono (hσ _) (lt_min hε hε₀).le
    (min_le_right _ _) (hw _ _)) hk hq'.1 hq'.2).1
  exact isNearlyHolomorphic_of_forall hk (fun p => Γ.comp_self q.1 q.2.1 k p _)
    fun p => hq.2 _ (hq'' p) _
    (isWithin_mono (hσ _) (lt_min hε hε₀).le (min_le_left _ _) (hw _ _))

end BareCurves
