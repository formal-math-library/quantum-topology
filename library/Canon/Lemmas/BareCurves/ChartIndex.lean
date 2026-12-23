/-
The number of coordinates of a chart of curves that may have nodes and critical points.
-/
import Canon.Lemmas.BareCurves.Chain.Generic
import Canon.Lemmas.BareCurves.ChartDimension
import Canon.Lemmas.BareCurves.ChartParameters
import Canon.Lemmas.BareCurves.DefectVelocities
import Canon.Lemmas.BareCurves.Exact.SheetWindows
import Canon.Lemmas.BareCurves.Freezing.RigidSections
import Canon.Lemmas.BareCurves.MapFamily.ChartExists
import Canon.Lemmas.BareCurves.Position.Defects
import Canon.Lemmas.BareCurves.Position.Diffeomorph
import Canon.Lemmas.BareCurves.Position.NodeEquations
import Canon.Lemmas.BareCurves.RealVolumes
import Canon.Lemmas.BareCurves.SheetStructures
import Canon.Lemmas.BareCurves.TestTemplates

/-!
# The index of a curve

A chart of curves has as many coordinates as their equation has parameters.  At an embedded curve
this is the index of the linearised equation.  With enough parameters there are embedded curves near
each curve, and the difference of the two numbers does not depend on the parameters.

## Main results

* `BareCurves.IsChart.eventually_hasVelocities_tests`: near a curve with enough parameters all
  curves move freely at their defects.
* `BareCurves.IsChart.finrank_eq_of_isJoined`: **the number of coordinates**.
-/

open Filter Function Manifold Metric Module Set SkeinCount Topology
open BorderedRiemannSurface (IsBiholomorphism)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {A : EndoField E X} {i : M → X} {u : BareMap (range i)} {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J' : P → u.carrier → EndoField E X} {r : ℝ} {y : V → P} {v : V → BareMap (range i)}
  {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- A constant family of almost complex structures is smooth. -/
private theorem isSmoothFamily_of_const {J : EndoField E X} (hJ : IsAlmostComplexStructure J)
    (e : P) : IsSmoothFamily (fun _ : P => J) e :=
  ⟨univ, univ_mem, fun _ _ => hJ, (hJ.contMDiff.comp contMDiff_snd).contMDiffOn⟩

/-- The number of coordinates of a chart at an embedded curve. -/
private theorem IsChart.finrank_eq_of_nodes [FiniteDimensional ℝ P] [FiniteDimensional ℝ V]
    (h : IsChart i u J' r y v θ) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hA : IsAlmostComplexStructure A) (hσ : σ.IsTamed A)
    {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolumeForm A i Ω)
    (hJ : ∀ p m, J' 0 p (i m) = A (i m))
    (hJA : ∀ p, IsJoined σ (u.toFun p) (A (u.toFun p)) (J' 0 p (u.toFun p)))
    (hd : defects (E := E) i u.toFun 1 = ∅) (hn : nodes i u.toFun = ∅) :
    finrank ℝ V = finrank ℝ P := by
  obtain ⟨h1, h2, h3⟩ := h.apply_zero
  have h0 := mem_ball_self (x := (0 : V)) h.pos
  have hJ' : IsSheetFamily J' 0 u.toFun := by
    have h4 := h.isSheetFamily 0 h0
    rwa [h1, h3] at h4
  have hinj (p q) (hpq : u.toFun p = u.toFun q) : p = q := by
    by_contra h4
    exact hn.le (Or.inl ⟨q, Ne.symm h4, hpq.symm⟩ : p ∈ nodes i u.toFun)
  obtain ⟨J₂, h4, h5, h6, -, h7⟩ := exists_isSmoothFamily_eq_of_isJoined
    (isSmoothFamily_of_const hA (0 : P)) hσ u.continuous_toFun hJ' (fun p q hpq => by
      obtain rfl := hinj p q hpq
      exact .of_forall fun _ => rfl) hJA
  have hJ₂ := h4.isAlmostComplexStructure
  have hv0 : (v 0).toFun = u.toFun ∘ (θ 0).symm := by
    rw [← h3]
    exact funext fun q => by simp
  have h8 (q : (v 0).carrier) : ∀ᶠ x in 𝓝 ((v 0).toFun q),
      J' (y 0) ((θ 0).symm q) x = J₂ 0 x := by
    have h9 : Tendsto (fun x => ((0 : P), (θ 0).symm q, x)) (𝓝 ((v 0).toFun q))
        (𝓝 0 ×ˢ 𝓝ˢ (range fun p => (p, u.toFun p))) := by
      refine tendsto_const_nhds.prodMk (Tendsto.mono_right ?_ (nhds_le_nhdsSet
        (mem_range_self ((θ 0).symm q))))
      rw [hv0]
      exact (Continuous.prodMk_right _).tendsto _
    filter_upwards [h9.eventually h6] with x hx
    rw [h1]
    exact hx.symm
  obtain ⟨Ω', hΩ'⟩ := hΩ.exists_of_isTamed hA hJ₂ hσ h5 fun m => h7 0 (i m) fun p => hJ p m
  have hh := h.isHolomorphic 0 h0
  have hu : (v 0).IsHolomorphic fun _ => J₂ 0 := ⟨hh.1, fun q =>
    (hh.2 q).trans (congrArg (fun L : E →L[ℝ] E => L _) (h8 q).self_of_nhds)⟩
  have hb : IsBorderedCurve (J₂ 0) i (v 0).toFun := by
    refine isBorderedCurve_of_isHolomorphic hi hJ₂ h5 hu fun q => ?_
    refine (injective_curveDeriv_or_eq_zero fun b => hu.curveDeriv_turn (p := q)
      (hJ₂.comp_self _) b).resolve_right fun h9 => ?_
    have h10 : {q} ∈ defects (E := E) i (v 0).toFun 1 := ⟨q, rfl, h9⟩
    exact ((defects_comp_eq_empty_iff (θ 0)).1 (h3 ▸ hd)).le h10
  exact h.finrank_eq h0 h8 hb (hΩ'.isRealVolume hb.contMDiff)

/-- **Enough parameters**: the structures near a curve are a member of a family with enough
parameters. -/
private theorem exists_isFreeFor {k : ℕ} {J : u.carrier → EndoField E X}
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hA : IsAlmostComplexStructure A) (hσ : σ.IsTamed A) (hJ : ∀ p, IsAlmostComplexStructure (J p))
    (hJ' : ∀ p, ∀ᶠ q in 𝓝 (p, u.toFun p), J q.1 q.2 = J p q.2) (hJA : ∀ p m, J p (i m) = A (i m))
    (hu : u.IsHolomorphic J) (hk : k ≤ 6) (hd : ∀ j < k, defects (E := E) i u.toFun j = ∅) :
    ∃ (N : ℕ) (J₁ : (Fin 0 → ℝ) × (Fin N → ℝ) → u.carrier → EndoField E X), J₁ 0 = J ∧
      IsSheetFamily J₁ 0 u.toFun ∧ (∀ᶠ e in 𝓝 0, ∀ p, IsSmoothFamily (fun e => J₁ e p) e) ∧
      (∀ e p m, J₁ e p (i m) = A (i m)) ∧ IsFreeFor i u J₁ k := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have hr (m v v') (h : threefoldDeriv (E := E) i m v =
      structureAt A (i m) (threefoldDeriv i m v')) : v = 0 := eq_zero_of_threefoldDeriv_eq hi hσ h
  obtain ⟨O, -, hO, hne, hO'⟩ := exists_isOpen_injective_curveDeriv hi hJ hJ' (fun p m v v' h =>
    hr m v v' (h.trans (congrArg (fun L : E →L[ℝ] E => L _) (hJA p m)))) hu isOpen_univ
      (fun p => ⟨p, mem_connectedComponent, trivial⟩) hc
  have hW (q : u.carrier) : ∃ W, q ∈ O → IsOpen W ∧ u.toFun q ∈ W ∧
      InjOn u.toFun (connectedComponentIn (u.toFun ⁻¹' W) q) := by
    by_cases hq : q ∈ O
    · obtain ⟨U, hU, hUi⟩ := exists_mem_nhds_injOn hu.1 (hO' q hq).2.1
      obtain ⟨W, -, hW⟩ := exists_window u.continuous_toFun hU hUi univ_mem
      exact ⟨W, fun _ => hW⟩
    · exact ⟨∅, fun h => (hq h).elim⟩
  choose W hW using hW
  obtain ⟨N, q, R, hR, h⟩ := exists_templates_isFreeFor (P := Fin 0 → ℝ) hi hc hA hr hJ hJ' hJA hu
    hk hd hO hO' hne hW
  choose C hC hCW hRC using fun j => (hR j).2.2
  have hR' : IsTemplate (range i) R := ⟨fun j => (hR j).2.1, ⋃ j, C j, isCompact_iUnion hC,
    disjoint_iUnion_left.2 fun j => disjoint_left.2 fun x hx => (hCW j hx).2,
      fun j x hx => hRC j x fun h => hx (mem_iUnion.2 ⟨j, h⟩)⟩
  let l (j : Fin N) (p : u.carrier) : ℝ :=
    (connectedComponentIn (u.toFun ⁻¹' W (q j)) (q j)).indicator 1 p
  obtain ⟨h1, h2, h3⟩ := h l (fun _ _ _ => rfl) (fun _ => J) rfl
    ⟨fun p => isSmoothFamily_of_const (hJ p) 0, fun p =>
      (continuous_snd.tendsto ((0 : Fin 0 → ℝ), p, u.toFun p)).eventually (hJ' p)⟩
  refine ⟨N, _, h2, h1, ?_, fun e p m => ?_, h3⟩
  · obtain ⟨O₁, hO₁, h4, -⟩ := hR'.isSmoothFamily_movedField (c := 0)
      (isSmoothFamily_of_const hA (0 : Fin 0 → ℝ)) (by simp)
    obtain ⟨δ, hδ, h5⟩ := Metric.mem_nhds_iff.1 hO₁
    filter_upwards [ball_mem_nhds 0 hδ] with e he p
    have h6 : ‖e.2 * fun j => l j p‖ ≤ ‖e‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg e)).2 fun j => ?_
      have h7 : |l j p| ≤ 1 := by
        by_cases h : p ∈ connectedComponentIn (u.toFun ⁻¹' W (q j)) (q j) <;> simp [l, h]
      rw [Pi.mul_apply, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) h7).trans
        ((norm_le_pi_norm e.2 j).trans (norm_snd_le e))
    replace h6 : (e.1, e.2 * fun j => l j p) ∈ O₁ := h5 (mem_ball_zero_iff.2
      ((max_le (norm_fst_le e) h6).trans_lt (mem_ball_zero_iff.1 he)))
    have h7 := hR'.isSmoothFamily_movedField (isSmoothFamily_of_const (hJ p) e.1)
      (isUnit_of_movedField (h4 _ h6))
    exact h7.comp (g := fun e : (Fin 0 → ℝ) × (Fin N → ℝ) => (e.1, e.2 * fun j => l j p)) univ_mem
      (by fun_prop)
  · exact (movedField_eq (R := R) (J' := J p) (c := fun j => e.2 j * l j p) fun j =>
      .inr (hRC j _ fun h => (hCW j h).2 ⟨m, rfl⟩)).trans (hJA p m)

omit [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold (𝓡 3) ∞ M] in
/-- Without the first six kinds of defects there are none. -/
private theorem defects_eq_empty {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {w : S → X}
    (hw : ∀ j < 6, defects (E := E) i w j = ∅) (j : ℕ) : defects (E := E) i w j = ∅ := by
  obtain hj | hj := lt_or_ge j 6
  · exact hw j hj
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rfl

/-- **If a curve has enough parameters**, the curves near it move freely at their defects. -/
theorem IsChart.eventually_hasVelocities_tests [FiniteDimensional ℝ V] (h : IsChart i u J' r y v θ)
    {J : V → EndoField E X} (hw : IsMapFamily J i (ball 0 r) fun z p => (v z).toFun (θ z p)) {k : ℕ}
    (hk : k ≤ 6) (hd : ∀ j < k, defects (E := E) i u.toFun j = ∅)
    (hm : ∀ Q ∈ tests E i k u.toFun, MovesFreely i J' 0 u.toFun Q) :
    ∀ᶠ z in 𝓝 0, ∀ Q ∈ tests E i k fun p => (v z).toFun (θ z p),
      HasVelocities (E := E) i (fun z p => (v z).toFun (θ z p)) z Q := by
  obtain hk | rfl := hk.lt_or_eq
  · simp only [tests, hk, if_true] at hm ⊢
    exact h.eventually_forall_hasVelocities hw hd hm
  · simpa [tests] using h.eventually_hasVelocities_nodes hw (defects_eq_empty hd)
      (by simpa [tests] using hm)

/-- Near a curve with enough parameters there are curves with fewer defects. -/
private theorem IsChart.frequently_defects_eq_empty [FiniteDimensional ℝ V]
    (h : IsChart i u J' r y v θ) {J : V → EndoField E X}
    (hw : IsMapFamily J i (ball 0 r) fun z p => (v z).toFun (θ z p)) {k : ℕ}
    (hk : k ≤ 6) (hd : ∀ j < k, defects (E := E) i u.toFun j = ∅)
    (hm : ∀ Q ∈ tests E i k u.toFun, MovesFreely i J' 0 u.toFun Q) :
    ∃ᶠ z in 𝓝 0, (∀ j < k + 1, defects (E := E) i (v z).toFun j = ∅) ∧
      (k = 6 → nodes i (v z).toFun = ∅) := by
  have h0 := mem_ball_self (x := (0 : V)) h.pos
  have h1 := hw.eventually_defects_eq_empty h0 (k := k)
    (by simpa only [show (fun p => (v 0).toFun (θ 0 p)) = u.toFun from h.apply_zero.2.2] using hd)
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1
    ((h1.and (h.eventually_hasVelocities_tests hw hk hd hm)).and (isOpen_ball.eventually_mem h0))
  have hw' := hw.mono isOpen_ball fun z hz => (h2 z hz).2
  obtain hk | rfl := hk.lt_or_eq
  · simp only [tests, hk, if_true] at h2
    refine ((hw'.frequently_defects_eq_empty (fun z hz => (h2 z hz).1.1) (fun z hz => (h2 z hz).1.2)
      (mem_ball_self hρ)).and_eventually h1).mono fun z hz =>
        ⟨fun j hj => (defects_comp_eq_empty_iff (θ z)).1 ?_, fun h => (hk.ne h).elim⟩
    obtain hj | rfl := (Nat.lt_succ_iff.1 hj).lt_or_eq
    exacts [hz.2 j hj, hz.1]
  · refine ((hw'.frequently_nodes_eq_empty (fun z hz => defects_eq_empty (h2 z hz).1.1)
      (fun z hz => (h2 z hz).1.2 _ (by simp [tests])) (mem_ball_self hρ)).and_eventually h1).mono
        fun z hz => ⟨fun j _ => (defects_comp_eq_empty_iff (θ z)).1 (defects_eq_empty hz.2 j),
          fun _ => (θ z).surjective.preimage_injective ((nodes_comp (θ z)).symm.trans hz.1)⟩

omit [FiniteDimensional ℝ E] [T2Space X] [IsManifold (𝓡 3) ∞ M] in
/-- A property that holds near a curve holds for the curves near it. -/
private theorem IsChart.eventually_forall (h : IsChart i u J' r y v θ)
    {Q : P × u.carrier × X → Prop} (hQ : ∀ p, ∀ᶠ x in 𝓝 (0, p, u.toFun p), Q x) :
    ∀ᶠ z in 𝓝 0, ∀ p, Q (y z, p, (v z).toFun (θ z p)) := by
  have h0 : ball (0 : V) r ∈ 𝓝 0 := ball_mem_nhds 0 h.pos
  obtain ⟨h1, -, h3⟩ := h.apply_zero
  refine (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : V))
    (P := fun z p => Q (y z, p, (v z).toFun (θ z p))) fun p _ => ?_).mono fun z hz p => hz p trivial
  have h4 := h.contMDiffOn.continuousOn.continuousAt (x := (0, p)) (prod_mem_nhds h0 univ_mem)
  refine ((ContinuousAt.comp (x := ((0 : V), p)) (g := y)
    (h.contDiffOn.continuousOn.continuousAt h0) continuousAt_fst).prodMk
      (continuousAt_snd.prodMk h4)).eventually ?_
  change ∀ᶠ x in 𝓝 (y 0, p, (v 0).toFun (θ 0 p)), Q x
  rw [h1, show (v 0).toFun (θ 0 p) = u.toFun p from congrFun h3 p]
  exact hQ p

/-- The number of coordinates, by induction on the defects. -/
private theorem finrank_eq_of_defects (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (hA : IsAlmostComplexStructure A) (hσ : σ.IsTamed A)
    {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolumeForm A i Ω) (n : ℕ) :
    ∀ {k : ℕ}, k + n = 7 → ∀ {u : BareMap (range i)} {P : Type} [NormedAddCommGroup P]
      [NormedSpace ℝ P] [FiniteDimensional ℝ P] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V] {J' : P → u.carrier → EndoField E X} {r : ℝ} {y : V → P}
      {v : V → BareMap (range i)} {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier},
      IsChart i u J' r y v θ → (∀ p m, J' 0 p (i m) = A (i m)) →
      (∀ p, IsJoined σ (u.toFun p) (A (u.toFun p)) (J' 0 p (u.toFun p))) →
      (∀ j < k, defects (E := E) i u.toFun j = ∅) → (k = 7 → nodes i u.toFun = ∅) →
        finrank ℝ V = finrank ℝ P := by
  induction n with
  | zero =>
    rintro k hk u P _ _ _ V _ _ _ J' r y v θ h hJ hJA hd hn
    exact h.finrank_eq_of_nodes hi hA hσ hΩ hJ hJA (hd 1 (by omega)) (hn hk)
  | succ n ih =>
    rintro k hk u P _ _ _ V _ _ _ J' r y v θ h hJ hJA hd -
    have hE : finrank ℝ E = 6 := by rw [hi.2.1, finrank_euclideanSpace_fin]
    have hi' := FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hi.1
    have hr (m v v') (h : threefoldDeriv (E := E) i m v =
      structureAt A (i m) (threefoldDeriv i m v')) : v = 0 := eq_zero_of_threefoldDeriv_eq hi hσ h
    obtain ⟨h1, h2, h3⟩ := h.apply_zero
    have h0 := mem_ball_self (x := (0 : V)) h.pos
    have hS : IsSheetFamily J' 0 u.toFun := by
      have h4 := h.isSheetFamily 0 h0
      rwa [h1, h3] at h4
    have hJ' (p) := (hS.1 p).isAlmostComplexStructure
    have hu : u.IsHolomorphic (J' 0) := by
      have h4 := (h.isHolomorphic 0 h0).comp h2 h3 fun q => by rw [h1]; exact (hJ' _).comp_self
      simpa only [h1, (θ 0).symm_apply_apply] using h4
    -- a family with enough parameters
    obtain ⟨N, J₁, h4, h5, h6, h7, hf⟩ := exists_isFreeFor hi hc hA hσ hJ' (fun p =>
      ((Continuous.prodMk_right (0 : P)).tendsto (p, u.toFun p)).eventually (hS.2 p)) hJ hu
        (Nat.le_of_lt_succ (by omega : k < 7)) hd
    obtain ⟨d, r₁, y₁, v₁, θ₁, h'⟩ := exists_isChart_of_isTotallyReal hi h6 h5
      (fun p m v v' h8 => hr m v v' (h8.trans (congrArg (fun L : E →L[ℝ] E => L _) (h7 0 p m))))
      (h4 ▸ hu) hf.isOntoFor
    have hw : IsMapFamily (fun _ => A) i (ball 0 r₁) fun z p => (v₁ z).toFun (θ₁ z p) :=
      h'.isMapFamily hE hi' hc (J := fun _ => A) (fun z _ => isSmoothFamily_of_const hA _)
        (fun z _ p m => h7 _ p m) fun z _ => hr
    have h8 := eventually_isJoined (isSmoothFamily_of_const hA (0 : (Fin 0 → ℝ) × (Fin N → ℝ))) hσ
      u.continuous_toFun h5 (by rwa [h4])
    replace h8 := h'.eventually_forall fun p => h8.filter_mono (by
      rw [nhds_prod_eq]
      exact prod_mono le_rfl (nhds_le_nhdsSet (mem_range_self p)))
    have h9 : Tendsto y₁ (𝓝 0) (𝓝 0) := by
      have h9 := h'.contDiffOn.continuousOn.continuousAt (ball_mem_nhds 0 h'.pos)
      rwa [ContinuousAt, h'.apply_zero.1] at h9
    obtain ⟨z₀, ⟨hz1, hz2⟩, hz3, hz4, hz5⟩ := ((h'.frequently_defects_eq_empty hw (by omega) hd
      hf.movesFreely).and_eventually (h8.and ((h9.eventually h6.eventually_nhds).and
        (isOpen_ball.eventually_mem (mem_ball_self h'.pos))))).exists
    obtain ⟨r₂, θ₂, h10, -⟩ := h'.exists_translate hz5 (g := .refl _ _ _)
      BorderedRiemannSurface.isBiholomorphism_refl rfl
      (J₂ := fun e q => J₁ (y₁ z₀ + e) ((θ₁ z₀).symm q)) (by
        have h10 : Tendsto (y₁ z₀ + ·) (𝓝 0) (𝓝 (y₁ z₀)) := by
          simpa using (continuous_const_add (y₁ z₀)).tendsto 0
        filter_upwards [h10.eventually hz4] with e he q
        exact (he _).comp univ_mem (contDiff_const.add contDiff_id).contDiffOn)
      fun p => .of_forall fun q => by simp
    have h11 := ih (k := k + 1) (by omega) h10 (fun p m => h7 _ _ m) (fun q => by
      obtain ⟨p, rfl⟩ := (θ₁ z₀).surjective q
      simpa using hz3 p) hz1 fun hk => hz2 (by omega)
    have h12 := h.finrank_add_finrank_eq hi' h' fun p => by simp [h4]
    omega

/-- **A chart of curves has as many coordinates as the equation has parameters**, if the structures
along its first curve are joined with a tamed one that has a real volume form. -/
theorem IsChart.finrank_eq_of_isJoined [FiniteDimensional ℝ P] [FiniteDimensional ℝ V]
    (h : IsChart i u J' r y v θ) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hA : IsAlmostComplexStructure A) (hσ : σ.IsTamed A)
    {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolumeForm A i Ω)
    (hJ : ∀ p m, J' 0 p (i m) = A (i m))
    (hJA : ∀ p, IsJoined σ (u.toFun p) (A (u.toFun p)) (J' 0 p (u.toFun p))) :
    finrank ℝ V = finrank ℝ P :=
  finrank_eq_of_defects hi hc hA hσ hΩ 7 (k := 0) rfl h hJ hJA (by simp) (by simp)

end BareCurves
