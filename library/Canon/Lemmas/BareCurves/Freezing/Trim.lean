/-
Smooth families of almost complex structures near a curve, and near one structure elsewhere.
-/
import Canon.Lemmas.BareCurves.ApproachGraph
import Canon.Lemmas.BareCurves.CurveCharts
import Canon.Lemmas.BareCurves.CutStructure
import Canon.Lemmas.BareCurves.Linear.SheetForms
import Canon.Lemmas.BareCurves.NearlyHolomorphic

/-!
# Trimmed families

The curves near a given one only see the almost complex structures near its image.  So a family of
structures that is close to `J` along a curve may be replaced by one that is close to `J`
everywhere.

## Main results

* `BareCurves.IsChart.exists_congr`: charts depend on the structures near the curve only.
* `BareCurves.IsSmoothFamily.exists_trimmed`: trimmed families.
-/

open Bundle Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J' : P → EndoField E X}

/-- **Charts** depend on the structures near the curve only. -/
theorem IsChart.exists_congr [T2Space X] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {u : BareMap (range i)} {r : ℝ} {y : V → P} {v : V → BareMap (range i)}
    {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}
    (h : IsChart i u (fun e _ => J' e) r y v θ) {J₁ : P → EndoField E X} (hJ₁ : IsSmoothFamily J₁ 0)
    (h' : ∀ p, ∀ᶠ q in 𝓝 ((0 : P), u.toFun p), J₁ q.1 q.2 = J' q.1 q.2) :
    ∃ r' ≤ r, IsChart i u (fun e _ => J₁ e) r' y v θ := by
  let N : Set (P × X) := interior {q | J₁ q.1 q.2 = J' q.1 q.2}
  have hNJ {q : P × X} (hq : q ∈ N) : J₁ q.1 q.2 = J' q.1 q.2 :=
    interior_subset (s := {q : P × X | J₁ q.1 q.2 = J' q.1 q.2}) hq
  have hr := ball_mem_nhds (0 : V) h.pos
  have hy : Tendsto y (𝓝 0) (𝓝 0) := by
    have h1 := h.contDiffOn.continuousOn.continuousAt hr
    rwa [ContinuousAt, h.apply_zero.1] at h1
  have h1 : ∀ᶠ z in 𝓝 (0 : V), IsSmoothFamily J₁ (y z) := by
    obtain ⟨O, hO, hJO, hs⟩ := hJ₁
    filter_upwards [hy.eventually (eventually_eventually_nhds.2 hO)] with z hz
    exact ⟨O, hz, hJO, hs⟩
  have h2 : ∀ᶠ z in 𝓝 (0 : V), ∀ p ∈ (univ : Set u.carrier), (y z, (v z).toFun (θ z p)) ∈ N := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_
    have h3 := (h.contMDiffOn.contMDiffAt (x := (0, p)) (prod_mem_nhds hr univ_mem)).continuousAt
    have h4 : (v 0).toFun (θ 0 p) = u.toFun p := congrFun h.apply_zero.2.2 p
    rw [ContinuousAt, h4] at h3
    exact ((hy.comp (continuous_fst.tendsto' (0, p) 0 rfl)).prodMk_nhds h3).eventually
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 (h' p)))
  obtain ⟨r', hr', hr1⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  have hb : ball (0 : V) (min r r') ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hN {z : V} (hz : z ∈ ball 0 (min r r')) (q : (v z).carrier) : (y z, (v z).toFun q) ∈ N := by
    have h3 := (hr1 z (ball_subset_ball (min_le_right _ _) hz)).2 ((θ z).symm q) trivial
    rwa [(θ z).apply_symm_apply] at h3
  have hJ {z : V} (hz : z ∈ ball 0 (min r r')) (q : (v z).carrier) :
      J₁ (y z) ((v z).toFun q) = J' (y z) ((v z).toFun q) :=
    hNJ (hN hz q)
  have hE {z : V} (hz : z ∈ ball 0 (min r r')) (c : P) (ξ : (v z).carrier → E) (q : (v z).carrier)
      (b : EuclideanSpace ℝ (Fin 2)) :
      sheetEquation (fun e (_ : (v z).carrier) => J₁ e) (y z) (v z).toFun c ξ q b =
        sheetEquation (fun e (_ : (v z).carrier) => J' e) (y z) (v z).toFun c ξ q b := by
    have h3 := isOpen_interior.mem_nhds (hN hz q)
    have h4 : ∀ᶠ x in 𝓝 ((v z).toFun q), J₁ (y z) x = J' (y z) x :=
      ((Continuous.prodMk_right (y z)).continuousAt.eventually h3).mono fun x hx => hNJ hx
    have h5 : ∀ᶠ e in 𝓝 (y z), J₁ e ((v z).toFun q) = J' e ((v z).toFun q) :=
      ((Continuous.prodMk_left ((v z).toFun q)).continuousAt.eventually h3).mono fun x hx => hNJ hx
    refine congrArg₂ (· + ·) (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L b)
      (linearisedEquation_congr_structure h4)) (congrArg (fun L : P →L[ℝ] E => L c)
        (EventuallyEq.fderiv_eq ?_))
    filter_upwards [h5] with e he
    exact congrArg (fun L : E →L[ℝ] E => L _) he
  refine ⟨min r r', min_le_left _ _, lt_min h.pos hr', h.apply_zero, h.contDiffOn.mono hb,
    h.contMDiffOn.mono (prod_mono hb subset_rfl), ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨j, hj, hj'⟩ := h.exists_surface
    exact ⟨j, hj.mono (prod_mono hb subset_rfl), fun z hz => hj' z (hb hz)⟩
  · exact ⟨fun _ => (hr1 z (ball_subset_ball (min_le_right _ _) hz)).1,
      fun _ => .of_forall fun _ => rfl⟩
  · exact (isHolomorphic_congr fun q => hJ hz q).2 (h.isHolomorphic z (hb hz))
  · intro f hf hf'
    obtain ⟨c, ξ, hξ, h3⟩ := h.isOntoFor z (hb hz) f hf fun q b => (hf' q b).trans
      (congrArg (fun L : E →L[ℝ] E => -L (f q b)) (hJ hz q))
    exact ⟨c, ξ, hξ, fun q b => (hE hz c ξ q b).trans (h3 q b)⟩
  · intro c ξ hξ β hβ h3
    exact h.existsUnique_tangent z (hb hz) c ξ hξ β hβ fun q b =>
      (hE hz c ξ q b).symm.trans (h3 q b)
  · obtain ⟨D, hD, h3⟩ := h.exists_unique
    refine ⟨D, hD, fun D' hD' z₀ hz₀ O hO A => ?_⟩
    have h4 : {y z₀} ×ˢ range (v z₀).toFun ⊆ N := by
      rintro ⟨_, _⟩ ⟨rfl, q, rfl⟩
      exact hN hz₀ q
    obtain ⟨N₁, U₁, hN₁, hU₁, hyN, hvU, hNU⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_range (v z₀).continuous_toFun) isOpen_interior h4
    filter_upwards [h3 D' hD' z₀ (hb hz₀) O hO A, prod_mem_prod (hN₁.mem_nhds (hyN rfl))
      (eventually_forall_mem_of_approach (v z₀) A (isOpen_univ.prod hU₁) fun p =>
        ⟨trivial, hvU (mem_range_self p)⟩)] with q hq hq' θ' hθ' hqJ
    have h5 (p : q.2.1.carrier) : J₁ q.1 (q.2.1.toFun p) = J' q.1 (q.2.1.toFun p) := by
      have h6 := (hq'.2 θ'.toHomeomorph hθ' (θ'.symm p)).2
      have h7 : θ'.toHomeomorph (θ'.symm p) = p := θ'.apply_symm_apply p
      rw [h7] at h6
      exact hNJ (hNU (a := (q.1, q.2.1.toFun p)) ⟨hq'.1, h6⟩)
    obtain ⟨z, hz, hR, hz'⟩ := hq θ' hθ' ((isHolomorphic_congr h5).1 hqJ)
    exact ⟨z, hz, hR, fun z' h => hz' z' (hb h)⟩
  · obtain ⟨D, hD, h3⟩ := h.comp_eq
    exact ⟨D, hD, fun z hz z' hz' => h3 z (hb hz) z' (hb hz')⟩

variable [FiniteDimensional ℝ E] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- **Trimmed families**: the structures `J' e` near a compact set, extended by structures near
`J`, and by `J` outside of a given neighbourhood `U'`. -/
theorem IsSmoothFamily.exists_trimmed [T2Space X] [SecondCountableTopology X]
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hJ' : IsSmoothFamily J' 0) {S : Type} [TopologicalSpace S] [CompactSpace S] {u : S → X}
    (hu : Continuous u) {U' : Set X} (hU' : IsOpen U') (hu' : ∀ p, u p ∈ U') {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 8) (h : ∀ p, IsWithin σ J δ (u p) (J' 0 (u p)) (J (u p))) :
    ∃ J₁ : P → EndoField E X, IsSmoothFamily J₁ 0 ∧
      (∀ p, ∀ᶠ q in 𝓝 ((0 : P), u p), J₁ q.1 q.2 = J' q.1 q.2) ∧ (∀ e, ∀ x ∉ U', J₁ e x = J x) ∧
      ∀ᶠ e in 𝓝 0, ∀ x, IsWithin σ J (4 * δ) x (J₁ e x) (J x) ∧ (J' e x = J x → J₁ e x = J x) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  obtain ⟨O₀, hO₀, hJO, hJs⟩ := hJ'
  have h1 : ∀ᶠ q in 𝓝ˢ ({(0 : P)} ×ˢ range u), IsWithin σ J (2 * δ) q.2 (J' q.1 q.2) (J q.2) := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro ⟨_, _⟩ ⟨rfl, p, rfl⟩
    exact eventually_isWithin_two_mul hJ hσ
      (hJs.contMDiffAt (prod_mem_nhds hO₀ univ_mem)) hδ (h p)
  rw [isCompact_singleton.nhdsSet_prod_eq (isCompact_range hu), nhdsSet_singleton] at h1
  obtain ⟨O₁, hO₁, U₁, hU₁, hOU⟩ := mem_prod_iff.1 h1
  obtain ⟨U, hU, huU, hUU₁⟩ := mem_nhdsSet_iff_exists.1
    (inter_mem hU₁ (hU'.mem_nhdsSet.2 (range_subset_iff.2 hu')))
  obtain ⟨t, ht, hut, htU⟩ := exists_compact_between (isCompact_range hu) hU huU
  obtain ⟨θ, hθ1, hθ0, hθ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, E)
    (isCompact_range hu).isClosed hut
  obtain ⟨O, hOO, hO, h0O⟩ := _root_.mem_nhds_iff.1 (inter_mem hO₀ hO₁)
  have h2 : 0 ≤ 2 * δ := by linarith
  have h2' : 2 * δ ≤ 1 / 4 := by linarith
  have key {e : P} (he : e ∈ O) {x : X} (hx : x ∈ U) : IsWithin σ J (2 * δ) x (J' e x) (J x) :=
    @hOU (e, x) ⟨(hOO he).2, (hUU₁ hx).1⟩
  let J₁ (e : P) : EndoField E X := cutStructure J θ (J' e)
  have hJ₁ (e : P) {x : X} (hx : x ∉ t) : J₁ e x = J x := cutStructure_eq_left (.inl (hθ0 x hx))
  have hs (q : P × X) (hq : q.1 ∈ O) : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun q : P × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J₁ q.1 q.2)) q := by
    have h3 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun q : P × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J q.2)) q := (hJ.contMDiff.comp contMDiff_snd) q
    by_cases hx : q.2 ∈ U
    · exact contMDiffAt_cutStructure (θ.contMDiff q.2) hJ (hJs.contMDiffAt (prod_mem_nhds
        (mem_of_superset (hO.mem_nhds hq) fun _ h => (hOO h).1) univ_mem))
          (isUnit_add_of_isWithin hJ hσ h2 h2' (key hq hx))
          (isUnit_one_add_cutCoefficient hJ h2 h2' (key hq hx) (hθ q.2) hσ)
    · refine h3.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (ht.isClosed.isOpen_compl.mem_nhds fun h => hx (htU h))] with q' hq'
      exact congrArg (TotalSpace.mk' (E →L[ℝ] E) q'.2) (hJ₁ q'.1 hq')
  refine ⟨J₁, ⟨O, hO.mem_nhds h0O, fun e he => ⟨fun x => ?_, fun x => ?_⟩,
    fun q hq => (hs q hq.1).contMDiffWithinAt⟩, fun p => ?_,
      fun e x hx => hJ₁ e fun h => hx (hUU₁ (htU h)).2, ?_⟩
  · by_cases hx : x ∈ U
    · exact cutStructure_comp_self hJ h2 h2' (key he hx) (hθ x) hσ
    · rw [hJ₁ e fun h => hx (htU h)]
      exact hJ.comp_self x
  · exact (hs (e, x) he).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  · filter_upwards [prod_mem_nhds (hO.mem_nhds h0O) (inter_mem
      (eventually_nhdsSet_iff_forall.1 hθ1 _ (mem_range_self p))
        (hU.mem_nhds (huU (mem_range_self p))))] with q hq
    exact cutStructure_eq_right hJ hσ h2 h2' (key hq.1 hq.2.2) ((hJO _ (hOO hq.1).1).comp_self q.2)
      hq.2.1
  · filter_upwards [hO.mem_nhds h0O] with e he x
    refine ⟨?_, fun hx => cutStructure_eq_left (.inr hx)⟩
    · by_cases hx : x ∈ U
      · convert isWithin_cutStructure hJ h2 h2' (key he hx) (hθ x) hσ using 1
        ring
      · rw [hJ₁ e fun h => hx (htU h)]
        refine (isWithin_iff_structureNorm hσ (by positivity)).2 fun v => ?_
        rw [sub_self]
        exact (map_zero _).trans_le (mul_nonneg (by positivity) (apply_nonneg _ v))

end BareCurves
