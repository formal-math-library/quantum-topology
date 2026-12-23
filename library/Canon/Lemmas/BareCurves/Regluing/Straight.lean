/-
Surfaces that contain a given one without small discs are small changes of its complex structure.
-/
import Canon.Lemmas.BareCurves.Distance.Families
import Canon.Lemmas.BareCurves.HolomorphicEmbedding
import Canon.Lemmas.BareCurves.Linear.Turn
import Canon.Lemmas.BareCurves.Regluing.Diffeomorph
import Canon.Lemmas.BareCurves.Slice.Basic
import Canon.Lemmas.BareCurves.Slice.Tails
import Canon.Lemmas.FurtherTheory.VectorBundleCharts

/-!
# Small changes of a surface are small changes of its complex structure

A compact surface that contains a given one without small discs is the given one with one of the
complex structures which Laurent tails on the discs give.

## Main results

* `BareCurves.exists_straightens`: the diffeomorphism, with small tails.
* `BareCurves.exists_diffeomorph_isConformalUpTo`: it is nearly conformal.
-/

open Filter Manifold Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T]

/-- A smooth map that straightens a continuous structure on a dense set does so everywhere. -/
theorem straightens_of_dense {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {θ : T → S}
    (hθ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ θ)
    {j : T → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hj : Continuous fun x : TangentBundle (𝓡∂ 2) T =>
      (⟨x.1, j x.1 x.2⟩ : TangentBundle (𝓡∂ 2) T)) {G : Set T} (hG : Dense G)
    (h : ∀ p ∈ G, ∀ b, surfaceDeriv θ p (j p b) = turn (surfaceDeriv θ p b)) :
    Straightens j θ := by
  let W := EuclideanSpace ℝ (Fin 2)
  have : T2Space (TangentBundle (𝓡∂ 2) S) :=
    FurtherTheory.VectorBundleCharts.t2Space_totalSpace W (TangentSpace (𝓡∂ 2) (M := S))
  have h1 : Continuous (tangentMap (𝓡∂ 2) (𝓡∂ 2) θ) := hθ.continuous_tangentMap (by simp)
  have h2 := (h1.comp hj).ext_on
    (hG.preimage (FiberBundle.isOpenMap_proj W (TangentSpace (𝓡∂ 2) (M := T))))
    (contMDiff_turn.continuous.comp h1) fun x hx => congrArg (Bundle.TotalSpace.mk _) (h x.1 hx x.2)
  exact fun p b => eq_of_heq (Bundle.TotalSpace.mk.inj (congrFun h2 ⟨p, b⟩)).2

/-- **A surface that contains a given one without small discs** is the given one with a complex
structure near its own, by a diffeomorphism that extends the given embedding. -/
theorem exists_straightens [CompactSpace T] (P : Finset T) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
    ∃ i : (P → Series × Series) → T → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsSurfaceFamily i ∧ ∀ O ∈ 𝓝 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ {S : Type} [TopologicalSpace S]
        [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S]
        (ψ : T → S), IsAlmostAll (⋃ p ∈ P, chartDisc p r) (⋃ p ∈ P, chartDisc p ρ) ψ →
          ∃ f ∈ O, ∃ θ : T ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, EqOn θ ψ (⋃ p ∈ P, chartDisc p ρ)ᶜ ∧
            Straightens (i f) θ := by
  filter_upwards [exists_isSurfaceFamily_tailChange P, exists_diffeomorph_form P,
    self_mem_nhdsWithin] with ρ ⟨i, hi, hf⟩ hθ hρ
  refine ⟨i, hi, fun O hO => ?_⟩
  obtain ⟨O', hO', -, hi'⟩ := hi.exists_nhds
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 (inter_mem hO (inter_mem hO' hf))
  filter_upwards [hθ ε hε, Ioo_mem_nhdsGT hρ] with r hr hrρ S _ _ _ _ ψ hψ
  obtain ⟨θ, f, h1, h2⟩ := hr ψ hψ
  obtain ⟨h3, h4, h5, h6⟩ := hεO (show (fun p : P => f p) ∈ Metric.ball 0 ε from
    mem_ball_zero_iff.2 ((pi_norm_lt_iff hε).2 fun p => (h2 p p.2).1))
  set D := ⋃ p ∈ P, chartDisc p ρ
  refine ⟨fun p => f p, h3, θ, h1, straightens_of_dense θ.contMDiff ?_ (G := D ∪ (closure D)ᶜ) ?_
    fun q hq b => ?_⟩
  · exact hi'.continuousOn.comp_continuous (Continuous.prodMk_right _) fun x => ⟨h4, mem_univ x⟩
  · intro q
    by_cases hq : q ∈ closure D
    · exact closure_mono subset_union_left hq
    · exact subset_closure (.inr hq)
  · obtain hq | hq := hq
    · obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hq
      exact (h2 p hp).2.2 q hqp b _ (h6 ⟨p, hp⟩ q hqp b)
    · have hqD : q ∉ D := fun h => hq (subset_closure h)
      obtain ⟨U, hU, hU', hU''⟩ := hψ.exists_opens
      have h7 : surfaceDeriv θ q = surfaceDeriv ψ q := by
        refine Filter.EventuallyEq.mfderiv_eq ?_
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with x hx using
          h1 fun h => hx (subset_closure h)
      rw [h5 q hqD, h7]
      refine ((contMDiffOn_of_isHolomorphic hU' hU'').2 q (hU fun h => hqD ?_)).2.2 b
      obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨p, hp, hqp.1, hqp.2.trans hrρ.2⟩

/-- Maps that straighten a complex structure near the given one are nearly conformal. -/
theorem IsSurfaceFamily.eventually_isConformalUpTo [CompactSpace T] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : V → T → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hj : IsSurfaceFamily j)
    {s : ℝ} (hs : 0 < s) : ∀ᶠ z in 𝓝 (0 : V), ∀ {S : Type} [TopologicalSpace S]
      [ChartedSpace (EuclideanHalfSpace 2) S] {θ : T → S},
      (∀ p, Function.Injective (surfaceDeriv θ p)) → Straightens (j z) θ →
        ∀ p, IsConformalUpTo s (surfaceDeriv θ p) := by
  obtain ⟨O, hO, -, hj'⟩ := hj.exists_nhds
  choose C hC N hN D hD h1 using exists_forall_norm_apply_sub_le isOpen_interior
    (mem_interior_iff_mem_nhds.2 hO) (hj'.mono (prod_mono_left interior_subset))
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover D fun p _ => hD p
  have h2 : ∀ᶠ z in 𝓝 (0 : V), ∀ p ∈ t, z ∈ N p ∧ C p * ‖z‖ < s := by
    refine (Finset.eventually_all t).2 fun p _ => (eventually_mem_set.2 (hN p)).and ?_
    exact (continuous_const.mul continuous_norm).continuousAt.eventually_lt continuousAt_const
      (by simpa)
  filter_upwards [h2] with z hz S _ _ θ hθ hθz p b
  obtain ⟨p₀, hp₀, hpp⟩ := mem_iUnion₂.1 (ht (mem_univ p))
  have h3 := h1 p₀ z (hz p₀ hp₀).1 0 (mem_of_mem_nhds (hN p₀)) p hpp (surfaceDeriv θ p) (hθ p)
    (hθz p) b
  have h4 : surfaceDeriv θ p (j z p b) = turn (surfaceDeriv θ p b) := hθz p b
  rw [hj.apply_zero, sub_zero, h4] at h3
  exact h3.trans (by gcongr; exact (hz p₀ hp₀).2.le)

/-- **A surface that contains a given one without small neighbourhoods** of finitely many points is
diffeomorphic to it, by a nearly conformal map that extends the given embedding. -/
theorem exists_diffeomorph_isConformalUpTo [CompactSpace T] (P : Finset T) {N : Set T}
    (hN : IsOpen N) (hP : ↑P ⊆ N) {s : ℝ} (hs : 0 < s) : ∃ W : Set T, IsOpen W ∧ ↑P ⊆ W ∧
      ∀ {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [BorderedRiemannSurface S] [CompactSpace S] (ψ : T → S), IsAlmostAll W N ψ →
          ∃ θ : T ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, EqOn θ ψ Nᶜ ∧ ∀ p, IsConformalUpTo s (surfaceDeriv θ p) := by
  obtain ⟨ρ, ⟨i, hi, hρ⟩, hρN⟩ := ((exists_straightens P).and (nhdsWithin_le_nhds
    ((Finset.eventually_all P).2 fun p hp => eventually_chartDisc_subset
      (hN.mem_nhds (hP hp))))).exists
  replace hρN := iUnion₂_subset hρN
  obtain ⟨r, hr, hr0⟩ := ((hρ _ (hi.eventually_isConformalUpTo hs)).and self_mem_nhdsWithin).exists
  refine ⟨⋃ p ∈ P, chartDisc p r, isOpen_biUnion fun p _ => isOpen_chartDisc p r, fun p hp =>
    mem_iUnion₂.2 ⟨p, hp, mem_chartDisc p hr0⟩, fun {S} _ _ _ _ ψ h => ?_⟩
  obtain ⟨f, hf, θ, h1, h2⟩ := hr ψ ⟨h.exists_opens, fun C hC hC' => (h.exists_mem C hC hC').imp
    fun p hp => ⟨fun h2 => hp.1 (hρN h2), hp.2⟩, h.le⟩
  exact ⟨θ, h1.mono (compl_subset_compl.2 hρN), hf (fun p => Function.LeftInverse.injective
    (DFunLike.congr_fun (surfaceDeriv_symm_comp θ p))) h2⟩

end BareCurves
