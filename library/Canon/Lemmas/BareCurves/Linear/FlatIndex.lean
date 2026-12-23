/-
The index of an operator with flat frames.
-/
import Canon.Lemmas.BareCurves.Linear.FlatStokes
import Canon.Lemmas.BareCurves.Linear.Leibniz
import Canon.Lemmas.BareCurves.Linear.RealisedIndex
import Canon.Lemmas.BareCurves.Linear.SmallSupport

/-!
# The index of an operator with flat frames

Let an operator of a bundle along a curve have flat frames.  Then the sections that it kills are
dual to the forms up to its range, by the pairing with a complex volume form.  So its index is zero.

## Main results

* `BareCurves.exists_pairing`: the pairing of fields and forms.
* `BareCurves.index_eq_zero_of_flat`: the index is zero.
-/

open Manifold Filter Metric Set SkeinCount SingularInstanton FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  {u : S → X} {π : S → E →L[ℝ] E} {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
  {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ}

omit [BorderedRiemannSurface S] in
/-- Smooth functions times sections are sections. -/
theorem smul_mem_sectionSpace (hu : IsBorderedCurve J i u) {χ : S → ℝ}
    (hχ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ χ) {w : S → E} (hw : w ∈ sectionSpace hu π) :
    (fun p => χ p • w p) ∈ sectionSpace hu π := by
  refine ⟨isSmoothAlong_smul hχ hw.1, fun p => ?_, fun p hp => ?_⟩
  · rw [map_smul, hw.2.1]
  · obtain ⟨m, hm, v, hv⟩ := hw.2.2 p hp
    exact ⟨m, hm, χ p • v, by
      beta_reduce
      rw [hv, map_smul, map_smul]⟩

omit [BorderedRiemannSurface S] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The product of a smooth field along a map and a smooth function is smooth. -/
theorem contMDiff_field_mul {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    {g : N → X} {w : N → E} {χ : N → ℝ} (hχ : ContMDiff K 𝓘(ℝ) ∞ χ)
    (hw : ContMDiff K 𝓘(ℝ, E).tangent ∞ fun q => (⟨g q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) :
    ContMDiff K 𝓘(ℝ, E).tangent ∞ fun q => (⟨g q, χ q • w q⟩ : TangentBundle 𝓘(ℝ, E) X) :=
  contMDiff_field_iff.2 fun p => ⟨(contMDiff_field_iff.1 hw p).1,
    ((hχ p).smul (contMDiff_field_iff.1 hw p).2).congr_of_eventuallyEq
      (.of_forall fun _ => map_smul _ _ _)⟩

/-- The product of forms with a smooth function. -/
def mulForm (hu : IsBorderedCurve J i u) {χ : S → ℝ} (hχ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ χ) :
    formSpace hu π →ₗ[ℝ] formSpace hu π where
  toFun f := ⟨fun p => χ p • f.1 p, contMDiff_field_mul (hχ.comp contMDiff_tangentProj) f.2.1,
    fun p v => by
      simp only [smul_apply, map_smul, (f.2.2 p v).1, (f.2.2 p v).2, smul_neg, and_self]⟩
  map_add' f f' := Subtype.ext (funext fun p => smul_add (χ p) (f.1 p) (f'.1 p))
  map_smul' c f := Subtype.ext (funext fun p => smul_comm (χ p) c (f.1 p))

/-- **The pairing of fields and forms.** -/
theorem exists_pairing [CompactSpace S] (hu : IsBorderedCurve J i u) (hΩ : IsRealVolume J i u Ω) :
    ∃ Φ : fieldSpace hu →ₗ[ℝ] formSpace hu π →ₗ[ℝ] ℝ, ∀ q, ∃ N ∈ 𝓝 q, ∀ w f,
      tsupport f.1 ⊆ N → Φ w f = chartPairing u Ω q f.1 w.1 := by
  choose B N hN hNs hB using fun q => exists_chartPairing_eq (π := π) hu hΩ q
  obtain ⟨t, χ, hχ, ht, hsum⟩ := exists_finset_sum_eq_one (K := univ) isClosed_univ (N := N)
    fun p _ => hN p
  refine ⟨∑ p ∈ t, (B p).compl₂ (mulForm hu (hχ p)), fun q => ⟨N q, hN q, fun w f hf => ?_⟩⟩
  have h1 (p : (univ : Set S)) : tsupport (mulForm hu (hχ p) f).1 ⊆ N p ∩ N q := fun r hr =>
    ⟨ht p (tsupport_smul_subset_left (χ p) f.1 hr), hf (tsupport_smul_subset_right (χ p) f.1 hr)⟩
  have h2 : ∑ p ∈ t, mulForm hu (hχ p) f = f := by
    refine Subtype.ext (funext fun r => ?_)
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine (Finset.sum_smul (f := fun p => χ p r) (x := f.1 r)).symm.trans ?_
    rw [hsum r trivial, one_smul]
  rw [← hB q w f hf, ← congrArg (B q w) h2, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.compl₂_apply, hB p w _ fun r hr => (h1 p hr).1, hB q w _ fun r hr => (h1 p hr).2]
  exact chartPairing_congr hu hΩ (fun r hr => ⟨hNs p (h1 p hr).1, hNs q (h1 p hr).2⟩) w.1

/-- **Operators with flat frames have the index zero.** -/
theorem index_eq_zero_of_flat [FiniteDimensional ℝ E] [CompactSpace S] (hu : IsBorderedCurve J i u)
    (hπ : IsSubbundle J i u π) (hπu : ∀ p x, π p x = 0 ↔ x ∈ range (curveDeriv (E := E) u p))
    (hΩ : IsRealVolume J i u Ω) (hA : A ∈ bundlePotentials J u π)
    (hflat : ∀ q : S, ∃ e : Fin 2 → S → E, (∀ k, e k ∈ bundleSections i u π) ∧ ∀ᶠ p in 𝓝 q,
      (∀ k, bundleOperator J u π A (e k) p = 0 ∧
        bundleOperator J u π A (fun r => structureAt J (u r) (e k r)) p = 0) ∧
          ∀ v, Ω p ![curveDeriv u p v, e 0 p, e 1 p] = chartDeriv q p v)
    {Q : Set ((S → E) → ℝ)} {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : Realisation (sectionSpace hu π) (formSpace hu π) Q W V) {L : W →L[ℝ] V}
    (hL : R.Realises (bundleOperator J u π A) L) (hF : IsFredholm L)
    (hd : ∀ y, ∀ ε > 0, ∃ f : formSpace hu π,
      (∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), f.1 p = 0) ∧ ‖R.tgt f - y‖ < ε)
    (hc : ∀ {Θ : Type} [TopologicalSpace Θ] (f : Θ → formSpace hu π),
      (Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S =>
        (⟨u q.2.1, (f q.1).1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) →
          Continuous fun τ => R.tgt (f τ)) : L.toLinearMap.index = 0 := by
  set D := operatorMap hu hπ hA with hD'
  have hD (w : sectionSpace hu π) : (D w : S → _) = bundleOperator J u π A w := rfl
  have hπu' (p v) : π p (curveDeriv u p v) = 0 := (hπu p _).2 ⟨v, rfl⟩
  obtain ⟨Φ, hΦ⟩ := exists_pairing (π := π) hu hΩ
  have hle : sectionSpace hu π ≤ fieldSpace hu := fun w hw => hw.1
  let Ψ := Φ ∘ₗ Submodule.inclusion hle
  -- Stokes
  have h1 (w : D.ker) (s : sectionSpace hu π) : Ψ w (D s) = 0 := by
    refine map_eq_zero_of_forall_exists_nhds (T := Ψ w ∘ₗ D)
      (fun χ hχ w hw => smul_mem_sectionSpace hu hχ hw) fun p _ => ?_
    obtain ⟨e, he, heD⟩ := hflat p
    obtain ⟨N, hN, h1⟩ := exists_nhds_chartPairing_eq_zero hu hπ hπu hΩ hA he heD
    obtain ⟨N', hN', h2⟩ := hΦ p
    refine ⟨_, Filter.inter_mem hN hN', fun s hs => ?_⟩
    exact (h2 _ _ ((closure_minimal (fun r hr => by_contra fun h => Function.mem_support.1 hr
      (operatorMap_apply_eq_zero hu hπ hA h)) (isClosed_tsupport _)).trans
        (hs.trans inter_subset_right))).trans (h1 s w (hs.trans inter_subset_left) w.2)
  let P : D.ker →ₗ[ℝ] (formSpace hu π ⧸ D.range) →ₗ[ℝ] ℝ :=
    { toFun w := D.range.liftQ (Ψ w) (by
        rintro _ ⟨s, rfl⟩
        exact h1 w s)
      map_add' w w' := Submodule.linearMap_qext _ (LinearMap.ext fun f => by simp)
      map_smul' c w := Submodule.linearMap_qext _ (LinearMap.ext fun f => by simp) }
  have hP (w : D.ker) (f) : P w (D.range.mkQ f) = Ψ w f := rfl
  obtain ⟨e⟩ := R.exists_kerEquiv hL hD
  obtain ⟨e', -⟩ := R.exists_cokerEquiv hL hF hD
  have := hF.finite_coker
  have := e'.symm.finiteDimensional
  have hbij : Function.Bijective P := by
    refine ⟨fun w w' hw => ?_, fun ψ => ?_⟩
    · have h2 (f) : Ψ w f = Ψ w' f :=
        congrArg (fun φ : (formSpace hu π ⧸ D.range) →ₗ[ℝ] ℝ => φ (D.range.mkQ f)) hw
      have h3 (p : S) (hp : p ∈ (𝓡∂ 2).interior S) : (w.1.1 - w'.1.1) p = 0 := by
        obtain ⟨e, he, heD⟩ := hflat p
        obtain ⟨N, hN, h3⟩ := hΦ p
        refine sub_eq_zero.2 (eq_of_chartPairing_eq hu hπ hπu' hΩ hp (fun k => (he k).1)
          (fun k => (he k).2.1) heD.self_of_nhds.2 w.1.2.1 w'.1.2.1 (w.1.2.2.1 p) (w'.1.2.2.1 p) hN
            fun f hf => ?_)
        exact (h3 (Submodule.inclusion hle w) f hf).symm.trans ((h2 f).trans (h3 _ f hf))
      refine Subtype.ext (Subtype.ext (funext fun p => sub_eq_zero.1 (eq_zero_of_frequently
        ((fieldSpace hu).sub_mem w.1.2.1 w'.1.2.1) ((mem_closure_iff_frequently.1
          ((𝓡∂ 2).dense_interior (M := S) p)).mono h3))))
    · have h2 (s : sectionSpace hu π) : (ψ ∘ₗ D.range.mkQ) (D s) = 0 :=
        (congrArg ψ ((Submodule.Quotient.mk_eq_zero _).2 ⟨s, rfl⟩)).trans (map_zero ψ)
      obtain ⟨l, hl⟩ := R.exists_functional_eq hL hF hD h2
      obtain ⟨w, hw, hDw, hwψ⟩ := exists_section hu hπ hπu' hΩ hflat (φ := ψ ∘ₗ D.range.mkQ)
        (fun f hf => (l.continuous.comp (hc f hf)).congr fun τ => hl _) fun w hw f hf => by
          rw [show f = D ⟨w, hw⟩ from Subtype.ext hf, h2]
      let w' : D.ker := ⟨⟨w, hw⟩, Subtype.ext hDw⟩
      obtain ⟨l', hl'⟩ := R.exists_functional_eq hL hF hD (φ := ψ ∘ₗ D.range.mkQ - Ψ w')
        fun s => by rw [LinearMap.sub_apply, h2, h1, sub_zero]
      have h3 (f : formSpace hu π) (hf : ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), f.1 p = 0) :
          l' (R.tgt f) = 0 := by
        refine (hl' f).trans (map_eq_zero_of_forall_exists_nhds
          (fun χ hχ f hf => (mulForm hu hχ ⟨f, hf⟩).2) fun p hp => ?_)
        have hp' : p ∈ (𝓡∂ 2).interior S := by
          rw [← ModelWithCorners.compl_boundary]
          exact fun h => notMem_tsupport_iff_eventuallyEq.2
            (eventually_nhdsSet_iff_forall.1 hf p h) hp
        obtain ⟨N, hN, h3⟩ := hwψ p
        obtain ⟨N', hN', h4⟩ := hΦ p
        refine ⟨_, Filter.inter_mem (Filter.inter_mem hN (((𝓡∂ 2).isOpen_interior (n := ∞)
          (by simp)).mem_nhds hp')) hN', fun g hg => sub_eq_zero.2 ?_⟩
        exact (h3 g (hg.trans inter_subset_left)).trans
          (h4 (Submodule.inclusion hle w') g (hg.trans inter_subset_right)).symm
      refine ⟨w', Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)⟩
      have h4 : R.tgt f ∈ closure {y | l' y = 0} := Metric.mem_closure_iff.2 fun ε hε => by
        obtain ⟨g, hg, h4⟩ := hd (R.tgt f) ε hε
        exact ⟨_, h3 g hg, by rwa [dist_comm, dist_eq_norm]⟩
      rw [(isClosed_eq l'.continuous continuous_const).closure_eq] at h4
      have h5 := (hl' f).symm.trans h4
      exact (sub_eq_zero.1 h5).symm
  rw [R.index_eq hL hF hD, LinearMap.index_eq_finrank_sub,
    (LinearEquiv.ofBijective P hbij).finrank_eq, Subspace.dual_finrank_eq, sub_self]

end BareCurves
