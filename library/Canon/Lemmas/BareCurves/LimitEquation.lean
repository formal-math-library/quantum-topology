/-
Limits of holomorphic bare maps are holomorphic.
-/
import Canon.Lemmas.BareCurves.EdgeRegularity
import Canon.Lemmas.BareCurves.LimitInterior
import Canon.Lemmas.BareCurves.RemovablePoint
import Canon.Lemmas.Manifold.KahlerKoszul
import Canon.Lemmas.FurtherProofs.SkeinCount.BareMap

/-!
# The limit equation

Bare maps that are holomorphic for structures near a tame one tend to a bare map off a finite set,
and their structures tend to a smooth family.  Then the limit is holomorphic for this family.

## Main results

* `BareCurves.isClosed_setOf_isWithin`: to be within `ε` is a closed condition.
* `BareCurves.isHolomorphic_of_tendsto`: the limit is holomorphic.
-/

open Bundle Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- A symplectic form is continuous on continuous families of tangent vectors. -/
theorem continuousAt_apply {N : Type*} [TopologicalSpace N] {f : N → X}
    {Y Z : ∀ n, TangentSpace 𝓘(ℝ, E) (f n)} {n₀ : N}
    (hY : ContinuousAt (fun n => TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) (f n) (Y n)) n₀)
    (hZ : ContinuousAt (fun n => TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) (f n) (Z n)) n₀) :
    ContinuousAt (fun n => σ.toFun (f n) ![Y n, Z n]) n₀ := by
  obtain ⟨hf, hy⟩ := (FiberBundle.continuousAt_totalSpace E _).1 hY
  have hz := ((FiberBundle.continuousAt_totalSpace E _).1 hZ).2
  have h1 := ContinuousAt.comp (f := f)
    (σ.contMDiffAt_localTwoForm_extChartAt (f n₀)).continuousAt hf
  let t := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (f n₀)
  have h2 : ContinuousAt (fun n => ![(t ⟨f n, Y n⟩).2, (t ⟨f n, Z n⟩).2]) n₀ :=
    continuousAt_pi.2 (Fin.forall_fin_two.2 ⟨hy, hz⟩)
  refine (h1.eval h2).congr ?_
  filter_upwards [hf.preimage_mem_nhds
    ((chartAt E (f n₀)).open_source.mem_nhds (mem_chart_source E (f n₀)))] with n hn
  exact (σ.apply_eq_localTwoForm (f n₀) hn (Y n) (Z n)).symm

/-- To be within `ε` is a closed condition, for a smooth family of structures. -/
theorem isClosed_setOf_isWithin {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S]
    (hJ : IsAlmostComplexStructure J)
    {J' : S → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ' : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun q : S × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J' q.1 q.2)) (ε : ℝ) :
    IsClosed {q : S × X | IsWithin σ J ε q.2 (J' q.1 q.2) (J q.2)} := by
  refine isClosed_iff_frequently.2 fun q₀ hq v => ?_
  have hV : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q : S × X => TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) q.2
        (FiberBundle.extend E v q.2)) q₀ :=
    (FiberBundle.contMDiffAt_extend (k := ∞) 𝓘(ℝ, E) E v).comp q₀ contMDiffAt_snd
  have hJs : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : S × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J q.2)) q₀ := (hJ.contMDiff.comp contMDiff_snd) q₀
  have h1 := (hJ' q₀).clm_bundle_apply hV
  have h2 := hJs.clm_bundle_apply hV
  have h3 := hJs.clm_bundle_apply h1
  have h4 := hJs.clm_bundle_apply h2
  have hF := (((continuousAt_apply (σ := σ) h1.continuousAt h3.continuousAt).sub
    (continuousAt_apply (σ := σ) h1.continuousAt h4.continuousAt)).sub
    (continuousAt_apply (σ := σ) h2.continuousAt h3.continuousAt)).add
    (continuousAt_apply (σ := σ) h2.continuousAt h4.continuousAt)
  have hG := (continuousAt_apply (σ := σ) hV.continuousAt h2.continuousAt).const_mul (ε ^ 2)
  have h5 := le_of_tendsto_of_tendsto_of_frequently hF.tendsto hG.tendsto (hq.mono fun q h =>
    (apply_two_sub (E := E) (σ.toFun q.2) (J q.2) _ _).symm.trans_le
      (h (FiberBundle.extend E v q.2)))
  simp only [Pi.add_apply, Pi.sub_apply, FiberBundle.extend_apply_self] at h5
  exact (apply_two_sub (E := E) (σ.toFun q₀.2) (J q₀.2) _ _).trans_le h5

/-- The limits of structures near `J` along converging maps are near `J`. -/
theorem isWithin_of_tendsto (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {L : Set X}
    {α : Type*} {l : Filter α} [l.NeBot] {u : α → BareMap L}
    {J' : ∀ k, (u k).carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ k p, IsWithin σ J ε ((u k).toFun p) (J' k p ((u k).toFun p)) (J ((u k).toFun p)))
    {v : BareMap L} {P : Finset v.carrier} {ψ : ∀ k, v.carrier → (u k).carrier}
    (h : Tendsto (fun k => (⟨u k, ψ k⟩ : Σ v' : BareMap L, v.carrier → v'.carrier)) l
      (v.exactApproach P))
    {J₀ : v.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ₀ : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun q : v.carrier × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J₀ q.1 q.2))
    (hc : ∀ O, IsOpen O → ↑P ⊆ O → ∀ δ > 0, ∀ᶠ k in l, ∀ p ∉ O, let x := (u k).toFun (ψ k p)
      IsWithin σ J δ x (J' k (ψ k p) x) (J₀ p x)) (p : v.carrier) :
    IsWithin σ J (2 * ε) (v.toFun p) (J₀ p (v.toFun p)) (J (v.toFun p)) := by
  have hF := isClosed_setOf_isWithin (σ := σ) hJ hJ₀ (2 * ε)
  set F := {q : v.carrier × X | IsWithin σ J (2 * ε) q.2 (J₀ q.1 q.2) (J q.2)}
  have hG : IsClosed {p | (p, v.toFun p) ∈ F} :=
    hF.preimage (continuous_id.prodMk v.continuous_toFun)
  have := v.neBot_punctured
  have hd : Dense (univ \ (P : Set v.carrier)) := dense_univ.sdiff_finset P
  refine hG.closure_subset_iff.2 (fun p hp => ?_) (hd p)
  by_contra hpF
  have hW : IsOpen ({p}ᶜ : Set v.carrier) := isClosed_singleton.isOpen_compl
  have hPW : (P : Set v.carrier) ⊆ {p}ᶜ := fun q hq hqp => hp.2 (hqp ▸ hq)
  have hU : IsOpen (Fᶜ ∪ {p}ᶜ ×ˢ univ) := hF.isOpen_compl.union (hW.prod isOpen_univ)
  have hvU (q : v.carrier) : (q, v.toFun q) ∈ Fᶜ ∪ {p}ᶜ ×ˢ univ := by
    rcases eq_or_ne q p with rfl | hq
    · exact Or.inl hpF
    · exact Or.inr ⟨hq, mem_univ _⟩
  obtain ⟨k, hk, hk'⟩ := ((h.eventually (mem_iInf_of_mem _ (mem_iInf_of_mem ⟨hW, hPW⟩
    (mem_iInf_of_mem _ (mem_iInf_of_mem ⟨hU, hvU⟩ (mem_principal_self _)))))).and
      (hc _ hW hPW ε hε)).exists
  refine (hk.2.1 p (by simp)).elim (fun hk => hk ?_) fun hk => hk.1 rfl
  exact isWithin_two_mul ht (hk' p (by simp)) (hw k (ψ k p))

/-- In a compact set all structures near a tame one are tamed. -/
theorem exists_forall_pos_of_isWithin [FiniteDimensional ℝ E] (hJ : IsAlmostComplexStructure J)
    (ht : σ.IsTamed J) {K : Set X} (hK : IsCompact K) : ∃ ε > 0, ∀ x ∈ K,
      ∀ A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x, IsWithin σ J ε x A (J x) →
        ∀ v ≠ 0, 0 < σ.toFun x ![v, A v] := by
  obtain ⟨M, hM, hMK⟩ := exists_forall_abs_le σ hJ ht (contMDiff_const (c := (0 : ℝ))) hK
  refine ⟨1 / (2 * (M + 1)), by positivity, fun x hx A hA v hv => ?_⟩
  obtain ⟨c, hc, hcx⟩ := exists_mul_sq_le (E := E) (σ.toFun x) (J x) (ht x)
  have h1 := (sq_norm_add_sq_norm_le (E := E) (f := σ.toFun x) (D := ContinuousLinearMap.id ℝ E)
    (A := J x) (A' := A) (N := 1 / c) (fun w => DFunLike.congr_fun (hJ.comp_self x) w)
    (hMK x hx).1 (fun w => ?_) (by positivity) hM (by positivity) ?_ ?_
    (apply_nonneg_of_isTamed σ ht x) (hA v)).2
  · have h2 : 0 < ‖(show E from v)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff (a := (show E from v)).2 hv)
    have h3 := h2.trans_le ((le_add_of_nonneg_left (sq_nonneg _)).trans h1)
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h3
  · rw [one_div, inv_mul_eq_div, le_div_iff₀' hc]
    exact hcx w
  · rw [div_le_one (by positivity)]
    linarith
  · rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
    linarith

/-- **The limit equation**: if bare maps `u k` that are holomorphic for structures `J' k` near a
tame one tend to a bare map `v` with values in `K`, off a finite set, and the structures `J' k` tend
to a smooth family `J₀`, then `v` is holomorphic for `J₀`. -/
theorem isHolomorphic_of_tendsto [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {i : M → X}
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) {K : Set X} (hK : IsCompact K) :
    ∃ ε > 0, ∀ {α : Type*} (l : Filter α) [l.NeBot] (u : α → BareMap (range i))
      (J' : ∀ k, (u k).carrier →
        ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x),
      (∀ k p x, (J' k p x).comp (J' k p x) =
        -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) →
      (∀ k p, IsWithin σ J ε ((u k).toFun p) (J' k p ((u k).toFun p)) (J ((u k).toFun p))) →
      (∀ k, (u k).IsHolomorphic (J' k)) →
      ∀ (v : BareMap (range i)) (P : Finset v.carrier) (ψ : ∀ k, v.carrier → (u k).carrier),
        Tendsto (fun k => (⟨u k, ψ k⟩ : Σ v' : BareMap (range i), v.carrier → v'.carrier)) l
          (v.exactApproach P) →
        (∀ p, v.toFun p ∈ K) →
        ∀ (J₀ : v.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x),
          (∀ p x, (J₀ p x).comp (J₀ p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) →
          ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
            (fun q : v.carrier × X => TotalSpace.mk'
              (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
              (E →L[ℝ] E) q.2 (J₀ q.1 q.2)) →
          (∀ O, IsOpen O → ↑P ⊆ O → ∀ δ > 0, ∀ᶠ k in l, ∀ p ∉ O,
            let x := (u k).toFun (ψ k p)
            IsWithin σ J δ x (J' k (ψ k p) x) (J₀ p x)) →
          v.IsHolomorphic J₀ := by
  obtain ⟨ε, hε, hεK⟩ := exists_forall_pos_of_isWithin hJ ht hK
  refine ⟨ε / 2, half_pos hε, fun l _ u J' hJ' hw hu v P ψ h hvK J₀ hJ₀ hJ₀' hc => ?_⟩
  refine isHolomorphic_of_interior hi hJ₀ hJ₀' (fun p _ => hεK _ (hvK p) _ ?_) fun p hp =>
    isHolomorphicAt_of_forall_notMem v.continuous_toFun hJ₀ hJ₀' (P := P) (fun q hq hqP =>
      isHolomorphicAt_of_tendsto hJ ht hJ' hu h hJ₀ hJ₀' hc hq hqP) hp
  have h1 := isWithin_of_tendsto hJ ht (half_pos hε) hw h hJ₀' hc p
  rwa [mul_div_cancel₀ ε two_ne_zero] at h1

end BareCurves
