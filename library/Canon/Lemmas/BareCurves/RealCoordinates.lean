/-
Coordinates near a threefold that are real on it and holomorphic there.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.Linear.Variation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Real coordinates of a threefold

Let `d` be a local diffeomorphism from a Lagrangian threefold to Euclidean space.  It is extended to
complex coordinates near the threefold, which is their real part.  Their differentials are complex
linear at the points of the threefold.  The almost complex structure moves along a path, and the
coordinates with it.

## Main results

* `BareCurves.IsRealAt`: functions that extend `d` and are holomorphic to first order, at a point.
* `BareCurves.exists_forall_isRealAt`: their existence for all points of the threefold.
* `BareCurves.isInvertible_mfderiv_of_isRealAt`, `BareCurves.exists_isOpen_injOn`: they are
  coordinates near the threefold.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff NNReal

noncomputable section

namespace BareCurves

/-- The real parts of the coordinates. -/
private def reMap : (Fin 3 → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (.pi fun k => Complex.reCLM.comp (.proj k))

/-- The imaginary parts of the coordinates. -/
private def imMap : (Fin 3 → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (.pi fun k => Complex.imCLM.comp (.proj k))

/-- The points with real coordinates. -/
private def realPoint : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℂ) :=
  .pi fun k => Complex.ofRealCLM.comp (EuclideanSpace.proj k)

private theorem reMap_I_smul (z : Fin 3 → ℂ) : reMap (Complex.I • z) = -imMap z := by
  ext k
  simp [reMap, imMap]

private theorem imMap_I_smul (z : Fin 3 → ℂ) : imMap (Complex.I • z) = reMap z := by
  ext k
  simp [reMap, imMap]

private theorem reMap_realPoint (a : EuclideanSpace ℝ (Fin 3)) : reMap (realPoint a) = a := by
  ext k
  simp [reMap, realPoint]

private theorem imMap_realPoint (a : EuclideanSpace ℝ (Fin 3)) : imMap (realPoint a) = 0 := by
  ext k
  simp [imMap, realPoint]

private theorem eq_zero_of_parts {z : Fin 3 → ℂ} (h : reMap z = 0) (h' : imMap z = 0) : z = 0 := by
  ext k : 1
  exact Complex.ext (congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a k) h)
    (congrArg (fun a : EuclideanSpace ℝ (Fin 3) => a k) h')

/-- Near a point of a totally real threefold there are coordinates that are holomorphic to first
order along the threefold, with given real values there. -/
private theorem exists_coordinates_of_totallyReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 6) {A : ℝ × E → E →L[ℝ] E}
    {ι : EuclideanSpace ℝ (Fin 3) → E} {t₀ : ℝ} {a₀ : EuclideanSpace ℝ (Fin 3)}
    (hι : ∀ᶠ a in 𝓝 a₀, ContDiffAt ℝ ∞ ι a) (hA : ∀ᶠ q in 𝓝 (t₀, ι a₀), ContDiffAt ℝ ∞ A q)
    (hA' : ∀ᶠ q in 𝓝 (t₀, ι a₀), ∀ v, A q (A q v) = -v)
    (hr : ∀ a b, fderiv ℝ ι a₀ a = A (t₀, ι a₀) (fderiv ℝ ι a₀ b) → a = 0) :
    ∃ ψ : ℝ × E → Fin 3 → ℂ, (∀ᶠ q in 𝓝 (t₀, ι a₀), ContDiffAt ℝ ∞ ψ q) ∧ ∀ᶠ q in 𝓝 (t₀, a₀),
      (ψ (q.1, ι q.2) = fun k => (q.2 k : ℂ)) ∧ ∀ v,
        fderiv ℝ (fun y => ψ (q.1, y)) (ι q.2) (A (q.1, ι q.2) v) =
          Complex.I • fderiv ℝ (fun y => ψ (q.1, y)) (ι q.2) v := by
  let Λ (q : ℝ × (Fin 3 → ℂ)) : E :=
    ι (reMap q.2) + A (q.1, ι (reMap q.2)) (fderiv ℝ ι (reMap q.2) (imMap q.2))
  let g (q : ℝ × (Fin 3 → ℂ)) : ℝ × E := (q.1, Λ q)
  have h0 : reMap (realPoint a₀) = a₀ := reMap_realPoint a₀
  have hg : ∀ᶠ q in 𝓝 (t₀, realPoint a₀), ContDiffAt ℝ ∞ g q := by
    have h1 : Tendsto (fun q : ℝ × (Fin 3 → ℂ) => reMap q.2) (𝓝 (t₀, realPoint a₀)) (𝓝 a₀) :=
      Continuous.tendsto' (by fun_prop) _ _ h0
    have h2 : Tendsto (fun q : ℝ × (Fin 3 → ℂ) => (q.1, ι (reMap q.2))) (𝓝 (t₀, realPoint a₀))
        (𝓝 (t₀, ι a₀)) :=
      continuousAt_fst.prodMk_nhds (hι.self_of_nhds.continuousAt.tendsto.comp h1)
    filter_upwards [h1.eventually hι, h2.eventually hA] with q h3 h4
    have h5 : ContDiffAt ℝ ∞ (fun q : ℝ × (Fin 3 → ℂ) => reMap q.2) q := by fun_prop
    have h6 := ContDiffAt.comp q h3 h5
    exact contDiffAt_fst.prodMk (h6.add (ContDiffAt.clm_apply (ContDiffAt.comp q h4
      (contDiffAt_fst.prodMk h6)) ((ContDiffAt.comp q (h3.fderiv_right (by simp)) h5).clm_apply
        (by fun_prop))))
  have hι2 : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (q.1, ι q.2)) (t₀, a₀) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) hι.self_of_nhds.continuousAt
      continuousAt_snd)
  have hD : ∀ᶠ q in 𝓝 (t₀, a₀), HasFDerivAt (fun z => Λ (q.1, z))
      ((fderiv ℝ ι q.2).comp reMap + (A (q.1, ι q.2)).comp ((fderiv ℝ ι q.2).comp imMap))
      (realPoint q.2) := by
    filter_upwards [hι2.eventually hA, continuousAt_snd.eventually hι] with q h2 h3
    have h4 : ContDiffAt ℝ ∞ (fderiv ℝ ι) q.2 := h3.fderiv_right (by simp)
    have h5 : reMap (realPoint q.2) = q.2 := reMap_realPoint q.2
    have h6 : imMap (realPoint q.2) = 0 := imMap_realPoint q.2
    have h7 : HasFDerivAt (fun z => ι (reMap z)) ((fderiv ℝ ι q.2).comp reMap) (realPoint q.2) :=
      HasFDerivAt.comp _ (by rw [h5]; exact (h3.differentiableAt (by simp)).hasFDerivAt)
        reMap.hasFDerivAt
    have h8 : HasFDerivAt (fun z => fderiv ℝ ι (reMap z) (imMap z)) ((fderiv ℝ ι q.2).comp imMap)
        (realPoint q.2) := by
      have h9 : HasFDerivAt (fun z => fderiv ℝ ι (reMap z)) ((fderiv ℝ (fderiv ℝ ι) q.2).comp reMap)
          (realPoint q.2) :=
        HasFDerivAt.comp _ (by rw [h5]; exact (h4.differentiableAt (by simp)).hasFDerivAt)
          reMap.hasFDerivAt
      refine (h9.clm_apply imMap.hasFDerivAt).congr_fderiv ?_
      simp [h5, h6]
    have h10 : DifferentiableAt ℝ (fun z => A (q.1, ι (reMap z))) (realPoint q.2) := by
      refine DifferentiableAt.comp (realPoint q.2) (g := A) (f := fun z => (q.1, ι (reMap z))) ?_
        ((differentiableAt_const _).prodMk h7.differentiableAt)
      rw [h5]
      exact h2.differentiableAt (by simp)
    refine (h7.add (h10.hasFDerivAt.clm_apply h8)).congr_fderiv ?_
    simp [h5, h6]
  have hg0 : g (t₀, realPoint a₀) = (t₀, ι a₀) := by
    simp [g, Λ, reMap_realPoint, imMap_realPoint]
  obtain ⟨D, hD'⟩ : ∃ D : (ℝ × (Fin 3 → ℂ)) ≃L[ℝ] ℝ × E,
      HasFDerivAt g (D : (ℝ × (Fin 3 → ℂ)) →L[ℝ] ℝ × E) (t₀, realPoint a₀) := by
    have h1 := (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h2 := (h1.comp (realPoint a₀) (hasFDerivAt_prodMk_right t₀ (realPoint a₀))).unique
      ((hasFDerivAt_const t₀ _).prodMk hD.self_of_nhds)
    have h3 := (hasFDerivAt_fst.comp (t₀, realPoint a₀) h1).unique hasFDerivAt_fst
    have h4 : Function.Injective (fderiv ℝ g (t₀, realPoint a₀)) := by
      refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
      obtain ⟨τ, ζ⟩ := p
      have h5 : τ = 0 := by simpa [hp] using (congrArg (· (τ, ζ)) h3).symm
      subst h5
      have h6 := congrArg Prod.snd (congrArg (· ζ) h2)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hp] at h6
      have h7 : fderiv ℝ ι a₀ (reMap ζ) = A (t₀, ι a₀) (fderiv ℝ ι a₀ (-imMap ζ)) := by
        simp only [map_neg]
        exact eq_neg_of_add_eq_zero_left h6.symm
      have h8 := hr _ _ h7
      have h9 : fderiv ℝ ι a₀ (imMap ζ) = 0 := by
        have := hA'.self_of_nhds (fderiv ℝ ι a₀ (-imMap ζ))
        rw [← h7, h8, map_zero, map_zero, map_neg, neg_neg] at this
        exact this.symm
      rw [eq_zero_of_parts h8 (hr _ 0 (by rw [h9, map_zero, map_zero]))]
      rfl
    refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ g (t₀, realPoint a₀)).toLinearMap h4
      ?_).toContinuousLinearEquiv, h1⟩
    simp [hE, Module.finrank_pi_fintype]
  have hs := hg.self_of_nhds.hasStrictFDerivAt' hD' (by simp)
  have hF : ∀ᶠ q in 𝓝 (t₀, ι a₀), ContDiffAt ℝ ∞ (hs.localInverse g D _) q := by
    have h1 : ∀ᶠ p in 𝓝 (t₀, realPoint a₀), fderiv ℝ g p ∈
        range ((↑) : ((ℝ × (Fin 3 → ℂ)) ≃L[ℝ] ℝ × E) → (ℝ × (Fin 3 → ℂ)) →L[ℝ] ℝ × E) := by
      refine (hg.self_of_nhds.continuousAt_fderiv (by simp)).preimage_mem_nhds ?_
      rw [hD'.fderiv]
      exact D.nhds
    have h2 := hs.localInverse_tendsto.eventually (h1.and hg)
    have h3 := (hs.toOpenPartialHomeomorph g).open_target.mem_nhds
      hs.image_mem_toOpenPartialHomeomorph_target
    rw [hg0] at h2 h3
    filter_upwards [h2, h3] with q ⟨⟨L, hL⟩, h4⟩ h5
    exact (hs.toOpenPartialHomeomorph g).contDiffAt_symm h5 (f₀' := L)
      (by rw [hL]; exact (h4.differentiableAt (by simp)).hasFDerivAt) h4
  refine ⟨fun q => (hs.localInverse g D _ q).2, hF.mono fun q hq => contDiffAt_snd.comp q hq, ?_⟩
  have h1 : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (q.1, realPoint q.2))
      (t₀, a₀) := by fun_prop
  filter_upwards [h1.eventually (eventually_eventually_nhds.2 hs.eventually_left_inverse), hD,
    hι2.eventually hA', hι2.eventually hF] with q h4 h5 h6 h7
  set F := hs.localInverse g D _
  have h8 : Λ (q.1, realPoint q.2) = ι q.2 := by simp [Λ, reMap_realPoint, imMap_realPoint]
  have h9 : F (q.1, ι q.2) = (q.1, realPoint q.2) := by
    rw [← h8]
    exact h4.self_of_nhds
  refine ⟨congrArg Prod.snd h9, fun v => ?_⟩
  set D := (fderiv ℝ ι q.2).comp reMap + (A (q.1, ι q.2)).comp ((fderiv ℝ ι q.2).comp imMap)
  have h10 : DifferentiableAt ℝ (fun y => (F (q.1, y)).2) (ι q.2) :=
    ((h7.differentiableAt (by simp)).comp (ι q.2)
      ((differentiableAt_const _).prodMk differentiableAt_id)).snd
  have h11 : (fderiv ℝ (fun y => (F (q.1, y)).2) (ι q.2)).comp D = .id ℝ _ := by
    rw [← h8] at h10
    rw [← h8]
    refine (h10.hasFDerivAt.comp (realPoint q.2) h5).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq ?_)
    have h12 : ContinuousAt (fun z => (q.1, z)) (realPoint q.2) := by fun_prop
    filter_upwards [h12.eventually h4] with z hz
    exact congrArg Prod.snd hz
  have h12 (ζ) : fderiv ℝ (fun y => (F (q.1, y)).2) (ι q.2) (D ζ) = ζ := congrArg (· ζ) h11
  obtain ⟨ζ, rfl⟩ : ∃ ζ, D ζ = v := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) ?_).1
      (Function.LeftInverse.injective h12) v
    simp [hE, Module.finrank_pi_fintype]
  have h13 : A (q.1, ι q.2) (D ζ) = D (Complex.I • ζ) := by
    simp [D, h6, reMap_I_smul, imMap_I_smul, add_comm]
  rw [h13, h12, h12]

/-- A map with injective partial derivative is locally injective, uniformly in the parameter. -/
private theorem exists_injOn_of_partialDeriv {P E F : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P × E → F} {f' : P × E →L[ℝ] F} {q : P × E}
    (hf : HasStrictFDerivAt f f' q) (h : ∀ v, f' (0, v) = 0 → v = 0) :
    ∃ V ∈ 𝓝 q, ∀ s y y', (s, y) ∈ V → (s, y') ∈ V → f (s, y) = f (s, y') → y = y' := by
  obtain ⟨K, hK, hK'⟩ := (f'.comp (.inr ℝ P E)).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot'.2 fun v hv => h v hv)
  obtain ⟨V, hV, hV'⟩ := hf.approximates_deriv_on_nhds (c := K⁻¹ / 2) (Or.inr (by positivity))
  refine ⟨V, hV, fun s y y' h1 h2 h3 => ?_⟩
  have h4 := hV' (s, y) h1 (s, y') h2
  have h5 := hK'.le_mul_dist y y'
  rw [dist_eq_norm, dist_eq_norm, ← map_sub] at h5
  rw [h3, sub_self, zero_sub, norm_neg, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
    max_eq_right (norm_nonneg _)] at h4
  have h6 : ‖y - y'‖ ≤ K * ((K⁻¹ / 2 : ℝ≥0) * ‖y - y'‖) := h5.trans (by gcongr; exact h4)
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  have h7 : (K : ℝ) * ((K⁻¹ / 2 : ℝ≥0) * ‖y - y'‖) = ‖y - y'‖ / 2 := by
    push_cast
    field_simp
  linarith

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A smooth family of almost complex structures is smooth in all charts. -/
private theorem contDiffAt_structureInChart_family_of_mem {x y : X}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).source)
    {J' : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {e₁ : P}
    (hJ : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J' q.1 q.2)) (e₁, y)) :
    ContDiffAt ℝ ∞ (fun q : P × E => structureInChart (J' q.1) x q.2)
      (e₁, extChartAt 𝓘(ℝ, E) x y) := by
  have h1 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, P).prod 𝓘(ℝ, E)) ∞
      (fun q : P × E => (q.1, (extChartAt 𝓘(ℝ, E) x).symm q.2)) (e₁, extChartAt 𝓘(ℝ, E) x y) :=
    contMDiffAt_fst.prodMk (((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      (extChartAt_target_mem_nhds' ((extChartAt 𝓘(ℝ, E) x).map_source hy))).comp
        (e₁, extChartAt 𝓘(ℝ, E) x y) contMDiffAt_snd)
  let e := trivializationAt (E →L[ℝ] E)
    (fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) x
  have hy' : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := by
    simpa using hy
  have h2 := ContMDiffAt.comp_of_eq ((e.contMDiffAt_iff ⟨hy', hy'⟩).1 hJ).2 h1
    (congrArg (Prod.mk e₁) ((extChartAt 𝓘(ℝ, E) x).left_inv hy))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
  refine h2.contDiffAt.congr_of_eventuallyEq ?_
  have h3 : ContinuousAt (fun q : P × E => (extChartAt 𝓘(ℝ, E) x).symm q.2)
      (e₁, extChartAt 𝓘(ℝ, E) x y) :=
    ContinuousAt.comp (f := Prod.snd) (continuousAt_extChartAt_symm' (I := 𝓘(ℝ, E)) hy)
      continuousAt_snd
  filter_upwards [h3.preimage_mem_nhds ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x).mem_nhds
    (by rw [(extChartAt 𝓘(ℝ, E) x).left_inv hy]; exact hy))] with q hq
  exact (inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) id id (J' q.1) (by simpa using hq)
    (by simpa using hq)).symm

end Charts

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {d : M → EuclideanSpace ℝ (Fin 3)}

/-- At the point `i m` of the threefold the function `ψ` has the real value `d m`, and its
differential is complex linear. -/
def IsRealAt (J : EndoField E X) (i : M → X) (d : M → EuclideanSpace ℝ (Fin 3)) (m : M)
    (ψ : X → Fin 3 → ℂ) : Prop :=
  (ψ (i m) = fun k => (d m k : ℂ)) ∧ ∀ v,
    (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ψ (i m) (J (i m) v)) =
      Complex.I • (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ψ (i m) v)

/-- A function that is real on the threefold, with local coordinates of the threefold as values, and
holomorphic to first order there has an invertible differential. -/
theorem isInvertible_mfderiv_of_isRealAt {J : EndoField E X} {ψ : X → Fin 3 → ℂ} {m : M}
    (hE : Module.finrank ℝ E = 6)
    (hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ψ (i m)) (h : ∀ m, IsRealAt J i d m ψ)
    (hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) i m) (hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ d m) :
    (show E →L[ℝ] Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ψ (i m)).IsInvertible := by
  let θ : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ψ (i m)
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m
  let e := hd.mfderivToContinuousLinearEquiv (by simp)
  have h1 (a : EuclideanSpace ℝ (Fin 3)) : θ (D (e.symm a)) = realPoint a := by
    have h2 : ψ ∘ i = realPoint ∘ d := funext fun m => (h m).1
    have h3 := hψ.hasMFDerivAt.comp m hi.hasMFDerivAt
    rw [h2] at h3
    have h4 := h3.mfderiv.symm.trans (realPoint.hasFDerivAt.hasMFDerivAt.comp m
      (hd.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℂ => L (e.symm a)) h4).trans ?_
    exact congrArg realPoint (e.apply_symm_apply a)
  have h2 : Function.Surjective θ := fun z => by
    refine ⟨D (e.symm (reMap z)) + (show E from J (i m) (D (e.symm (imMap z)))), ?_⟩
    have h3 : θ (J (i m) (D (e.symm (imMap z)))) = Complex.I • θ (D (e.symm (imMap z))) :=
      (h m).2 _
    rw [map_add, h3, h1, h1]
    ext k : 1
    simp [realPoint, reMap, imMap, mul_comm Complex.I]
  have h3 : Module.finrank ℝ E = Module.finrank ℝ (Fin 3 → ℂ) := by
    simp [hE, Module.finrank_pi_fintype]
  have h4 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := θ.toLinearMap) h3).2 h2
  exact ⟨(LinearEquiv.ofBijective θ.toLinearMap ⟨h4, h2⟩).toContinuousLinearEquiv, rfl⟩

variable [IsManifold 𝓘(ℝ, E) ∞ X] {J : ℝ → EndoField E X}

/-- Functions that are real on the threefold and have an invertible differential there are local
coordinates, and they are real at nearby points of the threefold only. -/
theorem exists_isOpen_injOn {Ψ : ℝ → X → Fin 3 → ℂ} {t : ℝ} {m : M}
    (hΨ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun q : ℝ × X => Ψ q.1 q.2)
      (t, i m))
    (h : ∀ t m, IsRealAt (J t) i d m (Ψ t)) (hi : Continuous i)
    (hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ d m)
    (hθ : (show E →L[ℝ] Fin 3 → ℂ from
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Ψ t) (i m)).IsInvertible) :
    ∃ U : Set (ℝ × X), IsOpen U ∧ (t, i m) ∈ U ∧ (∀ s, InjOn (Ψ s) {x | (s, x) ∈ U}) ∧
      ∀ q ∈ U, q.2 ∈ range i ↔ ∀ k, (Ψ q.1 q.2 k).im = 0 := by
  let c := extChartAt 𝓘(ℝ, E) (i m)
  have hx : i m ∈ c.source := mem_extChartAt_source (i m)
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × E => (q.1, c.symm q.2)) (t, c (i m)) :=
    contMDiffAt_fst.prodMk (((contMDiffOn_extChartAt_symm (n := ∞) (i m)).contMDiffAt
      (extChartAt_target_mem_nhds (i m))).comp (t, c (i m)) contMDiffAt_snd)
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × E => Ψ q.1 (c.symm q.2)) (t, c (i m)) := by
    have := hΨ.comp_of_eq h1 (congrArg (Prod.mk t) (c.left_inv hx))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact this.contDiffAt
  obtain ⟨V, hV, hV'⟩ := exists_injOn_of_partialDeriv (h2.hasStrictFDerivAt (by simp))
      fun v hv => by
    have h3 : HasFDerivAt (fun y => Ψ t (c.symm y))
        (show E →L[ℝ] Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (Ψ t) (i m)) (c (i m)) := by
      have h4 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ (Ψ t) (i m) :=
        hΨ.comp (i m) (contMDiffAt_const.prodMk contMDiffAt_id)
      rw [← hasFDerivWithinAt_univ]
      simpa [writtenInExtChartAt, chartAt_self_eq] using!
        (h4.mdifferentiableAt (by simp)).hasMFDerivAt.2
    have h4 := ((h2.differentiableAt (by simp)).hasFDerivAt.comp (c (i m))
      (hasFDerivAt_prodMk_right t (c (i m)))).unique h3
    refine hθ.injective ?_
    rw [← h4, map_zero]
    exact hv
  have h3 {q : ℝ × X} (hq : q.2 ∈ c.source ∧ (q.1, c q.2) ∈ V) {x : X}
      (hx : x ∈ c.source ∧ (q.1, c x) ∈ V) (hxq : Ψ q.1 q.2 = Ψ q.1 x) : q.2 = x :=
    c.injOn hq.1 hx.1 (hV' q.1 _ _ hq.2 hx.2 (by rwa [c.left_inv hq.1, c.left_inv hx.1]))
  have h4 : ∀ᶠ q in 𝓝 (t, i m), q.2 ∈ c.source ∧ (q.1, c q.2) ∈ V := by
    refine (continuousAt_snd.eventually ((isOpen_extChartAt_source (i m)).mem_nhds hx)).and ?_
    exact (continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd)
      (continuousAt_extChartAt (i m)) continuousAt_snd)).preimage_mem_nhds hV
  have h5 : reMap (Ψ t (i m)) = d m := by
    rw [(h t m).1]
    exact reMap_realPoint (d m)
  have h6 : ContinuousAt (fun q : ℝ × X => reMap (Ψ q.1 q.2)) (t, i m) :=
    reMap.continuous.continuousAt.comp hΨ.continuousAt
  have hd₀ : d m ∈ hd.localInverse.source := hd.localInverse_mem_source
  have h7 : ∀ᶠ q in 𝓝 (t, i m), reMap (Ψ q.1 q.2) ∈ hd.localInverse.source ∧
      i (hd.localInverse (reMap (Ψ q.1 q.2))) ∈ c.source ∧
        (q.1, c (i (hd.localInverse (reMap (Ψ q.1 q.2))))) ∈ V := by
    rw [← h5] at hd₀
    have h8 : Tendsto (fun q : ℝ × X => (q.1, i (hd.localInverse (reMap (Ψ q.1 q.2)))))
        (𝓝 (t, i m)) (𝓝 (t, i m)) := by
      have h9 := hd.localInverse_contMDiffAt.continuousAt.tendsto
      rw [hd.localInverse_left_inv hd.localInverse_mem_target, ← h5] at h9
      exact continuousAt_fst.tendsto.prodMk_nhds (hi.continuousAt.tendsto.comp (h9.comp h6))
    exact (h6.eventually (hd.localInverse_open_source.mem_nhds hd₀)).and (h8.eventually h4)
  obtain ⟨U, hU, hUo, hmU⟩ := mem_nhds_iff.1 (h4.and h7)
  refine ⟨U, hUo, hmU, fun s x hx y hy hxy => ?_, fun q hq => ⟨?_, fun hq' => ?_⟩⟩
  · exact h3 (q := (s, x)) (hU hx).1 (hU hy).1 hxy
  · rintro ⟨m', hm'⟩ k
    rw [← hm', (h _ _).1]
    simp
  · obtain ⟨h8, h9, h10⟩ := hU hq
    refine ⟨_, (h3 h8 h10 ?_).symm⟩
    rw [(h _ _).1, hd.localInverse_right_inv h9]
    exact funext fun k => Complex.ext rfl (hq' k)

variable [IsManifold (𝓡 3) ∞ M]

/-- Near a point of a Lagrangian threefold there are functions that are real on it and holomorphic
to first order there. -/
private theorem exists_isRealAt {σ : SymplecticForm 𝓘(ℝ, E) X} {t₀ : ℝ} {m₀ : M}
    (hJ : IsSmoothFamily J t₀) (hσ : σ.IsTamed (J t₀))
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ d m₀) :
    ∃ ψ : ℝ → X → Fin 3 → ℂ, ∀ᶠ q in 𝓝 (t₀, i m₀),
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun q : ℝ × X => ψ q.1 q.2) q ∧
        ∀ m, i m = q.2 → IsRealAt (J q.1) i d m (ψ q.1) := by
  obtain ⟨O, hO, hJO, hJs⟩ := hJ
  let c := extChartAt 𝓘(ℝ, E) (i m₀)
  let g := hd.localInverse
  let ι (a : EuclideanSpace ℝ (Fin 3)) : E := c (i (g a))
  have hg : g (d m₀) = m₀ := hd.localInverse_left_inv hd.localInverse_mem_target
  have hx₀ : i m₀ ∈ c.source := mem_extChartAt_source (i m₀)
  have hc : IsOpen c.source := isOpen_extChartAt_source (i m₀)
  have hι0 : ι (d m₀) = c (i m₀) := by simp only [ι, hg]
  have hi' : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i := hi.1.contMDiff
  have h1 : ∀ᶠ a in 𝓝 (d m₀), a ∈ g.source ∧ i (g a) ∈ c.source := by
    refine (show ∀ᶠ a in 𝓝 (d m₀), a ∈ g.source from
      hd.localInverse_open_source.mem_nhds hd.localInverse_mem_source).and ?_
    refine (ContinuousAt.comp (g := i) (f := g) hi'.continuous.continuousAt
      hd.localInverse_contMDiffAt.continuousAt).preimage_mem_nhds (hc.mem_nhds ?_)
    rwa [Function.comp_apply, hg]
  have hι : ∀ᶠ a in 𝓝 (d m₀), ContDiffAt ℝ ∞ ι a := by
    filter_upwards [h1] with a ha
    exact ((contMDiffAt_extChartAt' (by simpa [c] using ha.2)).comp a ((hi' _).comp a
      (hd.localInverse_contMDiffOn.contMDiffAt
        (hd.localInverse_open_source.mem_nhds ha.1)))).contDiffAt
  have h2 : ∀ᶠ q in 𝓝 (t₀, ι (d m₀)), q.1 ∈ interior O ∧ q.2 ∈ c.target := by
    refine prod_mem_nhds (interior_mem_nhds.2 hO) ((isOpen_extChartAt_target (i m₀)).mem_nhds ?_)
    rw [hι0]
    exact c.map_source hx₀
  have hA : ∀ᶠ q in 𝓝 (t₀, ι (d m₀)), ContDiffAt ℝ ∞
      (fun q : ℝ × E => structureInChart (J q.1) (i m₀) q.2) q := by
    filter_upwards [h2] with q hq
    have := contDiffAt_structureInChart_family_of_mem (c.map_target hq.2)
      (hJs.contMDiffAt (prod_mem_nhds (mem_interior_iff_mem_nhds.1 hq.1) univ_mem))
    rwa [c.right_inv hq.2] at this
  have hA' : ∀ᶠ q in 𝓝 (t₀, ι (d m₀)), ∀ v, structureInChart (J q.1) (i m₀) q.2
      (structureInChart (J q.1) (i m₀) q.2 v) = -v := by
    filter_upwards [h2] with q hq v
    have h3 := c.map_target hq.2
    have h4 := mem_extChartAt_source (I := 𝓘(ℝ, E)) (c.symm q.2)
    simp only [structureInChart, ContinuousLinearMap.comp_apply]
    rw [tangentCoordChange_comp ⟨⟨h4, h3⟩, h4⟩, tangentCoordChange_self h4]
    refine (congrArg _ (congrArg (fun L : E →L[ℝ] E => L _)
      ((hJO q.1 (interior_subset hq.1)).comp_self _))).trans ?_
    refine (map_neg _ _).trans (congrArg Neg.neg ?_)
    exact (tangentCoordChange_comp ⟨⟨h3, h4⟩, h3⟩).trans (tangentCoordChange_self h3)
  have hr (a b : EuclideanSpace ℝ (Fin 3)) (h : fderiv ℝ ι (d m₀) a =
      structureInChart (J t₀) (i m₀) (ι (d m₀)) (fderiv ℝ ι (d m₀) b)) : a = 0 := by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) g (d m₀)
    have h3 : HasMFDerivAt (𝓡 3) (𝓡 3) g (d m₀) L :=
      (hd.localInverse_mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, E) i (g (d m₀)) (mfderiv (𝓡 3) 𝓘(ℝ, E) i (g (d m₀))) :=
      ((hi' _).mdifferentiableAt (by simp)).hasMFDerivAt
    have h5 : i (g (d m₀)) = i m₀ := congrArg i hg
    let T : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) (i m₀) (i m₀) (i m₀)
    have h6 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (i (g (d m₀))) T := by
      rw [h5]
      exact (hasMFDerivAt_extChartAt (mem_chart_source E (i m₀))).congr_mfderiv
        (mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source E (i m₀)))
    have h7 : HasFDerivAt ι (T.comp ((threefoldDeriv i (g (d m₀))).comp L)) (d m₀) :=
      (h6.comp (d m₀) (h4.comp (d m₀) h3)).hasFDerivAt
    have h8 (a : E) : T a = a := tangentCoordChange_self hx₀
    rw [h7.fderiv, hι0, structureInChart_self] at h
    simp only [ContinuousLinearMap.comp_apply, h8, hg] at h
    have h9 := eq_zero_of_threefoldDeriv_eq hi hσ h
    exact (hd.localInverse_isLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (by simp)).injective (h9.trans (map_zero L).symm)
  obtain ⟨ψ, hψ, hψ'⟩ := exists_coordinates_of_totallyReal (by
    rw [hi.2.1, finrank_euclideanSpace_fin]) hι hA hA' hr
  refine ⟨fun t x => ψ (t, c x), ?_⟩
  have h3 : ∀ᶠ p in 𝓝 (t₀, m₀), p.2 ∈ g.target ∧
      (ψ (p.1, ι (d p.2)) = fun k => (d p.2 k : ℂ)) ∧ ∀ v,
        fderiv ℝ (fun y => ψ (p.1, y)) (ι (d p.2)) (structureInChart (J p.1) (i m₀) (ι (d p.2)) v) =
          Complex.I • fderiv ℝ (fun y => ψ (p.1, y)) (ι (d p.2)) v := by
    refine (continuousAt_snd.eventually
      (hd.localInverse.open_target.mem_nhds hd.localInverse_mem_target)).and ?_
    have h4 : ContinuousAt (fun p : ℝ × M => (p.1, d p.2)) (t₀, m₀) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) hd.contMDiffAt.continuousAt
        continuousAt_snd)
    exact h4.eventually hψ'
  rw [(IsInducing.id.prodMap hi.1.isEmbedding.isInducing).nhds_eq_comap] at h3
  have h4 : ContinuousAt (fun q : ℝ × X => (q.1, c q.2)) (t₀, i m₀) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (continuousAt_extChartAt (i m₀))
      continuousAt_snd)
  rw [hι0] at hψ
  filter_upwards [eventually_comap.1 h3, h4.eventually hψ,
    continuousAt_snd.eventually (hc.mem_nhds hx₀)] with q h5 h6 h7
  refine ⟨?_, fun m hm => ?_⟩
  · exact h6.contMDiffAt.comp q (contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt' (by
        rwa [← extChartAt_source 𝓘(ℝ, E)])).comp q contMDiffAt_snd))
  · obtain ⟨t, x⟩ := q
    obtain rfl : i m = x := hm
    obtain ⟨h8, h9, h10⟩ := h5 (t, m) rfl
    have h11 : ι (d m) = c (i m) := by
      simp only [ι, g, hd.localInverse_left_inv h8]
    simp only [h11] at h9 h10
    refine ⟨h9, fun v => ?_⟩
    have h12 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (i m)
        (show E →L[ℝ] E from tangentCoordChange 𝓘(ℝ, E) (i m) (i m₀) (i m)) := by
      rw [extChartAt_source] at h7
      exact (hasMFDerivAt_extChartAt h7).congr_mfderiv (mfderiv_chartAt_eq_tangentCoordChange h7)
    have h13 : HasFDerivAt (fun y => ψ (t, y)) (fderiv ℝ (fun y => ψ (t, y)) (c (i m)))
        (c (i m)) :=
      ((h6.differentiableAt (by simp)).comp (c (i m))
        ((differentiableAt_const t).prodMk differentiableAt_id)).hasFDerivAt
    have h14 := (h13.hasMFDerivAt.comp (i m) h12).mfderiv
    have h15 := structureInChart_tangentCoordChange (J := J t) (mem_extChartAt_source (i m)) h7 v
    rw [structureInChart_self] at h15
    refine (congrArg (fun L : E →L[ℝ] Fin 3 → ℂ => L (J t (i m) v)) h14).trans
      ((congrArg (fderiv ℝ (fun y => ψ (t, y)) (c (i m))) h15).symm.trans ((h10 _).trans ?_))
    exact (congrArg (fun L : E →L[ℝ] Fin 3 → ℂ => Complex.I • L v) h14).symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The derivative of a product at a zero of the second factor. -/
private theorem hasMFDerivAt_smul_of_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → ℝ} {g : X → F} {x : X} {g' : E →L[ℝ] F}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) (hg : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) g x g')
    (h : g x = 0) : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) (fun y => f y • g y) x (f x • g') :=
  (((isBoundedBilinearMap_smul (𝕜 := ℝ) (E := F)).hasFDerivAt (f x, g x)).hasMFDerivAt.comp x
    (f := fun y => (f y, g y)) ⟨hf.continuousAt.prodMk hg.1, hf.hasMFDerivAt.2.prodMk hg.2⟩
    ).congr_mfderiv (ContinuousLinearMap.ext fun v => by
      change f x • g' v + (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v) • g x = f x • g' v
      rw [h, smul_zero, add_zero])

/-- For a path of almost complex structures there are functions that are real on a closed Lagrangian
threefold, where they have given values, and holomorphic to first order there. -/
theorem exists_forall_isRealAt [T2Space X] [SecondCountableTopology X]
    {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} (hJ : ∀ t, IsSmoothFamily J t)
    (hσ : ∀ t, (σ t).IsTamed (J t))
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ d) :
    ∃ Ψ : ℝ → X → Fin 3 → ℂ,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun q : ℝ × X => Ψ q.1 q.2) ∧
        ∀ t m, IsRealAt (J t) i d m (Ψ t) := by
  have h1 (q : ℝ × X) : ∃ ψ : ℝ → X → Fin 3 → ℂ, ∀ᶠ q in 𝓝 q,
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun q : ℝ × X => ψ q.1 q.2) q ∧
        ∀ m, i m = q.2 → IsRealAt (J q.1) i d m (ψ q.1) := by
    by_cases hq : q.2 ∈ range i
    · obtain ⟨t, x⟩ := q
      obtain ⟨m, rfl⟩ := hq
      exact exists_isRealAt (hJ t) (hσ t) (hi t) (hd m)
    · refine ⟨0, (continuousAt_snd.eventually (hc.isOpen_compl.mem_nhds hq)).mono fun q hq =>
        ⟨contMDiffAt_const, fun m hm => (hq ⟨m, hm⟩).elim⟩⟩
  choose ψ hψ using h1
  choose U hU hUo hqU using fun q => mem_nhds_iff.1 (hψ q)
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
    isClosed_univ U hUo fun q _ => mem_iUnion.2 ⟨q, hqU q⟩
  refine ⟨fun t x => ∑ᶠ q, ρ q (t, x) • ψ q t x, ?_, fun t m => ?_⟩
  · exact ρ.contMDiff_finsum_smul (g := fun p q => ψ p q.1 q.2) fun p q hq => (hU p (hρ p hq)).1
  have h2 : ∀ p ∈ ρ.fintsupport (t, i m), (t, i m) ∈ U p := fun p hp =>
    hρ p ((ρ.mem_fintsupport_iff _ p).1 hp)
  have h3 : ∀ᶠ x in 𝓝 (i m), ∑ᶠ p, ρ p (t, x) • ψ p t x = (fun k => (d m k : ℂ)) +
      ∑ p ∈ ρ.fintsupport (t, i m), ρ p (t, x) • (ψ p t x - fun k => (d m k : ℂ)) := by
    have h4 : ContinuousAt (fun x => (t, x)) (i m) := by fun_prop
    filter_upwards [h4.eventually (ρ.eventually_finsupport_subset (t, i m))] with x hx
    rw [← ρ.sum_finsupport_smul_eq_finsum (x₀ := (t, x)) (φ := fun p q => ψ p q.1 q.2)]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [ρ.sum_finsupport' (t, x) (mem_univ _) hx, one_smul, add_sub_cancel]
    exact Finset.sum_subset hx fun p _ hp => by
      rw [ρ.mem_finsupport, Function.notMem_support] at hp
      rw [hp, zero_smul]
  let D (p : ℝ × X) : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (ψ p t) (i m)
  have h4 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (fun x => ∑ᶠ p, ρ p (t, x) • ψ p t x) (i m)
      (∑ p ∈ ρ.fintsupport (t, i m), ρ p (t, i m) • D p) := by
    have h5 : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (fun x => (t, x)) (i m) :=
      contMDiffAt_const.prodMk contMDiffAt_id
    have h6 : ∀ p ∈ ρ.fintsupport (t, i m), HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ)
        (fun x => ρ p (t, x) • (ψ p t x - fun k => (d m k : ℂ))) (i m) (ρ p (t, i m) • D p) := by
      intro p hp
      have h7 := ((hU p (h2 p hp)).1.comp (i m) h5).mdifferentiableAt (by simp)
      refine hasMFDerivAt_smul_of_eq_zero
        ((((ρ p).contMDiff _).comp (i m) h5).mdifferentiableAt (by simp)) ?_ ?_
      · exact (h7.hasMFDerivAt.sub (hasMFDerivAt_const _ _)).congr_mfderiv (sub_zero _)
      · rw [((hU p (h2 p hp)).2 m rfl).1, sub_self]
    refine (((hasMFDerivAt_const (fun k => (d m k : ℂ)) (i m)).add
      (HasMFDerivAt.sum h6)).congr_of_eventuallyEq (h3.mono fun x hx => ?_)).congr_mfderiv
        (zero_add _)
    rw [hx]
    simp
  refine ⟨?_, fun v => ?_⟩
  · refine h3.self_of_nhds.trans ?_
    rw [Finset.sum_eq_zero, add_zero]
    intro p hp
    rw [((hU p (h2 p hp)).2 m rfl).1, sub_self, smul_zero]
  have h5 (v : E) :
      (show Fin 3 → ℂ from
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (fun x => ∑ᶠ p, ρ p (t, x) • ψ p t x) (i m) v) =
      ∑ p ∈ ρ.fintsupport (t, i m), ρ p (t, i m) • D p v := by
    rw [h4.mfderiv]
    exact sum_apply _ _ _
  have h6 (v : E) : ∑ p ∈ ρ.fintsupport (t, i m), ρ p (t, i m) • D p (J t (i m) v) =
      Complex.I • ∑ p ∈ ρ.fintsupport (t, i m), ρ p (t, i m) • D p v := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [smul_comm]
    exact congrArg _ (((hU p (h2 p hp)).2 m rfl).2 v)
  exact (h5 _).trans ((h6 v).trans (congrArg (fun z : Fin 3 → ℂ => Complex.I • z) (h5 v)).symm)

end BareCurves
