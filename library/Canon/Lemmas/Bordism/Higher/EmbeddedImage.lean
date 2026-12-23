import Canon.Bordism.Higher.Submanifold
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The image of an embedding is a submanifold

The image of a manifold without boundary under a smooth closed embedding with injective
differentials into a finite-dimensional vector space is a submanifold in the sense of local
equations: near every point it is the zero set of a smooth map whose derivative there is onto.

With a linear left inverse `ρ` of the differential at a point `x`, the map `ρ ∘ e` is a local
diffeomorphism at `x`, with local inverse `τ`; the map `y ↦ y - e (τ (ρ y))` takes its values in
the kernel of `ρ` and vanishes exactly on the image of `e` near `e x`.  A bump function makes it
a smooth map on the whole space.

## Main results

* `HigherBord.exists_isLocalEquation_range_of_isInteriorPoint`: the same at an interior point
  of a manifold that may have boundary.
* `HigherBord.isSubmanifold_range_of_isClosedEmbedding`: the statement.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace HigherBord

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- At the image of an interior point, the image of a manifold under a smooth closed embedding
with injective differentials has a local equation of the complementary dimension. -/
theorem exists_isLocalEquation_range_of_isInteriorPoint {e : M → E}
    (he : ContMDiff I 𝓘(ℝ, E) ∞ e) (hemb : Topology.IsClosedEmbedding e)
    (hd : ∀ x, Injective (mfderiv I 𝓘(ℝ, E) e x)) {x : M} (hx : I.IsInteriorPoint x) :
    ∃ (c : ℕ) (F : E → Fin c → ℝ), c + Module.finrank ℝ E₀ = Module.finrank ℝ E ∧
      IsLocalEquation (range e) (e x) F := by
  have : CompleteSpace E₀ := FiniteDimensional.complete ℝ E₀
  -- a linear left inverse `ρ` of the differential of `e` at `x`
  obtain ⟨ρ, hρ⟩ := (mfderiv I 𝓘(ℝ, E) e x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (hd x))
  let ρc : E →L[ℝ] E₀ := LinearMap.toContinuousLinearMap ρ
  let D : E₀ →L[ℝ] E := mfderiv I 𝓘(ℝ, E) e x
  have hρD : ∀ v, ρc (D v) = v := fun v => LinearMap.congr_fun hρ v
  -- `ρ ∘ e` is a local diffeomorphism at `x`
  have hf : ContMDiff I 𝓘(ℝ, E₀) ∞ (ρc ∘ e) := ρc.contMDiff.comp he
  have hder : mfderiv I 𝓘(ℝ, E₀) (ρc ∘ e) x = ρc.comp (mfderiv I 𝓘(ℝ, E) e x) := by
    rw [mfderiv_comp x ((ρc.contMDiffAt (n := ∞)).mdifferentiableAt (by simp))
      ((he x).mdifferentiableAt (by simp))]
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  have hid : ∀ v, mfderiv I 𝓘(ℝ, E₀) (ρc ∘ e) x v = v := by
    intro v
    rw [hder]
    exact hρD v
  have hbij : Bijective (mfderiv I 𝓘(ℝ, E₀) (ρc ∘ e) x) :=
    ⟨fun v w hvw => by rw [← hid v, ← hid w, hvw], fun v => ⟨v, hid v⟩⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ : IsLocalDiffeomorphAt I 𝓘(ℝ, E₀) ∞ (ρc ∘ e) x :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      hx (Eventually.of_forall fun y => hf y) hbij
  have hΦx : ρc (e x) = Φ x := hΦ hxΦ
  -- the kernel `N` of `ρ`, the projection onto it along the image of the differential, and
  -- coordinates on it
  let N : Submodule ℝ E := LinearMap.ker (ρc : E →ₗ[ℝ] E₀)
  let Pl : E →ₗ[ℝ] E := LinearMap.id - (D : E₀ →ₗ[ℝ] E) ∘ₗ (ρc : E →ₗ[ℝ] E₀)
  have hPl : ∀ y, Pl y ∈ N := fun y => by
    change ρc (y - D (ρc y)) = 0
    rw [map_sub, hρD, sub_self]
  have hPlN : ∀ n : E, ρc n = 0 → Pl n = n := fun n hn => by
    change n - D (ρc n) = n
    rw [hn, map_zero, sub_zero]
  let b : N ≃ₗ[ℝ] (Fin (Module.finrank ℝ N) → ℝ) := (Module.finBasis ℝ N).equivFun
  let ι : E →ₗ[ℝ] (Fin (Module.finrank ℝ N) → ℝ) := b.toLinearMap ∘ₗ Pl.codRestrict N hPl
  let ιc : E →L[ℝ] (Fin (Module.finrank ℝ N) → ℝ) := LinearMap.toContinuousLinearMap ι
  have hι0 : ∀ n : E, ρc n = 0 → ιc n = 0 → n = 0 := fun n hn h0 => by
    have h1 : b (Pl.codRestrict N hPl n) = 0 := h0
    have h2 : Pl.codRestrict N hPl n = 0 := b.map_eq_zero_iff.1 h1
    have h3 : Pl n = 0 := congrArg Subtype.val h2
    rwa [hPlN n hn] at h3
  -- the local equation, on the open set `V`
  have hVo : IsOpen (ρc ⁻¹' Φ.target) := Φ.open_target.preimage ρc.continuous
  have hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y => e (Φ.invFun (ρc y))) (ρc ⁻¹' Φ.target) :=
    he.comp_contMDiffOn (Φ.contMDiffOn_invFun.comp ρc.contMDiff.contMDiffOn fun y hy => hy)
  have hF₀ : ContDiffOn ℝ ∞ (fun y => ιc (y - e (Φ.invFun (ρc y)))) (ρc ⁻¹' Φ.target) :=
    ιc.contDiff.comp_contDiffOn (contDiffOn_id.sub (contMDiffOn_iff_contDiffOn.1 hg))
  have hxV : e x ∈ ρc ⁻¹' Φ.target := by
    change ρc (e x) ∈ Φ.target
    rw [hΦx]
    exact Φ.map_source hxΦ
  -- cut off by a bump function
  obtain ⟨R, hR, hRV⟩ : ∃ R > 0, Metric.closedBall (e x) R ⊆ ρc ⁻¹' Φ.target :=
    (Metric.nhds_basis_closedBall.mem_iff).1 (hVo.mem_nhds hxV)
  let χ : ContDiffBump (e x) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let F : E → Fin (Module.finrank ℝ N) → ℝ := fun y => χ y • ιc (y - e (Φ.invFun (ρc y)))
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ ρc ⁻¹' Φ.target
    · exact (χ.contDiff.contDiffAt).smul (hF₀.contDiffAt (hVo.mem_nhds hy))
    · have h0 : F =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds
          (fun h => hy (hRV h) : y ∈ (Metric.closedBall (e x) R)ᶜ)] with z hz
        have hz' : R ≤ dist z (e x) := le_of_lt (by simpa using hz)
        have hχ : χ z = 0 := χ.zero_of_le_dist hz'
        simp [F, hχ]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hFeq : ∀ y ∈ Metric.ball (e x) (R / 2), F y = ιc (y - e (Φ.invFun (ρc y))) := by
    intro y hy
    have hχ : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [F, hχ]
  have hballV : Metric.ball (e x) (R / 2) ⊆ ρc ⁻¹' Φ.target := fun y hy =>
    hRV (Metric.closedBall_subset_closedBall (half_le_self hR.le)
      (Metric.ball_subset_closedBall hy))
  refine ⟨Module.finrank ℝ N, F, ?_, hF, ?_, Metric.ball (e x) (R / 2) ∩ (e '' Φ.sourceᶜ)ᶜ,
    Metric.isOpen_ball.inter (hemb.isClosedMap _ Φ.open_source.isClosed_compl).isOpen_compl,
    ⟨Metric.mem_ball_self (half_pos hR), ?_⟩, ?_⟩
  · -- the dimension
    have hsurj : Surjective (ρc : E →ₗ[ℝ] E₀) := fun v => ⟨D v, hρD v⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker (ρc : E →ₗ[ℝ] E₀)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h1
    rw [add_comm]
    exact h1
  · -- the derivative at `e x` is onto: on `e x + N` the equation is the linear map `ι`
    have hev : F =ᶠ[𝓝 (e x)] fun y => ιc (y - e (Φ.invFun (ρc y))) :=
      Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds _ (half_pos hR)) hFeq
    rw [hev.fderiv_eq]
    have hdiff : DifferentiableAt ℝ (fun y => ιc (y - e (Φ.invFun (ρc y)))) (e x) :=
      (hF₀.contDiffAt (hVo.mem_nhds hxV)).differentiableAt (by simp)
    have hline : ∀ n : E, ρc n = 0 →
        fderiv ℝ (fun y => ιc (y - e (Φ.invFun (ρc y)))) (e x) n = ιc n := by
      intro n hn
      have hℓ : HasDerivAt (fun t : ℝ => e x + t • n) n 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add (e x)
      have hd0 : HasFDerivAt (fun y => ιc (y - e (Φ.invFun (ρc y))))
          (fderiv ℝ (fun y => ιc (y - e (Φ.invFun (ρc y)))) (e x)) (e x + (0 : ℝ) • n) := by
        rw [zero_smul, add_zero]
        exact hdiff.hasFDerivAt
      have h1 := hd0.comp_hasDerivAt (0 : ℝ) hℓ
      have h2 : ((fun y => ιc (y - e (Φ.invFun (ρc y)))) ∘ fun t : ℝ => e x + t • n) =
          fun t : ℝ => t • ιc n := by
        funext t
        have h3 : ρc (e x + t • n) = Φ x := by
          rw [map_add, map_smul, hn, smul_zero, add_zero, hΦx]
        have h4 : Φ.invFun (Φ x) = x := Φ.left_inv hxΦ
        change ιc (e x + t • n - e (Φ.invFun (ρc (e x + t • n)))) = t • ιc n
        rw [h3, h4, add_sub_cancel_left, map_smul]
      rw [h2] at h1
      have h5 : HasDerivAt (fun t : ℝ => t • ιc n) (ιc n) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ιc n)
      exact h1.unique h5
    intro v
    refine ⟨(b.symm v : E), ?_⟩
    have hn : ρc (b.symm v : E) = 0 := (b.symm v).2
    rw [hline _ hn]
    change b (Pl.codRestrict N hPl (b.symm v : E)) = v
    have h6 : Pl.codRestrict N hPl (b.symm v : E) = b.symm v := Subtype.ext (hPlN _ hn)
    rw [h6, b.apply_symm_apply]
  · rintro ⟨m, hm, hmx⟩
    exact hm (hemb.injective hmx ▸ hxΦ)
  · ext y
    constructor
    · rintro ⟨⟨m, rfl⟩, hball, hU⟩
      refine ⟨?_, hball, hU⟩
      have hm : m ∈ Φ.source := by
        by_contra hm
        exact hU ⟨m, hm, rfl⟩
      have h1 : ρc (e m) = Φ m := hΦ hm
      have h2 : Φ.invFun (Φ m) = m := Φ.left_inv hm
      rw [mem_preimage, hFeq _ hball, h1, h2, sub_self, map_zero]
      rfl
    · rintro ⟨h0, hball, hU⟩
      refine ⟨?_, hball, hU⟩
      have hyV : ρc y ∈ Φ.target := hballV hball
      have hm : Φ.invFun (ρc y) ∈ Φ.source := Φ.map_target hyV
      have h1 : ρc (e (Φ.invFun (ρc y))) = Φ (Φ.invFun (ρc y)) := hΦ hm
      have h2 : Φ (Φ.invFun (ρc y)) = ρc y := Φ.right_inv hyV
      have h3 : ρc (y - e (Φ.invFun (ρc y))) = 0 := by rw [map_sub, h1, h2, sub_self]
      have h4 : ιc (y - e (Φ.invFun (ρc y))) = 0 := by
        rw [← hFeq _ hball]
        exact h0
      have h5 := hι0 _ h3 h4
      exact ⟨Φ.invFun (ρc y), (sub_eq_zero.1 h5).symm⟩

/-- The image of a manifold without boundary, modelled on the vector space `E₀`, under a smooth
closed embedding with injective differentials into a finite-dimensional vector space is a
submanifold of the dimension of `E₀`. -/
theorem isSubmanifold_range_of_isClosedEmbedding [BoundarylessManifold I M] {e : M → E}
    (he : ContMDiff I 𝓘(ℝ, E) ∞ e) (hemb : Topology.IsClosedEmbedding e)
    (hd : ∀ x, Injective (mfderiv I 𝓘(ℝ, E) e x)) :
    IsSubmanifold (Module.finrank ℝ E₀) (range e) := by
  rintro _ ⟨x, rfl⟩
  exact exists_isLocalEquation_range_of_isInteriorPoint he hemb hd
    BoundarylessManifold.isInteriorPoint

end HigherBord
