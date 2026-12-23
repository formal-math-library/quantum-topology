import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Members
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.SmoothMaps

/-!
# Displaced manifolds

A manifold in a member of a family of submanifolds is displaced in normal directions onto the near
members.  The displaced inclusions form a continuous family of smooth maps with injective
differentials, whose images are the tangent spaces of the members.

## Main results

* `FurtherTheorems.TopologicalCobordism.IsNormalMap.isLocalRestriction`
* `FurtherTheorems.TopologicalCobordism.IsNormalMap.injective_mfderiv`
* `FurtherTheorems.TopologicalCobordism.IsNormalMap.range_mfderiv`
-/

open Set Filter Function Metric Manifold Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheorems.TopologicalCobordism

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : Type*}
  [TopologicalSpace P] {k : ℕ} {S : Set (V × P)} {s₀ : P} {K : Set V} {δ : ℝ} {U : Set P}
  {F : V × P → V} {B H : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace H]
  {I : ModelWithCorners ℝ B H} {M : Type} [TopologicalSpace M] [ChartedSpace H M] {ι : M → V}

omit [TopologicalSpace M] in
/-- The displaced inclusions are locally restrictions of maps smooth along the fibres. -/
theorem IsNormalMap.isLocalRestriction (h : IsNormalMap S s₀ K δ U F) (hι : ∀ m, ι m ∈ K) :
    IsLocalRestriction ι fun m (s : U) ↦ F (ι m, s) := fun m s ↦ by
  obtain ⟨N, F', hN, hm, hF, hq⟩ := h.exists_smooth (ι m) (hι m) s s.2
  let φ : V × U → V × P := fun q ↦ (q.1, q.2)
  have hφ : Continuous φ :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact ⟨φ ⁻¹' N, F' ∘ φ, hN.preimage hφ, hm, ⟨fun q hq ↦ hF.1 (φ q) hq,
    fun i ↦ (hF.2 i).comp hφ.continuousOn fun _ h ↦ h⟩, fun m' s' h' ↦ hq _ h' (hι m') s'.2⟩

variable (h : IsNormalMap S s₀ K δ U F) (hK : ∀ w ∈ K, (w, s₀) ∈ S) (hιK : ∀ m, ι m ∈ K)
  (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) {s : P} (hs : s ∈ U) {m : M}
  (hinj : Injective (mfderiv I 𝓘(ℝ, V) ι m))

include h hK hιK hι hs hinj

/-- The differentials of the displaced inclusions are injective. -/
theorem IsNormalMap.injective_mfderiv :
    Injective (mfderiv I 𝓘(ℝ, V) (fun m ↦ F (ι m, s)) m) := by
  have hG := (h.isLocalRestriction hιK).contMDiff hι ⟨s, hs⟩
  obtain ⟨ζ, hζ, hw⟩ := h.exists_foot (ι m) (hιK m)
  have hd := h.dist_lt (ι m) (hιK m) s hs
  have hδ : 0 < δ := dist_nonneg.trans_lt hd
  have hmem : F (ι m, s) ∈ ball (ι m) (2 * δ) := mem_ball.2 (hd.trans (by linarith))
  have he : ι =ᶠ[𝓝 m] ζ ∘ fun m ↦ F (ι m, s) := by
    filter_upwards [(isOpen_ball.preimage hι.continuous).mem_nhds
      (mem_ball_self (by linarith : 0 < 2 * δ)),
      (isOpen_ball.preimage hG.continuous).mem_nhds hmem] with m' h₁ h₂
    exact hw _ h₁ (hK _ (hιK m')) _ h₂ (h.isNormal _ (hιK m') s hs)
  have hζd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) ζ (F (ι m, s)) :=
    ((hζ.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)).mdifferentiableAt
  have hc := mfderiv_comp m hζd ((hG m).mdifferentiableAt (by simp))
  rw [he.mfderiv_eq, hc] at hinj
  exact Injective.of_comp hinj

/-- The images of the differentials are the tangent spaces of the members. -/
theorem IsNormalMap.range_mfderiv [FiniteDimensional ℝ V] [FiniteDimensional ℝ B]
    (hS : IsCutOut k S) (hk : Module.finrank ℝ V = Module.finrank ℝ B + k) :
    (mfderiv I 𝓘(ℝ, V) (fun m ↦ F (ι m, s)) m : B →L[ℝ] V).range =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, s) ∈ S} (F (ι m, s))) := by
  have hi : Injective (mfderiv I 𝓘(ℝ, V) (fun m ↦ F (ι m, s)) m : B →L[ℝ] V) :=
    h.injective_mfderiv hK hιK hι hs hinj
  have hG := (h.isLocalRestriction hιK).contMDiff hι ⟨s, hs⟩
  have hp := h.mem _ (hιK m) s hs
  obtain ⟨f, O, hO, hpO, hf, hsurj, hfS⟩ := hS _ hp
  rw [span_tangentConeAt_slice hO hf hsurj hfS hpO hp]
  have hz : (fun e ↦ f (e, s)) ∘ (fun m ↦ F (ι m, s)) =ᶠ[𝓝 m] fun _ ↦ 0 := by
    filter_upwards [((hO.preimage (Continuous.prodMk_left s)).preimage hG.continuous).mem_nhds hpO]
      with m' hm'
    exact (hfS _ hm').1 (h.mem _ (hιK m') s hs)
  have hfd : HasFDerivAt (fun e ↦ f (e, s)) (fibreDeriv f (F (ι m, s), s)) (F (ι m, s)) :=
    ((hf.1 _ hpO).differentiableAt (by simp)).hasFDerivAt
  have hc := mfderiv_comp m hfd.differentiableAt.mdifferentiableAt
    ((hG m).mdifferentiableAt (by simp))
  rw [hz.mfderiv_eq, mfderiv_const, mfderiv_eq_fderiv, hfd.fderiv] at hc
  refine @Submodule.eq_of_le_of_finrank_eq ℝ V _ _ _ _ _
    (FiniteDimensional.finiteDimensional_submodule _) ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact (DFunLike.congr_fun hc v).symm
  · have h₁ := (fibreDeriv f (F (ι m, s), s)).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (hsurj _ hpO), finrank_top, finrank_euclideanSpace_fin] at h₁
    have h₂ : Module.finrank ℝ B = Module.finrank ℝ (fibreDeriv f (F (ι m, s), s)).ker := by omega
    exact (LinearMap.finrank_range_of_inj hi).trans h₂

end FurtherTheorems.TopologicalCobordism
