import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit

noncomputable section
open Set Topology Manifold ClosedOrientedManifold
open scoped Manifold ContDiff
universe u
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "ℍ" n:max => ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)
namespace BordismConstruction
variable (n : ℕ)

namespace NearestPoint

/-- Euclidean space of dimension `k` -/
abbrev En (k : ℕ) := EuclideanSpace ℝ (Fin k)

variable {n N : ℕ}

/-- the derivative of `u ↦ -‖x - φ u‖² / 2` -/
def grad (φ : En n → En N) (x : En N) (u : En n) : En n →L[ℝ] ℝ :=
  (innerSL ℝ (x - φ u)).comp (fderiv ℝ φ u)

theorem finrank_eq :
    Module.finrank ℝ (En N × En n) = Module.finrank ℝ (En N × (En n →L[ℝ] ℝ)) := by
  rw [Module.finrank_prod, Module.finrank_prod,
    ← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := En n) (F' := ℝ)).finrank_eq,
    Module.finrank_linearMap]
  simp

theorem analytic (φ : En n → En N) (T : Set (En n)) (hT : IsOpen T) (u₀ : En n) (hu₀ : u₀ ∈ T)
    (hφ : ContDiffOn ℝ ∞ φ T) (hA : Function.Injective (fderiv ℝ φ u₀)) :
    ∃ V B : Set _, IsOpen V ∧ IsOpen B ∧ φ u₀ ∈ V ∧ u₀ ∈ B ∧ B ⊆ T ∧ ∃ σ : En N → En n,
      ∀ x ∈ V, ∀ u ∈ B, grad φ x u = 0 → σ x = u ∧ ContDiffAt ℝ ∞ σ x := by
  set F : En N × En n → En N × (En n →L[ℝ] ℝ) := fun p => (p.1, grad φ p.1 p.2) with hFdef
  have hφa : ∀ u ∈ T, ContDiffAt ℝ ∞ φ u := fun u hu => hφ.contDiffAt (hT.mem_nhds hu)
  have hFc : ∀ p : En N × En n, p.2 ∈ T → ContDiffAt ℝ ∞ F p := by
    intro p hp
    refine contDiffAt_fst.prodMk ?_
    refine ContDiffAt.clm_comp ?_ ?_
    · exact (innerSL ℝ).contDiff.contDiffAt.comp _
        (contDiffAt_fst.sub ((hφa _ hp).comp _ contDiffAt_snd))
    · exact ((hφa _ hp).fderiv_right (m := ∞) (by simp)).comp _ contDiffAt_snd
  set p₀ : En N × En n := (φ u₀, u₀)
  set A := fderiv ℝ φ u₀
  have hd : DifferentiableAt ℝ (fun p : En N × En n => fderiv ℝ φ p.2) p₀ :=
    (((hφa _ hu₀).fderiv_right (m := ∞) (by simp)).comp _ contDiffAt_snd).differentiableAt
      (by simp)
  have hc : HasFDerivAt (fun p : En N × En n => innerSL ℝ (p.1 - φ p.2))
      ((innerSL ℝ).comp (ContinuousLinearMap.fst ℝ _ _ - A.comp (ContinuousLinearMap.snd ℝ _ _)))
      p₀ :=
    (innerSL ℝ).hasFDerivAt.comp p₀ (hasFDerivAt_fst.sub
      (((hφa u₀ hu₀).differentiableAt (by simp)).hasFDerivAt.comp p₀ hasFDerivAt_snd))
  have hF := hasFDerivAt_fst.prodMk (hc.clm_comp hd.hasFDerivAt)
  obtain ⟨D, hF, hDv⟩ : ∃ D : En N × En n →L[ℝ] En N × (En n →L[ℝ] ℝ), HasFDerivAt F D p₀ ∧
      ∀ v, D v = (v.1, (innerSL ℝ (v.1 - A v.2)).comp A) :=
    ⟨_, hF, fun v => by simp [p₀, A]⟩
  have hDinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun ⟨ξ, h⟩ hξ => ?_
    rw [hDv, Prod.mk_eq_zero] at hξ
    obtain ⟨rfl, h2⟩ := hξ
    have h3 := congrArg (fun L => L h) h2
    simp at h3
    simp [hA.eq_iff' (map_zero _) |>.mp h3]
  set L := ((D : En N × En n →ₗ[ℝ] _).linearEquivOfInjective hDinj finrank_eq
    ).toContinuousLinearEquiv
  have hL : (L : En N × En n →L[ℝ] _) = D := ContinuousLinearMap.ext fun _ => rfl
  rw [← hL] at hF
  set Φ := (hFc p₀ hu₀).toOpenPartialHomeomorph F hF (by simp)
  have hΦ : (Φ : _ → _) = F := rfl
  have hcont : ContinuousAt (fderiv ℝ F) p₀ :=
    ((hFc p₀ hu₀).fderiv_right (m := 0) (by simp)).continuousAt
  have hev : ∀ᶠ p in 𝓝 p₀, p ∈ Φ.source ∧ p.2 ∈ T ∧
      fderiv ℝ F p ∈ range (fun L : (En N × En n) ≃L[ℝ] En N × (En n →L[ℝ] ℝ) =>
        (L : En N × En n →L[ℝ] _)) := by
    refine (Φ.open_source.eventually_mem ?_).and ?_
    · exact (hFc p₀ hu₀).mem_toOpenPartialHomeomorph_source hF (by simp)
    refine (continuous_snd.continuousAt.eventually_mem (hT.mem_nhds hu₀)).and
      ?_
    refine hcont.eventually_mem (ContinuousLinearEquiv.isOpen.mem_nhds ?_)
    rw [hF.fderiv]; exact ⟨L, rfl⟩
  obtain ⟨V, B, hV, hx₀, hB, hu₀B, hVB⟩ := mem_nhds_prod_iff'.1 hev
  refine ⟨V, B, hV, hB, hx₀, hu₀B, fun u hu => (hVB (show (φ u₀, u) ∈ V ×ˢ B from ⟨hx₀, hu⟩)).2.1,
    fun x => (Φ.symm (x, 0)).2, fun x hx u hu hG => ?_⟩
  obtain ⟨hs, hT', L', hL'⟩ := hVB (show (x, u) ∈ V ×ˢ B from ⟨hx, hu⟩)
  have hc := hFc _ hT'
  have h1 : Φ (x, u) = (x, 0) := by rw [hΦ, hFdef]; simp only [hG]
  have h2 : Φ.symm (x, 0) = (x, u) := by rw [← h1, Φ.left_inv hs]
  refine ⟨by simp only [h2], ?_⟩
  have h3 : ContDiffAt ℝ ∞ Φ.symm (x, 0) := by
    refine Φ.contDiffAt_symm (f₀' := L') (by rw [← h1]; exact Φ.map_source hs) ?_ ?_
    · rw [h2, show (L' : En N × En n →L[ℝ] _) = fderiv ℝ F (x, u) from hL', hΦ]
      exact (hc.differentiableAt (by simp)).hasFDerivAt
    · rw [h2]; exact hc
  exact contDiffAt_snd.comp _ (h3.comp (f := fun y : En N => (y, (0 : En n →L[ℝ] ℝ))) _
    (contDiffAt_id.prodMk contDiffAt_const))

end NearestPoint

namespace NearestPoint

theorem grad_eq_zero {n N : ℕ} (φ : En n → En N) (T : Set (En n)) (hT : IsOpen T) (x : En N)
    (u : En n) (hu : u ∈ T) (hφ : DifferentiableAt ℝ φ u)
    (hmin : ∀ v ∈ T, ‖x - φ u‖ ≤ ‖x - φ v‖) : grad φ x u = 0 := by
  have hloc : IsLocalMin (fun v => ‖x - φ v‖ ^ 2) u :=
    Filter.eventually_of_mem (hT.mem_nhds hu) fun v hv =>
      pow_le_pow_left₀ (norm_nonneg _) (hmin v hv) 2
  have h := hloc.hasFDerivAt_eq_zero ((hasFDerivAt_const x u).sub hφ.hasFDerivAt).norm_sq
  ext h'
  have h2 := congrArg (fun L => L h') h
  simp at h2
  simp [grad]
  linarith

theorem near {N : ℕ} {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (e : Y → En N)
    (he : Continuous e) (hinj : Function.Injective e) (y₀ : Y) (O : Set Y) (hO : IsOpen O)
    (hy₀ : y₀ ∈ O) : ∃ δ > 0, ∀ x, dist x (e y₀) < δ →
      ∀ y, (∀ y', ‖x - e y‖ ≤ ‖x - e y'‖) → y ∈ O := by
  have hK : IsClosed (e '' Oᶜ) := (hO.isClosed_compl.isCompact.image he).isClosed
  have hy : e y₀ ∈ (e '' Oᶜ)ᶜ := by
    rintro ⟨y, hy, h⟩
    exact hy (hinj h ▸ hy₀)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl _ hy
  refine ⟨ε / 2, by positivity, fun x hx y hmin => ?_⟩
  by_contra hyO
  have h1 : e y ∉ Metric.ball (e y₀) ε := fun h => hball h ⟨y, hyO, rfl⟩
  have h2 := hmin y₀
  rw [Metric.mem_ball, not_lt] at h1
  rw [dist_eq_norm] at hx h1
  have : ‖e y - e y₀‖ ≤ ‖x - e y‖ + ‖x - e y₀‖ := by
    calc ‖e y - e y₀‖ = ‖(x - e y₀) - (x - e y)‖ := by congr 1; abel
      _ ≤ _ := by rw [add_comm]; exact norm_sub_le _ _
  linarith

end NearestPoint

namespace NearestPoint

theorem local_nearest {n N : ℕ} (Y : ClosedOrientedManifold.{u} n) (e : Y → En N)
    (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e) (hinj : Function.Injective e)
    (hd : ∀ y, Function.Injective (mfderiv (𝓡 n) (𝓡 N) e y)) (y₀ : Y) :
    ∃ V : Set (En N), IsOpen V ∧ e y₀ ∈ V ∧ ∃ s : En N → Y, ∀ x ∈ V,
      ContMDiffAt (𝓡 N) (𝓡 n) ∞ s x ∧ ∀ y, (∀ y', ‖x - e y‖ ≤ ‖x - e y'‖) → y = s x := by
  set c := extChartAt (𝓡 n) y₀
  set φ : En n → En N := e ∘ c.symm
  have hT : IsOpen c.target := isOpen_extChartAt_target y₀
  have hu₀ : c y₀ ∈ c.target := mem_extChartAt_target y₀
  have hφ : ContDiffOn ℝ ∞ φ c.target :=
    contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm y₀))
  have hA : Function.Injective (fderiv ℝ φ (c y₀)) := by
    have h := hd y₀
    rw [(he.mdifferentiableAt (by simp)).mfderiv] at h
    simp [writtenInExtChartAt, chartAt_self_eq] at h
    exact h
  obtain ⟨V, B, hV, hB, hx₀, hu₀B, hBT, σ, hσ⟩ := analytic φ c.target hT (c y₀) hu₀ hφ hA
  have hφ₀ : φ (c y₀) = e y₀ := by simp [φ, c]
  have hO : IsOpen (c.source ∩ c ⁻¹' B) :=
    (continuousOn_extChartAt y₀).isOpen_inter_preimage (isOpen_extChartAt_source y₀) hB
  obtain ⟨δ, hδ, hnear⟩ :=
    near e he.continuous hinj y₀ _ hO ⟨mem_extChartAt_source y₀, hu₀B⟩
  refine ⟨V ∩ Metric.ball (e y₀) δ, hV.inter Metric.isOpen_ball,
    ⟨hφ₀ ▸ hx₀, Metric.mem_ball_self hδ⟩, c.symm ∘ σ, fun x hx => ?_⟩
  have key : ∀ y, (∀ y', ‖x - e y‖ ≤ ‖x - e y'‖) →
      y ∈ c.source ∧ σ x = c y ∧ ContDiffAt ℝ ∞ σ x := by
    intro y hy
    obtain ⟨hys, hyB⟩ := hnear x hx.2 y hy
    refine ⟨hys, hσ x hx.1 (c y) hyB (grad_eq_zero φ c.target hT x (c y) (hBT hyB) ?_ ?_)⟩
    · exact (hφ.contDiffAt (hT.mem_nhds (hBT hyB))).differentiableAt (by simp)
    · intro v _
      simp only [φ, Function.comp, c.left_inv hys]
      exact hy _
  have : Nonempty Y := ⟨y₀⟩
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (f := fun y => ‖x - e y‖) (continuous_const.sub he.continuous).norm.continuousOn
  obtain ⟨h0, h1, h2⟩ := key y fun y' => hy (mem_univ y')
  refine ⟨?_, fun y' hy' => ?_⟩
  · refine ContMDiffAt.comp x ?_ h2.contMDiffAt
    rw [h1]
    exact (contMDiffOn_extChartAt_symm y₀).contMDiffAt (hT.mem_nhds (c.map_source h0))
  · obtain ⟨h3, h4, -⟩ := key y' hy'
    simp [h4, c.left_inv h3]

end NearestPoint

/-- a closed manifold is a smooth retract of an open neighbourhood of a Euclidean embedding -/
theorem retract : Retract n := by
  intro Y
  obtain ⟨N, e, he, hemb, hd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := Y)
  have hinj := hemb.injective
  choose V hV hyV s hs using NearestPoint.local_nearest Y e he hinj hd
  set U := ⋃ y, V y
  have hex : ∀ x ∈ U, ∃ y, ∀ y', ‖x - e y‖ ≤ ‖x - e y'‖ := by
    intro x hx
    obtain ⟨y₁, -⟩ := mem_iUnion.1 hx
    have : Nonempty Y := ⟨y₁⟩
    obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (f := fun y => ‖x - e y‖) (continuous_const.sub he.continuous).norm.continuousOn
    exact ⟨y, fun y' => hy (mem_univ y')⟩
  set ρ : U → Y := fun x => Classical.choose (hex x x.2)
  refine ⟨N, e, U, ρ, he, isOpen_iUnion hV, fun y => mem_iUnion.2 ⟨y, hyV y⟩, ?_, ?_⟩
  · intro y
    have h := Classical.choose_spec (hex _ (mem_iUnion.2 ⟨y, hyV y⟩)) y
    rw [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h
    exact (hinj h).symm
  · intro y₀
    classical
    refine ⟨fun x => if h : x ∈ U then ρ ⟨x, h⟩ else y₀, fun x => dif_pos x.2, ?_⟩
    intro x hx
    obtain ⟨y₁, hx1⟩ := mem_iUnion.1 hx
    refine ((hs y₁ x hx1).1.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(hV y₁).mem_nhds hx1] with z hz
    have hzU : z ∈ U := mem_iUnion.2 ⟨y₁, hz⟩
    rw [dif_pos hzU]
    exact (hs y₁ z hz).2 _ (Classical.choose_spec (hex z hzU))

end BordismConstruction
