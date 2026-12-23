/-
Collars squeezed so that the cut maps are trivial along the line over the base point.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarLayers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Squeezed collars

A collar composed with `(p, t) ↦ (p, ε arctan t)` is a collar of the same surface with the same
bands, generators and cut maps, and its range is as thin as wanted: for small `ε` all cut maps
are `1` about the whole line over the base point, so that all transports along it are trivial.

## Main definitions

* `FarTopology.InstantonClosed.Casson.CollarLayers.squeeze`: the squeezed data.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_stretch`: cut maps `1` along the line.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Cut maps on an open set are cut maps on a smaller one. -/
theorem IsCutSystem.mono {g : ℕ} {H L L' : Set M} {x₀ : ↥H}
    {free : FreeGroup (Fin g) ≃* FundamentalGroup ↥H x₀} {f : Fin g → M → ℂ}
    (h : IsCutSystem H L x₀ free f) (hL : L' ⊆ L) : IsCutSystem H L' x₀ free f :=
  { h with
    contMDiffOn := fun i => (h.contMDiffOn i).mono hL
    norm_eq_one := fun i y hy => h.norm_eq_one i y (hL hy)
    disjoint := fun y hy => h.disjoint y (hL hy) }

/-- The heights squeezed to `(-επ/2, επ/2)`, as a partial diffeomorphism of a cylinder. -/
def squeezeHeights (S : Type*) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    {ε : ℝ} (hε : 0 < ε) :
    PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (S × ℝ) (S × ℝ) ∞ where
  toFun z := (z.1, ε * Real.arctan z.2)
  invFun z := (z.1, Real.tan (z.2 / ε))
  source := univ
  target := univ ×ˢ Ioo (-(ε * (Real.pi / 2))) (ε * (Real.pi / 2))
  map_source' z _ := ⟨trivial, by nlinarith [Real.neg_pi_div_two_lt_arctan z.2],
    by nlinarith [Real.arctan_lt_pi_div_two z.2]⟩
  map_target' _ _ := trivial
  left_inv' z _ := by simp [mul_div_cancel_left₀ _ hε.ne', Real.tan_arctan]
  right_inv' z hz := by
    have h1 : -(Real.pi / 2) < z.2 / ε := by
      rw [lt_div_iff₀ hε]; linarith [hz.2.1]
    have h2 : z.2 / ε < Real.pi / 2 := by
      rw [div_lt_iff₀ hε]; linarith [hz.2.2]
    simp [Real.arctan_tan h1 h2, mul_div_cancel₀ _ hε.ne']
  open_source := isOpen_univ
  open_target := isOpen_univ.prod isOpen_Ioo
  contMDiffOn_toFun := (contMDiff_fst.prodMk
    ((contDiff_const.mul Real.contDiff_arctan).contMDiff.comp contMDiff_snd)).contMDiffOn
  contMDiffOn_invFun z hz := by
    have h1 : Real.cos (z.2 / ε) ≠ 0 := by
      refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
      · rw [lt_div_iff₀ hε]; linarith [hz.2.1]
      · rw [div_lt_iff₀ hε]; linarith [hz.2.2]
    have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => Real.tan (t / ε)) z.2 :=
      ContDiffAt.comp (g := Real.tan) (f := fun t : ℝ => t / ε) z.2 (Real.contDiffAt_tan.2 h1)
        (contDiffAt_id.div_const ε)
    exact (contMDiffAt_fst.prodMk
      (h2.contMDiffAt.comp z contMDiffAt_snd)).contMDiffWithinAt

namespace CollarLayers

variable {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} (C : CollarLayers o g) {ε : ℝ} (hε : 0 < ε)

/-- The data with the collar squeezed to the heights below `επ/2`. -/
def squeeze : CollarLayers o g :=
  { C with
    collar := fun z => C.collar (z.1, ε * Real.arctan z.2)
    isLocalDiffeomorph := fun z => by
      obtain ⟨Φ, hΦ, heq⟩ := C.isLocalDiffeomorph (z.1, ε * Real.arctan z.2)
      exact ⟨(squeezeHeights C.surface hε).trans Φ, ⟨trivial, hΦ⟩, fun w hw => heq hw.2⟩
    injective := fun z w h => by
      have h' := C.injective h
      simp only [Prod.mk.injEq, mul_eq_mul_left_iff, Real.arctan_inj, hε.ne', or_false] at h'
      exact Prod.ext h'.1 h'.2
    preservesOrientation := fun z => by
      have hd := ((C.isLocalDiffeomorph.mdifferentiable (by simp) _).hasMFDerivAt.comp z
        ((hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ)) (x := z)).prodMk
          (((Real.hasDerivAt_arctan z.2).const_mul ε).hasFDerivAt.hasMFDerivAt.comp z
            (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ)) (x := z)))))
      rw [show Canon.differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
        (fun z : C.surface × ℝ => C.collar (z.1, ε * Real.arctan z.2)) z = _ from hd.mfderiv]
      have hpos : 0 < ε * (1 / (1 + z.2 ^ 2)) := by positivity
      exact (Canon.PreservesOrientation.prodMap
        (Canon.preservesOrientation_id (C.orientation.orient z.1))
        ((Canon.preservesOrientation_self_iff_det_pos
          (ContinuousLinearMap.toSpanSingleton ℝ (ε * (1 / (1 + z.2 ^ 2)))).toLinearMap
          Canon.realOrientation).2 (by
            rw [show (ContinuousLinearMap.toSpanSingleton ℝ
              (ε * (1 / (1 + z.2 ^ 2)))).toLinearMap =
                (ε * (1 / (1 + z.2 ^ 2))) • LinearMap.id by ext; simp]
            simpa [LinearMap.det_smul] using hpos))).comp
        (C.preservesOrientation (z.1, ε * Real.arctan z.2))
    collar_mem_left := fun p t => by
      rw [C.collar_mem_left, mul_nonpos_iff_pos_imp_nonpos, Real.arctan_le_zero]
      exact ⟨fun h => h.1 hε, fun h => ⟨fun _ => h, fun _ => hε.le⟩⟩
    collar_mem_right := fun p t => by
      rw [C.collar_mem_right, mul_nonneg_iff_of_pos_left hε, Real.arctan_nonneg]
    inter_subset := C.inter_subset.trans (image_subset_iff.2 fun z hz => ⟨z, hz, by
      obtain ⟨q, t⟩ := z
      obtain ⟨-, rfl⟩ := hz
      simp⟩)
    coe_inclusion := fun p => by simp [C.coe_inclusion]
    isCutSystem_left := C.isCutSystem_left.mono
      (union_subset_union_right _ (range_subset_iff.2 fun _ => mem_range_self _))
    isCutSystem_right := C.isCutSystem_right.mono
      (union_subset_union_right _ (range_subset_iff.2 fun _ => mem_range_self _)) }

/-- **A collar with trivial cut maps along the line over the base point**, with the same sides and
words. -/
theorem exists_stretch :
    ∃ C' : CollarLayers o g, C'.U = C.U ∧ C'.V = C.V ∧ C'.leftWord = C.leftWord ∧
      C'.rightWord = C.rightWord ∧
      (∀ i (h : ℝ), C'.leftCut i =ᶠ[𝓝 (C'.collar (C'.base, h))] fun _ => 1) ∧
      ∀ i (h : ℝ), C'.rightCut i =ᶠ[𝓝 (C'.collar (C'.base, h))] fun _ => 1 := by
  have hline : Continuous fun t : ℝ => C.collar (C.base, t) :=
    C.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
  have key : ∀ f : M → ℂ, f =ᶠ[𝓝 (C.collar (C.base, 0))] (fun _ => 1) →
      ∀ᶠ t in 𝓝 (0 : ℝ), f =ᶠ[𝓝 (C.collar (C.base, t))] fun _ => 1 := fun f hf =>
    (hline.tendsto 0).eventually (eventually_eventually_nhds.2 hf)
  have hl : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), C.leftCut i =ᶠ[𝓝 (C.collar (C.base, t))] fun _ => 1 :=
    fun i => key _ (by simpa [C.coe_inclusion] using C.isCutSystem_left.eventually_one i)
  have hr : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), C.rightCut i =ᶠ[𝓝 (C.collar (C.base, t))] fun _ => 1 :=
    fun i => key _ (by simpa [C.coe_inclusion] using C.isCutSystem_right.eventually_one i)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((eventually_all.2 hl).and (eventually_all.2 hr))
  have hε : 0 < δ / Real.pi := div_pos hδ Real.pi_pos
  have hsmall : ∀ h : ℝ, dist (δ / Real.pi * Real.arctan h) 0 < δ := fun h => by
    rw [Real.dist_0_eq_abs, abs_mul, abs_of_pos hε, div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
    refine mul_lt_mul_of_pos_left ?_ hδ
    rw [abs_lt]
    constructor <;>
      linarith [Real.neg_pi_div_two_lt_arctan h, Real.arctan_lt_pi_div_two h, Real.pi_pos]
  exact ⟨C.squeeze hε, rfl, rfl, rfl, rfl, fun i h => (hball (hsmall h)).1 i,
    fun i h => (hball (hsmall h)).2 i⟩

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
