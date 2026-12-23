/-
The change of parameters between two slab charts.
-/
import Canon.Lemmas.Bordism.SlabChart
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.ModelSpaceOrientation

/-!
# The change of parameters between two slab charts

Two slab charts of a function on a two-dimensional bordism whose windows of levels both contain
the height of a point of the first chart differ, near that point, by a smooth change of
parameters of the plane which respects the heights and has positive Jacobian determinant.

## Main definitions and results

* `IsLocalDiffeomorphAt.exists_transition`: two local diffeomorphisms with a common value differ
  by a change of parameters, as smooth as they are.
* `Manifold.Orientation.det_fderiv_pos_of_preservesAt_ofModel`: a map of a vector space which
  preserves a constant orientation at a point has positive Jacobian determinant there.
* `Manifold.Orientation.det_fderiv_pos_of_preservesAt_comp`: a change of parameters between two
  orientation-preserving parametrisations has positive Jacobian determinant.
* `BordismB.IsSlabChart.exists_transition`: the change of parameters between two slab charts.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

section Transition

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'} {J : ModelWithCorners 𝕜 F G}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace H' X']
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] {n : WithTop ℕ∞}

/-- **The transition between two local diffeomorphisms.**  If `f` is a local diffeomorphism at
`x` and `f'` is a local diffeomorphism at `x'`, with the same value, then near `x` the map `f` is
`f'` after a change of parameters `T` which is as smooth as `f` and `f'` and sends `x` to `x'`:
`T` is `f` followed by a local inverse of `f'`. -/
theorem IsLocalDiffeomorphAt.exists_transition {f : X → Y} {f' : X' → Y} {x : X} {x' : X'}
    (hf : IsLocalDiffeomorphAt I J n f x) (hf' : IsLocalDiffeomorphAt I' J n f' x')
    (hx : f x = f' x') :
    ∃ T : X → X', ContMDiffAt I I' n T x ∧ T x = x' ∧ ∀ᶠ w in 𝓝 x, f' (T w) = f w := by
  refine ⟨hf'.localInverse ∘ f, ?_, ?_, ?_⟩
  · have h1 : ContMDiffAt J I' n hf'.localInverse (f x) := by
      rw [hx]
      exact hf'.localInverse_contMDiffAt
    exact h1.comp x hf.contMDiffAt
  · change hf'.localInverse (f x) = x'
    rw [hx]
    exact hf'.localInverse_left_inv hf'.localInverse_mem_target
  · have hmem : hf'.localInverse.source ∈ 𝓝 (f x) := by
      rw [hx]
      exact hf'.localInverse_open_source.mem_nhds hf'.localInverse_mem_source
    filter_upwards [hf.contMDiffAt.continuousAt.preimage_mem_nhds hmem] with w hw
    exact hf'.localInverse_right_inv hw

end Transition

namespace Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- A map of a finite-dimensional real vector space to itself which preserves a constant
orientation at a point has positive Jacobian determinant there. -/
theorem Orientation.det_fderiv_pos_of_preservesAt_ofModel
    (oV : _root_.Orientation ℝ V (Fin (Module.finrank ℝ V))) {T : V → V} {z : V}
    (h : (Orientation.ofModel 𝓘(ℝ, V) oV).PreservesAt (Orientation.ofModel 𝓘(ℝ, V) oV) T z) :
    0 < (fderiv ℝ T z).det := by
  rcases (exists_linearEquiv_mfderiv_map_eq_iff T z oV oV).1 h with ⟨hd, -⟩ | ⟨-, hneg⟩
  · exact hd
  · exact absurd hneg (Module.Ray.ne_neg_self oV)

/-- **Changes of parameters between oriented parametrisations have positive Jacobian.**  Let
`Ψ` and `Ψ'` be maps of an oriented finite-dimensional vector space into an oriented manifold,
and let `T` be a change of parameters with `Ψ' ∘ T = Ψ` near `z`.  If `Ψ` preserves the
orientation at `z` and `Ψ'` preserves it at `T z`, then the Jacobian determinant of `T` at `z`
is positive. -/
theorem Orientation.det_fderiv_pos_of_preservesAt_comp
    (oV : _root_.Orientation ℝ V (Fin (Module.finrank ℝ V))) {o : Orientation I' M'}
    {Ψ Ψ' : V → M'} {T : V → V} {z : V}
    (hΨ : (Orientation.ofModel 𝓘(ℝ, V) oV).PreservesAt o Ψ z)
    (hΨ' : (Orientation.ofModel 𝓘(ℝ, V) oV).PreservesAt o Ψ' (T z))
    (hd : MDifferentiableAt 𝓘(ℝ, V) I' Ψ' (T z)) (hT : DifferentiableAt ℝ T z)
    (heq : ∀ᶠ w in 𝓝 z, Ψ' (T w) = Ψ w) : 0 < (fderiv ℝ T z).det := by
  have hcomp : (Orientation.ofModel 𝓘(ℝ, V) oV).PreservesAt o (Ψ' ∘ T) z :=
    hΨ.congr_of_eventuallyEq (heq.mono fun w hw => hw.symm)
  exact Orientation.det_fderiv_pos_of_preservesAt_ofModel oV
    (Orientation.PreservesAt.of_comp_left hΨ' hcomp hd hT.mdifferentiableAt)

end Manifold

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- Conjugation by the coordinate of the plane of the parameters does not change the
determinant. -/
theorem det_stripCoord_conj (D : ℂ →L[ℝ] ℂ) :
    ((stripCoord : ℂ →L[ℝ] ℝ × ℝ).comp (D.comp (stripCoord.symm : ℝ × ℝ →L[ℝ] ℂ))).det =
      D.det :=
  LinearMap.det_conj (D : ℂ →ₗ[ℝ] ℂ) stripCoord.toLinearEquiv

/-- **The change of parameters between two slab charts** preserves the orientation
of the plane. -/
theorem IsSlabChart.exists_transition {W : BordismB M N} {f : W.carrier → ℝ} {a b a' b' : ℝ}
    {g g' : ℝ × ℝ → ℝ} {ψ ψ' : ℝ × ℝ → W.carrier} (hc : IsSlabChart W f a b g ψ)
    (hc' : IsSlabChart W f a' b' g' ψ') {p : ℝ × ℝ} (hp : g p ∈ Ioo a b)
    (hp' : g p ∈ Ioo a' b') :
    ∃ τ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ τ p ∧
      (∀ᶠ x in 𝓝 p, ψ' (τ x) = ψ x ∧ g' (τ x) = g x) ∧ 0 < (fderiv ℝ τ p).det := by
  -- the point of the second chart over `ψ p`
  have hfp : f (ψ p) = g p := hc.apply_eq p hp
  obtain ⟨q, hq, hψq⟩ := hc'.surj (ψ p) (by rw [hfp]; exact hp')
  have hgq : g' q = g p := by rw [← hc'.apply_eq q hq, hψq, hfp]
  obtain ⟨hloc, hor⟩ := hc.isStripDiffeoAt p hp
  obtain ⟨hloc', hor'⟩ := hc'.isStripDiffeoAt q hq
  rw [← stripCoord_symm_apply] at hloc hor hloc' hor'
  -- the transition in the complex coordinate
  obtain ⟨T, hTs, hTz, hTeq⟩ := hloc.exists_transition hloc' (by
    change ψ (stripCoord (stripCoord.symm p)) = ψ' (stripCoord (stripCoord.symm q))
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, hψq])
  have hTc : ContDiffAt ℝ ∞ T (stripCoord.symm p) := contMDiffAt_iff_contDiffAt.1 hTs
  have hTd : DifferentiableAt ℝ T (stripCoord.symm p) := hTc.differentiableAt (by simp)
  refine ⟨fun x => stripCoord (T (stripCoord.symm x)), ?_, ?_, ?_⟩
  · exact stripCoord.contDiff.contDiffAt.comp p
      (hTc.comp p stripCoord.symm.contDiff.contDiffAt)
  · -- the two charts agree after the transition
    have h1 : ∀ᶠ x in 𝓝 p, ψ' (stripCoord (T (stripCoord.symm x))) = ψ x := by
      have h := (stripCoord.symm.continuous.tendsto p).eventually hTeq
      filter_upwards [h] with x hx
      have hx' : ψ' (stripCoord (T (stripCoord.symm x))) =
          ψ (stripCoord (stripCoord.symm x)) := hx
      rw [hx', ContinuousLinearEquiv.apply_symm_apply]
    -- the heights stay in their windows near `p`
    have hτc : ContinuousAt (fun x => stripCoord (T (stripCoord.symm x))) p :=
      stripCoord.continuous.continuousAt.comp
        (ContinuousAt.comp (f := fun x : ℝ × ℝ => stripCoord.symm x) hTc.continuousAt
          stripCoord.symm.continuous.continuousAt)
    have hτp : stripCoord (T (stripCoord.symm p)) = q := by
      rw [hTz, ContinuousLinearEquiv.apply_symm_apply]
    have h2 : ∀ᶠ x in 𝓝 p, g' (stripCoord (T (stripCoord.symm x))) ∈ Ioo a' b' := by
      have hg' : ContinuousAt g' (stripCoord (T (stripCoord.symm p))) :=
        hc'.isAnnulusHeight.contDiff.continuous.continuousAt
      have hcomp : ContinuousAt (fun x => g' (stripCoord (T (stripCoord.symm x)))) p :=
        ContinuousAt.comp (g := g') hg' hτc
      refine hcomp.eventually_mem (isOpen_Ioo.mem_nhds ?_)
      rw [hτp, hgq]
      exact hp'
    have h3 : ∀ᶠ x in 𝓝 p, g x ∈ Ioo a b :=
      hc.isAnnulusHeight.contDiff.continuous.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hp)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    refine ⟨hx1, ?_⟩
    rw [← hc'.apply_eq _ hx2, hx1, hc.apply_eq x hx3]
  · -- the Jacobian determinant
    have hdet : 0 < (fderiv ℝ T (stripCoord.symm p)).det := by
      refine Manifold.Orientation.det_fderiv_pos_of_preservesAt_comp
        (Ψ' := fun z : ℂ => ψ' (z.im, z.re)) PlanarDomain.complexOrientation hor ?_ ?_ hTd hTeq
      · rw [hTz]
        exact hor'
      · rw [hTz]
        exact hloc'.mdifferentiableAt (by simp)
    have hfd : fderiv ℝ (fun x => stripCoord (T (stripCoord.symm x))) p =
        (stripCoord : ℂ →L[ℝ] ℝ × ℝ).comp ((fderiv ℝ T (stripCoord.symm p)).comp
          (stripCoord.symm : ℝ × ℝ →L[ℝ] ℂ)) := by
      have h1 : HasFDerivAt (fun x : ℝ × ℝ => T (stripCoord.symm x))
          ((fderiv ℝ T (stripCoord.symm p)).comp (stripCoord.symm : ℝ × ℝ →L[ℝ] ℂ)) p :=
        hTd.hasFDerivAt.comp p stripCoord.symm.hasFDerivAt
      exact (stripCoord.hasFDerivAt.comp p h1).fderiv
    rw [hfd, det_stripCoord_conj]
    exact hdet

end BordismB
