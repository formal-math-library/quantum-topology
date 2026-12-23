import Canon.Bridge.Proofs.PL.Basic
import Canon.PL.Orientable
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Inversion
import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.Double

/-!
# Orientable piecewise-linear manifolds are orientable topological manifolds

An injective continuous map that is near a point a selection among affine maps of positive
determinant has local degree `1` there, since some point nearby has a neighbourhood on which a
single one of the affine maps is used.  So the signs of the charts of an orientable
piecewise-linear manifold give an atlas of local degree `1` of its interior.

## Main results

* `PL.isOrientationPreservingAt_of_affine_selection`: the local degree of a selection among
  affine maps of positive determinant.
* `PL.IsOrientableB.isOrientableManifold`: an orientable piecewise-linear manifold is orientable
  as a topological manifold.
-/

open Set Filter Topology Metric
open scoped Manifold

namespace PL

variable {n : ℕ}

/-- If finitely many closed conditions cover a nonempty open set, one of them holds on a nonempty
open subset. -/
theorem exists_open_eqOn_of_selection {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {ι : Type*} {g : X → Y} (f : ι → X → Y) (A : Finset ι)
    (hf : ∀ a ∈ A, Continuous (f a)) {B : Set X} (hB : IsOpen B) (hne : B.Nonempty)
    (hg : ContinuousOn g B) (h : ∀ x ∈ B, ∃ a ∈ A, g x = f a x) :
    ∃ a ∈ A, ∃ W ⊆ B, IsOpen W ∧ W.Nonempty ∧ EqOn g (f a) W := by
  classical
  induction A using Finset.induction_on generalizing B with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    obtain ⟨a, ha, -⟩ := h x hx
    simp at ha
  | @insert a A ha ih =>
    by_cases hall : EqOn g (f a) B
    · exact ⟨a, Finset.mem_insert_self a A, B, subset_rfl, hB, hne, hall⟩
    · simp only [EqOn, not_forall] at hall
      obtain ⟨x, hx, hxne⟩ := hall
      set B' : Set X := {y ∈ B | g y ≠ f a y} with hB'
      have hB'o : IsOpen B' := by
        have := (hg.prodMk (hf a (Finset.mem_insert_self a A)).continuousOn).isOpen_inter_preimage
          hB isClosed_diagonal.isOpen_compl
        exact this
      obtain ⟨b, hb, W, hWB, hWo, hWne, hWeq⟩ := ih
        (fun b hb => hf b (Finset.mem_insert_of_mem hb)) hB'o ⟨x, hx, hxne⟩
        (hg.mono fun y hy => hy.1) fun y hy => by
          obtain ⟨b, hb, hyb⟩ := h y hy.1
          refine ⟨b, ?_, hyb⟩
          rcases Finset.mem_insert.1 hb with rfl | hb
          · exact absurd hyb hy.2
          · exact hb
      exact ⟨b, Finset.mem_insert_of_mem hb, W, fun y hy => (hWB hy).1, hWo, hWne, hWeq⟩

/-- An injective continuous map that is, on an open set, a selection among finitely many affine
maps of positive determinant has local degree `1` at each point of the set. -/
theorem isOrientationPreservingAt_of_affine_selection
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ U) (hc : ContinuousOn g U) (hi : InjOn g U)
    (A : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)))
    (hdet : ∀ a ∈ A, 0 < LinearMap.det a.linear) (h : ∀ y ∈ U, ∃ a ∈ A, g y = a y) :
    Canon.IsOrientationPreservingAt g p := by
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1 (hU.mem_nhds hp)
  obtain ⟨a, ha, W, hWB, hWo, ⟨q, hq⟩, hWeq⟩ := exists_open_eqOn_of_selection
    (fun a : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) => (a : _ → _)) A
    (fun a _ => a.continuous_of_finiteDimensional) isOpen_ball ⟨p, mem_ball_self hR⟩
    (hc.mono hsub) fun y hy => h y (hsub hy)
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearMap.equivOfDetNeZero a.linear (hdet a ha).ne').toContinuousLinearEquiv
  have hev : g =ᶠ[𝓝 q] fun v => L v + a 0 := by
    filter_upwards [hWo.mem_nhds hq] with v hv
    rw [hWeq hv]
    exact congrFun a.decomp v
  have hderiv : HasFDerivAt g
      (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) q :=
    (L.hasFDerivAt.add_const (a 0)).congr_of_eventuallyEq hev
  have hcont : ∀ᶠ x in 𝓝 q, ContinuousAt g x := by
    filter_upwards [hU.mem_nhds (hsub (hWB hq))] with x hx
    exact hc.continuousAt (hU.mem_nhds hx)
  have hqo : Canon.IsOrientationPreservingAt g q :=
    (Canon.isOrientationPreservingAt_iff_det_pos hderiv hcont).2 (hdet a ha)
  exact (Canon.hasLocalClass_iff_of_isPreconnected isOpen_ball (convex_ball p R).isPreconnected
    (hc.mono hsub) (hi.mono hsub) (mem_ball_self hR) (hWB hq)).2 hqo

/-- A linear automorphism of `ℝⁿ` whose determinant has the sign `s`. -/
noncomputable def signedFrame (n : ℕ) [NeZero n] (s : ℤˣ) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  if s = 1 then ContinuousLinearEquiv.refl ℝ _ else Canon.coordReflection n

/-- The determinant of `signedFrame n s` has the sign `s`. -/
theorem det_signedFrame [NeZero n] (s : ℤˣ) :
    0 < ((s : ℤ) : ℝ) * LinearMap.det ((signedFrame n s).toLinearEquiv :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · have h : ((signedFrame n 1).toLinearEquiv :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = LinearMap.id := by
      ext v
      simp [signedFrame]
    simp [h]
  · have h : LinearMap.det ((Canon.coordReflection n).toLinearEquiv :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) < 0 :=
      Canon.det_coordReflection
    simpa [signedFrame] using h

/-- An orientable piecewise-linear manifold with boundary is an orientable topological manifold:
its interior is covered by charts whose transition maps have local degree `1`. -/
theorem IsOrientableB.isOrientableManifold [NeZero n] {M : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace n) M]
    [HasGroupoid M (plGroupoid (𝓡∂ n))] (hM : IsOrientableB (𝓡∂ n) M) :
    Canon.IsOrientableManifold n M := by
  obtain ⟨σ, hσ, hsel⟩ := hM
  refine ⟨⟨inferInstance, inferInstance, fun x => ⟨_, mem_chart_source _ x⟩⟩,
    {f | ∃ e ∈ (plGroupoid (𝓡∂ n)).maximalAtlas M, ∃ s : ℤˣ,
      ∀ x ∈ f.source, x ∈ e.source ∧ σ e x = s ∧ 0 < (e x).1 0 ∧
        f x = signedFrame n s (e x).1}, fun x hx => ?_, ?_⟩
  · obtain ⟨Ψ, hΨ⟩ := hx
    set c := chartAt (EuclideanHalfSpace n) x with hc
    have hcA := StructureGroupoid.chart_mem_maximalAtlas (G := plGroupoid (𝓡∂ n)) (M := M) x
    have hpos : 0 < (c x).1 0 := lt_of_le_of_ne (c x).2 fun h0 =>
      TopManifold.notMem_boundary_of_mem_source Ψ hΨ ⟨c, mem_chart_source _ x, h0.symm⟩
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 (hσ c hcA x (mem_chart_source _ x))
    refine ⟨((c.restrOpen W hWo).trans (TopManifold.halfSpaceInteriorChart n)).trans
      (signedFrame n (σ c x)).toHomeomorph.toOpenPartialHomeomorph,
      ⟨c, hcA, σ c x, fun y hy => ?_⟩, ?_⟩
    · obtain ⟨⟨⟨hy₁, hy₂⟩, hy₃⟩, -⟩ := hy
      exact ⟨hy₁, hW y hy₂, hy₃, rfl⟩
    · exact ⟨⟨⟨mem_chart_source _ x, hxW⟩, hpos⟩, mem_univ _⟩
  · rintro f ⟨e, he, s, hf⟩ f' ⟨e', he', s', hf'⟩ x ⟨hx, hx'⟩
    obtain ⟨hxe, hσx, hposx, -⟩ := hf x hx
    obtain ⟨hxe', hσx', -, -⟩ := hf' x hx'
    obtain ⟨u, hu, A, hA, hAu⟩ := hsel e he e' he' x ⟨hxe, hxe'⟩
    rw [hσx, hσx'] at hA
    obtain ⟨u', hu'u, hu'o, hxu'⟩ := _root_.mem_nhds_iff.1 hu
    set V : Set M := f'.source ∩ (e.source ∩ e ⁻¹' u') with hV
    have hVo : IsOpen V := f'.open_source.inter (e.isOpen_inter_preimage hu'o)
    set U : Set (EuclideanSpace ℝ (Fin n)) := f.target ∩ f.symm ⁻¹' V with hUdef
    have hUo : IsOpen U := f.isOpen_inter_preimage_symm hVo
    have hpU : f x ∈ U := ⟨f.map_source hx, by
      rw [mem_preimage, f.left_inv hx]
      exact ⟨hx', hxe, hxu'⟩⟩
    classical
    let R := signedFrame n s
    let R' := signedFrame n s'
    refine isOrientationPreservingAt_of_affine_selection hUo hpU ?_ ?_
      (A.image fun a =>
        (R'.toLinearEquiv : _ →ₗ[ℝ] _).toAffineMap.comp
          (a.comp (R.symm.toLinearEquiv : _ →ₗ[ℝ] _).toAffineMap)) ?_ ?_
    · exact f'.continuousOn.comp (f.continuousOn_symm.mono inter_subset_left)
        fun v hv => hv.2.1
    · exact f'.injOn.comp (f.symm.injOn.mono inter_subset_left) fun v hv => hv.2.1
    · simp only [Finset.mem_image]
      rintro _ ⟨a, ha, rfl⟩
      have ha' := hA a ha
      have h1 := det_signedFrame (n := n) s
      have h2 := det_signedFrame (n := n) s'
      simp only [AffineMap.comp_linear, LinearMap.toAffineMap_linear, LinearMap.det_comp]
      have h3 : LinearMap.det (R.symm.toLinearEquiv :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) *
          LinearMap.det (R.toLinearEquiv :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = 1 := by
        rw [← LinearMap.det_comp]
        convert LinearMap.det_id
        ext v
        simp
      simp only [R, R'] at h3 ⊢
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        rcases Int.units_eq_one_or s' with rfl | rfl <;>
        simp only [one_mul, mul_one, neg_mul, mul_neg, neg_neg, Units.val_neg, Units.val_one,
          Int.cast_neg, Int.cast_one] at h1 h2 ha' <;>
        nlinarith [mul_pos (mul_pos h1 h2) ha', mul_pos h1 h1]
    · rintro v ⟨hvt, hv', hve, hvu⟩
      obtain ⟨a, ha, hva⟩ := hAu (e (f.symm v)) (hu'u hvu)
      simp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply, e.left_inv hve] at hva
      have hfe := (hf _ (f.map_target hvt)).2.2.2
      rw [f.right_inv hvt] at hfe
      refine ⟨_, Finset.mem_image_of_mem _ ha, ?_⟩
      simp only [Function.comp_apply, AffineMap.comp_apply, LinearMap.coe_toAffineMap]
      rw [(hf' _ hv').2.2.2]
      have hRv : R.symm v = (e (f.symm v)).1 := by
        exact (congrArg R.symm hfe).trans (R.symm_apply_apply _)
      show R' _ = R' (a (R.symm v))
      rw [hRv]
      exact congrArg R' hva

end PL
