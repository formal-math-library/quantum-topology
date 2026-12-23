/-
Sections of a vector bundle that is trivialised by a smooth family of isomorphisms.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Sections in a global trivialisation

A family of isomorphisms `Φ x` of a finite-dimensional space with the fibres of a vector bundle is
smooth when the sections `x ↦ Φ x q` are.  Then differentiable sections belong to differentiable
functions, and a one-form with values in the bundle is smooth when its values on the fields of a
smooth frame are.

## Main results

* `Checks.SeibergWitten.mdifferentiableAt_symm_of_section`: the functions of sections.
* `Checks.SeibergWitten.contMDiff_hom_of_frame`: the criterion for one-forms.
-/

open Bundle Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- The values of a smooth family of isomorphisms `Φ y : G → V y` in a trivialisation form a
smooth family of isomorphisms `G → F`, with a smooth family of inverses. -/
theorem exists_inverse_of_isomorphisms {Φ : (x : M) → G ≃ₗ[ℝ] V x}
    (hΦ : ∀ q, CMDiff ∞ (T% fun x => Φ x q)) (x : M) :
    ∃ B : M → F →L[ℝ] G, ContMDiffAt I 𝓘(ℝ, F →L[ℝ] G) ∞ B x ∧
      ∀ᶠ y in 𝓝 x, ∀ v, B y (trivializationAt F V x ⟨y, v⟩).2 = (Φ y).symm v := by
  set e := trivializationAt F V x with he
  have hbase : ∀ᶠ y in 𝓝 x, y ∈ e.baseSet :=
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x)
  let b := Module.finBasis ℝ G
  let A : M → G →L[ℝ] F := fun y =>
    ∑ j, (LinearMap.toContinuousLinearMap (b.coord j)).smulRight (e ⟨y, Φ y (b j)⟩).2
  have hA : ContMDiffAt I 𝓘(ℝ, G →L[ℝ] F) ∞ A x := by
    refine contMDiffAt_finsetSum fun j _ => ?_
    have h1 := (contMDiffAt_section x).1 (hΦ (b j) x)
    exact ((ContinuousLinearMap.smulRightL ℝ G F
      (LinearMap.toContinuousLinearMap (b.coord j))).contMDiff.contMDiffAt (n := ∞)).comp x h1
  have hAy : ∀ᶠ y in 𝓝 x, ∃ Q : G ≃L[ℝ] F, (Q : G →L[ℝ] F) = A y ∧
      ∀ q, Q q = (e ⟨y, Φ y q⟩).2 := by
    filter_upwards [hbase] with y hy
    refine ⟨((Φ y).trans (e.continuousLinearEquivAt ℝ y hy).toLinearEquiv).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun q => ?_, fun q => rfl⟩
    change e.continuousLinearEquivAt ℝ y hy (Φ y q) = _
    conv_lhs => rw [← b.sum_repr q]
    simp only [map_sum, map_smul, A, _root_.sum_apply]
    rfl
  obtain ⟨Q, hQ, -⟩ := hAy.self_of_nhds
  refine ⟨fun y => ContinuousLinearMap.inverse (A y), ?_, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (A x) := hQ ▸ contDiffAt_map_inverse Q
    exact h1.contMDiffAt.comp x hA
  · filter_upwards [hAy] with y ⟨Q, hQ, hQ'⟩ v
    rw [← hQ, ContinuousLinearMap.inverse_equiv]
    have := hQ' ((Φ y).symm v)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [← this]
    simp

/-- The functions that belong to differentiable sections are differentiable. -/
theorem mdifferentiableAt_symm_of_section {Φ : (x : M) → G ≃ₗ[ℝ] V x}
    (hΦ : ∀ q, CMDiff ∞ (T% fun x => Φ x q)) {σ : (x : M) → V x} {x : M} (hσ : MDiffAt (T% σ) x) :
    MDifferentiableAt I 𝓘(ℝ, G) (fun y => (Φ y).symm (σ y)) x := by
  obtain ⟨B, hB, h⟩ := exists_inverse_of_isomorphisms hΦ x
  refine ((hB.mdifferentiableAt (by simp)).clm_apply
    ((mdifferentiableAt_section I σ).1 hσ)).congr_of_eventuallyEq ?_
  filter_upwards [h] with y hy
  exact (hy _).symm

/-- A family of linear maps from the tangent spaces to the fibres is smooth when its values on the
fields of a smooth frame are. -/
theorem contMDiff_hom_of_frame [IsManifold I ∞ M] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    [ContMDiffVectorBundle ∞ F V I] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    {e : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    {L : (x : M) → TangentSpace I x →L[ℝ] V x} (h : ∀ i, CMDiff ∞ (T% fun x => L x (e i x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun x => (⟨x, L x⟩ : TotalSpace (E →L[ℝ] F) fun x => TangentSpace I x →L[ℝ] V x)) := by
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let Φ : (x : M) → (ι → ℝ) ≃ₗ[ℝ] TangentSpace I x := fun x =>
    (he.toBasisAt (mem_univ x)).equivFun.symm
  have hΦ' : ∀ x q, Φ x q = ∑ i, q i • e i x := fun x q => by
    simp [Φ, Basis.equivFun_symm_apply]
  have hΦ : ∀ q, CMDiff ∞ (T% fun x => Φ x q) := fun q => by
    simp only [hΦ']
    exact ContMDiff.sum_section fun i _ =>
      contMDiff_const.smul_section (contMDiffOn_univ.1 (he.contMDiffOn i))
  obtain ⟨B, hB, hB'⟩ := exists_inverse_of_isomorphisms hΦ x₀
  have hsm : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞ (fun x => ∑ i,
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp (B x)).smulRight
        (trivializationAt F V x₀ ⟨x, L x (e i x)⟩).2) x₀ := by
    refine contMDiffAt_finsetSum fun i _ => ?_
    have h1 : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (fun x =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp (B x)) x₀ :=
      contMDiffAt_const.clm_comp hB
    have h2 := (contMDiffAt_section x₀).1 (h i x₀)
    exact ((ContinuousLinearMap.smulRightL ℝ E F).contMDiff.contMDiffAt.comp x₀ h1).clm_apply h2
  refine hsm.congr_of_eventuallyEq ?_
  filter_upwards [hB', (trivializationAt F V x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F V x₀),
    (trivializationAt E (TangentSpace I : M → Type _) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E _ x₀)] with x hx hV hT
  rw [ContinuousLinearMap.inCoordinates_eq hT hV]
  refine ContinuousLinearMap.ext fun w => ?_
  set v := ((trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearEquivAt ℝ x
    hT).symm w with hv
  have hw : (trivializationAt E (TangentSpace I : M → Type _) x₀ ⟨x, v⟩).2 = w :=
    ((trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearEquivAt ℝ x
      hT).apply_symm_apply w
  have h1 := hx v
  rw [hw] at h1
  have h2 : v = ∑ i, (Φ x).symm v i • e i x := by rw [← hΦ', LinearEquiv.apply_symm_apply]
  change (trivializationAt F V x₀).continuousLinearEquivAt ℝ x hV (L x v) = _
  conv_lhs => rw [h2]
  simp only [map_sum, map_smul, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, h1]
  rfl

end Checks.SeibergWitten
