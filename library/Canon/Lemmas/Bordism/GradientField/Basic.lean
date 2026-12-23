/-
Definitions and first lemmas: existence of gradient-like vector fields.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Existence of gradient-like vector fields: definitions and first lemmas

## Main definitions

* `Manifold.pushField I I' c Y`: the image of a vector field under an injective map.

## Main results

* `Manifold.contMDiffOn_pushField`: the image of a smooth field under an injective local
  diffeomorphism is smooth.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Manifold

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

open Classical in
/-- The image of the vector field `Y` under the map `c`: at a point `c q` of the range of `c`
its value is the image of `Y q` under the differential of `c` at `q`, for a chosen `q`; off the
range of `c` it is zero.  It is meant for injective maps `c`. -/
def pushField (c : M → M') (Y : (q : M) → TangentSpace I q) (w : M') : TangentSpace I' w :=
  if h : ∃ q, c q = w then mfderiv I I' c h.choose (Y h.choose) else 0

variable {I I'}

/-- The image of a vector field under an injective map, at a point of the range. -/
theorem pushField_apply {c : M → M'} (hc : Function.Injective c)
    (Y : (q : M) → TangentSpace I q) (q : M) :
    pushField I I' c Y (c q) = mfderiv I I' c q (Y q) := by
  have h : ∃ q', c q' = c q := ⟨q, rfl⟩
  have hq : h.choose = q := hc h.choose_spec
  have h1 : pushField I I' c Y (c q) = mfderiv I I' c h.choose (Y h.choose) := dif_pos h
  rw [h1, hq]

/-- The image of a smooth vector field under an injective local diffeomorphism is a smooth
vector field on the image. -/
theorem contMDiffOn_pushField [IsManifold I ∞ M] [IsManifold I' ∞ M'] {c : M → M'}
    (hc : Function.Injective c) (hcd : IsLocalDiffeomorph I I' ∞ c)
    {Y : (q : M) → TangentSpace I q} {S : Set M} (hS : IsOpen S)
    (hY : ContMDiffOn I I.tangent ∞ (fun q => (⟨q, Y q⟩ : TangentBundle I M)) S) :
    ContMDiffOn I' I'.tangent ∞
      (fun w => (⟨w, pushField I I' c Y w⟩ : TangentBundle I' M')) (c '' S) := by
  rintro _ ⟨q₀, hq₀, rfl⟩
  obtain ⟨Φ, hΦ, hEq⟩ := hcd q₀
  set e := Φ.toOpenPartialHomeomorph with he
  have hΦ' : q₀ ∈ e.source := hΦ
  have hEq' : EqOn c e e.source := hEq
  have hT : IsOpen (e.target ∩ e.symm ⁻¹' S) := e.symm.isOpen_inter_preimage hS
  have hmem : c q₀ ∈ e.target ∩ e.symm ⁻¹' S := by
    rw [hEq' hΦ']
    exact ⟨e.map_source hΦ', by rw [mem_preimage, e.left_inv hΦ']; exact hq₀⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hinv : ContMDiffOn I' I ∞ e.symm e.target := Φ.contMDiffOn_invFun
  have hsm : ContMDiffOn I' I'.tangent ∞ (fun w => tangentMap I I' c
      (⟨e.symm w, Y (e.symm w)⟩ : TangentBundle I M)) (e.target ∩ e.symm ⁻¹' S) :=
    (hcd.contMDiff.contMDiff_tangentMap le_rfl).comp_contMDiffOn
      (hY.comp (hinv.mono inter_subset_left) fun w hw => hw.2)
  refine (hsm.contMDiffAt (hT.mem_nhds hmem)).congr_of_eventuallyEq ?_
  filter_upwards [hT.mem_nhds hmem] with w hw
  have h1 : c (e.symm w) = w := by
    rw [hEq' (e.map_target hw.1)]
    exact e.right_inv hw.1
  have h2 : ∀ q : M, (⟨c q, pushField I I' c Y (c q)⟩ : TangentBundle I' M') =
      tangentMap I I' c (⟨q, Y q⟩ : TangentBundle I M) := fun q => by
    rw [pushField_apply hc]
    rfl
  have h3 := h2 (e.symm w)
  rw [h1] at h3
  exact h3

end Push

end Manifold
