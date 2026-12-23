/-
Embeddings given on finitely many compact pieces glue to an embedding of a neighbourhood.
-/
import Canon.Lemmas.Manifold.CurveCrossings
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Gluing embeddings of compact pieces

Finitely many compact pieces of the plane carry maps with positive Jacobian.  When the maps agree
near the common points of the pieces and separate points, they come from one embedding of a
neighbourhood of the union of the pieces.

## Main results

* `Standardisation.exists_embedding_glue`.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace Standardisation

/-- Two compact sets whose common part lies in an open set have neighbourhoods with the same
property. -/
theorem exists_nhds_inter_subset {K L W : Set ℂ} (hK : IsCompact K) (hL : IsCompact L)
    (hW : IsOpen W) (h : K ∩ L ⊆ W) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ L ⊆ V ∧ U ∩ V ⊆ W := by
  obtain ⟨U, V, hU, hV, hKU, hLV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hK.diff hW) hL
    (disjoint_left.2 fun x hx hx' => hx.2 (h ⟨hx.1, hx'⟩))
  refine ⟨W ∪ U, V, hW.union hU, hV, fun x hx => ?_, hLV, fun x hx => ?_⟩
  · by_cases hxW : x ∈ W
    · exact Or.inl hxW
    · exact Or.inr (hKU ⟨hx, hxW⟩)
  · rcases hx.1 with h1 | h1
    · exact h1
    · exact absurd hx.2 (disjoint_left.1 hUV h1)

/-- A map of the plane with positive Jacobian at a point is injective near it. -/
theorem exists_nhds_injOn_of_det_pos {f : ℂ → ℂ} {x : ℂ} (hf : ContDiffAt ℝ ∞ f x)
    (hdet : 0 < (fderiv ℝ f x).det) : ∃ U ∈ 𝓝 x, InjOn f U := by
  have h : Injective (fderiv ℝ f x) := by
    have hu : IsUnit (LinearMap.det ((fderiv ℝ f x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) :=
      isUnit_iff_ne_zero.2 hdet.ne'
    rw [← LinearMap.isUnit_iff_isUnit_det] at hu
    exact ((Module.End.isUnit_iff _).1 hu).1
  exact (hf.hasStrictFDerivAt (by simp)).exists_nhds_injOn h

/-- **Gluing.**  Maps given near compact pieces, of positive Jacobian, that agree near common
points and take different points to different ones are one embedding near the union. -/
theorem exists_embedding_glue {ι : Type*} [Finite ι] {K O : ι → Set ℂ} {f : ι → ℂ → ℂ}
    (hK : ∀ i, IsCompact (K i)) (hO : ∀ i, IsOpen (O i)) (hKO : ∀ i, K i ⊆ O i)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (O i))
    (hdet : ∀ i, ∀ x ∈ K i, 0 < (fderiv ℝ (f i) x).det)
    (hagree : ∀ i j, ∀ x ∈ K i ∩ K j, f i =ᶠ[𝓝 x] f j)
    (hsep : ∀ i j, ∀ x ∈ K i, ∀ y ∈ K j, f i x = f j y → x = y) :
    ∃ (N : Set ℂ) (Φ : ℂ → ℂ), IsOpen N ∧ (⋃ i, K i) ⊆ N ∧ ContDiffOn ℝ ∞ Φ N ∧ InjOn Φ N ∧
      (∀ x ∈ N, 0 < (fderiv ℝ Φ x).det) ∧ ∀ i, ∀ x ∈ K i, Φ =ᶠ[𝓝 x] f i := by
  choose U V hU hV hKU hKV hUV using fun i j =>
    exists_nhds_inter_subset (hK i) (hK j) isOpen_interior
      fun x hx => mem_interior_iff_mem_nhds.2 (hagree i j x hx)
  let R : ι → Set ℂ := fun i => O i ∩ ⋂ j, U i j ∩ V j i
  have hR : ∀ i, IsOpen (R i) := fun i =>
    (hO i).inter (isOpen_iInter_of_finite fun j => (hU i j).inter (hV j i))
  have hKR : ∀ i, K i ⊆ R i := fun i x hx =>
    ⟨hKO i hx, mem_iInter.2 fun j => ⟨hKU i j hx, hKV j i hx⟩⟩
  classical
  let Φ : ℂ → ℂ := fun x => if h : ∃ i, x ∈ R i then f h.choose x else x
  have hΦ : ∀ i, ∀ x ∈ R i, Φ x = f i x := fun i x hx => by
    have h : ∃ k, x ∈ R k := ⟨i, hx⟩
    simp only [Φ, dif_pos h]
    have h1 := mem_iInter.1 h.choose_spec.2 i
    have h2 := mem_iInter.1 hx.2 h.choose
    exact interior_subset (s := {z | f h.choose z = f i z}) (hUV _ _ ⟨h1.1, h2.2⟩)
  have hev : ∀ i, ∀ x ∈ K i, Φ =ᶠ[𝓝 x] f i := fun i x hx =>
    eventually_of_mem ((hR i).mem_nhds (hKR i hx)) (hΦ i)
  have hS : IsCompact (⋃ i, K i) := isCompact_iUnion hK
  have hsmooth : ∀ x ∈ ⋃ i, K i, ContDiffAt ℝ ∞ Φ x := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ((hf i).contDiffAt ((hO i).mem_nhds (hKO i hi))).congr_of_eventuallyEq (hev i x hi)
  have hpos : ∀ x ∈ ⋃ i, K i, 0 < (fderiv ℝ Φ x).det := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [(hev i x hi).fderiv_eq]
    exact hdet i x hi
  have hinj : InjOn Φ (⋃ i, K i) := fun x hx y hy hxy => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    rw [(hev i x hi).eq_of_nhds, (hev j y hj).eq_of_nhds] at hxy
    exact hsep i j x hi y hj hxy
  obtain ⟨T, hT, hST, hTinj⟩ := hinj.exists_isOpen_superset hS
    (fun x hx => (hsmooth x hx).continuousAt)
    fun x hx => exists_nhds_injOn_of_det_pos (hsmooth x hx) (hpos x hx)
  have hRU : IsOpen (⋃ i, R i) := isOpen_iUnion hR
  have hΦR : ContDiffOn ℝ ∞ Φ (⋃ i, R i) := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact (((hf i).contDiffAt ((hO i).mem_nhds hi.1)).congr_of_eventuallyEq
      (eventually_of_mem ((hR i).mem_nhds hi) (hΦ i))).contDiffWithinAt
  have hP : IsOpen ((⋃ i, R i) ∩ (fun x => (fderiv ℝ Φ x).det) ⁻¹' Ioi 0) :=
    ((ContinuousLinearMap.continuous_det.comp_continuousOn
      (hΦR.continuousOn_fderiv_of_isOpen hRU (by simp))).isOpen_inter_preimage hRU isOpen_Ioi)
  refine ⟨T ∩ ((⋃ i, R i) ∩ (fun x => (fderiv ℝ Φ x).det) ⁻¹' Ioi 0), Φ, hT.inter hP,
    fun x hx => ⟨hST hx, ?_, hpos x hx⟩, hΦR.mono fun x hx => hx.2.1,
    hTinj.mono inter_subset_left, fun x hx => hx.2.2, hev⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨i, hKR i hi⟩

end Standardisation
