/-
Positive discs at the marked points of a decorated surface.
-/
import Canon.Bridge.Proofs.CGP.State.Surface
import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.PictureSpace
import Canon.Other.Proofs.Lemmas.Manifold.Plane.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FinitePoints
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Discs at the marked points

Every point of an oriented surface is the centre of a positively oriented smooth copy of the
complex plane inside a given neighbourhood.  Hence the marked points of a decorated surface have
disjoint ones off the base points and off a given closed set missing the marks.

## Main results

* `Canon.exists_positive_planeDisc`
* `CGP.DecoratedSurface.exists_planeDiscs`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A positively oriented copy of the complex plane centred at a point, inside an open set. -/
theorem exists_positive_planeDisc {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (o : ManifoldOrientation (𝓡 2) X) {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ c : ℂ → X, Injective c ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ c ∧
      (∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z)) ∧
      IsOrientationPreserving Manifold.planeOrientation o c ∧ c 0 = x ∧ range c ⊆ U := by
  obtain ⟨j, hj, hemb, hjU, hj0⟩ := exists_modelSpace_embedding_subset
    (E := EuclideanSpace ℝ (Fin 2)) hU hx
  let ψ : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hcomp : ∀ L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (j ∘ L) ∧
      ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (j ∘ L) z) := fun L => by
    refine ⟨hj.contMDiff.comp L.contDiff.contMDiff, fun z => ?_⟩
    rw [mfderiv_comp z (hj.contMDiff.mdifferentiableAt (by simp))
      L.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, L.fderiv]
    exact ((bijective_differential (hj (L z)) (by simp)).comp L.bijective :)
  have key : ∀ (L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) {o' : ManifoldOrientation (𝓡 2) X},
      PreservesOrientationAt Manifold.planeOrientation o' (j ∘ L) 0 →
        IsOrientationPreserving Manifold.planeOrientation o' (j ∘ L) := fun L _ h z =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => ((hcomp L).1.of_le (by simp)).contMDiffAt) (fun y _ => (hcomp L).2 y)
      (mem_univ 0) h (mem_univ z)
  have hres : ∀ L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsOrientationPreserving Manifold.planeOrientation o (j ∘ L) →
      ∃ c : ℂ → X, Injective c ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ c ∧
        (∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c z)) ∧
        IsOrientationPreserving Manifold.planeOrientation o c ∧ c 0 = x ∧ range c ⊆ U :=
    fun L h => ⟨_, hemb.injective.comp L.injective, (hcomp L).1, (hcomp L).2, h,
      by rw [comp_apply, map_zero, hj0], (range_comp_subset_range _ _).trans hjU⟩
  rcases preservesOrientationAt_or_neg (o := Manifold.planeOrientation) (o' := o)
    ((hcomp ψ).2 0) with h | h
  · exact hres ψ (key ψ h)
  refine hres (Complex.conjCLE.trans ψ) (key _ ?_)
  refine (preservesOrientationAt_or_neg (o := Manifold.planeOrientation) (o' := o)
    ((hcomp (Complex.conjCLE.trans ψ)).2 0)).resolve_right fun hneg => ?_
  have hψ0 : PreservesOrientationAt Manifold.planeOrientation (-o) (j ∘ ψ)
      (Complex.conjCLE 0) := by rwa [map_zero]
  have hc : PreservesOrientationAt Manifold.planeOrientation Manifold.planeOrientation
      (Complex.conjCLE : ℂ → ℂ) 0 :=
    PreservesOrientationAt.of_comp_left (g := j ∘ ψ) (o'' := -o) hψ0 hneg
      ((hcomp ψ).1.mdifferentiableAt (by simp))
      (Complex.conjCLE.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
  have hd : differential 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Complex.conjCLE : ℂ → ℂ) 0 =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    rw [differential, mfderiv_eq_fderiv]
    exact Complex.conjCLE.fderiv
  unfold PreservesOrientationAt at hc
  rw [hd, map_zero] at hc
  have hpos := (preservesOrientation_self_iff_det_pos _ _).1 hc
  norm_num [Complex.det_conjAe] at hpos

end Canon

namespace CGP.DecoratedSurface

/-- The marked points of a decorated surface are the centres of disjoint positively oriented discs
off the base points and off a given closed set missing the marks. -/
theorem exists_planeDiscs {r : ℕ} (S : DecoratedSurface r) {A : Set S.surface.carrier}
    (hA : IsClosed A) (hAS : Disjoint A (MarkedPoint.pt '' S.marks)) :
    ∃ c : S.marks → ℂ → S.surface.carrier,
      (∀ p, Injective (c p) ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (c p) ∧
        (∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (c p) z)) ∧
        Canon.IsOrientationPreserving Canon.Manifold.planeOrientation S.surface.orientation.toOther
          (c p) ∧
        c p 0 = (p : MarkedPoint r S.surface).pt) ∧
      Pairwise (Disjoint on fun p => range (c p)) ∧
      ∀ p, Disjoint (range (c p)) (A ∪ range S.base) := by
  obtain ⟨U, hU, hUd⟩ := (S.finite_marks.image MarkedPoint.pt).t2_separation
  have hO : IsOpen (A ∪ range S.base)ᶜ := (hA.union (finite_range S.base).isClosed).isOpen_compl
  have hd : ∀ p : S.marks, (p : MarkedPoint r S.surface).pt ∈
      U (p : MarkedPoint r S.surface).pt ∩ (A ∪ range S.base)ᶜ := fun p =>
    ⟨(hU _).1, fun h => h.elim (disjoint_right.1 hAS (mem_image_of_mem _ p.2))
      fun ⟨i, hi⟩ => S.base_notMem i ⟨_, p.2, hi.symm⟩⟩
  choose c hinj hs hb ho h0 hsub using fun p : S.marks =>
    Canon.exists_positive_planeDisc S.surface.orientation.toOther ((hU _).2.inter hO) (hd p)
  refine ⟨c, fun p => ⟨hinj p, hs p, hb p, ho p, h0 p⟩, fun p q hpq => ?_, fun p => ?_⟩
  · exact (hUd (mem_image_of_mem _ p.2) (mem_image_of_mem _ q.2)
      fun e => hpq (Subtype.ext (S.injOn_pt p.2 q.2 e))).mono
      ((hsub p).trans inter_subset_left) ((hsub q).trans inter_subset_left)
  · exact disjoint_compl_left.mono_left ((hsub p).trans inter_subset_right)

end CGP.DecoratedSurface
