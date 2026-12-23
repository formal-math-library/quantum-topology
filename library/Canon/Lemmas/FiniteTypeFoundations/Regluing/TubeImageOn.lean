import Canon.Manifold3.OrientedSurgery
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The image of a tube under a map defined near it

A map which is a local diffeomorphism on a set and injective there carries a link in that set to
a link, and a tube in that set to a tube of the image link, positive if the tube was and the map
keeps orientation.

## Main definitions

* `linkImage`: the image link;
* `tubeImage`: the image tube.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

open Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {n : ℕ}
  {L : Link (𝓡 3) M n} {f : M → N} {U : Set M}

/-- The image of a link in `U` under a local diffeomorphism on `U` which is injective on `U`. -/
def linkImage (L : Link (𝓡 3) M n) (hU : ∀ i t, L i t ∈ U)
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hinj : InjOn f U) :
    Link (𝓡 3) N n where
  toFun i t := f (L i t)
  contMDiff' i t := (hf _ (hU i t)).contMDiffAt.comp t (L.contMDiff i t)
  periodic' i t := congrArg f (L.periodic i t)
  mfderiv_ne_zero' i t := by
    have hf' := hf _ (hU i t)
    intro h0
    apply L.mfderiv_ne_zero' i t
    have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => f (L i s)) t =
        (mfderiv (𝓡 3) (𝓡 3) f (L i t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t) :=
      mfderiv_comp t (hf'.contMDiffAt.mdifferentiableAt (by simp))
        ((L.contMDiff i t).mdifferentiableAt (by simp))
    refine ContinuousLinearMap.ext fun v => ?_
    apply (hf'.mfderivToContinuousLinearEquiv (by simp)).injective
    have h1 := congrArg (fun φ => φ v) (hd.symm.trans h0)
    exact h1.trans (map_zero _).symm
  injective' i j s t h := L.injective (hinj (hU i s) (hU j t) h)

/-- The image of a tube in `U` under a local diffeomorphism on `U` which is injective on `U`. -/
def tubeImage (T : Tube L) (hU : ∀ i p, T i p ∈ U)
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hinj : InjOn f U) :
    Tube (linkImage L (fun i t => T.core i t ▸ hU i (t, 0)) hf hinj) where
  toFun i p := f (T i p)
  contMDiff' i p := (hf _ (hU i p)).contMDiffAt.comp p (T.contMDiff i p)
  periodic' i t w := congrArg f (T.periodic i t w)
  mfderiv_injective' i p := by
    have hf' := hf _ (hU i p)
    have hd : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun x => f (T i x)) p =
        (mfderiv (𝓡 3) (𝓡 3) f (T i p)).comp
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p) :=
      mfderiv_comp p (hf'.contMDiffAt.mdifferentiableAt (by simp))
        ((T.contMDiff i p).mdifferentiableAt (by simp))
    rw [hd]
    exact (hf'.mfderivToContinuousLinearEquiv (by simp)).injective.comp (T.mfderiv_injective i p)
  injective' i j s t w w' h := T.injective (hinj (hU i (s, w)) (hU j (t, w')) h)
  core' i t := congrArg f (T.core i t)

/-- The image of a positive tube under a map which keeps orientation is positive. -/
theorem preservesOrientation_tubeImage (T : Tube L) (hU : ∀ i p, T i p ∈ U)
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hinj : InjOn f U)
    {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
    (hT : T.PreservesOrientation oM) (ho : ∀ x ∈ U, oM.PreservesAt oN f x) :
    (tubeImage T hU hf hinj).PreservesOrientation oN := fun i p =>
  (ho _ (hU i p)).comp (hT i p) ((hf _ (hU i p)).contMDiffAt.mdifferentiableAt (by simp))
    ((T.contMDiff_self i p).mdifferentiableAt (by simp))

end FiniteTypeFoundations.Regluing

end
