/-
The complex frames of a bounding four-manifold along its collar given by a p₁-structure.
-/
import Canon.Lemmas.Bordism.P1.AdaptedData
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollapsedBundleMap
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexFrames
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The frames along the collar given by a p₁-structure

The outward normal and a p₁-structure `α` on the boundary of a four-manifold `W` trivialise the
complexified tangent bundle of `W` along the collar.  The inverse isomorphisms are continuous frames
of `TW ⊗ ℂ`, also jointly with a parameter of the p₁-structure.

## Main results

* `BordismB.continuousAt_collarValue`: the trivialisation is continuous.
* `BordismB.collarInverse`, `BordismB.collarInverse_collarValue`: the inverse.
* `BordismB.continuousAt_collarInverse`: the inverse is continuous.
-/

open Bundle Manifold Module Set
open ComparisonTheorems.FramingNumber (Complexified realVector)
open scoped ContDiff Topology

noncomputable section

namespace BordismB

attribute [local instance] ComparisonTheorems.FramingNumber.ringHomIsometric_algebraMap
  ComparisonTheorems.FramingNumber.finiteDimensional_complexified

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (W : Bounding (𝓡 3) M o)

/-- The differential of the collar, as a map of the tangent bundles. -/
def collarBundleMap : BundleMap ℝ BoundingModel
    (TangentSpace boundingCorners : EuclideanHalfSpace 1 × M → Type) BoundingModel
    (TangentSpace boundingCorners : W.carrier → Type) where
  baseMap := W.collar
  fiberEquiv p :=
    ((W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  continuous_toFun := (W.isLocalDiffeomorph_collar.contMDiff.continuous_tangentMap (by simp)).congr
    fun q => congrArg (TotalSpace.mk (W.collar q.proj)) (DFunLike.congr_fun
      ((W.isLocalDiffeomorph_collar q.proj).mfderivToContinuousLinearEquiv_coe (by simp)) q.2).symm

/-- The trivialisation along the collar in terms of the inverse differential of the collar. -/
theorem collarValue_eq (α : P1Lift o 0) (p : EuclideanHalfSpace 1 × M)
    (w : TangentSpace boundingCorners (W.collar p)) : collarValue W α p w =
      Fin.cons (-((((collarBundleMap W).fiberEquiv p).symm w).1 0 : ℂ))
        (α.toFun p.2 (0, (((collarBundleMap W).fiberEquiv p).symm w).2)) := by
  have h : (mfderiv boundingCorners boundingCorners W.collar p).inverse w =
      ((collarBundleMap W).fiberEquiv p).symm w := by
    rw [← (W.isLocalDiffeomorph_collar p).mfderivToContinuousLinearEquiv_coe (by simp),
      ContinuousLinearMap.inverse_equiv]
    rfl
  rw [collarValue, h]

/-- The trivialisation along the collar has an inverse on the complexified tangent spaces. -/
theorem exists_collarInverse (α : P1Lift o 0) (p : EuclideanHalfSpace 1 × M) :
    ∃ g : (Fin 4 → ℂ) ≃ₗ[ℂ] Complexified (TangentSpace boundingCorners (W.collar p)),
      ∀ w, g (collarValue W α p w) = realVector w := by
  let e := (collarBundleMap W).fiberEquiv p
  let l : TangentSpace boundingCorners (W.collar p) →ₗ[ℝ] (Fin 4 → ℂ) :=
    (collarP1 (fun _ => α) p).toLinearMap.comp e.symm.toLinearMap
  have hl : ∀ w, l w = collarValue W α p w := fun w => (collarValue_eq W α p w).symm
  let b : Basis (Fin 4) ℝ (TangentSpace boundingCorners (W.collar p)) := boundingBasis
  let N : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) := Fintype.linearCombination ℂ fun j => l (b j)
  have hN : ∀ a, N a = complexExtension mulI (collarP1 (fun _ => α) p)
      (e.symm (∑ j, (a j).re • b j), e.symm (∑ j, (a j).im • b j)) := fun a => by
    have h1 : N a = l (∑ j, (a j).re • b j) + Complex.I • l (∑ j, (a j).im • b j) := by
      change ∑ j, a j • l (b j) = _
      rw [map_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ext i
      simp only [map_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
      conv_lhs => rw [← Complex.re_add_im (a j)]
      ring
    exact h1
  have hinj : Function.Injective N := (injective_iff_map_eq_zero N).2 fun a ha => by
    have h0 := (isInvertible_complexExtension_collarP1 (fun _ => α) p).bijective.1
      (((hN a).symm.trans ha).trans (map_zero _).symm)
    have hre := (LinearEquiv.map_eq_zero_iff _).1 (congrArg Prod.fst h0)
    have him := (LinearEquiv.map_eq_zero_iff _).1 (congrArg Prod.snd h0)
    exact funext fun j => Complex.ext (Fintype.linearIndependent_iff.1 b.linearIndependent _ hre j)
      (Fintype.linearIndependent_iff.1 b.linearIndependent _ him j)
  let e' : TangentSpace boundingCorners (W.collar p) ≃L[ℝ] BoundingModel :=
    ContinuousLinearEquiv.refl ℝ BoundingModel
  obtain ⟨r, hr⟩ := ComparisonTheorems.FramingNumber.exists_complexifiedEquiv e' b
  refine ⟨(LinearEquiv.ofInjectiveEndo N hinj).symm.trans r, fun w => ?_⟩
  have h1 : collarValue W α p w = N fun j => (b.repr w j : ℂ) := by
    change _ = ∑ j, (b.repr w j : ℂ) • l (b j)
    rw [← hl]
    conv_lhs => rw [← b.sum_repr w, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    rfl
  have h2 : (LinearEquiv.ofInjectiveEndo N hinj).symm (N fun j => (b.repr w j : ℂ)) =
      fun j => (b.repr w j : ℂ) := (LinearEquiv.ofInjectiveEndo N hinj).symm_apply_apply _
  rw [h1, LinearEquiv.trans_apply, h2, hr]
  exact (ComparisonTheorems.FramingNumber.realVector_sum _ _).symm.trans
    (congrArg realVector (b.sum_repr w))

/-- The inverse of the trivialisation along the collar, on the complexified tangent spaces. -/
def collarInverse (α : P1Lift o 0) (p : EuclideanHalfSpace 1 × M) :
    (Fin 4 → ℂ) ≃ₗ[ℂ] Complexified (TangentSpace boundingCorners (W.collar p)) :=
  (exists_collarInverse W α p).choose

/-- It takes the coordinates of a real vector back to the vector. -/
theorem collarInverse_collarValue (α : P1Lift o 0) (p : EuclideanHalfSpace 1 × M)
    (w : TangentSpace boundingCorners (W.collar p)) :
    collarInverse W α p (collarValue W α p w) = realVector w :=
  (exists_collarInverse W α p).choose_spec w

variable {S Z : Type} [TopologicalSpace S] [TopologicalSpace Z] {β : S → P1Lift o 0}
  (hβ : Continuous fun q : S × TangentBundle (𝓡 3) M => (β q.1).toFun q.2.proj (0, q.2.2))
  {s : Z → S} {p : Z → EuclideanHalfSpace 1 × M} {z₀ : Z} (hs : ContinuousAt s z₀)
  (hp : ContinuousAt p z₀)

include hβ hs hp in
/-- **The trivialisation along the collar is continuous**, also jointly with a parameter of the
p₁-structure. -/
theorem continuousAt_collarValue {w : ∀ z, TangentSpace boundingCorners (W.collar (p z))}
    (hw : ContinuousAt (fun z => (⟨W.collar (p z), w z⟩ :
      TangentBundle boundingCorners W.carrier)) z₀) :
    ContinuousAt (fun z => collarValue W (β (s z)) (p z) (w z)) z₀ := by
  have h1 := ComparisonTheorems.FramingNumber.BundleMap.continuousAt_fiberEquiv_symm (collarBundleMap W)
    hp (s := w) hw
  have h2 := ((contMDiff_equivTangentBundleProd (I := 𝓡∂ 1) (I' := 𝓡 3) (n := ∞)
    (M := EuclideanHalfSpace 1) (M' := M)).continuous.continuousAt).comp h1
  have h3 := (contMDiff_snd_tangentBundle_modelSpace (EuclideanHalfSpace 1) (𝓡∂ 1)
    (n := ∞)).continuous.continuousAt.comp h2.fst
  have h4 := hβ.continuousAt.comp (hs.prodMk h2.snd)
  simp only [collarValue_eq]
  refine continuousAt_pi.2 (Fin.cases ?_ fun i => ?_)
  · exact (Complex.continuous_ofReal.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).neg.continuousAt.comp h3
  · exact (continuous_apply i).continuousAt.comp h4

include hβ hs hp in
/-- **The inverse of the trivialisation along the collar is continuous**, also jointly with a
parameter of the p₁-structure. -/
theorem continuousAt_collarInverse {c : Z → Fin 4 → ℂ} (hc : ContinuousAt c z₀) :
    ContinuousAt (fun z => (⟨W.collar (p z), collarInverse W (β (s z)) (p z) (c z)⟩ :
      TotalSpace (Complexified BoundingModel) fun x : W.carrier =>
        Complexified (TangentSpace boundingCorners x))) z₀ :=
  ComparisonTheorems.FramingNumber.continuousAt_complexFrame
    (W.isLocalDiffeomorph_collar.contMDiff.continuous.continuousAt.comp hp)
    (l := fun z => collarValue W (β (s z)) (p z))
    (fun _ hv => continuousAt_collarValue W hβ hs hp hv)
    (fun z => collarInverse_collarValue W (β (s z)) (p z)) hc

end BordismB
