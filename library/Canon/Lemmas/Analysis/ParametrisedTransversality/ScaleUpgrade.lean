/-
Smooth families of regular zeros in a scale of Banach spaces.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Zeros in a finer space

Let `ι : X' → X` be an injective continuous linear map carrying zeros of `F'` to zeros of `F`.  At
a zero at which both derivatives are onto and `ι` carries one kernel onto the other, both of
finite dimension, the two zero sets are locally the same manifold: a smooth map of `X` inverts
`ι` on the zeros nearby.  For regular elliptic equations this makes a family of solutions which
is continuous or smooth in one Sobolev space continuous or smooth in all of them.

## Main result

* `ParametrisedTransversality.exists_contDiffAt_inverse`: the inverse on zeros.
-/

open Set Filter Topology Function
open scoped ContDiff

namespace ParametrisedTransversality

variable {X' X Z' Z : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [CompleteSpace Z']
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- **Inverse on regular zeros.**  Near a zero `x'` of `F'` at which the derivatives of `F'` and
of `F` are onto and `ι` carries the kernel of the first onto the finite dimensional kernel of the
second, a smooth map inverts `ι` on the zeros of `F`, with zeros of `F'` as values. -/
theorem exists_contDiffAt_inverse (ι : X' →L[ℝ] X) (hι : Injective ι) {F' : X' → Z'} {F : X → Z}
    {x' : X'} (hF' : ContDiffAt ℝ ∞ F' x') (hF : ContDiffAt ℝ ∞ F (ι x'))
    (hcompat : ∀ y, F' y = 0 → F (ι y) = 0) (hsurj' : Surjective (fderiv ℝ F' x'))
    (hsurj : Surjective (fderiv ℝ F (ι x'))) [FiniteDimensional ℝ (fderiv ℝ F (ι x')).ker]
    (hker : ∀ v, fderiv ℝ F' x' v = 0 → fderiv ℝ F (ι x') (ι v) = 0)
    (hker' : ∀ v, fderiv ℝ F (ι x') v = 0 → ∃ v', fderiv ℝ F' x' v' = 0 ∧ ι v' = v)
    (h0 : F' x' = 0) :
    ∃ g : X → X', ContDiffAt ℝ ∞ g (ι x') ∧ g (ι x') = x' ∧
      ∀ᶠ y in 𝓝 (ι x'), F y = 0 → ι (g y) = y ∧ F' (g y) = 0 := by
  set K := (fderiv ℝ F (ι x')).ker
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional K
  set D' : X' →L[ℝ] Z' × K := (fderiv ℝ F' x').prod (π.comp ι)
  set D : X →L[ℝ] Z × K := (fderiv ℝ F (ι x')).prod π
  have hD'inj : Injective D' := by
    refine (injective_iff_map_eq_zero D').2 fun v hv => ?_
    have h1 : fderiv ℝ F' x' v = 0 := congrArg Prod.fst hv
    have h2 : π (ι v) = 0 := congrArg Prod.snd hv
    have h3 : π (ι v) = ⟨ι v, hker v h1⟩ := hπ ⟨ι v, hker v h1⟩
    exact hι (((congrArg Subtype.val h3).symm.trans (congrArg Subtype.val h2)).trans
      (map_zero ι).symm)
  have hD'surj : Surjective D' := by
    rintro ⟨z, k⟩
    obtain ⟨v, hv⟩ := hsurj' z
    obtain ⟨w, hw, hwk⟩ := hker' (k - π (ι v) : K) (k - π (ι v) : K).2
    refine ⟨v + w, Prod.ext ?_ ?_⟩
    · change fderiv ℝ F' x' (v + w) = z
      rw [map_add, hv, hw, add_zero]
    · change π (ι (v + w)) = k
      rw [map_add, map_add, hwk, hπ, add_sub_cancel]
  have hDinj : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have h1 : fderiv ℝ F (ι x') v = 0 := congrArg Prod.fst hv
    have h2 : π v = 0 := congrArg Prod.snd hv
    exact ((congrArg Subtype.val (hπ ⟨v, h1⟩)).symm.trans (congrArg Subtype.val h2))
  have hDsurj : Surjective D := by
    rintro ⟨z, k⟩
    obtain ⟨v, hv⟩ := hsurj z
    refine ⟨v + (k - π v : K), Prod.ext ?_ ?_⟩
    · change fderiv ℝ F (ι x') (v + _) = z
      rw [map_add, hv, show fderiv ℝ F (ι x') ((k - π v : K) : X) = 0 from (k - π v : K).2,
        add_zero]
    · change π (v + _) = k
      rw [map_add, hπ, add_sub_cancel]
  set A' : X' → Z' × K := fun y => (F' y, π (ι y))
  set A : X → Z × K := fun y => (F y, π y)
  have hA' : ContDiffAt ℝ ∞ A' x' := hF'.prodMk (π.comp ι).contDiff.contDiffAt
  have hA : ContDiffAt ℝ ∞ A (ι x') := hF.prodMk π.contDiff.contDiffAt
  let e' : X' ≃L[ℝ] Z' × K := ContinuousLinearEquiv.ofBijective D'
    (LinearMap.ker_eq_bot.2 hD'inj) (LinearMap.range_eq_top.2 hD'surj)
  let e : X ≃L[ℝ] Z × K := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.2 hDinj) (LinearMap.range_eq_top.2 hDsurj)
  have hd' : HasFDerivAt A' (e' : X' →L[ℝ] Z' × K) x' :=
    (hF'.differentiableAt (by simp)).hasFDerivAt.prodMk (π.comp ι).hasFDerivAt
  have hd : HasFDerivAt A (e : X →L[ℝ] Z × K) (ι x') :=
    (hF.differentiableAt (by simp)).hasFDerivAt.prodMk π.hasFDerivAt
  set Φ' := hA'.toOpenPartialHomeomorph A' hd' (by simp)
  set Φ := hA.toOpenPartialHomeomorph A hd (by simp)
  have hAx : A' x' = ((0 : Z'), π (ι x')) := Prod.ext h0 rfl
  have hmem' : ((0 : Z'), π (ι x')) ∈ Φ'.target :=
    hAx ▸ hA'.image_mem_toOpenPartialHomeomorph_target hd' (by simp)
  have hx : Φ'.symm ((0 : Z'), π (ι x')) = x' := by
    rw [← hAx]
    exact Φ'.left_inv (hA'.mem_toOpenPartialHomeomorph_source hd' (by simp))
  refine ⟨fun y => Φ'.symm ((0 : Z'), π y), ?_, hx, ?_⟩
  · refine ContDiffAt.comp (ι x') ?_ (contDiffAt_const.prodMk π.contDiff.contDiffAt)
    rw [← hAx]
    exact hA'.to_localInverse hd' (by simp)
  · have hc : Tendsto (fun y => ((0 : Z'), π y)) (𝓝 (ι x')) (𝓝 ((0 : Z'), π (ι x'))) :=
      tendsto_const_nhds.prodMk_nhds (π.continuous.tendsto _)
    have hιc : Tendsto (fun y => ι (Φ'.symm ((0 : Z'), π y))) (𝓝 (ι x')) (𝓝 (ι x')) :=
      (ι.continuous.tendsto _).comp (by
        have h := (Φ'.continuousAt_symm hmem').tendsto.comp hc
        rwa [hx] at h)
    have hsrc : Φ.source ∈ 𝓝 (ι x') :=
      Φ.open_source.mem_nhds (hA.mem_toOpenPartialHomeomorph_source hd (by simp))
    filter_upwards [hc.eventually (Φ'.open_target.mem_nhds hmem'), hιc.eventually hsrc, hsrc]
      with y hp hs₁ hs₂ hFy
    have hAy : A' (Φ'.symm ((0 : Z'), π y)) = ((0 : Z'), π y) := Φ'.right_inv hp
    have hF0 : F' (Φ'.symm ((0 : Z'), π y)) = 0 := congrArg Prod.fst hAy
    refine ⟨Φ.injOn hs₁ hs₂ ?_, hF0⟩
    exact Prod.ext ((hcompat _ hF0).trans hFy.symm) (congrArg Prod.snd hAy :)

end ParametrisedTransversality
