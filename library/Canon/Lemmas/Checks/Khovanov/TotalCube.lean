/-
The total complex of the cube of tensor powers of an algebra with integral structure constants.
-/
import Canon.Lemmas.Checks.Khovanov.TensorCube

/-!
# The differential of a cube of tensor powers

Let `A` be an algebra with a map `Δ : A → A ⊗ A` and a basis of two elements, for which the
structure constants of the product and of `Δ` are integers.  The differential of the cube of
smoothings of a link diagram, on the direct sum of the tensor powers of `A` at all smoothings, has
the matrix `KhovanovB.cubeIncidence` in the basis of smoothings with labelled circles.  Khovanov's
algebra and Lee's algebra are of this kind.

## Main definitions

* `Checks.TensorCube.total`: the differential on the sum of the tensor powers.
* `Checks.TensorCube.totalBasis`: the basis of smoothings with labelled circles.

## Main results

* `Checks.TensorCube.total_totalBasis`: the matrix of the differential.
-/

open Diagram KhovanovB TensorProduct DirectSum Module

noncomputable section

namespace Checks.TensorCube

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (Δ : A →ₗ[R] A ⊗[R] A)
  (D : PD)

/-- The differential of the cube of smoothings on the direct sum of the tensor powers at all
vertices: on the summand of a smoothing it is the sum of the maps of the edges that leave it, with
the standard signs. -/
def total : (⨁ s : D.State, ⨂[R] _ : D.Circle s, A) →ₗ[R] ⨁ s : D.State, ⨂[R] _ : D.Circle s, A :=
  DirectSum.toModule R _ _ fun s => ∑ c with s c = false, (edgeSign s c : R) •
    (DirectSum.lof R _ _ (Function.update s c true) ∘ₗ edgeMap Δ D s c)

variable (b : Basis Bool R A)

/-- The enhanced states are a basis of the sum of the tensor powers: an enhanced state stands for
the tensor of its labels, in the summand of its smoothing. -/
def totalBasis : Basis (EnhancedState D) R (⨁ s : D.State, ⨂[R] _ : D.Circle s, A) :=
  (DFinsupp.basis fun _ => Basis.piTensorProduct fun _ => b).reindex
    (EnhancedState.equivSigma D).symm

variable {D}

/-- The basis vector of an enhanced state. -/
theorem totalBasis_apply (x : EnhancedState D) :
    totalBasis D b x = DirectSum.lof R _ (fun s : D.State => ⨂[R] _ : D.Circle s, A) x.state
      (marking b x) := by
  rw [totalBasis, Basis.reindex_apply, Basis.apply_eq_iff]
  refine ((sigmaFinsuppLequivDFinsupp R).symm_apply_eq).2 ?_
  refine Eq.trans ?_ (sigmaFinsuppEquivDFinsupp_single _ _).symm
  refine (DFinsupp.mapRange_single (hf := fun _ => map_zero _)).trans (congrArg _ ?_)
  exact (congrArg _ (Basis.piTensorProduct_apply _ _).symm).trans (Basis.repr_self _ _)

variable {Δ b} {m δ : Bool → Bool → Bool → ℤ}

/-- **The differential in the basis of enhanced states**: for structure constants `m` and `δ` of
the multiplication and of `Δ` it has the matrix `KhovanovB.cubeIncidence m δ D`. -/
theorem total_totalBasis (hm : ∀ u v w, b.repr (b u * b v) w = m u v w)
    (hδ : ∀ u v w, (b.tensorProduct b).repr (Δ (b u)) (v, w) = δ u v w) (x : EnhancedState D) :
    total Δ D (totalBasis D b x) = ∑ y, (cubeIncidence m δ D x y : R) • totalBasis D b y := by
  obtain ⟨s, ℓ⟩ := x
  rw [totalBasis_apply, total]
  refine (DirectSum.toModule_lof ..).trans ?_
  simp only [cubeIncidence, Int.cast_sum, Int.cast_mul, Finset.sum_smul, LinearMap.sum_apply]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with hc
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, edgeMap_marking b hc ℓ
      (e := fun ℓ' => (edgeIncidence m δ D c ⟨s, ℓ⟩ ⟨Function.update s c true, ℓ'⟩ : R))
      fun ℓ' => ?_, map_sum, Finset.smul_sum]
    · refine Finset.sum_of_injOn (fun ℓ' => ⟨Function.update s c true, ℓ'⟩)
        (fun ℓ₁ _ ℓ₂ _ h => ?_) (fun _ _ => Finset.mem_univ _) (fun y _ hy => ?_) fun ℓ' _ => ?_
      · simpa using h
      · obtain ⟨s', ℓ'⟩ := y
        rw [edgeIncidence, if_neg, Int.cast_zero, mul_zero, zero_smul]
        rintro ⟨-, h, -⟩
        change s' = _ at h
        subst h
        exact hy ⟨ℓ', Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
      · rw [totalBasis_apply, map_smul, mul_smul]
    · rw [hm, hδ, edgeIncidence]
      by_cases hℓ : ∀ z : D.Edge, D.circleOf s z ≠ D.dartCircle s (c, 0) →
          D.circleOf s z ≠ D.dartCircle s (c, 2) → ℓ' (D.circleOf _ z) = ℓ (D.circleOf s z)
      · rw [if_pos hℓ, if_pos ⟨hc, rfl, (label_condition_iff c _ _ ℓ ℓ').2 hℓ⟩]
        by_cases he : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)
        · rw [if_neg fun h => h.1 he, if_pos ⟨he, ((mergeOrSplit hc).split he).1⟩, if_pos he]
        · rw [if_pos ⟨he, ((mergeOrSplit hc).merge he).2.1⟩, if_neg he]
      · rw [if_neg hℓ, if_neg fun h => hℓ ((label_condition_iff c _ _ ℓ ℓ').1 h.2.2), Int.cast_zero]
  · refine (Finset.sum_eq_zero fun y _ => ?_).symm
    rw [edgeIncidence, if_neg fun h => hc h.1, Int.cast_zero, mul_zero, zero_smul]

/-- In coordinates the differential is the multiplication with the matrix of the cube. -/
theorem equivFun_total (hm : ∀ u v w, b.repr (b u * b v) w = m u v w)
    (hδ : ∀ u v w, (b.tensorProduct b).repr (Δ (b u)) (v, w) = δ u v w)
    (y : ⨁ s : D.State, ⨂[R] _ : D.Circle s, A) :
    (totalBasis D b).equivFun (total Δ D y) = Matrix.vecMulLinear
      (Matrix.of fun x y => (cubeIncidence m δ D x y : R)) ((totalBasis D b).equivFun y) := by
  refine LinearMap.congr_fun (g := (Matrix.vecMulLinear _).comp
    (totalBasis D b).equivFun.toLinearMap) (f := (totalBasis D b).equivFun.toLinearMap.comp
      (total Δ D)) ((totalBasis D b).ext fun x => funext fun y => ?_) y
  simp [total_totalBasis hm hδ x, Finsupp.single_apply, Matrix.vecMul, dotProduct]

end Checks.TensorCube
