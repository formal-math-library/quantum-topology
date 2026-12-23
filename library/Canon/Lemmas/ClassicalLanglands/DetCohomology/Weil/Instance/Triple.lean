import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Triple
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Frames of the twists from frames of the bundle and of the line bundle

When on the overlap the twists are tensor products and the determinant is the exterior power,
frames of `E` and `L` on common pieces of a chart give the frames of all five modules.

## Main statements

* `DetCohomology.Weil.exists_tripleCover`.
-/

open Module TensorProduct

universe u

namespace DetCohomology.Weil

/-- An alternating map on a free module of rank `r` is its value at the standard basis times the
determinant. -/
theorem alternatingMap_pi_apply {P K : Type*} [CommRing P] [AddCommGroup K] [Module P K] {r : ℕ}
    (g : (Fin r → P) [⋀^Fin r]→ₗ[P] K) (a : Fin r → Fin r → P) :
    g a = Matrix.det (Matrix.of fun i j => a j i) • g fun j => Pi.single j 1 := by
  let h : (Fin r → P) [⋀^Fin r]→ₗ[P] K :=
    (LinearMap.toSpanSingleton P K (g fun j => Pi.single j 1)).compAlternatingMap
      (Pi.basisFun P (Fin r)).det
  have : g = h := Basis.ext_alternating (Pi.basisFun P (Fin r)) fun v hv => by
    let σ : Equiv.Perm (Fin r) := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
    show g (fun i => Pi.basisFun P (Fin r) (σ i)) = h fun i => Pi.basisFun P (Fin r) (σ i)
    rw [show (fun i => Pi.basisFun P (Fin r) (σ i)) = ⇑(Pi.basisFun P (Fin r)) ∘ σ from rfl,
      AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    show g _ = (Pi.basisFun P (Fin r)).det _ • g _
    rw [Basis.det_self, one_smul]
    congr 1
    funext j
    simp
  conv_lhs => rw [this]
  show (Pi.basisFun P (Fin r)).det a • g _ = _
  rw [Pi.basisFun_det_apply, ← Matrix.det_transpose]
  rfl

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P] {r : ℕ} {S : Setting P r}
  (T : Triple S) {A : Subalgebra R P} {SE : Submodule A S.E.carrier}
  {SY : Submodule A T.Y.carrier}

/-- Frames of `E` and `L` on common pieces give the frames of the twists. -/
theorem exists_tripleCover (K : Cover A SE r) (l : Fin K.size → T.Y.carrier)
    (hl : ∀ k, l k ∈ SY) (ψ : Fin K.size → T.Y.carrier →ₗ[P] P)
    (hψ : ∀ k, ∀ y ∈ SY, ψ k y ∈ A) (hψl : ∀ k, ψ k (l k) = K.f k)
    (hY : ∀ k y, (K.f k : P) • y = ψ k y • l k)
    (hβ : Function.Bijective (TensorProduct.lift T.β))
    (hα : Function.Bijective (exteriorPower.alternatingMapLinearEquiv S.α))
    (hγ : Function.Bijective (TensorProduct.lift T.γ)) : Nonempty (TripleCover T SE SY) := by
  let eX := LinearEquiv.ofBijective _ hβ
  let eK := LinearEquiv.ofBijective _ hα
  let eZ := LinearEquiv.ofBijective _ hγ
  have hX : ∀ v y, eX.symm (T.β v y) = v ⊗ₜ y := fun v y =>
    eX.injective (by rw [eX.apply_symm_apply]; exact (TensorProduct.lift.tmul v y).symm)
  have hK : ∀ v, eK.symm (S.α v) = exteriorPower.ιMulti P r v := fun v =>
    eK.injective (by
      rw [eK.apply_symm_apply]
      exact (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v).symm)
  have hZ : ∀ z y, eZ.symm (T.γ z y) = z ⊗ₜ y := fun v y =>
    eZ.injective (by rw [eZ.apply_symm_apply]; exact (TensorProduct.lift.tmul v y).symm)
  let ξ : Fin K.size → Fin r → T.X.carrier →ₗ[P] P := fun k j =>
    (TensorProduct.lift ((LinearMap.mul P P).compl₁₂ (K.φ k j) (ψ k))).comp eX.symm.toLinearMap
  let η : Fin K.size → S.K.carrier →ₗ[P] P := fun k =>
    (exteriorPower.alternatingMapLinearEquiv
      ((Pi.basisFun P (Fin r)).det.compLinearMap (LinearMap.pi (K.φ k)))).comp eK.symm.toLinearMap
  let ζ : Fin K.size → T.Z.carrier →ₗ[P] P := fun k =>
    (TensorProduct.lift ((LinearMap.mul P P).compl₁₂ (η k) (ψ k))).comp eZ.symm.toLinearMap
  have hξ : ∀ k j v y, ξ k j (T.β v y) = K.φ k j v * ψ k y := fun k j v y => by
    simp [ξ, hX]
  have hη : ∀ k v, η k (S.α v) = Matrix.det (Matrix.of fun i j => K.φ k i (v j)) := fun k v => by
    simp only [η, LinearMap.comp_apply, LinearEquiv.coe_coe, hK,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.compLinearMap_apply,
      Pi.basisFun_det_apply]
    rw [← Matrix.det_transpose]
    rfl
  have hζ : ∀ k z y, ζ k (T.γ z y) = η k z * ψ k y := fun k z y => by
    simp [ζ, hZ]
  have hsK : ∀ k z, (K.f k : P) ^ r • z = η k z • S.α (K.e k) := by
    intro k z
    suffices h : ((K.f k : P) ^ r • LinearMap.id).comp (exteriorPower.alternatingMapLinearEquiv S.α)
        = ((LinearMap.toSpanSingleton P _ (S.α (K.e k))).comp (η k)).comp
          (exteriorPower.alternatingMapLinearEquiv S.α) by
      obtain ⟨w, rfl⟩ := hα.2 z
      exact LinearMap.congr_fun h w
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      LinearMap.toSpanSingleton_apply, hη]
    let lc := Fintype.linearCombination P (K.e k)
    have e : S.α (fun j => (K.f k : P) • v j) = (K.f k : P) ^ r • S.α v := by
      rw [show S.α (fun j => (K.f k : P) • v j) =
        (∏ _j : Fin r, (K.f k : P)) • S.α v from S.α.toMultilinearMap.map_smul_univ _ v]
      simp
    rw [← e, show (fun j => (K.f k : P) • v j) = fun j => lc fun i => K.φ k i (v j) from
      funext fun j => by simp [lc, Fintype.linearCombination_apply, K.smul_eq]]
    refine (alternatingMap_pi_apply (S.α.compLinearMap lc) fun j i => K.φ k i (v j)).trans ?_
    refine congrArg (_ • ·) ?_
    show S.α (fun j => lc (Pi.single j 1)) = _
    refine congrArg S.α (funext fun j => ?_)
    simp [lc, Fintype.linearCombination_apply_single]
  refine ⟨⟨K, l, hl, ψ, hψ, hψl, hY, ξ, hξ, fun k x => ?_, η, hη, hsK, ζ, hζ, fun k z => ?_⟩⟩
  · obtain ⟨w, rfl⟩ := hβ.2 x
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul v y =>
      rw [TensorProduct.lift.tmul, sq, mul_smul, ← LinearMap.map_smul, ← LinearMap.map_smul₂,
        K.smul_eq, hY, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hξ, LinearMap.map_smul₂, LinearMap.map_smul, smul_smul]
    | add a b ha hb => simp only [map_add, smul_add, ha, hb, add_smul, Finset.sum_add_distrib]
  · obtain ⟨w, rfl⟩ := hγ.2 z
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul v y =>
      rw [TensorProduct.lift.tmul, pow_succ, mul_smul, ← LinearMap.map_smul,
        ← LinearMap.map_smul₂, hsK, hY, hζ, LinearMap.map_smul₂, LinearMap.map_smul, smul_smul]
    | add a b ha hb => simp only [map_add, smul_add, ha, hb, add_smul]

end DetCohomology.Weil
