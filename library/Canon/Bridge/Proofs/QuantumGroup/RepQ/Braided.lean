/-
The functor from `Rep_q^fd(G)` to integral representations is braided.
-/
import Canon.Bridge.Proofs.QuantumGroup.RepQ.Equivalence
import Canon.Bridge.Proofs.QuantumGroup.RepQ.Monoidal
import Canon.QuantumGroup.LusztigRepBraiding
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.StandardBraiding

/-!
# The functor to integral representations is braided

Both braidings are fixed by their values `v ⊗ w ↦ q^B (x, y) • w ⊗ v` on highest weight vectors
`v`.  The parameter is transcendental, so a vector killed by the first divided powers of the
`E i` is killed by all of them.

## Main definition

* `QuantumGroup.FreeLusztigRep.toRepQFd.braided`
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal
open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace QuantumGroup

namespace FreeLusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ}
  {σ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]} [RingHomInvPair σ σ] {d : ℕ}
  (hq : Units.map (σ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) q = Canon.rootVariable ^ d) (hd : 0 < d)
  {J X : Type} [AddCommGroup X] (eI : J ≃ I) (eX : X ≃+ Λ)

include hq hd in
/-- A vector killed by the first divided powers of `E i` is killed by all divided powers. -/
theorem rho_E_eq_zero_of_one (V : FreeLusztigRep G ℤ[T;T⁻¹] q) {i : I} {v : V.obj.V}
    (hv : V.obj.ρ (RestrictedUq.E G.latticeDatum ℤ[T;T⁻¹] q i 1) v = 0) {n : ℕ} (hn : n ≠ 0) :
    V.obj.ρ (RestrictedUq.E G.latticeDatum ℤ[T;T⁻¹] q i n) v = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h := LinearMap.congr_fun
    (congrArg V.obj.ρ (RestrictedUq.E_one_pow G.latticeDatum ℤ[T;T⁻¹] q i (m + 1))) v
  rw [map_pow, map_smul, pow_succ, Module.End.mul_apply, hv, map_zero, LinearMap.smul_apply] at h
  exact (smul_eq_zero.1 h.symm).resolve_left (qFactorial_ne_zero_parameter hq hd i _)

namespace toRepQFd

variable {b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ} {D : RibbonDatum G ℤ[T;T⁻¹] q}
  (hb : ∀ x y, Units.map (σ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (D.bicharacter (eX x) (eX y)) =
    Canon.rootVariable ^ b x y)
  [BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q)]
  [BraidedCategory (Canon.RepQFd (G.otherRootDatum eI eX) d)]

include hd hb in
/-- The functor carries a braiding with the values of `q^B` on highest weight vectors to the
standard braiding. -/
theorem μ_map_braiding (hD : IsRMatrixBraiding D)
    (hW : Canon.RepQFd.IsStandardBraiding (R := G.otherRootDatum eI eX) (d := d) b)
    (V W : FreeLusztigRep G ℤ[T;T⁻¹] q) :
    letI := monoidal (G := G) hq eI eX
    μ (toRepQFd hq eI eX) V W ≫ (toRepQFd hq eI eX).map (β_ V W).hom =
      (β_ ((toRepQFd hq eI eX).obj V) ((toRepQFd hq eI eX).obj W)).hom ≫
        μ (toRepQFd hq eI eX) W V := by
  refine Canon.RepQFd.hom_ext_highest (G.isReductive_otherRootDatum eI eX).finiteType hd ?_
  rintro x y _ ⟨v, hv, rfl⟩ hE _ ⟨w, hw, rfl⟩
  have hE' : ∀ (i : I) (n : ℕ), n ≠ 0 →
      V.obj.ρ (RestrictedUq.E G.latticeDatum ℤ[T;T⁻¹] q i n) v = 0 := fun i n hn => by
    refine rho_E_eq_zero_of_one hq hd V ?_ hn
    have h : twistEnd σ (V.obj.ρ (RestrictedUq.E G.latticeDatum ℤ[T;T⁻¹] q (eI (eI.symm i)) 1))
        (toTwisted σ V.obj.V v) = 0 := hE (eI.symm i)
    rw [twistEnd_apply, eI.apply_symm_apply] at h
    exact (LinearEquiv.map_eq_zero_iff _).1 h
  have hours := hD V W (eX x) (eX y) v w hv hw hE'
  have htheirs := hW.braiding_tmul ((toRepQFd hq eI eX).obj V) ((toRepQFd hq eI eX).obj W) x y
    _ ⟨v, hv, rfl⟩ hE _ ⟨w, hw, rfl⟩
  show ((toRepQFd hq eI eX).map (β_ V W).hom).hom.toLinearMap
      (twistedTensorEquiv σ V.obj.V W.obj.V
        (toTwisted σ V.obj.V v ⊗ₜ[ℤ[T;T⁻¹]] toTwisted σ W.obj.V w)) =
    twistedTensorEquiv σ W.obj.V V.obj.V
      ((β_ ((toRepQFd hq eI eX).obj V) ((toRepQFd hq eI eX).obj W)).hom.hom.toLinearMap
        (toTwisted σ V.obj.V v ⊗ₜ[ℤ[T;T⁻¹]] toTwisted σ W.obj.V w))
  rw [twistedTensorEquiv_tmul]
  refine (toRepQFd_map_apply hq eI eX _ _).trans ?_
  refine (congrArg _ hours).trans ?_
  refine (map_smulₛₗ _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg _ htheirs).symm
  refine Eq.trans ?_ (map_smul _ _ _).symm
  exact congrArg₂ (· • ·) (Units.ext_iff.1 (hb x y))
    (twistedTensorEquiv_tmul σ W.obj.V V.obj.V w v).symm

include hd hb in
/-- The functor to integral representations is braided. -/
@[instance_reducible]
def braided (hD : IsRMatrixBraiding D)
    (hW : Canon.RepQFd.IsStandardBraiding (R := G.otherRootDatum eI eX) (d := d) b) :
    (toRepQFd (G := G) hq eI eX).Braided :=
  letI := monoidal (G := G) hq eI eX
  { braided := μ_map_braiding hq hd eI eX hb hD hW }

end toRepQFd

end FreeLusztigRep

end QuantumGroup

end
