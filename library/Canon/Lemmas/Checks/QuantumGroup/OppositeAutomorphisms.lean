/-
Automorphisms of a quantum group and the opposite comultiplication.
-/
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.QuantumGroup.DiagramTwist

/-!
# Automorphisms of the Hopf algebra `U_q(𝔤)`

An automorphism of an algebra that commutes with the comultiplication commutes with the counit
(`counit_apply_of_comul`), and with the antipode of a Hopf algebra (`Hopf.bialgHom_antipode`).  For
`U_q(𝔤)` it is the same to commute with the comultiplication or with the opposite one.
-/

open scoped TensorProduct

namespace Checks.QuantumGroup

open _root_.QuantumGroup Uq Coalgebra

/-- An automorphism of the algebra that commutes with the comultiplication commutes with the
counit. -/
theorem counit_apply_of_comul {k A : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A]
    (φ : A ≃ₐ[k] A)
    (h : ∀ a, comul (R := k) (φ a) =
      Algebra.TensorProduct.map (φ : A →ₐ[k] A) (φ : A →ₐ[k] A) (comul (R := k) a))
    (a : A) : counit (R := k) (φ a) = counit (R := k) a := by
  have r := ℛ k a
  have hr : comul (R := k) (φ a) = ∑ i ∈ r.index, φ (r.left i) ⊗ₜ[k] φ (r.right i) := by
    rw [h, ← r.eq, map_sum]
    rfl
  have h1 : ∑ i ∈ r.index, counit (R := k) (φ (r.left i)) • r.right i = a := by
    refine φ.injective ?_
    have := congrArg (TensorProduct.lid k A) (rTensor_counit_comul (R := k) (φ a))
    rw [hr, map_sum, map_sum, TensorProduct.lid_tmul, one_smul] at this
    simpa using this
  have h2 : ∑ i ∈ r.index, counit (R := k) (r.right i) • r.left i = a := by
    have := congrArg (TensorProduct.rid k A) (lTensor_counit_comul (R := k) a)
    rw [← r.eq, map_sum, map_sum, TensorProduct.rid_tmul, one_smul] at this
    simpa using this
  calc counit (R := k) (φ a)
      = ∑ i ∈ r.index, counit (R := k) (r.right i) * counit (R := k) (φ (r.left i)) := by
        conv_lhs => rw [← h2]
        simp
    _ = counit (R := k) a := by
        conv_rhs => rw [← h1]
        simp [mul_comm]

/-- **The opposite comultiplication has the same automorphisms.**  An automorphism of the algebra
`U_q(𝔤)` commutes with the opposite comultiplication exactly when it is one of the bialgebra. -/
theorem exists_bialgEquiv_iff {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
    (φ : Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C)) :
    (∃ ψ : Uq k q (RootDatum.rootLattice C) ≃ₐc[k] Uq k q (RootDatum.rootLattice C),
      ∀ u, ψ u = φ u) ↔
      ∀ u, comulOp k q (RootDatum.rootLattice C) (φ u) =
        Algebra.TensorProduct.map
          (φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
          (φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C))
          (comulOp k q (RootDatum.rootLattice C) u) := by
  set f : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C) := ↑φ
  constructor
  · rintro ⟨ψ, hψ⟩ u
    have e : (ψ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)) = f :=
      AlgHom.ext hψ
    have h := comulOp_comp_of_comul ψ
    rw [e] at h
    exact DFunLike.congr_fun h u
  · intro h
    have hflip (w) : TensorProduct.comm k _ _ (comulOp k q (RootDatum.rootLattice C) w) =
        comul (R := k) w := by
      have := DFunLike.congr_fun (comulOp_eq (k := k) (q := q) (R := RootDatum.rootLattice C)) w
      exact (congrArg (TensorProduct.comm k _ _) this).trans (TensorProduct.comm_comm _ _ _ _)
    have hcomm (x) : TensorProduct.comm k _ _ (Algebra.TensorProduct.map f f x) =
        Algebra.TensorProduct.map f f (TensorProduct.comm k _ _ x) := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => rfl
    have hc (u) : comul (R := k) (φ u) = Algebra.TensorProduct.map f f (comul (R := k) u) := by
      rw [← hflip, h, hcomm, hflip]
    exact ⟨BialgEquiv.ofAlgEquiv φ (AlgHom.ext (counit_apply_of_comul φ hc))
      (AlgHom.ext fun u => (hc u).symm), fun _ => rfl⟩

end Checks.QuantumGroup
