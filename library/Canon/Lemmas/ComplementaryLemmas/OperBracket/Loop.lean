import Canon.Lemmas.ComplementaryLemmas.GelfandDickey.OperSpace

/-!
The operator `∇ = d/dt + ad η` on a loop algebra: it is a derivation of the bracket and skew for the
residue form, and it maps `𝔫((t))` to `𝔟((t))` for an oper `d + η dt`.
-/

noncomputable section

open scoped TensorProduct

namespace ComplementaryLemmas.OperBracket

open LieAlgebra GelfandDickey

variable {k g : Type*} [Field k] [LieRing g] [LieAlgebra k g] {Φ : LinearMap.BilinForm k g}

/-- The operator `∇ = d/dt + ad η` on `𝔤((t))` of the connection `d + η dt`. -/
def connection (η : formalLoopAlgebra k g) : formalLoopAlgebra k g →ₗ[k] formalLoopAlgebra k g :=
  loopDeriv k g + (ad k (formalLoopAlgebra k g) η : formalLoopAlgebra k g →ₗ[k] formalLoopAlgebra k g)

attribute [local instance 2000] LieRingModule.toBracket

theorem lie_tmul_tmul (f h : LaurentSeries k) (x y : g) :
    ⁅f ⊗ₜ[k] x, h ⊗ₜ[k] y⁆ = (f * h) ⊗ₜ[k] ⁅x, y⁆ := rfl

theorem connection_apply (η u : formalLoopAlgebra k g) :
    connection η u = loopDeriv k g u + ⁅η, u⁆ := rfl

/-- `∇` is a derivation of the bracket. -/
theorem connection_lie (η u v : formalLoopAlgebra k g) :
    connection η ⁅u, v⁆ = ⁅u, connection η v⁆ - ⁅v, connection η u⁆ := by
  have h : loopDeriv k g ⁅u, v⁆ = ⁅loopDeriv k g u, v⁆ + ⁅u, loopDeriv k g v⁆ := loopDeriv_lie u v
  simp only [connection_apply, h, lie_add, leibniz_lie η u v]
  rw [← lie_skew (loopDeriv k g u) v, ← lie_skew ⁅η, u⁆ v]
  abel

/-- `∇` is skew for the residue pairing. -/
theorem res_connection (hΦ : Φ.lieInvariant g) (η u v : formalLoopAlgebra k g) :
    loopResidueForm k Φ (connection η u) v = -loopResidueForm k Φ u (connection η v) := by
  have h : loopResidueForm k Φ ⁅u, η⁆ v = loopResidueForm k Φ u ⁅η, v⁆ := loopResidueForm_lie hΦ u η v
  rw [connection_apply, connection_apply, map_add, map_add, LinearMap.add_apply,
    loopResidueForm_loopDeriv, ← lie_skew, map_neg, LinearMap.neg_apply, h, neg_add]

/-- On the level set of a character `(p, ·)` of an isotropic subalgebra `𝔫`, the operator `∇` maps
`𝔫((t))` to its orthogonal complement. -/
theorem connection_mem {n : LieSubalgebra k g} {p : g} (hn : ∀ x ∈ n, ∀ y ∈ n, Φ x y = 0)
    (hΦ : Φ.lieInvariant g) (hp : ∀ x ∈ n, ∀ y ∈ n, Φ ⁅x, y⁆ p = 0) {η : formalLoopAlgebra k g}
    (hη : η ∈ operLevelSet k Φ n p) {u : formalLoopAlgebra k g}
    (hu : u ∈ loopSubmodule n.toSubmodule) :
    connection η u ∈ loopSubmodule (Φ.orthogonal n.toSubmodule) :=
  mem_loopSubmodule_orthogonal.2 fun z hz => by
    have hu' : loopDeriv k g u ∈ loopSubmodule n.toSubmodule := mem_loopSubmodule.2 fun i => by
      rw [loopCoeff_loopDeriv]
      exact Submodule.smul_mem _ _ (mem_loopSubmodule.1 hu _)
    have h : loopResidueForm k Φ z ⁅u, η⁆ = 0 :=
      (loopResidueForm_lie hΦ z u η).symm.trans (loopResidueForm_lie_eq_zero hp hη hz hu)
    rw [connection_apply, map_add, loopResidueForm_eq_zero_of_orthogonal hn hz hu', zero_add,
      ← lie_skew, map_neg, h, neg_zero]

/-- The element `u` of `𝔤((t))` is the function `η ↦ Res(u, η)` of the connection `d + η dt`. -/
theorem connectionEval_ι (u η : formalLoopAlgebra k g) :
    connectionEval k Φ (SymmetricAlgebra.ι k _ u) η = loopResidueForm k Φ u η := by
  rw [connectionEval, SymmetricAlgebra.lift_ι_apply]
  rfl

end ComplementaryLemmas.OperBracket
