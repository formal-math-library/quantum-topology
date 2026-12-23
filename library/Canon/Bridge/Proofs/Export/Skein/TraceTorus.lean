import Canon.Bridge.Proofs.Export.Skein.EdgeFormGluing

/-!
# The Chekhov–Fock algebras of gluing data and of a labelling at one parameter

For gluing data with the same sides as a labelling, the two Chekhov–Fock algebras with the same
parameter are isomorphic, monomials going to monomials, so coordinates in the monomial bases
correspond.

## Main results

* `Export.exists_chekhovFockMap`: the homomorphism, with its coordinates.
-/

noncomputable section

namespace Export

/-- The Chekhov–Fock algebra of gluing data maps to that of the labelling at the same parameter,
monomials going to monomials and coordinates to coordinates. -/
theorem exists_chekhovFockMap {E F E' F' : Type*} [Fintype E] [Fintype F] [Fintype F']
    {R : Type*} [CommRing R] (G : Canon.TriangleGluing E F) {side : F' → Fin 3 → E'}
    (eE : E ≃ E') (eF : F ≃ F') (h : ∀ f k, eE (G.side f k) = side (eF f) k) (v : Rˣ) :
    ∃ θ : G.ChekhovFockAlgebra v →ₐ[R] Skein.ChekhovFock R v side,
      (∀ a, θ (Canon.BasedQuantumTorus.monomial v _ a) =
        Skein.ChekhovFock.monomial v side (a ∘ eE.symm)) ∧
      ∀ (x : G.ChekhovFockAlgebra v) (y : E' → ℤ),
        (Skein.QuantumTorus.basis v (Surface.edgeForm side)).repr (θ x) y =
          (Canon.BasedQuantumTorus.basis v G.skewAdjacency).repr x (y ∘ eE) := by
  let f : (E → ℤ) → Skein.QuantumTorus R v (Surface.edgeForm side) := fun a =>
    Skein.QuantumTorus.e v (Surface.edgeForm side) (a ∘ eE.symm)
  let g := Canon.BasedQuantumTorus.lift (u := v) (L := G.skewAdjacency) f
    (by simp only [f, show (0 : E → ℤ) ∘ eE.symm = 0 from rfl, Skein.QuantumTorus.e_zero])
    fun a b => by
      simp only [f]
      rw [Skein.QuantumTorus.e_mul_e, edgeForm_eq_dotProduct_skewAdjacency G eE eF h]
      rfl
  let θ : G.ChekhovFockAlgebra v →ₐ[R] Skein.ChekhovFock R v side := g
  have hθ : ∀ a, θ (Canon.BasedQuantumTorus.monomial v _ a) =
      Skein.QuantumTorus.e v (Surface.edgeForm side) (a ∘ eE.symm) := fun a =>
    Canon.BasedQuantumTorus.lift_monomial f _ _ a
  refine ⟨θ, fun a => by rw [hθ, Skein.ChekhovFock.monomial_eq_e], fun x y => ?_⟩
  classical
  set B := Canon.BasedQuantumTorus.basis v G.skewAdjacency with hB
  set B' := Skein.QuantumTorus.basis v (Surface.edgeForm side) with hB'
  have hy : y = (y ∘ eE) ∘ eE.symm := funext fun j => by simp
  conv_lhs => rw [hy]
  generalize y ∘ eE = b
  induction x using B.repr.symm.surjective.forall.2 with
  | _ l => ?_
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add l l' hl hl' =>
    simp only [map_add, Finsupp.coe_add, Pi.add_apply] at hl hl' ⊢
    rw [hl, hl']
  | single a r =>
    rw [Module.Basis.repr_symm_single, map_smul, Canon.BasedQuantumTorus.basis_apply, hθ,
      ← Skein.QuantumTorus.basis_apply, ← Canon.BasedQuantumTorus.basis_apply]
    simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      hB, hB', smul_eq_mul]
    exact congrArg (r * ·) (if_congr
      (⟨fun e => funext fun i => by simpa using congrFun e (eE i),
        fun e => congrArg (· ∘ eE.symm) e⟩) rfl rfl)

end Export

end
