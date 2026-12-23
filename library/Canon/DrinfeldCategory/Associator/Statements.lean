import Canon.DrinfeldCategory.Associator

/-!
# Drinfeld's quantization of quasitriangular Lie quasi-bialgebras: statement
-/

universe u

open scoped TensorProduct

/-- **Drinfeld's quantization theorem.**  Let `k` be a field of characteristic zero and `g` a
Lie algebra over `k` with a symmetric invariant tensor `t`.  Then `(g, t)` has a Drinfeld
associator `Φ`.  Any two Drinfeld associators `Φ`, `Φ'` of `(g, t)`, in particular when `g` is
reductive, are related by twisting: `Φ' = F₂₃ · (id ⊗ Δ)(F) · Φ · (Δ ⊗ id)(F)⁻¹ · F₁₂⁻¹` for an
invertible invariant series `F` in `U(g)^{⊗ 2}[[ℏ]]` with constant term `1`.  There is a
universal formula whose values are Drinfeld associators for all Lie algebras with a symmetric
invariant tensor, and for every Lie algebra the values of two such universal formulas are
related by twisting by the value of a universal formula.

Catalogue: qt-thm-drinfeld-s-quantization-of-quasitriangular-lie-quasi-bialgeb

First proved or stated (we believe): Drinfeld (1989), Quasi-Hopf algebras; Drinfeld (1990), On quasitriangular quasi-Hopf algebras and a group closely connected with Gal(Q̄/Q).
See more: egno-tensor-categories p.285

Convention: uniqueness is for every (g, t), as printed, containing reductive g and universal formulas: in characteristic zero symmetrisation S(g) ≅ U(g) is g-equivariant, so invariants commute with cobar cohomology; a universal associator is a formula whose value at every (g, t) is one. -/
theorem LieAlgebra.exists_isDrinfeldAssociator_unique_up_to_twist
    (k : Type u) [Field k] [CharZero k] (g : Type u) [LieRing g] [LieAlgebra k g]
    (t : g ⊗[k] g) (ht : LieAlgebra.IsSymmInvariantTensor k t) :
    (∃ Φ, LieAlgebra.IsDrinfeldAssociator k g t Φ) ∧
    (∀ Φ Φ', LieAlgebra.IsDrinfeldAssociator k g t Φ →
      LieAlgebra.IsDrinfeldAssociator k g t Φ' →
      ∃ F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
        (∀ n, PowerSeries.coeff n
            (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈
          UniversalEnvelopingAlgebra.invariants k g 2) ∧
        PowerSeries.coeff 0
          (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 ∧
        Φ' = UniversalEnvelopingAlgebra.twistedAssociator k g F⁻¹ Φ) ∧
    (∃ Ψ : LieAlgebra.UniversalFormula k 3,
      ∀ (g' : Type u) [LieRing g'] [LieAlgebra k g'] (t' : g' ⊗[k] g'),
        LieAlgebra.IsSymmInvariantTensor k t' →
        LieAlgebra.IsDrinfeldAssociator k g' t' (Ψ.value g' t')) ∧
    (∀ Ψ Ψ' : LieAlgebra.UniversalFormula k 3,
      (∀ (g' : Type u) [LieRing g'] [LieAlgebra k g'] (t' : g' ⊗[k] g'),
        LieAlgebra.IsSymmInvariantTensor k t' →
        LieAlgebra.IsDrinfeldAssociator k g' t' (Ψ.value g' t') ∧
          LieAlgebra.IsDrinfeldAssociator k g' t' (Ψ'.value g' t')) →
      ∃ Ξ : LieAlgebra.UniversalFormula k 2,
        ∀ (g' : Type u) [LieRing g'] [LieAlgebra k g'] (t' : g' ⊗[k] g'),
          LieAlgebra.IsSymmInvariantTensor k t' →
          ∃ F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g'))ˣ,
            (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g')) =
              Ξ.value g' t' ∧
            (∀ n, PowerSeries.coeff n (Ξ.value g' t') ∈
              UniversalEnvelopingAlgebra.invariants k g' 2) ∧
            PowerSeries.coeff 0 (Ξ.value g' t') = 1 ∧
            Ψ'.value g' t' =
              UniversalEnvelopingAlgebra.twistedAssociator k g' F⁻¹ (Ψ.value g' t')) :=
  sorry
