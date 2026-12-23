import Canon.AlgebraicGeometry.AbelianVariety.Polarization
import Canon.Lemmas.ComplementaryLemmas.RationalHomology.Torsion
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Nondegenerate

/-!
# The rational homology of a complex abelian variety and its Tate module

The points of order `n` of a complex abelian variety `A` are the points `exp(λ/n)` with `λ` in the
kernel `H₁(A, ℤ)` of the exponential map. So `T_f A` is `H₁(A, ℤ) ⊗ Ẑ` and `V_f A` is
`H₁(A, ℚ) ⊗ 𝔸_f`.

## Main definitions and results

* `ComplementaryLemmas.RationalHomology.periodEquiv`: the isomorphism of `V_f A` with `H₁(A, ℚ) ⊗ 𝔸_f`.
* `ComplementaryLemmas.RationalHomology.periodEquiv_baseChange`: it extends the map `H₁(A, ℚ) → V_f A`.
* `ComplementaryLemmas.RationalHomology.periodEquiv_mem_iff`: it maps `T_f A` onto `H₁(A, ℤ) ⊗ Ẑ`.
* `ComplementaryLemmas.RationalHomology.continuous_periodEquiv`: it is continuous on `T_f A`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open IsDedekindDomain FiniteAdeleRing
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.RationalHomology

variable {A : Over (Spec (.of ℂ))} [GrpObj A] [IsCommMonObj A] [IsAbelianVariety A]
  (E : ExponentialUniformization A)

theorem exists_basis : ∃ r, Nonempty (Module.Basis (Fin r) ℤ E.torus.L) := by
  obtain ⟨⟨r, e, he, hL⟩, -⟩ := E.isFull
  exact ⟨r, ⟨(Module.Basis.span (he.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ hL)⟩⟩

theorem periodTateMap_apply (n : ℕ+) (v : E.Lie) (hv : v ∈ E.exp.ker) :
    (periodTateMap E ⟨v, hv⟩).toMul.1 n =
      toUnit (geometricPointOver ℂ) ≫ (E.exp ((n : ℂ)⁻¹ • v)).toMul :=
  rfl

/-- The points of order `n` are the points `exp(λ/n)` with `λ ∈ H₁(A, ℤ)`. -/
theorem isTorsionMap_periodTateMap : IsTorsionMap (periodTateMap E) := by
  have := WeilPairing.isIso_toUnit_geometricPointOver ℂ
  let u := toUnit (geometricPointOver ℂ)
  have hn (n : ℕ+) : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.ne_zero
  refine ⟨fun x => Iff.rfl, fun n l hl => ?_, fun n x hx => ?_⟩
  · obtain ⟨v, hv⟩ := l
    have hl' : E.exp ((n : ℂ)⁻¹ • (v : E.Lie)) = 0 := Additive.toMul.injective
      ((cancel_epi u).1 ((periodTateMap_apply E n v hv).symm.trans (hl.trans (comp_one u).symm)))
    refine ⟨⟨(n : ℂ)⁻¹ • (v : E.Lie), hl'⟩, Subtype.ext ?_⟩
    change (v : E.Lie) = ((n : ℕ) : ℤ) • ((n : ℂ)⁻¹ • (v : E.Lie))
    rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (hn n)]
  · obtain ⟨v, hv⟩ := E.exp_surjective (.ofMul (inv u ≫ x))
    have hv' : E.exp ((n : ℂ) • v) = 0 := by
      rw [Nat.cast_smul_eq_nsmul, map_nsmul, hv, ← ofMul_pow, ← comp_pow, hx, comp_one, ofMul_one]
    refine ⟨⟨(n : ℂ) • v, hv'⟩, (periodTateMap_apply E n _ hv').trans ?_⟩
    rw [inv_smul_smul₀ (hn n), hv]
    exact IsIso.hom_inv_id_assoc _ _

/-- **`V_f A = H₁(A, ℚ) ⊗ 𝔸_f`.** -/
def periodEquiv : rationalAdelicTateModule A ≃ₗ[ℚ] 𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] (ℚ ⊗[ℤ] E.torus.L) :=
  torsionEquiv (exists_basis E).choose_spec.some (isTorsionMap_periodTateMap E)

/-- The isomorphism does not depend on the basis. -/
theorem periodEquiv_eq {I : Type*} [Finite I] (b : Module.Basis I ℤ E.torus.L) :
    periodEquiv E = torsionEquiv b (isTorsionMap_periodTateMap E) :=
  torsionEquiv_eq _ _ b

/-- The isomorphism extends the map `H₁(A, ℚ) → V_f A`. -/
theorem periodEquiv_baseChange (x : ℚ ⊗[ℤ] E.torus.L) :
    periodEquiv E ((periodTateMap E).toIntLinearMap.baseChange ℚ x) = 1 ⊗ₜ x :=
  torsionEquiv_baseChange _ _ x

/-- It maps `T_f A` onto `H₁(A, ℤ) ⊗ Ẑ`. -/
theorem periodEquiv_mem_iff (x : rationalAdelicTateModule A) : (∃ t, 1 ⊗ₜ t = x) ↔
    periodEquiv E x ∈ profiniteLattice E.torus.L :=
  torsionEquiv_mem_iff _ _ x

/-- It maps a point of `T_f A` whose component of order `n` is `exp(λ/n)` to the class of `λ`. -/
theorem exists_periodEquiv_eq_iff (t : adelicTateModule A) (n : ℕ+) (l : E.torus.L) :
    (∃ s ∈ profiniteLattice E.torus.L,
      periodEquiv E (1 ⊗ₜ .ofMul t) = 1 ⊗ₜ (1 ⊗ₜ l) + (n : ℕ) • s) ↔
        t.1 n = (periodTateMap E l).toMul.1 n :=
  exists_torsionEquiv_eq_iff _ _ t n l

/-- It is continuous on `T_f A`. -/
theorem continuous_periodEquiv :
    @Continuous _ _ _ (moduleTopology 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] (ℚ ⊗[ℤ] E.torus.L)))
      fun t : adelicTateModule A => periodEquiv E (1 ⊗ₜ .ofMul t) := by
  refine continuous_torsionEquiv _ _ fun n t => ?_
  let : TopologicalSpace (geometricPointOver ℂ ⟶ A) := ⊥
  have : DiscreteTopology (geometricPointOver ℂ ⟶ A) := ⟨rfl⟩
  have h : Continuous fun x : ℕ+ → (geometricPointOver ℂ ⟶ A) => x n := continuous_apply n
  exact (isOpen_induced ((isOpen_discrete {t.1 n}).preimage h)).mem_nhds rfl

end ComplementaryLemmas.RationalHomology
