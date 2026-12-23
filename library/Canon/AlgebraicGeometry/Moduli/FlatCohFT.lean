/-
Cohomological field theories with flat unit on the Deligne–Mumford spaces.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Integral
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT

/-!
# Cohomological field theories with flat unit

A cohomological field theory with flat unit assigns to `n` vectors a class on the moduli space
`M̄_{g,n}` of stable curves, compatibly with relabelling, gluing and forgetting a point that carries
the unit.

## Main definitions

* `FlatCohFT η one`: the theories on a space with pairing `η` and unit `one`.
* `FlatCohFT.mul`, `FlatCohFT.IsSemisimple`: the quantum product, and when it is that of
  `ℂ^{dim V}`.
* `FlatCohFT.degreeZero`: the underlying topological field theory.
* `FlatCohFT.IsHomogeneous`: homogeneity for an Euler field.
-/

open DirectSum AlgebraicTopology

noncomputable section

namespace FurtherTheory

open StableNodalCurve (Moduli)
open DeligneMumford

/-- A **cohomological field theory with flat unit** on `(V, η, 1)`: multilinear maps
`Ω_{g,n} : V^{⊗n} → H^*(M̄_{g,n}; ℂ)` which are equivariant under relabelling, whose pullbacks by
the gluing maps are the classes of the pieces with the glued slots contracted by `η⁻¹`, with
`Ω_{g,n+1}(v, 1) = φ^*Ω_{g,n}(v)` for the forgetful map `φ` and `Ω_{0,3}(u, w, 1) = η(u, w)`.  The
pairing `η` is symmetric and nondegenerate.

See more: teleman-five-lectures-tft p.5 ; teleman-structure-2d-semi p.19
Convention: `V` is ungraded, odd classes are allowed, `η⁻¹` is a basis and its dual basis. For unstable `(g, n)` there is no curve and so no class. -/
structure FlatCohFT {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (η : LinearMap.BilinForm ℂ V) (one : V) where
  isSymm : η.IsSymm
  nondegenerate : η.Nondegenerate
  /-- The classes `Ω_{g,n}`. -/
  omega (g n : ℕ) : MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (Moduli g n))
  omega_relabel {g n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → V) :
    ComplexCohomology.pullback (gluing.relabel σ).hom (omega g n v) = omega g n (v ∘ σ)
  omega_glueSep {g n g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) {r : ℕ}
      (b : Module.Basis (Fin r) ℂ V) (v : Fin n → V) :
    ComplexCohomology.pullback (gluing.glueSep h h').hom (omega g n v) =
      ∑ i, ComplexCohomology.pullback
          (ContinuousMap.fst : C(Moduli g₁ (n₁ + 1) × Moduli g₂ (n₂ + 1), Moduli g₁ (n₁ + 1)))
          (omega g₁ (n₁ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.castAdd n₂ a))) (b i))) *
        ComplexCohomology.pullback
          (ContinuousMap.snd : C(Moduli g₁ (n₁ + 1) × Moduli g₂ (n₂ + 1), Moduli g₂ (n₂ + 1)))
          (omega g₂ (n₂ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.natAdd n₁ a)))
            (η.dualBasis nondegenerate b i)))
  omega_glueNonsep {g g' n : ℕ} (h : g' + 1 = g) {r : ℕ} (b : Module.Basis (Fin r) ℂ V)
      (v : Fin n → V) :
    ComplexCohomology.pullback (gluing.glueNonsep h).hom (omega g n v) =
      ∑ i, omega g' (n + 2) (Fin.snoc (Fin.snoc v (b i)) (η.dualBasis nondegenerate b i))
  omega_forget {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V) :
    omega g (n + 1) (Fin.snoc v one) = ComplexCohomology.pullback (forget h) (omega g n v)
  omega_three (u w : V) : omega 0 3 ![u, w, one] = η u w • 1

namespace FlatCohFT

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {η : LinearMap.BilinForm ℂ V} {one : V} (F : FlatCohFT η one)

/-- The **quantum product** of the theory: `u · w` is the vector with
`η(u · w, x) = ∫ Ω_{0,3}(u, w, x)` for every `x`, where the integral is over the point `M̄_{0,3}`.

See more: teleman-five-lectures-tft p.6 -/
def mul (u w : V) : V :=
  (η.toDual F.nondegenerate).symm
    (((integral 0 3).compMultilinearMap (F.omega 0 3)).toLinearMap ![u, w, 0] (Fin.last 2))

/-- The theory is **semisimple**: with its quantum product `V` is isomorphic as an algebra to
`ℂ^{dim V}` with the componentwise product.

See more: teleman-five-lectures-tft p.6 ; teleman-structure-2d-semi p.3 -/
def IsSemisimple : Prop :=
  ∃ e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ), ∀ u w, e (F.mul u w) = e u * e w

/-- The **underlying topological field theory** of a cohomological field theory: its classes of
degree zero, which again form a theory with the same pairing and flat unit.

See more: teleman-five-lectures-tft p.5 -/
def degreeZero : FlatCohFT η one where
  isSymm := F.isSymm
  nondegenerate := F.nondegenerate
  omega g n := (ComplexCohomology.degreeZero (Moduli g n)).compMultilinearMap (F.omega g n)
  omega_relabel σ v := by
    simp only [LinearMap.compMultilinearMap_apply, ← ComplexCohomology.degreeZero_pullback,
      F.omega_relabel σ v]
  omega_glueSep h h' r b v := by
    simp only [LinearMap.compMultilinearMap_apply]
    rw [← ComplexCohomology.degreeZero_pullback, F.omega_glueSep h h' b v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ComplexCohomology.degreeZero_mul, ComplexCohomology.degreeZero_pullback,
      ComplexCohomology.degreeZero_pullback]
  omega_glueNonsep h r b v := by
    simp only [LinearMap.compMultilinearMap_apply]
    rw [← ComplexCohomology.degreeZero_pullback, F.omega_glueNonsep h b v, map_sum]
  omega_forget h v := by
    simp only [LinearMap.compMultilinearMap_apply, F.omega_forget h v,
      ComplexCohomology.degreeZero_pullback]
  omega_three u w := by
    simp only [LinearMap.compMultilinearMap_apply, F.omega_three u w, map_smul,
      ComplexCohomology.degreeZero_one]

/-- The theory is **homogeneous** of weight `δ` for an Euler field with value `r` and action `μ`
on vectors.  For stable `(g, n)` and all vectors `Deg Ω_{g,n}(v) + φ_*Ω_{g,n+1}(v, r)` equals
`(g - 1)δ Ω_{g,n}(v)` plus the sum over `i` of `Ω_{g,n}(v_1, …, μ v_i, …, v_n)`, where `Deg` is half
the degree and `φ` forgets the last point.  For eigenvectors `μ v_i = q_i v_i` the right hand side
is `((g - 1)δ + q_1 + … + q_n) Ω_{g,n}(v)`.

See more: teleman-structure-2d-semi p.33
Convention: the data at one base point are the Euler field's value `r`, any vector, and its action `μ = L⁺`, any endomorphism, so neither constrains the other; `φ_*` is taken by duality against the integrals. -/
def IsHomogeneous (μ : Module.End ℂ V) (δ : ℂ) (r : V) : Prop :=
  ∀ (g n : ℕ) (h : 2 < 2 * g + n) (v : Fin n → V),
    ComplexCohomology.halfDegree (Moduli g n) (F.omega g n v) +
        pushforward (forget h) (integral g (n + 1)) (F.omega g (n + 1) (Fin.snoc v r)) =
      (((g : ℂ) - 1) * δ) • F.omega g n v + ∑ i, F.omega g n (Function.update v i (μ (v i)))

end FlatCohFT

end FurtherTheory
