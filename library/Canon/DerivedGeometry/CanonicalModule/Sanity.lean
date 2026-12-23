import Canon.DerivedGeometry.CanonicalModule
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Tests for the exterior powers of differentials

The induced map sends `da₁ ∧ ⋯ ∧ da_d` to `df(a₁) ∧ ⋯ ∧ df(a_d)`, it respects identities and
composites, the squaring substitution multiplies `dx` by `2x`, and for a polynomial algebra in
`d` variables the module is free of rank one, whereas the next exterior power vanishes.
-/

namespace DerivedGeometry

namespace CanonicalModuleSanity

universe u

open KaehlerDifferential

variable {k R S T : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
  [Algebra k S] [Algebra k T]

/-- The value on a wedge of exact differentials. -/
theorem map_ιMulti_D (f : R →ₐ[k] S) {d : ℕ} (a : Fin d → R) :
    canonicalModuleMap f d (exteriorPower.ιMulti R d fun i => D k R (a i)) =
      exteriorPower.ιMulti S d fun i => D k S (f (a i)) := by
  letI := Module.compHom (canonicalModule k S d) f.toRingHom
  change exteriorPower.alternatingMapLinearEquiv (canonicalAlternating f d) _ = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change exteriorPower.ιMulti S d _ = _
  congr 1
  funext i
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  exact KaehlerDifferential.map_D k k R S (a i)

/-- The wedges of exact differentials span. -/
theorem span_ιMulti_D (d : ℕ) :
    Submodule.span R (Set.range fun a : Fin d → R =>
      exteriorPower.ιMulti R d fun i => D k R (a i)) = ⊤ := by
  rw [← top_le_iff, ← exteriorPower.ιMulti_span_of_span R d Ω[R⁄k] (s := Set.range (D k R))
    (span_range_derivation k R)]
  refine Submodule.span_mono ?_
  rintro _ ⟨v, hv, rfl⟩
  choose a ha using fun i => hv ⟨i, rfl⟩
  exact ⟨a, by simp [ha]⟩

/-- The identity induces the identity. -/
theorem map_id (d : ℕ) (x : canonicalModule k R d) :
    canonicalModuleMap (AlgHom.id k R) d x = x := by
  have hx : x ∈ Submodule.span R (Set.range fun a : Fin d → R =>
      exteriorPower.ιMulti R d fun i => D k R (a i)) := (span_ιMulti_D (k := k) (R := R) d) ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact map_ιMulti_D _ a
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul r x _ hx => rw [LinearMap.map_smulₛₗ, hx]; rfl

/-- A composite induces the composite. -/
theorem map_comp (f : R →ₐ[k] S) (g : S →ₐ[k] T) (d : ℕ) (x : canonicalModule k R d) :
    canonicalModuleMap (g.comp f) d x = canonicalModuleMap g d (canonicalModuleMap f d x) := by
  have hx : x ∈ Submodule.span R (Set.range fun a : Fin d → R =>
      exteriorPower.ιMulti R d fun i => D k R (a i)) := (span_ιMulti_D (k := k) (R := R) d) ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [map_ιMulti_D, map_ιMulti_D, map_ιMulti_D]
    rfl
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul r x _ hx =>
    rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, hx]
    rfl

/-- In degree `0` the induced map sends the generator to the generator. -/
theorem map_degree_zero (f : R →ₐ[k] S) :
    canonicalModuleMap f 0 (exteriorPower.ιMulti R 0 (fun i => i.elim0)) =
      exteriorPower.ιMulti S 0 (fun i => i.elim0) := by
  rw [show (fun i : Fin 0 => i.elim0 : Fin 0 → Ω[R⁄k]) = fun i => D k R (i.elim0) from
    funext fun i => i.elim0, map_ιMulti_D]
  congr 1
  funext i
  exact i.elim0

open Polynomial in
/-- Substituting `x²` for `x` sends `dx` to `2x · dx`. -/
theorem map_square_dX :
    canonicalModuleMap (aeval (X ^ 2) : k[X] →ₐ[k] k[X]) 1
        (exteriorPower.ιMulti k[X] 1 fun _ => D k k[X] X) =
      (2 * X : k[X]) • exteriorPower.ιMulti k[X] 1 fun _ => D k k[X] X := by
  rw [map_ιMulti_D, aeval_X]
  have e : D k k[X] (X ^ 2) = (2 * X : k[X]) • D k k[X] X := by
    rw [Derivation.leibniz_pow, pow_one, two_mul, add_smul, two_nsmul]
  rw [e]
  exact (exteriorPower.ιMulti k[X] 1).map_smul_univ (fun _ => (2 * X : k[X]))
    (fun _ => D k k[X] X) |>.trans (by simp)

/-- For a polynomial algebra in `d` variables the module is free of rank one. -/
theorem finrank_mvPolynomial {k : Type u} [CommRing k] [Nontrivial k] (d : ℕ) :
    Module.finrank (MvPolynomial (Fin d) k) (canonicalModule k (MvPolynomial (Fin d) k) d) = 1 ∧
      Module.finrank (MvPolynomial (Fin d) k)
        (canonicalModule k (MvPolynomial (Fin d) k) (d + 1)) = 0 := by
  have b := mvPolynomialBasis k (Fin d)
  have : Module.Finite (MvPolynomial (Fin d) k) Ω[MvPolynomial (Fin d) k⁄k] :=
    Module.Finite.of_basis b
  have hr : Module.finrank (MvPolynomial (Fin d) k) Ω[MvPolynomial (Fin d) k⁄k] = d := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  constructor
  · rw [exteriorPower.finrank_eq, hr, Nat.choose_self]
  · rw [exteriorPower.finrank_eq, hr, Nat.choose_succ_self]

end CanonicalModuleSanity

end DerivedGeometry
