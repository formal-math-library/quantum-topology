import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Top exterior powers of differentials

For an algebra `R` over `k` and a natural number `d`, the `d`-th exterior power over `R` of the
module of Kähler differentials, and the semilinear maps that homomorphisms of algebras induce on
these modules. On a smooth algebra of relative dimension `d` this module is the module of the
canonical line bundle.

## Main definitions

* `DerivedGeometry.canonicalModule k R d`: the module `⋀[R]^d Ω[R⁄k]`.
* `DerivedGeometry.canonicalModuleMap f d`: the map induced by `f : R →ₐ[k] S`.
-/

universe u

namespace DerivedGeometry

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

variable (k R) in
/-- The `d`-th exterior power over `R` of the Kähler differentials of `R` over `k`; for a smooth
algebra of pure relative dimension `d` it is the invertible module of sections of the canonical
line bundle.

See more: standard textbooks
Convention: defined for every algebra and every `d`; it is invertible only in the smooth case of that dimension. -/
abbrev canonicalModule (d : ℕ) : Type u := ⋀[R]^d Ω[R⁄k]

/-- The map of differentials induced by an algebra homomorphism, semilinear along it. -/
noncomputable def differentialMap (f : R →ₐ[k] S) : Ω[R⁄k] →ₛₗ[f.toRingHom] Ω[S⁄k] :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  { toFun := KaehlerDifferential.map k k R S
    map_add' := map_add _
    map_smul' := fun r x => by
      rw [map_smul, algebra_compatible_smul S]
      rfl }

/-- The alternating map behind `canonicalModuleMap`. -/
noncomputable def canonicalAlternating (f : R →ₐ[k] S) (d : ℕ) :
    letI := Module.compHom (canonicalModule k S d) f.toRingHom
    Ω[R⁄k] [⋀^Fin d]→ₗ[R] canonicalModule k S d :=
  letI := Module.compHom (canonicalModule k S d) f.toRingHom
  { toFun := fun v => exteriorPower.ιMulti S d fun i => differentialMap f (v i)
    map_update_add' := fun v i x y => by
      have e : ∀ z, (fun j => differentialMap f (Function.update v i z j)) =
          Function.update (fun j => differentialMap f (v j)) i (differentialMap f z) :=
        fun z => funext fun j => Function.apply_update (fun _ => differentialMap f) v i z j
      rw [e, e, e, map_add, AlternatingMap.map_update_add]
    map_update_smul' := fun v i r x => by
      have e : ∀ z, (fun j => differentialMap f (Function.update v i z j)) =
          Function.update (fun j => differentialMap f (v j)) i (differentialMap f z) :=
        fun z => funext fun j => Function.apply_update (fun _ => differentialMap f) v i z j
      rw [e, e, LinearMap.map_smulₛₗ, AlternatingMap.map_update_smul]
      rfl
    map_eq_zero_of_eq' := fun v i j h hij =>
      AlternatingMap.map_eq_zero_of_eq _ _ (congrArg (differentialMap f) h) hij }

/-- An algebra homomorphism `f : R →ₐ[k] S` sends `da₁ ∧ ⋯ ∧ da_d` to
`df(a₁) ∧ ⋯ ∧ df(a_d)`; this is the semilinear map that it induces on the exterior powers of the
differentials.

See more: standard textbooks -/
noncomputable def canonicalModuleMap (f : R →ₐ[k] S) (d : ℕ) :
    canonicalModule k R d →ₛₗ[f.toRingHom] canonicalModule k S d :=
  letI := Module.compHom (canonicalModule k S d) f.toRingHom
  let φ := exteriorPower.alternatingMapLinearEquiv (canonicalAlternating f d)
  { toFun := φ
    map_add' := φ.map_add
    map_smul' := φ.map_smul }

end DerivedGeometry
