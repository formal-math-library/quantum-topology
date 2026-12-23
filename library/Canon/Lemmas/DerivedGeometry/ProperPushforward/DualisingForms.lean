import Canon.DerivedGeometry.CanonicalModule
import Canon.Lemmas.DerivedGeometry.ProperPushforward.HomologyWedge

/-!
# Top forms into the homology of the dualising sheaf

At a point the conormal classes `ν : Ω[S⁄k] → H₁(B)` of the self-intersection and an additive map
`ψ : H_d(B) → M` that is semilinear against them give a linear map `⋀ᵈ Ω[S⁄k] → M`.  It commutes
with the maps of forms, and it is bijective when `ψ` and `ν` are and products of a basis of
`H₁(B)` form a basis of `H_d(B)`.

## Main definitions and results

* `ProperPushforward.formsMap`: the map.
* `ProperPushforward.formsMap_natural`: it commutes with maps of points.
* `ProperPushforward.bijective_formsMap`: when it is bijective.
-/

universe u v

open CategoryTheory DerivedGeometry

noncomputable section

namespace ProperPushforward

open CommDGAlgCat

variable {k : Type u} [CommRing k] [Invertible (2 : k)] {B B' : CommDGAlgCat.{v} k}
  {S S' : Type u} [CommRing S] [CommRing S'] [Algebra k S] [Algebra k S']
  {φ : S →+* B.homologyZero} {φ' : S' →+* B'.homologyZero}
  (ν : Ω[S⁄k] →ₛₗ[φ] B.homologyModule 1) (ν' : Ω[S'⁄k] →ₛₗ[φ'] B'.homologyModule 1)
  {M M' : Type*} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S' M'] {d : ℕ}
  (ψ : B.homologyModule (d : ℤ) →+ M) (ψ' : B'.homologyModule (d : ℤ) →+ M')

set_option synthInstance.maxHeartbeats 80000 in
/-- The map of top forms. -/
def formsMap (hψ : ∀ (r : S) x, ψ (φ r • x) = r • ψ x) : canonicalModule k S d →ₗ[S] M where
  toFun z := ψ (homologyWedge ν d z)
  map_add' z z' := by simp only [map_add]
  map_smul' r z := by
    rw [LinearMap.map_smulₛₗ, hψ]
    rfl

set_option synthInstance.maxHeartbeats 80000 in
/-- **The map of top forms commutes with maps of points.** -/
theorem formsMap_natural (hψ : ∀ (r : S) x, ψ (φ r • x) = r • ψ x)
    (hψ' : ∀ (r : S') x, ψ' (φ' r • x) = r • ψ' x) (σ : S →ₐ[k] S') (f : B ⟶ B')
    (hσ : ∀ r, φ' (σ r) = homologyZeroMap f (φ r))
    (hν : ∀ w, ν' (differentialMap σ w) = homologyModuleMap f 1 (ν w))
    (g : M → M') (hg : ∀ x, ψ' (homologyModuleMap f (d : ℤ) x) = g (ψ x))
    (z : canonicalModule k S d) :
    formsMap ν' ψ' hψ' (canonicalModuleMap σ d z) = g (formsMap ν ψ hψ z) := by
  change ψ' _ = g (ψ _)
  rw [homologyWedge_natural ν ν' f (differentialMap σ) (canonicalModuleMap σ d) (fun v => ?_)
    hσ hν z, hg]
  let : Module S (canonicalModule k S' d) := Module.compHom _ σ.toRingHom
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (canonicalAlternating σ d) v

set_option synthInstance.maxHeartbeats 80000 in
/-- **When the map of top forms is bijective.** -/
theorem bijective_formsMap (hψ : ∀ (r : S) x, ψ (φ r • x) = r • ψ x)
    (hφ : Function.Bijective φ) (hν : Function.Bijective ν) (hψb : Function.Bijective ψ)
    (e : Module.Basis (Fin d) B.homologyZero (B.homologyModule 1))
    (t : Module.Basis Unit B.homologyZero (B.homologyModule (d : ℤ))) (ht : t () = classProduct e) :
    Function.Bijective (formsMap ν ψ hψ) :=
  hψb.comp (bijective_homologyWedge ν hφ hν e t ht)

end ProperPushforward

end
