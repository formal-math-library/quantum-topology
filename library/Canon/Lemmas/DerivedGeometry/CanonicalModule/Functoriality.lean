import Canon.DerivedGeometry.CanonicalModule
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Functoriality of the top forms

The maps of top forms compose, are bijective for isomorphisms of algebras, and coordinates pass
along isomorphisms.

## Main results

* `DerivedGeometry.canonicalModuleMap_comp`, `DerivedGeometry.canonicalModuleMap_id`;
* `DerivedGeometry.bijective_canonicalModuleMap`;
* `DerivedGeometry.exists_basis_D_of_algEquiv`.
-/

universe u

open KaehlerDifferential

noncomputable section

namespace DerivedGeometry

variable {k R S T : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
  [Algebra k S] [Algebra k T] {d : ℕ}

/-- The induced map on a wedge of differentials. -/
theorem canonicalModuleMap_ιMulti (f : R →ₐ[k] S) (v : Fin d → Ω[R⁄k]) :
    canonicalModuleMap f d (exteriorPower.ιMulti R d v) =
      exteriorPower.ιMulti S d fun i => differentialMap f (v i) := by
  let := Module.compHom (canonicalModule k S d) f.toRingHom
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (canonicalAlternating f d) v

omit [Algebra k S] in
/-- Semilinear maps agreeing on the wedges agree. -/
theorem canonicalModuleMap_ext {f : R →+* S} {M : Type u} [AddCommGroup M] [Module S M]
    {p q : canonicalModule k R d →ₛₗ[f] M}
    (h : ∀ v, p (exteriorPower.ιMulti R d v) = q (exteriorPower.ιMulti R d v)) (x) : p x = q x := by
  refine LinearMap.eqOn_span' (s := Set.range (exteriorPower.ιMulti R d)) ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact h v
  · rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top

/-- The maps of differentials compose. -/
theorem differentialMap_comp (f : R →ₐ[k] S) (g : S →ₐ[k] T) (x : Ω[R⁄k]) :
    differentialMap (g.comp f) x = differentialMap g (differentialMap f x) := by
  have hx : x ∈ Submodule.span R (Set.range (D k R)) :=
    (span_range_derivation k R).symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have h : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (e : A →ₐ[k] B)
        (a : A), differentialMap e (D k A a) = D k B (e a) := fun {A B} _ _ _ _ e a => by
      let := e.toRingHom.toAlgebra
      have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
      exact KaehlerDifferential.map_D k k A B a
    rw [h, h, h]
    rfl
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => simp only [LinearMap.map_smulₛₗ, hx]; rfl

/-- The maps of top forms compose. -/
theorem canonicalModuleMap_comp (f : R →ₐ[k] S) (g : S →ₐ[k] T) (x : canonicalModule k R d) :
    canonicalModuleMap (g.comp f) d x = canonicalModuleMap g d (canonicalModuleMap f d x) := by
  let q : canonicalModule k R d →ₛₗ[(g.comp f).toRingHom] canonicalModule k T d :=
    { toFun := fun x => canonicalModuleMap g d (canonicalModuleMap f d x)
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun r x => by simp only [LinearMap.map_smulₛₗ]; rfl }
  refine canonicalModuleMap_ext (q := q) (fun v => ?_) x
  show _ = canonicalModuleMap g d (canonicalModuleMap f d _)
  simp only [canonicalModuleMap_ιMulti, differentialMap_comp]

/-- The identity induces the identity. -/
theorem canonicalModuleMap_id (x : canonicalModule k R d) :
    canonicalModuleMap (AlgHom.id k R) d x = x := by
  refine canonicalModuleMap_ext (p := canonicalModuleMap (AlgHom.id k R) d)
    (q := (LinearMap.id : canonicalModule k R d →ₗ[R] canonicalModule k R d)) (fun v => ?_) x
  rw [canonicalModuleMap_ιMulti]
  refine congrArg (exteriorPower.ιMulti R d) (funext fun i => ?_)
  generalize v i = x
  have hx : x ∈ Submodule.span R (Set.range (D k R)) :=
    (span_range_derivation k R).symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact KaehlerDifferential.map_D k k R R a
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul r x _ hx => rw [LinearMap.map_smulₛₗ, hx]; rfl

/-- An isomorphism of algebras induces a bijection of top forms. -/
theorem bijective_canonicalModuleMap (e : R ≃ₐ[k] S) :
    Function.Bijective (canonicalModuleMap e.toAlgHom d) :=
  Function.bijective_iff_has_inverse.2 ⟨canonicalModuleMap e.symm.toAlgHom d,
    fun x => by
      rw [← canonicalModuleMap_comp, AlgEquiv.symm_comp, canonicalModuleMap_id],
    fun x => by
      rw [← canonicalModuleMap_comp, AlgEquiv.comp_symm, canonicalModuleMap_id]⟩

/-- Coordinates pass along isomorphisms of algebras. -/
theorem exists_basis_D_of_algEquiv (e : R ≃ₐ[k] S) {r : Fin d → R}
    (b : Module.Basis (Fin d) R Ω[R⁄k]) (hb : ∀ i, b i = D k R (r i)) :
    ∃ b' : Module.Basis (Fin d) S Ω[S⁄k], ∀ i, b' i = D k S (e (r i)) := by
  let := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  have : IsLocalization.Away (1 : R) S :=
    IsLocalization.away_of_isUnit_of_bijective S isUnit_one e.bijective
  refine ⟨b.ofIsLocalizedModule S (Submonoid.powers (1 : R)) (map k k R S), fun i => ?_⟩
  rw [Module.Basis.ofIsLocalizedModule_apply, hb, map_D]
  rfl

end DerivedGeometry

end
