import Canon.AlgebraicGeometry.Group.Reductive.QuasiSplit
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe u

open CategoryTheory MonObj AlgebraicGeometry

noncomputable section

namespace FiberwiseIdentityComponentWidening

/-- The multiplicative group `𝔾_m = Spec ℤ[t, t⁻¹]` over `Spec ℤ`, a group object of
`Over (Spec ℤ)` through the Hopf algebra structure of the Laurent polynomials (`t ↦ t ⊗ t`).

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.4, unnumbered (just before
Définition 2.4.5), p. 35.
Catalogue: nt-con-identity-component-of-a-group-scheme. -/
abbrev gmInt : Over (Spec (.of ℤ)) :=
  (Spec (.of (LaurentPolynomial ℤ))).asOver (Spec (.of ℤ))

/-- The declaration evaluated at `𝔾_m` over `Spec ℤ`: for every point `s` of `Spec ℤ` (the
generic point and every closed point `(p)`), the unit `e(s)` of the fibre lies in the
fibrewise neutral component `J⁰` of `J = 𝔾_m`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.4, unnumbered (just before
Définition 2.4.5), p. 35.
Catalogue: nt-con-identity-component-of-a-group-scheme. -/
theorem unit_mem_fiberwiseIdentityComponent_gmInt (s : Spec (.of ℤ)) :
    η[gmInt].left s ∈ Scheme.fiberwiseIdentityComponent gmInt := by
  have hs : gmInt.hom (η[gmInt].left s) = s := by
    rw [← Scheme.Hom.comp_apply, Over.w η[gmInt]]
    rfl
  show η[gmInt].left s ∈ connectedComponentIn (gmInt.hom ⁻¹' {gmInt.hom (η[gmInt].left s)})
    (η[gmInt].left (gmInt.hom (η[gmInt].left s)))
  rw [hs]
  exact mem_connectedComponentIn hs

/-- There is no ring map from a field to `ℤ`: its image of `2` would be `0` (if `2 = 0` in the
field) or a unit (if not), and `2` is neither in `ℤ`.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.4, unnumbered (just before
Définition 2.4.5), p. 35.
Catalogue: nt-con-identity-component-of-a-group-scheme. -/
theorem isEmpty_ringHom_int (k : Type u) [Field k] : IsEmpty (k →+* ℤ) := by
  refine ⟨fun f => ?_⟩
  by_cases h : (2 : k) = 0
  · have h0 := congrArg f h
    rw [map_ofNat, map_zero] at h0
    omega
  · have h1 : f 2 * f 2⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h, map_one]
    rw [map_ofNat] at h1
    omega

/-- The source's standing assumption fails at this instance: the base `Spec ℤ` of `𝔾_m` is a
scheme over no field `k` (Ngô's `c` is a `k`-scheme): there is no morphism `Spec ℤ ⟶ Spec k`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.4, unnumbered (just before
Définition 2.4.5), p. 35.
Catalogue: nt-con-identity-component-of-a-group-scheme. -/
theorem isEmpty_base_gmInt_to_spec_field (k : Type) [Field k] :
    IsEmpty ((Spec (.of ℤ) : Scheme) ⟶ Spec (.of k)) :=
  ⟨fun f => (isEmpty_ringHom_int k).false (Spec.preimage f).hom⟩

/-- The one-point base, not the source's case (`J¹` over `c`): over a field `K`, `J⁰` is the
identity component
`G°` of `G`, the connected component of the unit.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.4, unnumbered (just before
Définition 2.4.5), p. 35.
Catalogue: nt-con-identity-component-of-a-group-scheme. -/
theorem fiberwiseIdentityComponent_eq_identityComponent_of_field {K : Type u} [Field K]
    (G : Over (Spec (.of K))) [GrpObj G] :
    Scheme.fiberwiseIdentityComponent G = Scheme.identityComponent G := by
  have hs (a b : PrimeSpectrum K) : a = b := PrimeSpectrum.ext
    ((Ideal.eq_bot_of_prime a.asIdeal).trans (Ideal.eq_bot_of_prime b.asIdeal).symm)
  ext x
  have h1 : G.hom ⁻¹' {G.hom x} = Set.univ :=
    Set.eq_univ_of_forall fun y => show G.hom y = G.hom x from hs _ _
  show x ∈ connectedComponentIn (G.hom ⁻¹' {G.hom x}) (η[G].left (G.hom x)) ↔
    x ∈ connectedComponent (η[G].left (IsLocalRing.closedPoint K))
  rw [h1, connectedComponentIn_univ, hs (G.hom x) (IsLocalRing.closedPoint K)]

end FiberwiseIdentityComponentWidening
