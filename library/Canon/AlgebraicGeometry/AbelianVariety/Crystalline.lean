import Canon.AlgebraicGeometry.AbelianVariety.DeRham

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.AbelianScheme.DeRhamCohomology

variable {R : Type u} [CommRing R] {A : Over (Spec (.of R))} [GrpObj A] [IsAbelianScheme A]

/-- The notation `D(A)_S := R^1 a_*(Ω^•_{A/S})` for an abelian scheme `a : A → S = Spec R`: the
first de Rham cohomology `H^1_DR(A/S)` of the de Rham datum `D`. It is the value on `S` of the
crystalline cohomology of `A` (Berthelot–Breen–Messing, Illusie).
See more: clay-harmonic-analysis-trace-formula, §14.1, unnumbered, prose.
Catalogue: nt-not-notation-d-a-s-for-crystalline-cohomology. -/
abbrev dieudonneValue (D : DeRhamCohomology A) : Type u := D.H 1

end AlgebraicGeometry.AbelianScheme.DeRhamCohomology

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

/-- A Dieudonné module over `W(k)`, `k` perfect of characteristic `p`: a finite free
`W(k)`-module `M` (so `M = lim M/pⁿM`) with a `σ`-linear endomorphism `F` and a `σ⁻¹`-linear
endomorphism `V` such that `FV = VF = p`. In particular `F` and `V` are bijections on
`M ⊗_{W(k)} W(k)[1/p]`. These are the objects of the target of the contravariant Dieudonné
functor `G ↦ D(G)` on `p`-divisible groups over `k`.
See more: clay-harmonic-analysis-trace-formula, §14.3, unnumbered, prose.
Catalogue: nt-def-dieudonn-module-of-a-p-divisible-group. -/
structure DieudonneFVModule where
  /-- The underlying `W(k)`-module `M`. -/
  carrier : Type u
  /-- The group law on `M`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The `W(k)`-module structure on `M`. -/
  [module : Module (WittVector p k) carrier]
  /-- `M` is free over `W(k)`. -/
  [free : Module.Free (WittVector p k) carrier]
  /-- `M` is finitely generated over `W(k)`. -/
  [finite : Module.Finite (WittVector p k) carrier]
  /-- The Frobenius `F`, `σ`-linear. -/
  frob : carrier →ₛₗ[(WittVector.frobenius : WittVector p k →+* WittVector p k)] carrier
  /-- The Verschiebung `V`, `σ⁻¹`-linear. -/
  ver : carrier →ₛₗ[((WittVector.frobeniusEquiv p k).symm : WittVector p k →+* WittVector p k)]
    carrier
  /-- `FV = p`. -/
  frob_ver (x : carrier) : frob (ver x) = (p : WittVector p k) • x
  /-- `VF = p`. -/
  ver_frob (x : carrier) : ver (frob x) = (p : WittVector p k) • x

attribute [instance] DieudonneFVModule.addCommGroup DieudonneFVModule.module
  DieudonneFVModule.free DieudonneFVModule.finite

namespace DieudonneFVModule

variable {p k}

/-- A Dieudonné module over `W(k)` is coerced to its underlying `W(k)`-module `M`.
See more: clay-harmonic-analysis-trace-formula, §14.3, unnumbered, prose.
Catalogue: nt-def-dieudonn-module-of-a-p-divisible-group. -/
instance : CoeSort (DieudonneFVModule p k) (Type u) := ⟨carrier⟩

/-- A morphism `M → N` of Dieudonné modules over `W(k)`: a `W(k)`-linear map `f` with
`f ∘ F = F ∘ f` and `f ∘ V = V ∘ f`.
See more: clay-harmonic-analysis-trace-formula, §14.3, unnumbered, prose.
Catalogue: nt-def-dieudonn-module-of-a-p-divisible-group. -/
@[ext]
structure Hom (M N : DieudonneFVModule p k) where
  /-- The underlying `W(k)`-linear map `f`. -/
  toLinearMap : M →ₗ[WittVector p k] N
  /-- `f ∘ F = F ∘ f`. -/
  map_frob (x : M) : toLinearMap (M.frob x) = N.frob (toLinearMap x)
  /-- `f ∘ V = V ∘ f`. -/
  map_ver (x : M) : toLinearMap (M.ver x) = N.ver (toLinearMap x)

end DieudonneFVModule

end WittVector

namespace AlgebraicGeometry.AbelianScheme.CrystallineCohomology

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianScheme A]

/-- The integral Dieudonné crystal `D(A) = (H^1_crys(A/W(k)), F, V)` of an abelian variety `A`
over a perfect field `k` of characteristic `p` (the source: `k = 𝔽_{p^r}`), as a Dieudonné module
over `W(k)`: the free `W(k)`-module `H^1_crys(A/W(k))` of rank `2 dim A`, with its `σ`-linear
Frobenius `F` and `σ⁻¹`-linear Verschiebung `V`, which are bijections on `H^1_crys ⊗ W(k)[1/p]`.
See more: clay-harmonic-analysis-trace-formula, §14.2, unnumbered, prose.
Catalogue: nt-def-integral-dieudonn-crystal-of-an-abelian-variety. -/
def dieudonneCrystal (c : CrystallineCohomology p A) : WittVector.DieudonneFVModule p k :=
  haveI := c.free
  haveI := c.finite
  { carrier := c.D
    frob := c.frob
    ver := c.ver
    frob_ver := c.frob_ver
    ver_frob := c.ver_frob }

end AlgebraicGeometry.AbelianScheme.CrystallineCohomology
