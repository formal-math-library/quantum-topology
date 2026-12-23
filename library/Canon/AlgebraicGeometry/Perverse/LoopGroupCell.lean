import Canon.AlgebraicGeometry.Perverse.Lisse
import Canon.AlgebraicGeometry.AffineGrassmannian.IntersectionCohomology

noncomputable section

universe w u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (Fr : X ⟶ X) (R : Type u) [CommRing R]

set_option backward.isDefEq.respectTransparency.types false in
/-- A Weil sheaf on `X₀` (`X = X₀ ⊗ F̄_q`, `Fr : X ⟶ X` its Frobenius endomorphism): a sheaf `F`
of `R`-modules on `X_et` with `η : F ⟶ Fr_*F` exhibiting `F` as `Fr^*F`, i.e. an isomorphism
`Fr^*F ≅ F`.
This is the single-level (torsion, lattice-preserving) form of (1.1.14), a level of a Weil
faisceau with `c = 0`; it is not the Weil reading of ⸢faisceau⸣, which is `Faisceau .weil` /
`AdicWeilStructure`.
See more: Deligne, La conjecture de Weil II, (0.2).
See more: Deligne, La conjecture de Weil II, (1.1.14).
Catalogue: rt-not-convention-word-faisceau. -/
structure WeilSheaf where
  /-- The underlying sheaf `F` on `X_et`. -/
  sheaf : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)
  /-- `η : F ⟶ Fr_*F`, adjoint to `Fr^*F ⟶ F`. -/
  frob : sheaf.obj ⟶
    (MorphismProperty.Over.pullback (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) ⊤
      Fr : X.Etale ⥤ X.Etale).op ⋙ sheaf.obj
  /-- `η` exhibits `F` as `Fr^*F`: the Weil structure `Fr^*F ≅ F` is an isomorphism. -/
  isInverseImage : IsEtaleInverseImage Fr sheaf sheaf frob

variable {R} in
set_option backward.isDefEq.respectTransparency.types false in
/-- A Weil structure on a `π`-adic sheaf `F = (Fₙ)` on `X_et` (`Fr : X ⟶ X` the Frobenius
endomorphism of `X = X₀ ⊗ F̄_q`): an isomorphism `F^* : Fr^*F ≅ F` up to isogeny, i.e. of
`E`-sheaves (`R = 𝒪_E`, `π` a uniformiser; (1.1.1 c)), as Weil II's Weil `Q̄_ℓ`-sheaves require.
It consists of the inverse image `G = Fr^*F` (units `Fₙ ⟶ Fr_*Gₙ` exhibiting `Gₙ` as `Fr^*Fₙ`,
level by level), maps of systems `φ : G ⟶ F` and `ψ : F ⟶ G` with `φ ≫ ψ = π^c` and
`ψ ≫ φ = π^c`, and `d` with `F^* = π^{-d} φ`. The Frobenius need not preserve the lattice `F`:
`Q_ℓ^{(b)}` ((1.2.7)), for every `b ∈ E^×`, is a Weil structure on the constant `𝒪_E`, as
(1.1.14) requires; the Weil sheaves whose Frobenius preserves the lattice `F` (unit
eigenvalues) are those with `c = d = 0`. Meant for `π` non-invertible and `R` `π`-adically
complete (see `Faisceau`).
See more: Deligne, La conjecture de Weil II, (1.1.10), (1.1.14), (1.2.7), (1.3.2).
Catalogue: rt-not-convention-word-faisceau. -/
structure AdicWeilStructure {π : R} (F : AdicSheaf X.smallEtaleTopology R π) where
  /-- The inverse image `G = Fr^*F`, a `π`-adic sheaf. -/
  inverseImage : AdicSheaf X.smallEtaleTopology R π
  /-- The units `Fₙ ⟶ Fr_*Gₙ`. -/
  unit : ∀ n, (F.level n).obj ⟶
    (MorphismProperty.Over.pullback (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) ⊤
      Fr : X.Etale ⥤ X.Etale).op ⋙ (inverseImage.level n).obj
  /-- The unit exhibits `Gₙ` as `Fr^*Fₙ`. -/
  isInverseImage : ∀ n, IsEtaleInverseImage Fr (F.level n) (inverseImage.level n) (unit n)
  /-- The units commute with the transition maps. -/
  unit_comm : ∀ n, (F.transition n).hom ≫ unit n =
    unit (n + 1) ≫ Functor.whiskerLeft _ (inverseImage.transition n).hom
  /-- The integral map `φₙ : Gₙ ⟶ Fₙ`; the Frobenius is `F^* = π^{-d} φ`. -/
  frob : ∀ n, inverseImage.level n ⟶ F.level n
  /-- The `φₙ` commute with the transition maps. -/
  frob_comm : ∀ n, inverseImage.transition n ≫ frob n = frob (n + 1) ≫ F.transition n
  /-- The exponent `d` of `F^* = π^{-d} φ`. -/
  den : ℕ
  /-- The quasi-inverse `ψₙ : Fₙ ⟶ Gₙ`. -/
  inv : ∀ n, F.level n ⟶ inverseImage.level n
  /-- The `ψₙ` commute with the transition maps. -/
  inv_comm : ∀ n, F.transition n ≫ inv n = inv (n + 1) ≫ inverseImage.transition n
  /-- The exponent `c` of the isogeny. -/
  exp : ℕ
  /-- `φ ≫ ψ = π^c`. -/
  frob_inv : ∀ n, frob n ≫ inv n = π ^ exp • 𝟙 _
  /-- `ψ ≫ φ = π^c`. -/
  inv_frob : ∀ n, inv n ≫ frob n = π ^ exp • 𝟙 _

/-- The three readings of the word ⸢faisceau⸣ in Weil II (0.2): a sheaf for the étale topology,
a constructible (`ℓ`-adic) sheaf ((1.1.5)), a constructible `ℓ`-adic sheaf with a Weil structure
((1.1.10), (1.3.2)).
See more: Deligne, La conjecture de Weil II, (0.2).
Catalogue: rt-not-convention-word-faisceau. -/
inductive FaisceauReading
  /-- ⸢Faisceau⸣ read as an étale sheaf of `R`-modules. -/
  | etale
  /-- ⸢Constructible `Q_ℓ`-sheaf⸣ ((1.1.5)). -/
  | constructible
  /-- ⸢Weil sheaf⸣: a constructible `ℓ`-adic sheaf with a Weil structure ((1.1.10), (1.3.2)). -/
  | weil
  deriving DecidableEq

variable {R}

/-- What ⸢faisceau⸣ means on `X` under each reading: an étale sheaf of `R`-modules; a `π`-adic
sheaf with étale constructible levels (`ℓ`-adic: `R = ℤ_ℓ`, `π = ℓ`; for `E`- and `Q̄_ℓ`-sheaves
`R = 𝒪_E`, `π` a uniformiser, an `E`-sheaf being an `𝒪_E`-sheaf up to isogeny (1.1.1 c), and
a `Q̄_ℓ`-sheaf an `E`-sheaf for some finite `E` (1.1.1 d)); such a constructible `π`-adic sheaf
with a Weil structure for `Fr` (`AdicWeilStructure`, Frobenius an isomorphism up to isogeny),
which forgets (`Sigma.fst`) to the constructible reading (in n° 1.1–1.2 ⸢faisceau⸣ means
constructible, (1.1.5), (1.1.10) puts Weil sheaves in place of constructible sheaves, and
(1.3.2) does so throughout). Both `π`-adic readings are on the one integral carrier `AdicSheaf`
(objects only), not on `Scheme.EConstructibleSheaf` / `QlbarConstructibleSheaf`: the latter is
stated on `Scheme.{0}` only, and a Frobenius of `E`-sheaves, a morphism of the localised
category, needs `Fr^*` as a functor on constructible adic sheaves, which the library lacks.
Meant for `π` non-invertible and `R` `π`-adically complete (Weil II: `R` complete local
noetherian of residue characteristic `ℓ`, `π` in its maximal ideal): for a unit `π` every level
is `0`, and for `π = 0` the system is one constructible sheaf of `R`-modules.
See more: Deligne, La conjecture de Weil II, (0.2), (1.1.1), (1.1.5), (1.1.10), (1.3.2).
Catalogue: rt-not-convention-word-faisceau. -/
def Faisceau (π : R) : FaisceauReading → Type (u + 1)
  | .etale => Sheaf X.smallEtaleTopology (ModuleCat.{u} R)
  | .constructible => {F : AdicSheaf X.smallEtaleTopology R π // F.IsEtaleConstructible}
  | .weil => Σ F : {F : AdicSheaf X.smallEtaleTopology R π // F.IsEtaleConstructible},
      AdicWeilStructure Fr F.1

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.AffineGrassmannian

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
  [Module.Finite ℤ N] (G : HopfAlgebra.SplitReductiveGroup k H ι M N) (b : G.rootDatum.Base)

variable (k H) in
/-- The `L⁻G`-orbit `L⁻G · μ` of `t^μ`, `L⁻G = ker(ev_∞ : G(k[t⁻¹]) → G(k))` the loops regular
at `∞` with `f(∞) = 1`.
See more: ginzburg-perverse-loop-group, §5.7, prose (pp. 59-60).
Catalogue: rt-con-transverse-cell-decomposition-o-ui-yk-uk-jk-lk-jk-ic. -/
def negativeLoopOrbit (μ : H →ₐc[k] LaurentPolynomial k) : Set (AffineGrassmannian k H k) :=
  Set.range fun g : negativeCongruenceSubgroup k H k =>
    (QuotientGroup.mk (OppositeArcGroup.toLoopGroup k H k g * tPow k H μ) :
      AffineGrassmannian k H k)

/-- The dominant `ν` whose orbit `O_ν` contains `t^μ` in its closure, with
`\overline{O_ν} ⊆ \overline{O_λ}`.
See more: ginzburg-perverse-loop-group, §5.7, prose (pp. 59-60).
Catalogue: rt-con-transverse-cell-decomposition-o-ui-yk-uk-jk-lk-jk-ic. -/
def transverseOrbits (μ lam : N) : Set N :=
  {ν | ν ∈ b.dominantCoweights ∧
    (QuotientGroup.mk (tPow k H ((G.cocharacter μ).comp G.torus)) : AffineGrassmannian k H k) ∈
      orbitClosure G b ν ∧ orbitClosure G b ν ⊆ orbitClosure G b lam}

/-- The transverse cell decomposition of `O_λ` at `μ`: an enumeration `O₁, …, O_n` of the orbits
`O_ν`, `ν ∈ transverseOrbits`, with `dim Oᵢ = ⟨2ρ, νᵢ⟩` non-decreasing, for `λ` dominant.
See more: ginzburg-perverse-loop-group, §5.7, prose (pp. 59-60).
Catalogue: rt-con-transverse-cell-decomposition-o-ui-yk-uk-jk-lk-jk-ic. -/
structure TransverseCellDecomposition (μ lam : N) where
  /-- The number `n` of pieces. -/
  n : ℕ
  /-- The enumeration `i ↦ νᵢ` of the orbits. -/
  orbit : Fin n ≃ transverseOrbits G b μ lam
  /-- The dimensions `⟨2ρ, νᵢ⟩` are non-decreasing. -/
  dim_monotone : Monotone fun i => G.rootDatum.toLinearMap b.twoRho (orbit i : N)
  /-- `λ` is dominant. -/
  lam_mem : lam ∈ b.dominantCoweights

namespace TransverseCellDecomposition

variable {G b} {μ lam : N} (D : TransverseCellDecomposition G b μ lam)

/-- The piece `U_{i+1} = (L⁻G · μ) ∩ O_{ν_{i+1}}`.
See more: ginzburg-perverse-loop-group, §5.7, prose (pp. 59-60).
Catalogue: rt-con-transverse-cell-decomposition-o-ui-yk-uk-jk-lk-jk-ic. -/
def cell (i : Fin D.n) : Set (AffineGrassmannian k H k) :=
  negativeLoopOrbit k H ((G.cocharacter μ).comp G.torus) ∩
    cartanOrbit k H ((G.cocharacter (D.orbit i : N)).comp G.torus)

/-- `Y_k = ⋃_{i ≤ k} Uᵢ` (`k = 0, 1, …, n`; `Y_0 = ∅`, `Y_n` the whole slice).
See more: ginzburg-perverse-loop-group, §5.7, prose (pp. 59-60).
Catalogue: rt-con-transverse-cell-decomposition-o-ui-yk-uk-jk-lk-jk-ic. -/
def closedUnion (m : ℕ) : Set (AffineGrassmannian k H k) :=
  ⋃ (i : Fin D.n) (_ : (i : ℕ) < m), D.cell i

/-- `L_k = j_k^* IC_λ`, the restriction to `Y_k` (along `Y_k ↪ Gr`) of the intersection cohomology
complex `IC_λ` of `\overline{O_λ}`, which is the constant sheaf shifted by `dim O_λ = ⟨2ρ, λ⟩` on
`O_λ`.
See more: ginzburg-perverse-loop-group, §5.7, prose (pp. 59-60).
Catalogue: rt-con-transverse-cell-decomposition-o-ui-yk-uk-jk-lk-jk-ic. -/
def restrictedIC (F : ShriekSheafFormalism.{w} (Type u))
    {perv : ObjectProperty (F.D (AffineGrassmannian k H k))}
    (P : F.IntersectionComplex perv (orbitClosure G b lam)
      (cartanOrbit k H ((G.cocharacter lam).comp G.torus)) (G.rootDatum.toLinearMap b.twoRho lam))
    (m : ℕ) : F.D (D.closedUnion m) :=
  (F.pull (TypeCat.ofHom (Subtype.val : D.closedUnion m → AffineGrassmannian k H k))).obj P.obj

end TransverseCellDecomposition

end AlgebraicGeometry.AffineGrassmannian
