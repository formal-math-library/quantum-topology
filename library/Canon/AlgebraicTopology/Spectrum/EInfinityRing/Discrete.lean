import Canon.AlgebraicTopology.Spectrum.Symmetric.Postnikov
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.RingSpace
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.AlgebraicTopology.Quasicategory.Presentable.Basic
import Canon.AlgebraicGeometry.Spectral.FiniteFlat
import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.RingTheory.Flat.Basic

/-!
# Discrete spectra and discrete rings

Discrete spectra, abelian groups as a full subcategory of spectra, the Hurewicz map and the base
change along it, the derived tensor product of discrete modules, and flat modules over an `E∞` ring
space.
-/

universe w w' v u

open CategoryTheory Limits MonoidalCategory
open scoped Topology Topology.Homotopy TensorProduct

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C) {D : Type u} [Category.{v} D]
  (L : C ⥤ D) [L.IsLocalization S.stableEquivalence]

/-- A spectrum `X ∈ SHC` is *discrete* if its true homotopy groups `πₙX` vanish for `n ≠ 0`.
See more: Lurie, Elliptic Cohomology I, §Notation and Terminology, p. 6, unnumbered bullet 2.
See more: Lurie, Elliptic Cohomology II, p. 10, prose (Notation and Terminology).
See more: Lurie, Elliptic Cohomology III, p. 21, prose.
Catalogue: ht-not-abelian-groups-and-commutative-rings-as-full-subcategories-o. -/
def IsDiscrete (X : D) : Prop :=
  ∀ n : ℤ, n ≠ 0 → IsZero ((S.trueHomotopyLift L n).obj X)

/-- *Abelian groups as a full subcategory of spectra*: an Eilenberg–MacLane functor
`H : Ab ⥤ SHC`, fully faithful, with `π₀ ∘ H ≅ id`, every `HA` discrete, and every discrete
spectrum isomorphic to some `HA`; so `M` and `HM` are not distinguished.
See more: Lurie, Elliptic Cohomology I, §Notation and Terminology, p. 6, unnumbered bullet 2.
See more: Lurie, Elliptic Cohomology II, p. 10, prose (Notation and Terminology).
See more: Lurie, Elliptic Cohomology III, p. 21, prose.
Catalogue: ht-not-abelian-groups-and-commutative-rings-as-full-subcategories-o. -/
structure EilenbergMacLaneEmbedding where
  /-- The Eilenberg–MacLane functor `A ↦ HA`. -/
  H : AddCommGrpCat.{w} ⥤ D
  full : H.Full
  faithful : H.Faithful
  /-- `π₀(HA) ≅ A`, naturally in `A`. -/
  pi0Iso : H ⋙ S.trueHomotopyLift L 0 ≅ 𝟭 _
  isDiscrete (A : AddCommGrpCat.{w}) : S.IsDiscrete L (H.obj A)
  /-- The essential image of `H` is exactly the discrete spectra. -/
  essImage (X : D) : S.IsDiscrete L X → ∃ A, Nonempty (H.obj A ≅ X)

/-- The *Hurewicz map* `φ : S⁰ → τ≤0 S⁰ ≃ HZ`: a zeroth Postnikov section of the sphere spectrum,
i.e. `π_k H = 0` for `k > 0` and every map from `S⁰` to a spectrum with that property factors
uniquely through `φ`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §2.1, unnumbered, prose.
Catalogue: ht-con-hurewicz-map. -/
def IsHurewiczMap {H : D} (φ : L.obj S.sphere ⟶ H) : Prop :=
  S.IsPostnikovSection L 0 φ

/-- The *base change functor* `φ_* : Sp ≃ Mod_{S⁰} → Mod_{HZ} ≃ D(ℤ)` along the Hurewicz map
`φ : S⁰ → HZ`, on homotopy categories: a left adjoint `F` of the forgetful functor
`U : D(ℤ) ⥤ SHC` (restriction along `φ`), where `π_n(UK) ≅ H^{-n}(K)` naturally,
`U(ℤ[0]) ≅ HZ`, `F(S⁰) ≅ ℤ[0]`, and the unit of `F ⊣ U` at `S⁰` is `φ`.
See more: Barthel–Beaudry, Chromatic structures in stable homotopy theory, §2.1, unnumbered display.
Catalogue: ht-con-base-change-functor-from-spectra-to-the-derived-category-of. -/
structure BaseChangeToDerivedCategory [HasDerivedCategory.{w'} (ModuleCat.{w} ℤ)] where
  /-- The target `HZ` of the Hurewicz map. -/
  HZ : D
  /-- The Hurewicz map `φ : S⁰ → HZ`. -/
  φ : L.obj S.sphere ⟶ HZ
  isHurewiczMap : S.IsHurewiczMap L φ
  /-- The base change functor `φ_*`. -/
  F : D ⥤ DerivedCategory (ModuleCat.{w} ℤ)
  /-- The forgetful functor `φ^* : D(ℤ) ≃ Mod_{HZ} → Sp`. -/
  U : DerivedCategory (ModuleCat.{w} ℤ) ⥤ D
  /-- Base change is left adjoint to the forgetful functor. -/
  adj : F ⊣ U
  /-- `π_n(φ^*K) ≅ H^{-n}(K)`. -/
  homotopyIso (n : ℤ) : U ⋙ S.trueHomotopyLift L n ≅
    DerivedCategory.homologyFunctor _ (-n) ⋙ forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}
  /-- `φ^*(ℤ[0]) ≅ HZ`. -/
  unitIso : U.obj ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℤ (ULift.{w} ℤ))) ≅ HZ
  /-- `φ_*(S⁰) ≅ ℤ[0]`. -/
  sphereIso : F.obj (L.obj S.sphere) ≅
    (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℤ (ULift.{w} ℤ))
  unit_eq : adj.unit.app _ ≫ U.map sphereIso.hom ≫ unitIso.hom = φ

end SymmetricSpectrum.HomotopySetting

namespace ModuleCat

variable {A : Type u} [CommRing A]

/-- The complex `M ⊗_A P_•` computing `M ⊗^L_A N` from a projective resolution `P_• → N`,
reindexed cohomologically (`P_n` in degree `-n`).
See more: Lurie, Elliptic Cohomology II, p. 10, prose (Notation and Terminology).
See more: Lurie, Elliptic Cohomology I, §Notation and Terminology, p. 6, unnumbered bullet 4.
See more: Lurie, Elliptic Cohomology III, p. 21, prose.
Catalogue: ht-def-derived-tensor-product-2. -/
noncomputable def derivedTensorComplex (M : ModuleCat.{u} A) {N : ModuleCat.{u} A}
    (P : ProjectiveResolution N) : CochainComplex (ModuleCat.{u} A) ℤ :=
  ((((tensoringLeft _).obj M).mapHomologicalComplex _).obj P.complex).extend
    ComplexShape.embeddingDownNat

/-- The *derived tensor product* `M ⊗^L_A N` of discrete `A`-modules, an object of `D(A)`
(`≃ Mod_{HA}`), possibly not discrete: `π_n(M ⊗^L_A N) = H^{-n} ≅ Tor^A_n(M, N)`.
See more: Lurie, Elliptic Cohomology II, p. 10, prose (Notation and Terminology).
See more: Lurie, Elliptic Cohomology I, §Notation and Terminology, p. 6, unnumbered bullet 4.
See more: Lurie, Elliptic Cohomology III, p. 21, prose.
Catalogue: ht-def-derived-tensor-product-2. -/
noncomputable def derivedTensor [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    (M N : ModuleCat.{u} A) : DerivedCategory (ModuleCat.{u} A) :=
  DerivedCategory.Q.obj (derivedTensorComplex M (projectiveResolution N))

end ModuleCat

namespace EInfinityRingSpace

/-- *Commutative rings as discrete `E∞`-rings*, on morphisms: a ring map `f : R →+* S` as the map
`ofCommRing R → ofCommRing S` of `E∞` ring spaces (`f` itself, continuous since both topologies
are discrete, and compatible with `θ(c; y) = ∑ yᵢ` and `ξ(g; x) = ∏ xᵢ`).
See more: Lurie, Elliptic Cohomology I, §Notation and Terminology, p. 6, unnumbered bullet 2.
See more: Lurie, Elliptic Cohomology II, p. 10, prose (Notation and Terminology).
See more: Lurie, Elliptic Cohomology III, p. 21, prose.
Catalogue: ht-not-abelian-groups-and-commutative-rings-as-full-subcategories-o. -/
def ofCommRingMap (P : Operad.EInfinityPair.{u}) {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) : Hom (ofCommRing P R) (ofCommRing P S) where
  toContinuousMap :=
    haveI : DiscreteTopology (ofCommRing P R).carrier := ⟨rfl⟩
    ⟨(f : R → S), continuous_of_discreteTopology⟩
  isHom_add _ y := map_sum f (M := R) y Finset.univ
  isHom_mul _ x := map_prod f (M := R) x Finset.univ

end EInfinityRingSpace

namespace EInfinityRingSpace.RingSpaceHomotopyModule

variable {P : Operad.EInfinityPair.{u}} {A : EInfinityRingSpace P}

/-- A *flatness structure* on an `A`-module `M`: the ring `π₀A`, the `π₀A`-modules `πₖM`, `k ≥ 0`
(`[a] • [γ] = [a·γ]`), and `πₙ₊₁A`, and the maps that the action of `A` on `M` induces,
`πₙ₊₁A ⊗_{π₀A} π₀M → πₙ₊₁M`, `[γ] ⊗ [ξ] ↦ [(s, t) ↦ γ(s)·ξ(t)]`; `π₀M` is flat over `π₀A`, these
maps are bijective, and `πₙM = 0` for `n < 0`. In degree `0` the map `π₀A ⊗_{π₀A} π₀M → π₀M` is
always bijective, so it is left out; in degree `n < 0` it is bijective exactly when `πₙM = 0`, since
an `E∞` ring space has `πₙA = 0` there.
See more: Lurie, A survey of elliptic cohomology, Definition 2.1.
Catalogue: ht-def-flat-module-2. -/
structure FlatStructure (M : A.RingSpaceHomotopyModule) where
  /-- The ring `π₀A`. -/
  R : A.Pi0Ring
  /-- The `π₀A`-modules `πₖM`, `k ≥ 0`. -/
  N (k : ℕ) : ModuleCat.{u} R.ring
  /-- The identification with `πₖM`. -/
  equiv (k : ℕ) : N k ≃ M.homotopyGroup k
  map_add (k : ℕ) (x y : N k) : equiv k (x + y) = equiv k x * equiv k y
  map_smul (k : ℕ) (a : A.carrier)
    (γ γ' : Ω^ (Fin ((k : ℤ).toNat + 2)) (M.seq.space ((-(k : ℤ)).toNat + 2))
      (M.seq.base ((-(k : ℤ)).toNat + 2))) :
    (∀ t, γ' t = M.act _ (a, γ t)) → equiv k (R.equiv.symm (.mk a) • (equiv k).symm ⟦γ⟧) = ⟦γ'⟧
  connective (n : ℤ) : n < 0 → Subsingleton (M.homotopyGroup n)
  flat : Module.Flat R.ring (N 0)
  /-- The `π₀A`-modules `πₙ₊₁A`. -/
  AM (n : ℕ) : A.HomotopyModule R n
  /-- The comparison map `πₙ₊₁A ⊗_{π₀A} π₀M → πₙ₊₁M`. -/
  tensorMap (n : ℕ) : (AM n).mod ⊗[R.ring] N 0 →ₗ[R.ring] N (n + 1)
  /-- The comparison map is the one that the action of `A` on `M` induces. -/
  tensorMap_tmul (n : ℕ) (γ : Ω^ (Fin (n + 1)) A.carrier A.zero)
    (ξ : Ω^ (Fin 2) (M.seq.space 2) (M.seq.base 2))
    (ζ : Ω^ (Fin (n + 1 + 2)) (M.seq.space 2) (M.seq.base 2)) :
      ComplementaryLemmas.IsHomotopyProduct M γ ξ ζ →
      equiv (n + 1) (tensorMap n ((AM n).equiv.symm ⟦γ⟧ ⊗ₜ (equiv 0).symm ⟦ξ⟧)) = ⟦ζ⟧
  bijective (n : ℕ) : Function.Bijective (tensorMap n)

/-- An `A`-module `M` is *flat*: `π₀M` is flat over `π₀A`, and for every `n` the map
`πₙA ⊗_{π₀A} π₀M → πₙM` that the action of `A` on `M` induces is an isomorphism. Here `A` is an
`E∞` ring space, where the source takes any `E∞`-ring, and `M` is a homotopy module over it
(`RingSpaceHomotopyModule`), a wider notion than the source's `A`-module spectrum.
See more: Lurie, A survey of elliptic cohomology, Definition 2.1.
Catalogue: ht-def-flat-module-2. -/
def IsFlat (M : A.RingSpaceHomotopyModule) : Prop := Nonempty M.FlatStructure

end EInfinityRingSpace.RingSpaceHomotopyModule
