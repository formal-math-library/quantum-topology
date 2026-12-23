import Canon.AlgebraicGeometry.Spectral.CartierDuality.Functor
import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.AlgebraicTopology.Quasicategory.CommMon.Grouplike
import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.CompactGenerator
import Canon.InfinityCat.OppositeEdge
import Canon.InfinityCat.PresentablyStableMonoidal
import Canon.InfinityCat.UnitAndTensor
import Canon.InfinityCat.UnitTransformation
import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.InfinityCat.PresentableAlgebras.Quasicategories
import Canon.Lemmas.InfinityCat.SpacesProduct
import Canon.Lemmas.FurtherNotions.WeaklyAffine.TrivialAlgebra
import Canon.Lemmas.SSet.FunctorComplexVertex
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Finite flat group schemes over an `E∞`-ring and Cartier duality

An `E∞`-ring `A` is given by the symmetric monoidal ∞-category of its modules. Connective spectra
are grouplike commutative monoids in the ∞-category of spaces, and a map out of the smash product
of two of them is a bilinear map.

## Main definitions

* `AlgebraicGeometry.Spectral.AlgebrasOver`: an `E∞`-ring `A`, with the mapping spaces of
  `A`-algebras and the functor `GL₁`.
* `AlgebraicGeometry.Spectral.AlgebrasOver.IsFiniteFlatGroupScheme`: finite flat group schemes.
* `AlgebraicGeometry.Spectral.AlgebrasOver.CartierPairing`,
  `AlgebraicGeometry.Spectral.AlgebrasOver.IsCartierDual`: Cartier pairings and Cartier duals.
* `DerivedCategory.IsPFinite`, `CochainComplex.pontryaginDual`: `p`-finite ℤ-module spectra and
  Pontryagin duals.
-/

universe u w

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial InfinityCat

noncomputable section

namespace ComplementaryLemmas.CartierDuality

/-- The category `Fin_*` of the pointed sets `{*, 1, …, n}` with based maps, sent to its form in
which the base point is left out. -/
def toFinPtd : FinBasedSet.Skel ⥤ FinPtd.{u} where
  obj n := FinPtd.of (show ℕ from n)
  map f := fun i => f.hom.hom.toFun (some i)
  map_id _ := rfl
  map_comp {a b c} f g := by
    funext i
    change g.hom.hom.toFun (f.hom.hom.toFun (some i)) = (f.hom.hom.toFun (some i)).bind _
    have h : g.hom.hom.toFun none = none := g.hom.hom.map_point
    cases f.hom.hom.toFun (some i) with
    | none => exact h
    | some j => rfl

/-- The nerve `N(Fin_*)` over which the library's commutative monoid objects are formed. -/
abbrev finPointed : SSet.{u} := nerve (AsSmall.{u} FinBasedSet.Skel)

/-- The nerve of `toFinPtd`. -/
def toNFin : finPointed.{u} ⟶ NFin.{u} where
  app _ := ↾fun x => x ⋙ AsSmall.down ⋙ toFinPtd.{u}
  naturality _ _ _ := rfl

/-- `V` is the symmetric monoidal ∞-category of the modules over an `E∞`-ring: it is presentable and
stable, its tensor product preserves colimits in each variable, and its unit is a compact generator
(Lurie, Higher Algebra, Proposition 7.1.2.7). The ring is that of the endomorphisms of the unit. -/
def IsModuleCategory (V : SymmetricMonoidalInfinityCategory.{w + 1}) : Prop :=
  V.IsPresentablyStableSymmetricMonoidal.{w} ∧ ∃ A, V.IsUnitObject A ∧ IsCompactGenerator.{w} A

/-- The unit of `V` as a commutative algebra, whose structure maps are equivalences. It is the
initial commutative algebra of `V` (Lurie, Higher Algebra, Proposition 3.2.1.8). -/
def unitAlgebra (V : SymmetricMonoidalInfinityCategory.{u}) :
    (commutativeAlgebras V.proj : SSet.{u}) _⦋0⦌ :=
  (FurtherNotions.exists_trivialAlgebra V).choose

variable {K L X : SSet.{u}}

/-- The component `U k → M k` of a natural transformation `j : U → M` of functors `K → X`. -/
def component {U M : ((ihom K).obj X) _⦋0⦌} (j : SSet.Edge U M) (k : K _⦋0⦌) :
    SSet.hoObj ((SSet.homOfVertex U).app _ k) ⟶ SSet.hoObj ((SSet.homOfVertex M).app _ k) :=
  SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.toTruncated (SSet.Edge.mk
    (j.map (SSet.evalAt X k)).edge
    ((j.map (SSet.evalAt X k)).src_eq.trans (SSet.evalAt_app_eq_homOfVertex_app U k))
    ((j.map (SSet.evalAt X k)).tgt_eq.trans (SSet.evalAt_app_eq_homOfVertex_app M k))))

/-- Let `M` be a commutative monoid in `X`. A map `f : T → M⟨1⟩` is *invertible* if some
`z : T → M⟨2⟩`, that is, a pair of maps to `M⟨1⟩`, has first component `f` and the unit as its
product. -/
def IsInvertible (M : finPointed ⟶ X) {T : SSet.hoFunctor.obj X}
    (f : T ⟶ (SSet.segalDiagram M).obj (show FinBasedSet.Skel from (1 : ℕ))) : Prop :=
  ∃ (z : T ⟶ (SSet.segalDiagram M).obj (show FinBasedSet.Skel from (2 : ℕ)))
    (e : T ⟶ (SSet.segalDiagram M).obj (show FinBasedSet.Skel from (0 : ℕ))),
    z ≫ (SSet.segalDiagram M).map (FinBasedSet.rho 2 0) = f ∧
      z ≫ (SSet.segalDiagram M).map (FinBasedSet.fold 2) =
        e ≫ (SSet.segalDiagram M).map (FinBasedSet.fold 0)

/-- A map `j : U → M` of commutative monoids in `X` *exhibits `U` as the units of `M`*: composition
with `j` is a bijection from the maps `T → U⟨1⟩` to the invertible maps `T → M⟨1⟩`. In spaces this
says that `U⟨1⟩` is the union of the components of `M⟨1⟩` that are invertible in `π₀`. -/
def IsUnits {U M : ((ihom finPointed).obj X) _⦋0⦌} (j : SSet.Edge U M) : Prop :=
  ∀ T : SSet.hoFunctor.obj X,
    Set.BijOn (fun g : T ⟶ SSet.hoObj ((SSet.homOfVertex U).app _ (SSet.finPointedVertex 1)) =>
      g ≫ component j (SSet.finPointedVertex 1)) Set.univ {f | IsInvertible (SSet.homOfVertex M) f}

/-- The functor `(F, G) ↦ ((k, l) ↦ F k × G l)` on functors with values in `X`, for a product `μ`
on `X`. -/
def externalProduct (K L : SSet.{u}) (μ : X ⊗ X ⟶ X) :
    (ihom K).obj X ⊗ (ihom L).obj X ⟶ (ihom (K ⊗ L)).obj X :=
  curry (lift ((fst K L ⊗ₘ fst _ _) ≫ (ihom.ev K).app X)
    ((snd K L ⊗ₘ snd _ _) ≫ (ihom.ev L).app X) ≫ μ)

/-- The commutative monoid `⟨n⟩ ↦ e(B⟨n⟩)` of a commutative algebra `B` in `V`, for a functor `e`
on `V`. -/
def algebraMonoid {V : SSet.{u}} (q : V ⟶ NFin.{u}) (e : V ⟶ X) :
    commutativeAlgebras q ⟶ (ihom finPointed.{u}).obj X :=
  (operadAlgebras (𝟙 NFin.{u}) q).ι ≫ (ihom NFin.{u}).map e ≫ (pre toNFin.{u}).app X

end ComplementaryLemmas.CartierDuality

open ComplementaryLemmas.CartierDuality InfinityFoundations

namespace AlgebraicGeometry.Spectral

/-- An `E∞`-ring `A`, given by the symmetric monoidal ∞-category `Mod_A` of its modules, together
with the mapping spaces of the ∞-category `CAlg_A` of `E∞`-algebras over `A`, which are the
commutative algebras in `Mod_A`, and the functors `M ↦ Ω^∞M` and `B ↦ GL₁(B)`.

These functors are determined up to equivalence by the properties asked of them: `mapping` by the
arrows of `CAlg_A`, `points` by the maps out of the unit, and `units` as the invertible components
of `Ω^∞B` with its multiplication.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.3.8.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.3.10.
Catalogue: ht-def-finite-flat-commutative-group-scheme-over-an-e-infinity-ring. -/
structure AlgebrasOver where
  /-- The symmetric monoidal ∞-category `Mod_A` of `A`-modules. -/
  modules : SymmetricMonoidalInfinityCategory.{w + 1}
  /-- `modules` is the ∞-category of modules over an `E∞`-ring. -/
  isModuleCategory : IsModuleCategory.{w} modules
  /-- The mapping spaces `Map(B, B')` of `CAlg_A`, a functor of `B` and `B'`. -/
  mapping : SSet.op (commutativeAlgebras modules.proj) ⊗ commutativeAlgebras modules.proj ⟶
    SSet.infinityCategoryOfSpaces.{w}
  /-- `mapping` classifies the arrows of `CAlg_A`. -/
  isClassified_mapping :
    IsClassifiedBySpaces (SSet.twistedDiagonal (commutativeAlgebras modules.proj)) mapping
  /-- The functor `(M₁, …, Mₙ) ↦ Ω^∞M₁ × ⋯ × Ω^∞Mₙ` on families of `A`-modules. -/
  points : modules.total ⟶ SSet.infinityCategoryOfSpaces.{w}
  /-- `points` is the space of maps out of the empty family: a map from it to `M` is a map from
  the unit `A` to `M`. -/
  isClassified_points :
    IsClassifiedBySpaces (altSlice.forget (SSet.const ((evalVertex modules.total (NFin.pt 0)).app _
      (unitAlgebra modules).1) : Δ[0] ⟶ modules.total)) points
  /-- The units functor `GL₁` from `CAlg_A` to connective spectra. -/
  units : ((ihom (commutativeAlgebras modules.proj : SSet.{w + 1})).obj
    (SSet.commGroupObjects SSet.infinityCategoryOfSpaces.{w})) _⦋0⦌
  /-- The inclusion `GL₁(B) → Ω^∞B`, a map of commutative monoids natural in `B`. -/
  unitsInclusion : SSet.Edge
    (((ihom (commutativeAlgebras modules.proj : SSet.{w + 1})).map
      (SSet.commGroupObjects SSet.infinityCategoryOfSpaces.{w}).ι).app _ units)
    (SSet.diagramVertex (algebraMonoid modules.proj points))
  /-- `GL₁(B)` is the union of the components of `Ω^∞B` that are invertible in `π₀B`. -/
  isUnits_unitsInclusion (B : (commutativeAlgebras modules.proj : SSet.{w + 1}) _⦋0⦌) :
    IsUnits (unitsInclusion.map (SSet.evalAt _ B))

namespace AlgebrasOver

variable (C : AlgebrasOver.{w})

/-- The ∞-category `CAlg_A` of `E∞`-algebras over `A`. -/
abbrev algebras : SSet.{w + 1} := commutativeAlgebras C.modules.proj

instance algebras_quasicategory : C.algebras.Quasicategory :=
  have := C.modules.isSymmetricMonoidal.isCoCartesianFibration.1
  quasicategory_commutativeAlgebras

/-- `A` as an algebra over itself. -/
abbrev base : C.algebras _⦋0⦌ := unitAlgebra C.modules

/-- The ∞-category `S` of spaces. -/
abbrev spaces (_ : AlgebrasOver.{w}) : SSet.{w + 1} := SSet.infinityCategoryOfSpaces.{w}

instance spaces_quasicategory : C.spaces.Quasicategory :=
  SSet.quasicategory_infinityCategoryOfSpaces

/-- The ∞-category `Spcn` of connective spectra, as the grouplike commutative monoids in `S`
(Hopkins–Lurie, Notation 5.3.7). -/
abbrev connective : SSet.{w + 1} := SSet.commGroupObjects C.spaces

/-- The functor `Ω^∞ : Spcn → S`. -/
def omegaInfinity : (C.connective : SSet.{w + 1}) ⟶ C.spaces :=
  (SSet.commGroupObjects C.spaces).ι ≫ SSet.evalAt C.spaces (SSet.finPointedVertex 1)

/-- `B ↦ Map_{CAlg_A}(B, -)`, the functor `CAlg_A → S` corepresented by `B`. -/
def corepresented (B : C.algebras _⦋0⦌) : ((ihom C.algebras).obj C.spaces) _⦋0⦌ :=
  (curry ((β_ _ _).hom ≫ C.mapping)).app _ (SSet.opObjEquiv.symm B)

/-- `B` is *finite flat* over `A`: as an `A`-module it is a direct summand of `Aⁿ` for some `n`.
This is the same as `B` being flat with `π₀B` finitely generated and projective over `π₀A`. -/
def IsFiniteFlat (B : C.algebras _⦋0⦌) : Prop :=
  ∃ (n : ℕ) (F : Cofan fun _ : Fin n =>
      SSet.hoObj ((commutativeAlgebraForget C.modules.proj).app _ C.base)),
    Nonempty (IsColimit F) ∧
      Nonempty (Retract (SSet.hoObj ((commutativeAlgebraForget C.modules.proj).app _ B)) F.pt)

/-- The ∞-category `Fun(CAlg_A, Spcn)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.3.8.
Catalogue: ht-def-finite-flat-commutative-group-scheme-over-an-e-infinity-ring. -/
abbrev functors : SSet.{w + 1} := (ihom C.algebras).obj C.connective

/-- The composite `Ω^∞ ∘ G : CAlg_A → S`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.3.8.
Catalogue: ht-def-finite-flat-commutative-group-scheme-over-an-e-infinity-ring. -/
abbrev omegaInfinityComp (G : C.functors _⦋0⦌) : ((ihom C.algebras).obj C.spaces) _⦋0⦌ :=
  ((ihom C.algebras).map C.omegaInfinity).app _ G

/-- `G : CAlg_A → Spcn` is a finite flat commutative group scheme over `A`: `Ω^∞ ∘ G` is
corepresented by an `A`-algebra `B` that is finite flat over `A`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.3.8.
Catalogue: ht-def-finite-flat-commutative-group-scheme-over-an-e-infinity-ring. -/
def IsFiniteFlatGroupScheme (G : C.functors _⦋0⦌) : Prop :=
  ∃ B, C.IsFiniteFlat B ∧
    Nonempty (SSet.hoObj (C.omegaInfinityComp G) ≅ SSet.hoObj (C.corepresented B))

/-- `FF_A`: the full sub-∞-category of `Fun(CAlg_A, Spcn)` on the finite flat group schemes.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.3.8.
Catalogue: ht-def-finite-flat-commutative-group-scheme-over-an-e-infinity-ring. -/
def finiteFlatGroupSchemes : C.functors.Subcomplex :=
  SSet.fullSubcomplex _ C.IsFiniteFlatGroupScheme

end AlgebrasOver

end AlgebraicGeometry.Spectral

namespace ComplementaryLemmas.CartierDuality

open AlgebraicGeometry.Spectral

variable (C : AlgebrasOver.{w})

/-- The ∞-category of functors of an `E∞`-algebra over `A` and two finite pointed sets, with spaces
as values. -/
abbrev biFunctors : SSet.{w + 1} :=
  (ihom C.algebras).obj ((ihom (finPointed.{w + 1} ⊗ finPointed.{w + 1})).obj C.spaces)

/-- The functor `K ↦ (⟨m⟩, ⟨n⟩ ↦ K(⟨m⟩ ∧ ⟨n⟩))` on `Fun(CAlg_A, Spcn)`. -/
def onSmash : C.functors ⟶ biFunctors C :=
  (ihom C.algebras).map ((SSet.commGroupObjects C.spaces).ι ≫
    (pre SSet.finPointedSmash.{w + 1}).app C.spaces)

end ComplementaryLemmas.CartierDuality

namespace AlgebraicGeometry.Spectral.AlgebrasOver

variable (C : AlgebrasOver.{w})

/-- The smash product `X ⊗ Y` of connective spectra, recorded by the functor
`⟨m⟩, ⟨n⟩ ↦ X⟨m⟩ × Y⟨n⟩`: a map `X ⊗ Y → Z` is a bilinear map, that is, a natural transformation
from this functor to `⟨m⟩, ⟨n⟩ ↦ Z(⟨m⟩ ∧ ⟨n⟩)`.
See more: Lurie, Elliptic Cohomology I, Notation 3.6.2.
Catalogue: ht-def-cartier-pairing. -/
def smash : (C.connective : SSet.{w + 1}) ⊗ (C.connective : SSet.{w + 1}) ⟶
    (ihom (finPointed.{w + 1} ⊗ finPointed.{w + 1})).obj C.spaces :=
  ((SSet.commGroupObjects C.spaces).ι ⊗ₘ (SSet.commGroupObjects C.spaces).ι) ≫
    externalProduct _ _ SpacesProduct.map

/-- The pointwise smash product `(G, H) ↦ G ⊗ H` on `Fun(CAlg_A, Spcn)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.3.11.
Catalogue: ht-def-cartier-pairing. -/
def tensor : C.functors ⊗ C.functors ⟶ biFunctors C :=
  curry (lift (C.algebras ◁ fst _ _ ≫ (ihom.ev C.algebras).app C.connective)
    (C.algebras ◁ snd _ _ ≫ (ihom.ev C.algebras).app C.connective) ≫ C.smash)

/-- A Cartier pairing of `G` and `H`: a natural transformation `β : G ⊗ H → GL₁` of functors
`CAlg_A → Spcn`, i.e. a point of `Cart(G, H) = Map(G ⊗ H, GL₁)`. It is given by the bilinear maps
`G(B)⟨m⟩ × H(B)⟨n⟩ → GL₁(B)(⟨m⟩ ∧ ⟨n⟩)`, natural in `B`, `⟨m⟩` and `⟨n⟩`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.3.11.
Catalogue: ht-def-cartier-pairing. -/
abbrev CartierPairing (G H : C.functors _⦋0⦌) : Type (w + 1) :=
  SSet.Edge (C.tensor.app _ (G, H)) ((onSmash C).app _ C.units)

/-- The space `Cart(G, H) = Map_{Fun(CAlg_A, Spcn)}(G ⊗ H, GL₁)` of Cartier pairings of `G` with
`H`, as the right mapping space `Hom^R(G ⊗ H, GL₁)`; its vertices are the Cartier pairings.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.3.11.
Catalogue: ht-def-cartier-pairing. -/
abbrev cartierPairingSpace (G H : C.functors _⦋0⦌) : SSet.{w + 1} :=
  (SSet.homR (biFunctors C) (C.tensor.app _ (G, H)) ((onSmash C).app _ C.units)).toSSet

/-- `G ⊗ - ` on the homotopy category of `Fun(CAlg_A, Spcn)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.3.11.
Catalogue: ht-def-cartier-dual-of-a-commutative-finite-flat-group-scheme-over. -/
def tensorLeft (G : C.functors _⦋0⦌) :
    ((SSet.truncation 2).obj C.functors).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (biFunctors C)).HomotopyCategory :=
  (SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse _ _).obj (SSet.hoObj G) ⋙
    SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map C.tensor)

/-- `- ⊗ H` on the homotopy category of `Fun(CAlg_A, Spcn)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 5.3.13.
Catalogue: ht-def-cartier-dual-of-a-commutative-finite-flat-group-scheme-over. -/
def tensorRight (H : C.functors _⦋0⦌) :
    ((SSet.truncation 2).obj C.functors).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (biFunctors C)).HomotopyCategory :=
  (SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse _ _).flip.obj (SSet.hoObj H) ⋙
    SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map C.tensor)

end AlgebraicGeometry.Spectral.AlgebrasOver

namespace ComplementaryLemmas.CartierDuality

open AlgebraicGeometry.Spectral

variable (C : AlgebrasOver.{w})

/-- The functor `H ↦ G ⊗ H` on `FF_A`. -/
def tensorFrom (G : C.functors _⦋0⦌) :
    (C.finiteFlatGroupSchemes : SSet.{w + 1}) ⟶ biFunctors C :=
  lift (SSet.const G) C.finiteFlatGroupSchemes.ι ≫ C.tensor

/-- The functor `G ↦ G ⊗ H` on `FF_A`. -/
def tensorTo (H : C.functors _⦋0⦌) :
    (C.finiteFlatGroupSchemes : SSet.{w + 1}) ⟶ biFunctors C :=
  lift C.finiteFlatGroupSchemes.ι (SSet.const H) ≫ C.tensor

variable {C}

/-- A Cartier pairing of `G` with an object `H` of `FF_A`, as an edge out of the value at `H` of
`G ⊗ -`. -/
def pairingFrom {G : C.functors _⦋0⦌} {H : (C.finiteFlatGroupSchemes : SSet.{w + 1}) _⦋0⦌}
    (β : C.CartierPairing G H.1) :
    SSet.Edge ((tensorFrom C G).app _ H) ((onSmash C).app _ C.units) :=
  SSet.Edge.mk β.edge (β.src_eq.trans (congrArg (fun z => C.tensor.app _ (z, H.1))
    (SSet.const_app_vertex G H).symm)) β.tgt_eq

/-- A Cartier pairing of an object `G` of `FF_A` with `H`, as an edge out of the value at `G` of
`- ⊗ H`. -/
def pairingTo {G : (C.finiteFlatGroupSchemes : SSet.{w + 1}) _⦋0⦌} {H : C.functors _⦋0⦌}
    (β : C.CartierPairing G.1 H) :
    SSet.Edge ((tensorTo C H).app _ G) ((onSmash C).app _ C.units) :=
  SSet.Edge.mk β.edge (β.src_eq.trans (congrArg (fun z => C.tensor.app _ (G.1, z))
    (SSet.const_app_vertex H G).symm)) β.tgt_eq

end ComplementaryLemmas.CartierDuality

namespace AlgebraicGeometry.Spectral.AlgebrasOver

variable (C : AlgebrasOver.{w})

/-- `β : G ⊗ H → GL₁` is left universal: `H` lies in `FF_A` and, for every `H' ∈ FF_A`, the map
`f ↦ β ∘ (G ⊗ f)` is a homotopy equivalence `Map(H', H) → Cart(G, H')`. The mapping spaces are read
in the opposite ∞-categories, where `β` is a universal arrow.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.3.11.
See more: Lurie, Elliptic Cohomology I, Construction 6.3.1.
Catalogue: ht-def-cartier-dual-of-a-commutative-finite-flat-group-scheme-over. -/
def IsLeftUniversal {G H : C.functors _⦋0⦌} (β : C.CartierPairing G H) : Prop :=
  ∃ h : H ∈ C.finiteFlatGroupSchemes.obj _, IsUniversalArrow
    (d := SSet.opObjEquiv.symm (⟨H, h⟩ : (C.finiteFlatGroupSchemes : SSet.{w + 1}) _⦋0⦌))
    (SSet.opFunctor.map (tensorFrom C G)) (opEdge (pairingFrom β))

/-- `β : G ⊗ H → GL₁` is right universal: `G` lies in `FF_A` and, for every `G' ∈ FF_A`, the map
`f ↦ β ∘ (f ⊗ H)` is a homotopy equivalence `Map(G', G) → Cart(G', H)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 5.3.13.
See more: Lurie, Elliptic Cohomology I, Construction 6.3.1.
Catalogue: ht-def-cartier-dual-of-a-commutative-finite-flat-group-scheme-over. -/
def IsRightUniversal {G H : C.functors _⦋0⦌} (β : C.CartierPairing G H) : Prop :=
  ∃ h : G ∈ C.finiteFlatGroupSchemes.obj _, IsUniversalArrow
    (d := SSet.opObjEquiv.symm (⟨G, h⟩ : (C.finiteFlatGroupSchemes : SSet.{w + 1}) _⦋0⦌))
    (SSet.opFunctor.map (tensorTo C H)) (opEdge (pairingTo β))

/-- `H` is a Cartier dual `D(G)` of `G`: `G` and `H` lie in `FF_A` and some Cartier pairing
`G ⊗ H → GL₁` is left universal.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.3.11.
See more: Lurie, Elliptic Cohomology I, Construction 6.3.1.
Catalogue: ht-def-cartier-dual-of-a-commutative-finite-flat-group-scheme-over. -/
def IsCartierDual (G H : C.functors _⦋0⦌) : Prop :=
  C.IsFiniteFlatGroupScheme G ∧ C.IsFiniteFlatGroupScheme H ∧
    ∃ β : C.CartierPairing G H, C.IsLeftUniversal β

end AlgebraicGeometry.Spectral.AlgebrasOver

/-- The discrete ℤ-module `ℚ_p/ℤ_p`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.3.23.
Catalogue: ht-def-pontryagin-dual. -/
abbrev Padic.QuotPadicInt (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup

/-- A ℤ-module spectrum `M` is `p`-finite: every `π_m M = H^{-m} M` is a finite abelian `p`-group,
and `π_m M = 0` for `|m|` large.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.3.20.
Catalogue: ht-def-p-finite-z-module-spectra. -/
def DerivedCategory.IsPFinite [HasDerivedCategory.{w} AddCommGrpCat.{0}] (p : ℕ)
    (M : DerivedCategory AddCommGrpCat.{0}) : Prop :=
  (∀ m : ℤ, Finite ((homologyFunctor AddCommGrpCat.{0} (-m)).obj M) ∧
      ∃ k : ℕ, Nat.card ((homologyFunctor AddCommGrpCat.{0} (-m)).obj M) = p ^ k) ∧
    ∃ N : ℕ, ∀ m : ℤ, (N : ℤ) < |m| → Subsingleton ((homologyFunctor AddCommGrpCat.{0} m).obj M)

/-- `Mod_ℤ^{p-fin}`: the full subcategory of `Mod_ℤ` on the `p`-finite ℤ-module spectra.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.3.20.
Catalogue: ht-def-p-finite-z-module-spectra. -/
abbrev DerivedCategory.PFinite [HasDerivedCategory.{w} AddCommGrpCat.{0}] (p : ℕ) : Type _ :=
  ObjectProperty.FullSubcategory (DerivedCategory.IsPFinite.{w} p)

/-- The Pontryagin dual `M* = (ℚ_p/ℤ_p)^M` of a complex `M`: `(M*)ⁿ = Hom(M^{-n}, ℚ_p/ℤ_p)`, with
differential `f ↦ d ≫ f`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 5.3.23.
Catalogue: ht-def-pontryagin-dual. -/
def CochainComplex.pontryaginDual (p : ℕ) [Fact p.Prime]
    (M : CochainComplex AddCommGrpCat.{0} ℤ) : CochainComplex AddCommGrpCat.{0} ℤ :=
  CochainComplex.of (fun n ↦ AddCommGrpCat.of (M.X (-n) ⟶ AddCommGrpCat.of (Padic.QuotPadicInt p)))
    (fun n ↦ AddCommGrpCat.ofHom (Preadditive.leftComp _ (M.d (-(n + 1)) (-n))))
    (fun n ↦ by
      ext f
      simp only [Preadditive.leftComp, AddCommGrpCat.hom_comp, ConcreteCategory.hom_ofHom,
        AddMonoidHom.coe_comp, AddMonoidHom.mk'_apply, Function.comp_apply,
        HomologicalComplex.d_comp_d_assoc, zero_comp, AddCommGrpCat.hom_zero,
        AddMonoidHom.zero_apply])
