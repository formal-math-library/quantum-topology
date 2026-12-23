import Canon.AlgebraicTopology.GeneralizedCohomology.Basic
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.RingSpace
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Homotopy.Equiv

/-!
# The Zariski spectrum of an `E∞` ring space

The path components of an `E∞` ring space as a ring, its homotopy groups as modules over it, flat
maps, the Zariski spectrum of prime ideals, and localisations at one element.
-/

universe u

open CategoryTheory Opposite TopPair TensorProduct
open scoped Topology Topology.Homotopy

/-- The space `X` is homotopy equivalent to a Hausdorff CW complex. -/
def TopCat.HasCWHomotopyType (X : TopCat.{u}) : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y), T2Space Y ∧
    Nonempty (Topology.CWComplex (Set.univ : Set Y)) ∧ Nonempty (ContinuousMap.HomotopyEquiv X Y)

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}}

instance Hom.instTopologicalSpace (A B : EInfinityRingSpace P) : TopologicalSpace (Hom A B) :=
  .induced Hom.toContinuousMap inferInstance

/-- The space of strict maps from `A` to `B`, those that commute with both actions on the nose.
`A` is not replaced by a cofibrant ring space, so this is not the derived mapping space: an
equivalence in either variable may change it. -/
def mappingSpace (A B : EInfinityRingSpace P) : TopCat.{u} := TopCat.of (Hom A B)

/-- A commutative ring that is identified with the path components of `A`, with `pi0Add` as sum and
`pi0Mul` as product. -/
structure Pi0Ring (A : EInfinityRingSpace P) where
  /-- The ring. -/
  ring : CommRingCat.{u}
  /-- Its elements are the path components. -/
  equiv : ring ≃ ZerothHomotopy A.carrier
  map_add (x y : ring) : equiv (x + y) = A.pi0Add (equiv x) (equiv y)
  map_mul (x y : ring) : equiv (x * y) = A.pi0Mul (equiv x) (equiv y)

/-- The homotopy group `π_(n + 1)` of `A` at the zero of `A` as a module over the ring `R` of path
components. The component of a point `a` multiplies a class by multiplying the values of a
representative by `a`. -/
structure HomotopyModule (A : EInfinityRingSpace P) (R : A.Pi0Ring) (n : ℕ) where
  /-- The module. -/
  mod : ModuleCat.{u} R.ring
  /-- Its elements are the elements of the homotopy group. -/
  equiv : mod ≃ π_ (n + 1) A.carrier A.zero
  map_add (x y : mod) : equiv (x + y) = equiv x * equiv y
  map_smul (a : A.carrier) (c : P.mul.ops 2) (γ γ' : Ω^ (Fin (n + 1)) A.carrier A.zero) :
    (∀ t, γ' t = A.mulAct.act c ![a, γ t]) →
      equiv (R.equiv.symm (.mk a) • equiv.symm ⟦γ⟧) = ⟦γ'⟧

/-- What shows that the map `f` is flat: a flat homomorphism of the rings of path components that
`f` induces, and, for every `n`, a bijection onto `π_(n + 1)` of `B` from the extension of scalars
of `π_(n + 1)` of `A` that `f` induces. -/
structure Hom.FlatStructure {A B : EInfinityRingSpace P} (f : Hom A B) where
  /-- The ring of path components of `A`. -/
  R : A.Pi0Ring
  /-- The ring of path components of `B`. -/
  S : B.Pi0Ring
  /-- The homomorphism that `f` induces on path components. -/
  φ : R.ring ⟶ S.ring
  φ_mk (a : A.carrier) : S.equiv (φ.hom (R.equiv.symm (.mk a))) = .mk (f.toContinuousMap a)
  flat : φ.hom.Flat
  /-- The homotopy groups of `A` as modules. -/
  M (n : ℕ) : A.HomotopyModule R n
  /-- The homotopy groups of `B` as modules. -/
  N (n : ℕ) : B.HomotopyModule S n
  /-- The map that `f` induces from the extension of scalars of the homotopy group of `A` to that of
  `B`. -/
  tensorMap (n : ℕ) : letI := φ.hom.toAlgebra; (M n).mod ⊗[R.ring] S.ring →+ (N n).mod
  tensorMap_tmul (n : ℕ) (γ : Ω^ (Fin (n + 1)) A.carrier A.zero)
    (γ' : Ω^ (Fin (n + 1)) B.carrier B.zero) (s : S.ring) :
    (∀ t, γ' t = f.toContinuousMap (γ t)) →
      letI := φ.hom.toAlgebra; tensorMap n ((M n).equiv.symm ⟦γ⟧ ⊗ₜ s) = s • (N n).equiv.symm ⟦γ'⟧
  bijective (n : ℕ) : Function.Bijective (tensorMap n)

/-- The map `f` is flat: it is so on path components, and the higher homotopy groups of `B` are
those of `A` with the scalars extended. -/
def Hom.IsFlat {A B : EInfinityRingSpace P} (f : Hom A B) : Prop := Nonempty f.FlatStructure

/-- The prime ideals of the path components of `A`, for `pi0Add` as sum and `pi0Mul` as product. -/
structure ZariskiSpectrum (A : EInfinityRingSpace P) where
  /-- The path components in the ideal. -/
  asIdeal : Set (ZerothHomotopy A.carrier)
  zero_mem : ZerothHomotopy.mk A.zero ∈ asIdeal
  add_mem {a b : ZerothHomotopy A.carrier} : a ∈ asIdeal → b ∈ asIdeal → A.pi0Add a b ∈ asIdeal
  mul_mem (a : ZerothHomotopy A.carrier) {b : ZerothHomotopy A.carrier} :
    b ∈ asIdeal → A.pi0Mul a b ∈ asIdeal
  one_notMem : ZerothHomotopy.mk A.one ∉ asIdeal
  mem_or_mem {a b : ZerothHomotopy A.carrier} :
    A.pi0Mul a b ∈ asIdeal → a ∈ asIdeal ∨ b ∈ asIdeal

/-- The prime ideals that do not contain `f`. -/
def ZariskiSpectrum.basicOpen (A : EInfinityRingSpace P) (f : ZerothHomotopy A.carrier) :
    Set A.ZariskiSpectrum :=
  {p | f ∉ p.asIdeal}

instance ZariskiSpectrum.instTopologicalSpace (A : EInfinityRingSpace P) :
    TopologicalSpace A.ZariskiSpectrum :=
  .generateFrom (Set.range (ZariskiSpectrum.basicOpen A))

/-- The map `g` sends the points of the component `f` to components that have an inverse for the
product. -/
def Hom.InvertsPi0 {A B : EInfinityRingSpace P} (g : Hom A B) (f : ZerothHomotopy A.carrier) :
    Prop :=
  ∀ a, ZerothHomotopy.mk a = f →
    ∃ w, B.pi0Mul (.mk (g.toContinuousMap a)) w = ZerothHomotopy.mk B.one

/-- What shows that the map `ι` is a localisation at `f`: on the rings of path components and on
every homotopy group `π_(n + 1)` it is the localisation at the powers of `f`. -/
structure Hom.LocalizationStructure {A L : EInfinityRingSpace P} (ι : Hom A L)
    (f : ZerothHomotopy A.carrier) where
  inverts : ι.InvertsPi0 f
  /-- The ring of path components of `A`. -/
  R : A.Pi0Ring
  /-- The ring of path components of `L`. -/
  S : L.Pi0Ring
  /-- The homomorphism that `ι` induces on path components. -/
  φ : R.ring ⟶ S.ring
  φ_mk (a : A.carrier) : S.equiv (φ.hom (R.equiv.symm (.mk a))) = .mk (ι.toContinuousMap a)
  isLocalization : letI := φ.hom.toAlgebra; IsLocalization.Away (R.equiv.symm f) S.ring
  /-- The homotopy groups of `A` as modules. -/
  M (n : ℕ) : A.HomotopyModule R n
  /-- The homotopy groups of `L` as modules. -/
  N (n : ℕ) : L.HomotopyModule S n
  /-- The map that `ι` induces on the homotopy groups. -/
  homotopyMap (n : ℕ) : (M n).mod ⟶ (ModuleCat.restrictScalars φ.hom).obj (N n).mod
  homotopyMap_mk (n : ℕ) (γ : Ω^ (Fin (n + 1)) A.carrier A.zero)
    (γ' : Ω^ (Fin (n + 1)) L.carrier L.zero) :
    (∀ t, γ' t = ι.toContinuousMap (γ t)) →
      (N n).equiv ((homotopyMap n).hom ((M n).equiv.symm ⟦γ⟧)) = ⟦γ'⟧
  isLocalizedModule (n : ℕ) : IsLocalizedModule.Away (R.equiv.symm f) (homotopyMap n).hom

/-- The map `ι` is a localisation at `f`: on path components and on the higher homotopy groups it is
the localisation at the powers of `f`. -/
def Hom.IsLocalization {A L : EInfinityRingSpace P} (ι : Hom A L) (f : ZerothHomotopy A.carrier) :
    Prop :=
  Nonempty (ι.LocalizationStructure f)

/-- A localisation of `A` at `f`. -/
structure Localization (A : EInfinityRingSpace P) (f : ZerothHomotopy A.carrier) where
  /-- The ring space. -/
  obj : EInfinityRingSpace P
  /-- The map of `A` to it. -/
  map : Hom A obj
  isLocalization : map.IsLocalization f

end EInfinityRingSpace
