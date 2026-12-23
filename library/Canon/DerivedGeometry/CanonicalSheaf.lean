import Canon.DerivedGeometry.CanonicalModule
import Canon.DerivedGeometry.CanonicalSheaf.SmoothScheme
import Canon.DerivedGeometry.DG.DifferentialsMap
import Canon.DerivedGeometry.DG.HomologyModule
import Canon.DerivedGeometry.DG.ZeroHomologyMap

/-!
# The canonical sheaf in a homological degree

A quasi-coherent sheaf on a smooth scheme of pure dimension `d` is the canonical sheaf placed in
degree `n` if, on every affine open, its homology is the module of `d`-forms in degree `n` and zero
in all other degrees, compatibly with the restriction maps between affine opens.

## Main definitions

* `DerivedGeometry.Prestack.IsCanonicalSheafInDegree Y d n F`: `F` is the canonical sheaf of
  dimension `d` in homological degree `n`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The tuple of a vertex of the module family, at level zero of the forms. -/
abbrev levelZeroTuple (v : (moduleFamily k) _⦋0⦌) : ModuleTuple.{u} k :=
  (tupleOf v).forms.obj (op ⦋0⦌)

/-- The map of tuples at level zero of the forms that an edge of the module family gives. -/
def levelZeroMap {v w : (moduleFamily k) _⦋0⦌} (e : SSet.Edge v w) :
    levelZeroTuple v ⟶ levelZeroTuple w :=
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (moduleTuples k).Obj := e.edge
  let path := CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))
  eqToHom (congrArg levelZeroTuple e.src_eq.symm) ≫
    ((eHomEquiv SSet).symm (eHomEquiv SSet path ≫ S.map _ _)).1.app (op ⦋0⦌) ≫
      eqToHom (congrArg levelZeroTuple e.tgt_eq)

/-- Isomorphisms of the homology in degree `n` of the modules of a tuple with the module of
`d`-forms of the homology algebra of degree zero. -/
abbrev ModuleTuple.FormIsos (T : ModuleTuple.{u} k) (d : ℕ) (n : ℤ) : Type u :=
  ∀ a : Fin T.index.card,
    (T.obj a).homology n ≃ₗ[T.alg.zeroHomology] canonicalModule k T.alg.zeroHomology d

/-- Such isomorphisms `θ` and `θ'` are *compatible* with a map `f` of tuples if they turn the map
that `f` induces on homology into the map of forms. -/
def ModuleTuple.Hom.IsCompatible {T T' : ModuleTuple.{u} k} (f : T ⟶ T') {d : ℕ} {n : ℤ}
    (θ : T.FormIsos d n) (θ' : T'.FormIsos d n) : Prop :=
  ∀ a b, f.indexHom a = some b → ∀ (x : (T.obj a).cycles n) (x' : (T'.obj b).cycles n),
    (f.maps b).single a n x.1 x.2.1 = x'.1 →
      θ' b (QuotientAddGroup.mk x') =
        canonicalModuleMap (CommDGAlgCat.zeroHomologyMap f.algHom) d (θ a (QuotientAddGroup.mk x))

/-- A diagram `s` of tuples of modules *has canonical homology* on a set `P` of its vertices, of
dimension `d` in degree `n`, if on `P` the homology vanishes outside degree `n` and is, naturally
in the edges between points of `P`, the module of `d`-forms of the homology algebra of degree
zero in degree `n`. -/
def HasCanonicalHomology {K : SSet.{u + 1}} (s : K ⟶ moduleFamily k) (P : Set (K _⦋0⦌))
    (d : ℕ) (n : ℤ) : Prop :=
  ∃ θ : ∀ y ∈ P, (levelZeroTuple (s.app _ y)).FormIsos d n,
    (∀ y ∈ P, ∀ a, ∀ m ≠ n, ((levelZeroTuple (s.app _ y)).obj a).HomologyVanishes m) ∧
      ∀ y y' hy hy' (e : SSet.Edge y y'),
        ModuleTuple.Hom.IsCompatible (levelZeroMap (e.map s)) (θ y hy) (θ y' hy')

namespace Prestack

variable [Algebra ℚ k]

/-- The section of the module family over the dg points that a quasi-coherent sheaf is. -/
abbrev sheafSection {Y : Prestack k} (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k :=
  (SimplicialCategory.homEquiv' _ _).symm F.1.1.1

/-- The sheaf `F` *is the canonical sheaf of `Y`, placed in homological degree `n`*: `Y` is a smooth
scheme of pure dimension `d`, at every dg point of an affine open the homology of the value of `F`
vanishes outside degree `n`, and in degree `n` it is identified, linearly over the homology algebra
`R` of degree zero and compatibly with every map between such points, with the module `⋀ᵈ Ω` of `R`
over `k`.  So `F` is the canonical line bundle of `Y` shifted by `n`.

See more: standard textbooks
Convention: degree n is cohomological degree -n; maps between affine open points are restrictions to smaller affines; a prestack that is not a smooth scheme of pure dimension d has no canonical sheaf of dimension d; descent is not asked, a prestack having the sheaves of its stack. -/
def IsCanonicalSheafInDegree (Y : Prestack k) (d : ℕ) (n : ℤ)
    (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : Prop :=
  IsSmoothOfDimension Y d ∧
    HasCanonicalHomology (sheafSection F) {y | IsAffineOpenPoint Y y.1.1} d n

end Prestack

end DerivedGeometry

end
