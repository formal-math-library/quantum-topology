import Canon.DerivedGeometry.AlmostFiniteType
import Canon.DerivedGeometry.ClassicalAmong
import Canon.DerivedGeometry.DG.Coherent
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.DGCategory
import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.DerivedGeometry.QCoh
import Canon.DerivedGeometry.ZariskiOpen

/-!
# Coherent sheaves on derived schemes

Most conditions on a derived scheme and on its sheaves are read at its affine open points: the points
that corepresent a Zariski open subprestack, openness being measured on the spectra of `π₀`.

## Main definitions

* `DerivedGeometry.Prestack.IsAffineOpenPoint Y y`;
* `DerivedGeometry.Prestack.IsLocallyAlmostFiniteType Y`;
* `DerivedGeometry.Prestack.IsClassical Y`;
* `DerivedGeometry.Prestack.connectiveSheaves Y`;
* `DerivedGeometry.Prestack.coherentSheaves Y`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The point `y` is an affine open: it is initial among the points of some Zariski open
subprestack, so that subprestack is the spectrum of its algebra.

See more: gaitsgory-rozenblyum-vol1 p.186
Convention: an open embedding of an affine is given by its point, the corepresenting one of a Zariski open subprestack; openness is measured on spectra of π₀; any prestack and ground ring are allowed. -/
def IsAffineOpenPoint (Y : Prestack k) (y : Y.points _⦋0⦌) : Prop :=
  ∃ P : Set (Y.points _⦋0⦌), IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P ∧
    ∃ h : y ∈ (InfinityCat.fullSubcomplex Y.points P).obj (op ⦋0⦌),
      InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex Y.points P : SSet.{u + 1}))
        ⟨y, h⟩

/-- A derived scheme is *locally almost of finite type* if it is so as a prestack: it is convergent,
and for each `n` its points on `n`-truncated algebras commute with filtered colimits. Over a field
of characteristic zero this is the definition of the source, convergence and left Kan extension from
the algebras of finite type
(`DerivedGeometry.Prestack.isLocallyAlmostFiniteType_iff_isLeftKanExtendedFromFinite`). For a
quasi-compact scheme over a field of characteristic zero this says that the algebras of its affine
opens are almost of finite type
(`FurtherNotions.LocallyFiniteScheme.isLocallyAlmostFiniteType_iff_forall_isAffineOpenPoint`), or those
of the affine opens of one cover
(`FurtherNotions.LocallyFiniteScheme.isLocallyAlmostFiniteType_iff_exists_affineCover`).

See more: gaitsgory-rozenblyum-vol1 p.164
See more: gaitsgory-rozenblyum-vol1 p.143
Convention: any prestack is allowed, over any commutative ring, where the source works over a field of characteristic zero; schemes need not be separated. -/
def IsLocallyAlmostFiniteType (Y : Prestack k) : Prop :=
  IsLocallyAlmostOfFiniteType Y

/-- A derived scheme is *classical*, that is, `0`-coconnective, if it is so as a derived stack: it is
recovered from its points over ordinary algebras.  Its affine opens then have discrete algebras, and
for a scheme it is enough that those of one atlas are discrete
(`DerivedGeometry.Prestack.isClassical_iff_of_cover`).

See more: gaitsgory-rozenblyum-vol1 p.136
Convention: classical is meant as a stack: a derived scheme is 0-coconnective as an object of Stk, the stackified left Kan extension of its restriction to ordinary algebras; the source shows that this says that its affine opens are classical; it is stated for any prestack; schemes need not be separated. -/
def IsClassical (Y : Prestack k) : Prop :=
  IsClassicalAmong IsDerivedStack Y.obj

variable [Algebra ℚ k]

/-- The tuple of modules that a quasi-coherent sheaf gives at a dg point. -/
noncomputable def valueTuple (Y : Prestack k) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) : SemifreeTuple k :=
  tupleOf ((evaluation Y y).app _ F.1).1

/-- The connective quasi-coherent sheaves: those whose module at every point has no homology in
negative degrees, that is, no cohomology in positive degrees.

See more: gaitsgory-rozenblyum-vol1 p.186
Convention: homological degrees; connectivity is tested at all points presented by semifree dg algebras, being stable under base change. -/
def connectiveSheaves (Y : Prestack k) : Set ((QCoh Y : SSet.{u + 1}) _⦋0⦌) :=
  {F | ∀ y a, ∀ n : ℤ, n < 0 → ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes n}

/-- The coherent sheaves: those with cohomology in finitely many degrees, each coherent on the
underlying classical scheme. On an affine scheme they are the coherent modules of global sections
(`DerivedGeometry.Prestack.mem_coherentObjects_iff_of_isStronglyInitial`), and over a field of
characteristic zero it is enough to look at the charts of one finite affine cover
(`DerivedGeometry.Prestack.mem_coherentObjects_iff_of_charts`).

See more: gaitsgory-rozenblyum-vol1 p.217
Convention: read on all affine opens, with one bound on the degrees for all of them; coherent means finitely generated over π₀, the same for schemes almost of finite type; any prestack is allowed, the source having schemes almost of finite type, and where there are no affine opens every sheaf is coherent. -/
def coherentObjects (Y : Prestack k) :
    Set ((QCoh Y : SSet.{u + 1}) _⦋0⦌) :=
  {F | (∃ b c : ℤ, ∀ y, IsAffineOpenPoint Y y.1.1 → ∀ a, ∀ n : ℤ, n < b ∨ c < n →
      ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes n) ∧
    ∀ y, IsAffineOpenPoint Y y.1.1 → ∀ a, ∀ n : ℤ,
      ((valueTuple Y F y).obj a).toDGModule.HasFiniteHomology n}

/-- The infinity-category `Coh(Y)` of a derived scheme: the full subcategory of `QCoh(Y)` on the
coherent sheaves, the bounded complexes with coherent cohomology.

See more: gaitsgory-rozenblyum-vol1 p.217
Convention: read on the affine opens, as for the coherent objects; any prestack is allowed, the source having schemes almost of finite type. -/
noncomputable abbrev coherentSheaves (Y : Prestack k) : SSet.{u + 1} :=
  InfinityCat.fullSubcomplex (QCoh Y : SSet.{u + 1}) (coherentObjects Y)

/-- The inclusion of the coherent in the quasi-coherent sheaves on a derived scheme.

See more: gaitsgory-rozenblyum-vol1 p.217
Convention: coherent is read on the affine opens, and any prestack is allowed, as for the coherent objects. -/
noncomputable abbrev coherentSheavesIncl (Y : Prestack k) : coherentSheaves Y ⟶ (QCoh Y : SSet.{u + 1}) :=
  (InfinityCat.fullSubcomplex (QCoh Y : SSet.{u + 1}) (coherentObjects Y)).ι

end DerivedGeometry.Prestack
