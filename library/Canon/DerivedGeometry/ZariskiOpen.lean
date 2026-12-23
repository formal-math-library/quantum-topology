import Canon.AlgebraicTopology.Quasicategory.LeftFibration.Basic
import Canon.InfinityCat.FullSubcomplex
import Canon.InfinityCat.StronglyInitial
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Zariski open subprestacks and affine covers

A prestack is given by its total space `p : X ⟶ B` over an infinity-category `B` of algebras with
a functor `π` to ordinary algebras, in the case of interest `π₀` of animated algebras.  A vertex
of `X` is a point; an edge pushes a point forward along a map of algebras.  An open subprestack is
cut out by a set of points: as open immersions are monomorphisms, nothing more is needed.

## Main definitions

* `DerivedGeometry.IsZariskiOpen π p P`: the points in `P` form a Zariski open subprestack.
* `DerivedGeometry.IsAffineSubprestack P`: this subprestack is corepresented by one of its points.
* `DerivedGeometry.HasFiniteAffineOpenCover π p`: finitely many affine Zariski opens cover `X`.
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B X : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
  (p : X ⟶ B)

/-- The ordinary algebra over which a point lies: `π₀` of its algebra. -/
noncomputable def pointRing (x : X _⦋0⦌) : CommAlgCat.{u} k :=
  nerveEquiv ((p ≫ π).app _ x)

/-- The map of ordinary algebras along which an edge pushes its source forward. -/
noncomputable def pointMap {x y : X _⦋0⦌} (e : SSet.Edge x y) : pointRing π p x ⟶ pointRing π p y :=
  nerve.homEquiv (e.map (p ≫ π))

/-- A set `P` of points of a prestack *is a Zariski open subprestack* if for every point `x`, over
an algebra `A`, there is an open subset `W` of `Spec π₀(A)` such that the pushforward of `x` along
a map `A ⟶ A'` lies in `P` exactly when `Spec π₀(A')` maps into `W`.  Thus the fibre product of
the subprestack with every affine point is the open subscheme `W`, with the higher homotopy of
the structure sheaf unchanged.  Nothing is asked of `p`, which for a prestack is a left fibration.

See more: ben-zvi-francis-nadler-integral-transforms p.22
Convention: the subprestack is the full subcomplex spanned by P, as open immersions are monomorphisms; the base B is any simplicial set with a map to the nerve of ordinary k-algebras, the case of interest being π₀ of animated algebras. -/
def IsZariskiOpen (P : Set (X _⦋0⦌)) : Prop :=
  ∀ x : X _⦋0⦌, ∃ W : TopologicalSpace.Opens (PrimeSpectrum (pointRing π p x)),
    ∀ (y : X _⦋0⦌) (e : SSet.Edge x y),
      y ∈ P ↔ Set.range (PrimeSpectrum.comap (pointMap π p e).hom.toRingHom) ⊆ (W : Set _)

/-- A set `P` of points spans an affine subprestack if the full subcomplex has an initial point,
by which it is then corepresented. -/
def IsAffineSubprestack (P : Set (X _⦋0⦌)) : Prop :=
  ∃ x : (InfinityCat.fullSubcomplex X P : SSet.{u + 1}) _⦋0⦌, InfinityCat.IsStronglyInitial x

/-- A prestack *has a finite cover by affine Zariski opens*: it has finitely many Zariski open
subprestacks, each an affine derived scheme, that is, corepresented by an algebra, such that every
point with values in a field lies in one of them.  A derived stack with such a cover is a
quasi-compact derived scheme: every Zariski open cover then has a finite refinement, as affines are
quasi-compact.  The last argument says that `p` is a left fibration, the form in which a functor to
spaces is given; for a prestack it is found without being written.

See more: ben-zvi-francis-nadler-integral-transforms p.22
Convention: a derived stack is its left fibration p over animated algebras B, with π = π₀; other p, B and π are a default; an open is affine, Spec A, if its total space has a strongly initial vertex; quasi-compact is stated as finiteness of one affine cover; covering is tested on points whose π₀ is a field. -/
def HasFiniteAffineOpenCover
    (_hp : SSet.leftFibrations p := by first | assumption | exact (_ : SSet.LFib _).property) :
    Prop :=
  ∃ (n : ℕ) (P : Fin n → Set (X _⦋0⦌)),
    (∀ i, IsZariskiOpen π p (P i) ∧ IsAffineSubprestack (P i)) ∧
      ∀ x : X _⦋0⦌, IsField (pointRing π p x) → ∃ i, x ∈ P i

end DerivedGeometry
