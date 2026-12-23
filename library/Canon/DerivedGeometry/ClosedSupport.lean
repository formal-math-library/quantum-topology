import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.DerivedGeometry.DeRham
import Canon.DerivedGeometry.UnderlyingScheme
import Canon.InfinityCat.FullSubcomplex
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# D-modules killed by restriction to an open

For a closed immersion `i : Z ⟶ X` with open complement `j : W ⟶ X`, the D-modules on `X` with
support in `Z` are those whose pullback along `j` is zero.  The de Rham prestack sees only the
points on ordinary reduced algebras, so closed immersions and their complements are asked of the
underlying schemes.

## Main definitions

* `DerivedGeometry.Prestack.IsClosedImmersionWithComplement i j`;
* `DerivedGeometry.Prestack.dmodKilledBy j`: the D-modules killed by `j^*`;
* `DerivedGeometry.Prestack.IsMapOfAlgebraEdge e f`: a map of spectra comes from a map of
  algebras, as the origin of the affine line does.
-/

universe u

open CategoryTheory Simplicial AlgebraicGeometry Opposite

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Z W : Prestack k}

/-- Maps `i : Z ⟶ X` and `j : W ⟶ X` of prestacks are *a closed immersion of separated schemes
of finite type with its open complement* if they have underlying schemes and maps of schemes,
that of `X` is separated and of finite type over `k`, that of `i` is a closed immersion and that
of `j` an open immersion onto the complement of its image.

See more: standard textbooks
Convention: finite type is locally of finite type and quasi-compact; it and separatedness pass to the closed and the open subscheme; any prestacks with these schemes as their points on ordinary algebras are allowed, such as derived schemes. -/
def IsClosedImmersionWithComplement (i : Z ⟶ X) (j : W ⟶ X) : Prop :=
  ∃ (X₀ Z₀ W₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    (eX : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀)
    (eZ : (classicalPoints Z.obj).left ⟶ schemePointsNerve Z₀)
    (eW : (classicalPoints W.obj).left ⟶ schemePointsNerve W₀) (i₀ : Z₀ ⟶ X₀) (j₀ : W₀ ⟶ X₀),
    IsUnderlyingScheme X.obj X₀ eX ∧ IsUnderlyingScheme Z.obj Z₀ eZ ∧
      IsUnderlyingScheme W.obj W₀ eW ∧ IsUnderlyingMap i.hom eZ eX i₀ ∧
      IsUnderlyingMap j.hom eW eX j₀ ∧ IsSeparated X₀.hom ∧ LocallyOfFiniteType X₀.hom ∧
      QuasiCompact X₀.hom ∧ IsClosedImmersion i₀.left ∧ IsOpenImmersion j₀.left ∧
      Set.range j₀.left = (Set.range i₀.left)ᶜ

/-- A map of animated algebras `e : A → B`, as a point of `Spec A` over `B`. -/
noncomputable def Spec.edgePoint {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B) :
    (Spec A).points _⦋0⦌ :=
  InfinityCat.altSlice.coconeVertexOf
    (CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) B
    (by rw [InfinityCat.ι₀_snd_yonedaEquiv_symm, e.src_eq])
    (by rw [InfinityCat.ι₁_snd_yonedaEquiv_symm, e.tgt_eq])

/-- A map `f : Spec B ⟶ Spec A` is *the map of a map of animated algebras* `e : A → B` if it
takes the identity point of `Spec B` to the point `e` of `Spec A`.

See more: standard textbooks
Convention: the identity point is initial, so such a map exists and is determined by `e` up to homotopy. -/
def IsMapOfAlgebraEdge {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B)
    (f : Spec B ⟶ Spec A) : Prop :=
  (Hom.points f).app _ (Spec.identityPoint B) = Spec.edgePoint e

variable [Algebra ℚ k]

/-- The full subcategory of `D-mod(X)` of the objects killed by `j^*`: those whose pullback along
`j` is a zero object.

See more: standard textbooks -/
noncomputable def dmodKilledBy (j : W ⟶ X) : (DMod X : SSet.{u + 1}).Subcomplex :=
  InfinityCat.fullSubcomplex (DMod X : SSet.{u + 1})
    {M | SSet.IsZeroVertex (DMod W : SSet.{u + 1})
      ((underlyingPullback (deRhamMap j)).app _ M)}

end DerivedGeometry.Prestack
