/-
Smooth actions of dilations on prefactorization algebras on Euclidean space.
-/
import Canon.FieldTheory.TranslationAction

/-!
# Dilations of a prefactorization algebra

The dilations `y ↦ ty`, for `t > 0`, act smoothly on a prefactorization algebra on `ℝⁿ` when each
of them gives a map from the value of an open `U` to that of every open that contains `tU`,
compatibly with the structure maps, and these maps depend smoothly on `t`, with derivative given by
a derivation, the infinitesimal dilation. The action is trivial up to homotopy when the
infinitesimal dilation is null homotopic by an invariant derivation of degree `-1` and square zero.

As for translations, the values are convenient vector spaces, given by sets of linear forms, and a
family of elements is smooth when each of the forms of it is.

## Main definitions

* `PrefactorizationAlgebra.DilationAction`: smooth actions of the dilations.
* `PrefactorizationAlgebra.DilationAction.TrivialisingHomotopy`: the homotopy of a topological
  theory.
-/

universe v u

open CategoryTheory TopologicalSpace
open scoped ContDiff

namespace PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The factors `t > 0` for which the dilate `tU` of an open subset lies in `V`. -/
def dilationDomain (U V : Opens (EuclideanSpace ℝ (Fin n))) : Set ℝ :=
  {t | 0 < t ∧ ∀ y ∈ U, t • y ∈ V}

/-- A smooth action of the dilations `y ↦ ty`, for `t > 0`, of `ℝⁿ` on a prefactorization algebra
whose values are convenient vector spaces and whose structure maps are bounded. It is the same as
the isomorphisms of the value of `U` with that of `tU` by which the source defines an action
(`PrefactorizationAlgebra.DilationAction.existsUnique_toExpDilate_eq_iff`).

Whenever `tU ⊆ V` there is a bounded map of complexes from the value of `U` to that of `V`. These
maps compose as the factors multiply, are the extension maps for `t = 1`, and are compatible with
products and the unit.
There is a bounded derivation `deriv` of degree zero that commutes with the differential, the
infinitesimal dilation. For an element `a` of the value of `U` the images of `a` in the value of `V`
depend smoothly on `t`, among all `t` with `tU ⊆ V`, and the derivative at `t` is `1 / t` times the
image of `deriv a`.

See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 1, 3.7: smoothly equivariant prefactorization algebras, for the group of dilations)
Convention: differentiable values are convenient vector spaces given by the linear forms `probe`, with bounded structure maps, and a family is smooth when it is under each of these forms, the weak test of smoothness; smoothness is asked of the maps of single opens, for all `t` with `tU ⊆ V`, and gives that of products (`PrefactorizationAlgebra.DilationAction.exists_contDiffOn_dilates`); `deriv` is a datum, as in the source. -/
structure DilationAction [Algebra ℝ R]
    (F : PrefactorizationAlgebra.{v} R (EuclideanSpace ℝ (Fin n)))
    (probe : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)) where
  isConvenientOn (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) :
    letI := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
    IsConvenientOn (fun φ : probe U p => φ.1) Set.univ
  isScalarlyBoundedMap_d (U : Opens (EuclideanSpace ℝ (Fin n))) (p q : ℤ) :
    IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe U q => φ.1) Set.univ
      ((F.obj U).d p q)
  isScalarlyBounded_mul {U V W : Opens (EuclideanSpace ℝ (Fin n))} (hU : U ≤ W) (hV : V ≤ W)
    (hd : Disjoint U V) {p q r : ℤ} (hr : p + q = r) (A : Set ((F.obj U).X p))
    (B : Set ((F.obj V).X q)) (_ : IsScalarlyBounded (fun φ : probe U p => φ.1) A)
    (_ : IsScalarlyBounded (fun φ : probe V q => φ.1) B) :
    IsScalarlyBounded (fun φ : probe W r => φ.1)
      (Set.image2 (fun a b => F.mul hU hV hd hr a b) A B)
  /-- The map from the value of `U` to that of `V` given by the dilation by `t`, for `tU ⊆ V`. -/
  dilate {t : ℝ} {U V : Opens (EuclideanSpace ℝ (Fin n))} (h : t ∈ dilationDomain U V) :
    F.obj U ⟶ F.obj V
  isScalarlyBoundedMap_dilate {t : ℝ} {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (h : t ∈ dilationDomain U V) (p : ℤ) :
    IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe V p => φ.1) Set.univ
      ((dilate h).f p)
  dilate_one {U V : Opens (EuclideanSpace ℝ (Fin n))} (h : 1 ∈ dilationDomain U V) (hUV : U ≤ V) :
    dilate h = F.extend hUV
  dilate_comp {s t : ℝ} {U V W : Opens (EuclideanSpace ℝ (Fin n))} (h : s ∈ dilationDomain U V)
    (h' : t ∈ dilationDomain V W) (h'' : t * s ∈ dilationDomain U W) :
    dilate h ≫ dilate h' = dilate h''
  dilate_mul {t : ℝ} {U V W U' V' W' : Opens (EuclideanSpace ℝ (Fin n))}
    (hx : t ∈ dilationDomain U U') (hy : t ∈ dilationDomain V V') (hz : t ∈ dilationDomain W W')
    (hU : U ≤ W) (hV : V ≤ W) (hd : Disjoint U V) (hU' : U' ≤ W') (hV' : V' ≤ W')
    (hd' : Disjoint U' V') {p q r : ℤ} (hr : p + q = r) (a : (F.obj U).X p) (b : (F.obj V).X q) :
    (dilate hz).f r (F.mul hU hV hd hr a b) =
      F.mul hU' hV' hd' hr ((dilate hx).f p a) ((dilate hy).f q b)
  dilate_unit {t : ℝ} (h : t ∈ dilationDomain (⊥ : Opens (EuclideanSpace ℝ (Fin n))) ⊥) :
    (dilate h).f 0 F.one = F.one
  /-- The infinitesimal dilation. -/
  deriv : F.Derivation 0
  isScalarlyBoundedMap_deriv (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) :
    IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe U p => φ.1) Set.univ
      (deriv.app U (add_zero p))
  deriv_d (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : (F.obj U).X p) :
    deriv.app U (add_zero (p + 1)) ((F.obj U).d p (p + 1) a) =
      (F.obj U).d p (p + 1) (deriv.app U (add_zero p) a)
  smooth (U V : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : (F.obj U).X p)
    (φ : (F.obj V).X p → ℝ) (_ : φ ∈ probe V p) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (dilationDomain U V) ∧
      ∀ t (h : t ∈ dilationDomain U V), g t = φ ((dilate h).f p a) ∧
        HasDerivWithinAt g (t⁻¹ * φ ((dilate h).f p (deriv.app U (add_zero p) a)))
          (dilationDomain U V) t

/-- A trivialisation up to homotopy of the infinitesimal dilation: a bounded derivation `η` of
degree `-1` that commutes with the dilations, has square zero and satisfies `d η + η d = deriv`.
It makes the algebra locally constant on balls if translations act as well
(`PrefactorizationAlgebra.DilationAction.isLocallyConstantOnBalls`).

See more: standard notion (Elliott and Safronov, Topological twists of supersymmetric algebras of observables: homotopically trivial actions, for the group of dilations) -/
structure DilationAction.TrivialisingHomotopy [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{v} R (EuclideanSpace ℝ (Fin n))}
    {probe : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (δ : F.DilationAction probe) where
  /-- The homotopy. -/
  η : F.Derivation (-1)
  isScalarlyBoundedMap_η (U : Opens (EuclideanSpace ℝ (Fin n))) {p q : ℤ} (h : p + -1 = q) :
    IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe U q => φ.1) Set.univ
      (η.app U h)
  η_dilate {t : ℝ} {U V : Opens (EuclideanSpace ℝ (Fin n))} (ht : t ∈ dilationDomain U V) {p q : ℤ}
    (h : p + -1 = q) (a : (F.obj U).X p) :
    η.app V h ((δ.dilate ht).f p a) = (δ.dilate ht).f q (η.app U h a)
  η_η (U : Opens (EuclideanSpace ℝ (Fin n))) {p q r : ℤ} (h : p + -1 = q) (h' : q + -1 = r)
    (a : (F.obj U).X p) : η.app U h' (η.app U h a) = 0
  η_d (U : Opens (EuclideanSpace ℝ (Fin n))) {p q r : ℤ} (h : p + -1 = q) (h' : r + -1 = p)
    (a : (F.obj U).X p) :
    (F.obj U).d q p (η.app U h a) + η.app U h' ((F.obj U).d p r a) =
      δ.deriv.app U (add_zero p) a

end PrefactorizationAlgebra
