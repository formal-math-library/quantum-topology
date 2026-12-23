/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bordism.TwoDim
import Canon.BraidRep.Basic
import Canon.Surface.Basic

/-!
# Types of surfaces with several components

A compact oriented surface each of whose components has an outgoing circle is given up to
diffeomorphism by the genera of its components and by the circles that lie on each of them.

## Main definitions

* `KTheory.ConjugationTwisting.SurfaceType p q`: the types of such surfaces with `p` incoming and
  `q` outgoing circles.
* `KTheory.ConjugationTwisting.SurfaceType.IsTypeOf`: the surfaces of a type.
-/

noncomputable section

open BordismB

namespace KTheory.ConjugationTwisting

/-- The number of the circle on which a point of the union of `n` circles lies. -/
def circleIndex : (n : ℕ) → (BraidRep.tensorPow circle n).carrier → Fin n
  | 0 => fun x => isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) x
  | n + 1 => Sum.elim (fun _ => 0) fun x => (circleIndex n x).succ

/-- **The type of a surface** with `p` incoming and `q` outgoing circles each of whose components
has an outgoing circle: the genera of the components and the circles on each of them, numbered. A
surface has a type exactly when each of its components has an outgoing circle
(`KTheory.SurfaceTypeSanity.exists_isTypeOf_iff`), and the surfaces of its type are those equivalent
to it (`KTheory.ConjugationTwisting.SurfaceType.IsTypeOf.iff_equiv`). For a group that is not
trivial these are the surfaces for which the restriction `π₊` of flat connections to the outgoing
circles is representable, that is, faithful on the groupoids of flat connections
(`KTheory.ConjugationTwisting.SurfaceType.exists_isTypeOf_iff_faithful`).

See more: teleman-five-lectures-tft p.12
Convention: a surface with `p` inputs and `q > 0` outputs is given by this up to diffeomorphism; every component has an output, without which `(π₊)_*` has no meaning. -/
structure SurfaceType (p q : ℕ) where
  /-- The number of components. -/
  components : ℕ
  /-- The genus of a component. -/
  genus : Fin components → ℕ
  /-- The number of its incoming circles. -/
  incoming : Fin components → ℕ
  /-- The number of its outgoing circles after the first. -/
  outgoing : Fin components → ℕ
  /-- The incoming circles of the components are those of the surface. -/
  inCircle : (Σ i, Fin (incoming i)) ≃ Fin p
  /-- The outgoing circles of the components are those of the surface. -/
  outCircle : (Σ i, Fin (outgoing i + 1)) ≃ Fin q

/-- The surface `W` is **of type `T`**: its components are compact surfaces of the genera and with
the numbers of circles that `T` gives, and each circle lies on the component that `T` says. The
surfaces of the type of a surface `W` are those that are equivalent to `W`:
`KTheory.ConjugationTwisting.SurfaceType.IsTypeOf.iff_equiv`.

See more: teleman-five-lectures-tft p.12 -/
def SurfaceType.IsTypeOf {p q : ℕ} (T : SurfaceType p q)
    (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q)) : Prop :=
  ∃ c : C(W.carrier, Fin T.components),
    (∀ i, Surface.IsOfType (c ⁻¹' {i}) (T.genus i) (T.incoming i + (T.outgoing i + 1)) 0) ∧
      (∀ x, c (W.inCollar (0, x)) = (T.inCircle.symm (circleIndex p x)).1) ∧
        ∀ x, c (W.outCollar (0, x)) = (T.outCircle.symm (circleIndex q x)).1

end KTheory.ConjugationTwisting

end
