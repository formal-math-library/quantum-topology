/-
Compact oriented manifolds whose boundary is identified with a given closed manifold, and their
union along it.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Manifold.HalfLine
import Canon.Manifold.OrientedBoundary

/-!
# Manifolds bounded by a given closed manifold

For a closed oriented manifold `S` of dimension `m`, an `S`-manifold is a compact oriented smooth
manifold `A` of dimension `m + 1` together with an identification of its oriented boundary with
`S`; no collar is part of the data.  Two of them are equivalent when an orientation-preserving
diffeomorphism respects the identifications.  An `S`-manifold `A` and a second one `B` with its
orientation reversed make up a closed oriented manifold once collars of the two boundaries are
chosen.

## Main definitions

* `BordismB.SigmaManifold S`: the `S`-manifolds.
* `BordismB.SigmaManifold.Class S`: their equivalence classes.
* `BordismB.SigmaManifold.IsCollar A c`: the map `c` is a collar of the boundary of `A`.
* `BordismB.SigmaManifold.IsUnionAlong A B a b X i j`: by `i` and `j`, the closed manifold `X` is
  the union of `A` and the reverse of `B` along `S`, smoothed by the collars `a` and `b`.
* `BordismB.SigmaManifold.IsUnion A B X`: `X` is such a union for some collars and maps.
-/

open scoped Manifold ContDiff
open Function Set

noncomputable section

namespace BordismB

/-- An **`S`-manifold**: a compact oriented smooth manifold with boundary, one dimension higher
than the closed oriented manifold `S`, with an orientation-preserving diffeomorphism between `S`
and its boundary, the boundary being oriented by the outward normal first.  The manifold need
not be connected, and `S` may be empty.

See more: cfw-positivity-universal-pairing p.8
See more: fknsww-universal-manifold-pairings p.3
Convention: the identification is given by the map `S → A` (the inverse of a map from the boundary to `S`), a smooth embedding onto the boundary, which is a set in Mathlib; any dimension `m` of `S` (the source takes 2). -/
structure SigmaManifold {m : ℕ} (S : ClosedOrientedManifold m) where
  /-- The set of points of the manifold. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace (m + 1)) carrier]
  [isManifold : IsManifold (𝓡∂ (m + 1)) ∞ carrier]
  /-- The orientation of the manifold. -/
  orientation : Manifold.Orientation (𝓡∂ (m + 1)) carrier
  /-- The identification of `S` with the boundary. -/
  boundaryMap : S.carrier → carrier
  /-- The identification is smooth. -/
  contMDiff_boundaryMap : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ boundaryMap
  /-- By the identification, `S` is the oriented boundary. -/
  isBoundary_boundaryMap : S.orientation.IsBoundary boundaryMap orientation

namespace SigmaManifold

variable {m : ℕ} {S : ClosedOrientedManifold m}

instance (A : SigmaManifold S) : TopologicalSpace A.carrier := A.topologicalSpace

instance (A : SigmaManifold S) : T2Space A.carrier := A.t2Space

instance (A : SigmaManifold S) : CompactSpace A.carrier := A.compactSpace

instance (A : SigmaManifold S) : ChartedSpace (EuclideanHalfSpace (m + 1)) A.carrier :=
  A.chartedSpace

instance (A : SigmaManifold S) : IsManifold (𝓡∂ (m + 1)) ∞ A.carrier := A.isManifold

/-- Two `S`-manifolds are equivalent when an orientation-preserving diffeomorphism between them
carries the identification of `S` with the boundary of the first to that of the second.

See more: cfw-positivity-universal-pairing p.8
See more: fknsww-universal-manifold-pairings p.3
Convention: the diffeomorphism preserves orientation, which the source leaves implicit. -/
def Equiv (A B : SigmaManifold S) : Prop :=
  ∃ f : A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier,
    A.orientation.Preserves B.orientation f ∧ ∀ p, f (A.boundaryMap p) = B.boundaryMap p

/-- Equivalence of `S`-manifolds is an equivalence relation. -/
theorem equiv_equivalence (S : ClosedOrientedManifold m) :
    Equivalence (Equiv (S := S)) where
  refl A := ⟨Diffeomorph.refl _ A.carrier ∞, A.orientation.preserves_diffeomorph_refl,
    fun _ => rfl⟩
  symm := fun ⟨f, hf, hb⟩ => ⟨f.symm, hf.diffeomorph_symm,
    fun p => f.toEquiv.symm_apply_eq.2 (hb p).symm⟩
  trans := fun ⟨f, hf, hb⟩ ⟨g, hg, hc⟩ => ⟨f.trans g, hf.diffeomorph_trans hg,
    fun p => (congrArg g (hb p)).trans (hc p)⟩

/-- Equivalence of `S`-manifolds, as a setoid. -/
def setoid (S : ClosedOrientedManifold m) : Setoid (SigmaManifold S) :=
  ⟨Equiv, equiv_equivalence S⟩

/-- The set of equivalence classes of `S`-manifolds.

See more: cfw-positivity-universal-pairing p.8 -/
def Class (S : ClosedOrientedManifold m) : Type 1 :=
  Quotient (setoid S)

/-- The class of an `S`-manifold: the basis element of the span of the `S`-manifolds which it
gives.

See more: cfw-positivity-universal-pairing p.8
See more: fknsww-universal-manifold-pairings p.3 -/
def Class.mk (A : SigmaManifold S) : Class S :=
  Quotient.mk (setoid S) A

/-- Two `S`-manifolds have the same class exactly when they are equivalent. -/
theorem Class.mk_eq_mk {A B : SigmaManifold S} : Class.mk A = Class.mk B ↔ A.Equiv B :=
  Quotient.eq

/-- The map `a` is a **collar** of the boundary of `A`: a diffeomorphism of `[0, ∞) × S` onto an
open subset of `A`, given as an injective local diffeomorphism, which is the identification of
`S` with the boundary at time `0`.

See more: standard textbooks
Convention: collars are parametrised by the whole half line times `S`, half line first, as the collars of `BordismB`. -/
def IsCollar (A : SigmaManifold S) (a : EuclideanHalfSpace 1 × S.carrier → A.carrier) : Prop :=
  IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ a ∧ Injective a ∧
    ∀ p, a (Manifold.halfLineMk 0, p) = A.boundaryMap p

/-- The two-sided collar of `S` in a union: the point `(s, p)` of `ℝ × S` goes into `A` through
the collar `a` at time `-s` when `s ≤ 0`, and into `B` through the collar `b` at time `s` when
`0 < s`. -/
def unionBicollar {A B : SigmaManifold S} {X : Type*}
    (a : EuclideanHalfSpace 1 × S.carrier → A.carrier)
    (b : EuclideanHalfSpace 1 × S.carrier → B.carrier)
    (i : A.carrier → X) (j : B.carrier → X) (q : ℝ × S.carrier) : X :=
  if q.1 ≤ 0 then i (a (Manifold.halfLineMk (-q.1), q.2))
  else j (b (Manifold.halfLineMk q.1, q.2))

/-- By the maps `i : A → X` and `j : B → X`, the closed oriented manifold `X` is `A ∪ B̄`, the
union of `A` and of `B` with the opposite orientation along their common boundary `S`, with the
smooth structure of the collars `a` and `b`: the two maps are injective and smooth, cover `X`,
meet exactly where both come from the same point of `S`, the first preserves and the second
reverses orientation, and the two collars fit together to a local diffeomorphism at the points of
`{0} × S` in `ℝ × S`.

See more: cfw-positivity-universal-pairing p.8
Convention: a predicate on given maps and not a chosen quotient space, as for `BordismB.IsGluing`; the smooth structure along the seam is the one of the two collars, which the source leaves implicit. -/
def IsUnionAlong (A B : SigmaManifold S) (a : EuclideanHalfSpace 1 × S.carrier → A.carrier)
    (b : EuclideanHalfSpace 1 × S.carrier → B.carrier) (X : ClosedOrientedManifold (m + 1))
    (i : A.carrier → X.carrier) (j : B.carrier → X.carrier) : Prop :=
  A.IsCollar a ∧ B.IsCollar b ∧
    ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ i ∧ ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ j ∧
    Injective i ∧ Injective j ∧ range i ∪ range j = univ ∧
    (∀ x y, i x = j y ↔ ∃ p, x = A.boundaryMap p ∧ y = B.boundaryMap p) ∧
    A.orientation.Preserves X.orientation i ∧ B.orientation.Reverses X.orientation j ∧
    ∀ p : S.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞
      (unionBicollar a b i j) (0, p)

/-- The closed oriented manifold `X` is a union `A ∪ B̄` along `S`, for some collars of the two
boundaries and some maps of `A` and `B` into it: it is a manifold `AB` of the universal pairing.

See more: cfw-positivity-universal-pairing p.8
See more: fknsww-universal-manifold-pairings p.3
Convention: the second manifold is the reversed one; the collars are arbitrary, and uniqueness of `X` up to diffeomorphism is not part of the definition. -/
def IsUnion (A B : SigmaManifold S) (X : ClosedOrientedManifold (m + 1)) : Prop :=
  ∃ (a : EuclideanHalfSpace 1 × S.carrier → A.carrier)
    (b : EuclideanHalfSpace 1 × S.carrier → B.carrier)
    (i : A.carrier → X.carrier) (j : B.carrier → X.carrier), A.IsUnionAlong B a b X i j

end SigmaManifold

end BordismB
