/-
Semi-simplicial smooth projective varieties.
-/
import Canon.AlgebraicGeometry.Grassmannian.PairVariety
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Semi-simplicial smooth projective varieties

A complex projective variety is handled as a Zariski closed subset `Z` of a product of two
Grassmannians, which has the classical topology.  Deligne computes the weight filtration on the
cohomology of a complex variety from its hypercoverings, semi-simplicial smooth varieties over it.
This file has the smooth projective varieties and the semi-simplicial ones over `Z`, with finitely
many levels.

## Main definitions

* `Module.Grassmannian.IsNonsingularPair S`: the variety `S` has no singular point.
* `Module.Grassmannian.SmoothProjectiveVariety`: a smooth complex projective variety.
* `Module.Grassmannian.SmoothTruncation Z r`: a semi-simplicial smooth projective variety over `Z`
  with the levels `0, …, r - 1`, with its realisation and the map of that to `Z`.
-/

open Set

namespace Module.Grassmannian

attribute [local instance] Grassmannian.classicalTopology

/-- The linear forms on `ℂ^n` that the rows of `A` give, read as a family indexed by `ι`. -/
def rowForm {ι : Type} {n : ℕ} (A : ι → Fin n → ℂ) (i : ι) : Dual ℂ (Fin n → ℂ) :=
  ∑ j, A i j • LinearMap.proj j

/-- The pairs of coframes, as matrices with `a + b` rows, of the members of `S`. -/
def coframeSpace {n a b : ℕ} (S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)) :
    Set (Fin a ⊕ Fin b → Fin n → ℂ) :=
  {A | ∃ W ∈ S, W.1.IsCoframe (rowForm (A ∘ Sum.inl)) ∧ W.2.IsCoframe (rowForm (A ∘ Sum.inr))}

/-- The variety `S` in a product of two Grassmannians of `ℂ^n` is **nonsingular**.  For a Zariski
closed set `S` this says that the reduced closed subscheme of the product with the complex points
`S` is smooth over `ℂ` (`Module.Grassmannian.isNonsingularPair_iff_smooth`).  Here it is said of the
space of the pairs of coframes of the points of `S`, a principal bundle over it: near each of its
points it is the zero set of finitely many holomorphic functions with linearly independent
differentials, that is, a complex submanifold.

See more: standard textbooks
Convention: a reduced variety is nonsingular exactly when its analytic set is a submanifold; the components may have different dimensions and the empty variety is nonsingular. -/
def IsNonsingularPair {n a b : ℕ}
    (S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)) : Prop :=
  ∀ A ∈ coframeSpace S, ∃ (U : Set (Fin a ⊕ Fin b → Fin n → ℂ)) (r : ℕ)
    (g : (Fin a ⊕ Fin b → Fin n → ℂ) → Fin r → ℂ),
    IsOpen U ∧ A ∈ U ∧ ContDiffOn ℂ 1 g U ∧
      (∀ B ∈ U, Function.Surjective (fderiv ℂ g B)) ∧
      coframeSpace S ∩ U = {B ∈ U | g B = 0}

/-- A **smooth complex projective variety**, embedded in a product of two Grassmannians: a
Zariski closed and nonsingular set of pairs of subspaces of some `ℂ^n`.  As schemes these are, up to
isomorphism, exactly the smooth projective schemes over `ℂ`
(`Module.Grassmannian.SmoothProjectiveVariety.exists_iso_iff_isProjectiveOverComplex`). A Zariski
closed set of pairs is nonsingular exactly when the reduced closed subscheme with these complex
points is smooth over `ℂ` (`Module.Grassmannian.isNonsingularPair_iff_smooth`).

See more: standard textbooks
Convention: it may be empty or disconnected; a product of two Grassmannians contains every projective space, so no variety is left out. -/
structure SmoothProjectiveVariety : Type where
  /-- The dimension of the space whose subspaces are the points. -/
  dim : ℕ
  /-- The codimension of the first subspace of a point. -/
  codimFst : ℕ
  /-- The codimension of the second subspace of a point. -/
  codimSnd : ℕ
  /-- The points. -/
  points : Set (Grassmannian ℂ (Fin dim → ℂ) codimFst × Grassmannian ℂ (Fin dim → ℂ) codimSnd)
  isZariskiClosed : IsZariskiClosedPair points
  isNonsingular : IsNonsingularPair points

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}

/-- A **semi-simplicial smooth projective variety over `Z`, truncated** to the levels
`0, …, r - 1`: smooth projective varieties `obj p`, regular face maps satisfying the
semi-simplicial identities, and regular maps to `Z` commuting with the faces. The face maps extend
in exactly one way to a contravariant functor from the ordered sets `{0, …, p}` and their increasing
injections to varieties and regular maps over `Z`
(`Module.Grassmannian.SmoothTruncation.existsUnique_functor`). Regular maps are continuous for the
classical topology by `FurtherTheory.continuous_of_isRegularPairMap`, so the continuity recorded
here is no further condition.

See more: standard textbooks
Convention: regular maps are continuous for the classical topology, which is recorded with them; for `r = 0` there is nothing. -/
structure SmoothTruncation (Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)) (r : ℕ) : Type where
  /-- The variety at each level. -/
  obj : Fin r → SmoothProjectiveVariety
  /-- The face maps. -/
  face : ∀ (p : ℕ) (hp : p + 1 < r), Fin (p + 2) →
    (obj ⟨p + 1, hp⟩).points → (obj ⟨p, Nat.lt_of_succ_lt hp⟩).points
  isRegular_face : ∀ p hp i, IsRegularPairMap _ _ (face p hp i)
  continuous_face : ∀ p hp i, Continuous (face p hp i)
  face_face : ∀ (p : ℕ) (hp : p + 2 < r) (i j : Fin (p + 2)), i ≤ j → ∀ x,
    face p (Nat.lt_of_succ_lt hp) i (face (p + 1) hp j.succ x) =
      face p (Nat.lt_of_succ_lt hp) j (face (p + 1) hp i.castSucc x)
  /-- The map of each level to `Z`. -/
  toBase : ∀ p : Fin r, (obj p).points → Z
  isRegular_toBase : ∀ p, IsRegularPairMap _ _ (toBase p)
  continuous_toBase : ∀ p, Continuous (toBase p)
  toBase_face : ∀ p hp i x, toBase ⟨p, Nat.lt_of_succ_lt hp⟩ (face p hp i x) = toBase ⟨p + 1, hp⟩ x

namespace SmoothTruncation

variable {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {r : ℕ}

/-- The gluing of a face of a simplex to the simplex of the face. -/
def Glue (D : SmoothTruncation Z r)
    (u v : Σ p : Fin r, (D.obj p).points × stdSimplex ℝ (Fin (p.1 + 1))) : Prop :=
  ∃ (p : ℕ) (hp : p + 1 < r) (i : Fin (p + 2)) (x : (D.obj ⟨p + 1, hp⟩).points)
    (t : stdSimplex ℝ (Fin (p + 1))),
    u = ⟨⟨p + 1, hp⟩, x, stdSimplex.map i.succAbove t⟩ ∧
      v = ⟨⟨p, Nat.lt_of_succ_lt hp⟩, D.face p hp i x, t⟩

/-- The **realisation** of a truncated semi-simplicial variety: the simplices `{x} × Δ^p` on the
points of each level, each face glued to the simplex of the face of its point. Every point of it
lies inside the simplex of exactly one point of one level
(`Module.Grassmannian.SmoothTruncation.existsUnique_mk_eq`).

See more: standard textbooks -/
abbrev Realisation (D : SmoothTruncation Z r) : Type :=
  Quot D.Glue

/-- The map of the realisation to `Z`. -/
noncomputable def realisationMap (D : SmoothTruncation Z r) : C(D.Realisation, Z) where
  toFun := Quot.lift (fun u => D.toBase u.1 u.2.1) fun u v h => by
    obtain ⟨p, hp, i, x, t, rfl, rfl⟩ := h
    exact (D.toBase_face p hp i x).symm
  continuous_toFun := continuous_quot_lift _
    (continuous_sigma fun p => (D.continuous_toBase p).comp continuous_fst)

end SmoothTruncation

end Module.Grassmannian
