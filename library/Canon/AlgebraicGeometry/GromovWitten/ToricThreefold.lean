/-
Smooth toric Calabi-Yau threefolds from triangulations of lattice polygons.
-/
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Smooth toric Calabi-Yau threefolds

A smooth toric threefold with trivial canonical bundle has its primitive ray generators in a
hyperplane at height one, so its fan is the cone over lattice triangles of area one half in the
plane. Each triangle is a fixed point, each side shared by two triangles is a compact invariant
curve, and the second homology group is the lattice of relations among the ray generators.

## Main definitions

* `GromovWitten.ToricTriangulation`: the triangles of such a threefold.
* `GromovWitten.ToricTriangulation.InteriorSide`: a compact invariant curve with an orientation.
* `GromovWitten.ToricTriangulation.secondHomology`: the group `H₂(X; ℤ)`.
* `GromovWitten.ToricTriangulation.curveClass`: the class of a compact invariant curve.
* `GromovWitten.ToricTriangulation.invariantCurveMonoid`: the monoid spanned by
  these classes.
-/

namespace GromovWitten

/-- The determinant of two plane lattice vectors. -/
def planeDet (v w : ℤ × ℤ) : ℤ :=
  v.1 * w.2 - v.2 * w.1

/-- A **smooth quasi-projective toric Calabi-Yau threefold** all of whose cones lie in cones of
dimension three, given by the triangles cut out of the plane at height one by the maximal cones of
its fan. The vertices of each triangle are listed counterclockwise, and the triangle has area one
half. The height function is the support function of an ample divisor: on each triangle it is
affine, and that affine function lies strictly below it at every other vertex. In particular two
triangles meet in a common face. When their union is convex, they form a maximal regular
triangulation of the lattice points of the polygon that they fill; a general smooth quasi-projective
threefold, for instance the total space of `O(1) ⊕ O(-3)` over the line, has a non-convex union.

See more: akmv-topological-vertex p.9
See more: lllz-mathematical-theory-topological p.13
See more: lllz-mathematical-theory-topological p.14
Convention: rays (p, 1), p in ℤ²; triangles numbered, counterclockwise; quasi-projective: a strictly convex height exists. Wider than a triangulated point set: restrictions to convex support (hull covered; as we read it, this does not hold for LLLZ p.14's O(n-1)+O(-n-1) over P¹, |n|>1) and to connected curves are dropped. -/
structure ToricTriangulation where
  /-- The number of triangles, that is of fixed points. -/
  numTriangles : ℕ
  numTriangles_pos : 0 < numTriangles
  /-- The vertices of a triangle, counterclockwise. -/
  vertex : Fin numTriangles → Fin 3 → ℤ × ℤ
  det_eq_one : ∀ σ, planeDet (vertex σ 1 - vertex σ 0) (vertex σ 2 - vertex σ 0) = 1
  range_injective : Function.Injective fun σ => Set.range (vertex σ)
  exists_height : ∃ h : ℤ × ℤ → ℤ, ∀ σ, ∃ a b c : ℤ,
    (∀ i, a * (vertex σ i).1 + b * (vertex σ i).2 + c = h (vertex σ i)) ∧
      ∀ τ j, vertex τ j ∉ Set.range (vertex σ) →
        a * (vertex τ j).1 + b * (vertex τ j).2 + c < h (vertex τ j)

namespace ToricTriangulation

variable (X : ToricTriangulation)

/-- The third vertex of the triangle of a side: the side `i` runs from vertex `i` to `i + 1`. -/
def apex (a : Fin X.numTriangles × Fin 3) : ℤ × ℤ :=
  X.vertex a.1 (a.2 + 2)

/-- Two sides are the same segment run through in opposite directions. -/
def Adjacent (a b : Fin X.numTriangles × Fin 3) : Prop :=
  X.vertex a.1 a.2 = X.vertex b.1 (b.2 + 1) ∧ X.vertex a.1 (a.2 + 1) = X.vertex b.1 b.2

/-- An **interior side with an orientation**, from its source triangle to its target triangle: two
sides `i` and `j` of two triangles, the side `i` running from vertex `i` to vertex `i + 1`, that
are the same segment. Each interior side, that is each compact torus-invariant curve, occurs once
for either orientation.

See more: Cox, von Renesse, Primitive collections and toric varieties, arXiv:0808.1836, §1.4; Theorem
1.6
See more: lllz-mathematical-theory-topological p.13 -/
def InteriorSide : Type :=
  {x : (Fin X.numTriangles × Fin 3) × (Fin X.numTriangles × Fin 3) // X.Adjacent x.1 x.2}

namespace InteriorSide

variable {X}

/-- The source triangle and the number of the side in it. -/
def source (e : X.InteriorSide) : Fin X.numTriangles × Fin 3 :=
  e.1.1

/-- The target triangle and the number of the side in it. -/
def target (e : X.InteriorSide) : Fin X.numTriangles × Fin 3 :=
  e.1.2

/-- The same side with source and target exchanged. -/
def swap (e : X.InteriorSide) : X.InteriorSide :=
  ⟨(e.1.2, e.1.1), e.2.2.symm, e.2.1.symm⟩

/-- The first vertex `p` of the side, seen from the source. -/
def start (e : X.InteriorSide) : ℤ × ℤ :=
  X.vertex e.source.1 e.source.2

/-- The second vertex `p'` of the side, seen from the source. -/
def finish (e : X.InteriorSide) : ℤ × ℤ :=
  X.vertex e.source.1 (e.source.2 + 1)

/-- With source triangle `(p, p', r)` and third vertex `r'` of the target, the framing integer
`det (p' - r', p - r)`. -/
def framing (e : X.InteriorSide) : ℤ :=
  planeDet (e.finish - X.apex e.target) (e.start - X.apex e.source)

/-- The degrees `n - 1` and `-n - 1` on the curve of the divisors of the first and of the second
vertex of the side; they are the degrees of the two summands of its normal bundle. -/
def normalDegree (e : X.InteriorSide) : ℤ × ℤ :=
  (e.framing - 1, -e.framing - 1)

end InteriorSide

/-- The **second homology group** `H₂(X; ℤ)`: the integral relations among the ray generators
`(p, 1)`, the coefficient at `p` being the intersection number with the divisor of `p`.

See more: Cox, von Renesse, Primitive collections and toric varieties, arXiv:0808.1836, §1.2
See more: akmv-topological-vertex p.9
Convention: a class is recorded by its intersection numbers with the toric divisors. -/
def secondHomology : Submodule ℤ (ℤ × ℤ →₀ ℤ) where
  carrier := {c | (∀ p, (∀ σ i, X.vertex σ i ≠ p) → c p = 0) ∧
    Finsupp.linearCombination ℤ (fun p : ℤ × ℤ => (p, (1 : ℤ))) c = 0}
  zero_mem' := ⟨fun _ _ => rfl, map_zero _⟩
  add_mem' hc hd := ⟨fun p hp => by rw [Finsupp.add_apply, hc.1 p hp, hd.1 p hp, add_zero],
    by rw [map_add, hc.2, hd.2, add_zero]⟩
  smul_mem' a c hc := ⟨fun p hp => by rw [Finsupp.smul_apply, hc.1 p hp, smul_zero],
    by rw [map_smul, hc.2, smul_zero]⟩

variable {X}

/-- The **class of the compact invariant curve** of an interior side, by its intersection numbers
with the toric divisors: one at the two opposite vertices, and the degrees `n - 1`, `-n - 1` of
the normal summands at the vertices of the side, where `n` is the framing integer.

See more: Cox, von Renesse, Primitive collections and toric varieties, arXiv:0808.1836, 1.4
Convention: a class is recorded by its intersection numbers with the toric divisors. -/
noncomputable def curveClass (e : X.InteriorSide) : ℤ × ℤ →₀ ℤ :=
  Finsupp.single (X.apex e.source) 1 + Finsupp.single (X.apex e.target) 1 +
    Finsupp.single e.start e.normalDegree.1 + Finsupp.single e.finish e.normalDegree.2

variable (X)

/-- The **monoid of the invariant curves**, generated by the classes of the compact invariant
curves.

See more: Cox, von Renesse, Primitive collections and toric varieties, arXiv:0808.1836, §1.4; Theorem
1.6
Convention: the monoid spanned by the compact invariant curves only; it holds all effective classes when the support is convex, and may be smaller otherwise. -/
noncomputable def invariantCurveMonoid : AddSubmonoid (ℤ × ℤ →₀ ℤ) :=
  AddSubmonoid.closure (Set.range (curveClass (X := X)))

end ToricTriangulation

end GromovWitten
