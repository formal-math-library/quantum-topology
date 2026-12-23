import Canon.RingTheory.Frobenius.Separable
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Labels of the trivial Reshetikhin–Turaev defect theory

For the trivial modular category of vector spaces over a field `k` the Reshetikhin–Turaev defect
theory labels surfaces by Δ-separable symmetric Frobenius algebras and lines by cyclic
multimodules over the algebras of the adjacent surfaces.  Its Euler completion adds an invertible
scalar to every region and an invertible central element to every surface.

## Main definitions

* `DefectTQFT.SurfaceAlgebra k`: a Δ-separable symmetric Frobenius algebra over `k`.
* `DefectTQFT.SurfaceLabel k`: the label of a surface in the Euler completion.
* `DefectTQFT.LineMultimodule k`: the label of a line.
-/

universe u

open scoped TensorProduct

noncomputable section

namespace DefectTQFT

variable (k : Type u) [Field k]

/-- A Δ-separable symmetric Frobenius algebra in vector spaces over `k`, the label of a surface
of the trivial Reshetikhin–Turaev defect theory: a finite-dimensional algebra with a trace-like
counit and its copairing `∑ xᵢ ⊗ yᵢ`, such that `∑ xᵢ yᵢ = 1`, which says that the
multiplication after the comultiplication `a ↦ ∑ a xᵢ ⊗ yᵢ` is the identity.  With this
comultiplication these are exactly the source's tuples `(A, μ, η, Δ, ε)` in vector spaces:
`DefectTQFT.SurfaceAlgebra.existsUnique_comultiplication` and, conversely,
`DefectTQFT.SurfaceAlgebra.exists_of_coalgebra`.  They are also the source's algebras in the
category of finite-dimensional vector spaces, each once:
`SharedLemmasB.SurfaceAlgebras.bijective_toCategory`.

See more: crs-orbifolds-reshetikhin-turaev p.12 -/
structure SurfaceAlgebra where
  /-- The underlying space. -/
  carrier : Type u
  [ring : Ring carrier]
  [algebra : Algebra k carrier]
  [finite : Module.Finite k carrier]
  /-- The counit and the copairing. -/
  frobenius : Algebra.SymmetricFrobeniusStructure k carrier
  /-- The window `μ ∘ Δ` is the identity. -/
  mul_copairing : LinearMap.mul' k carrier frobenius.copairing = 1

instance (A : SurfaceAlgebra k) : Ring A.carrier := A.ring

instance (A : SurfaceAlgebra k) : Algebra k A.carrier := A.algebra

instance (A : SurfaceAlgebra k) : Module.Finite k A.carrier := A.finite

/-- The label of a surface in the Euler completion of the trivial Reshetikhin–Turaev defect
theory: an algebra, an invertible central element `ψ`, which is inserted as often as the
symmetric Euler characteristic of the surface says, and the labels `φ` of the regions on the two
sides, the source being the side that the normal of the surface leaves.  These are the triples of
the definition of the completion: an algebra, an invertible label of points on the surface, and one
in each region beside it (`FurtherTheory.TrivialRT.exists_bijective_surfaceLabel`).  The element `ψ`
is central because the space of a sphere with one circle is the centre of the algebra
(`FurtherTheory.EulerExamples.Equator.nonempty_range_equiv_center`).  (In Definition 2.22 of the
completion the element of the stratum itself is `φ` and those of the adjacent strata are `Ψ`; the
names here are those of the orbifold data, `ψ` on surfaces and `φ` on regions.)

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.32
See more: crs-orbifolds-reshetikhin-turaev p.12
Convention: the invertible elements of the space of a sphere with one equator are the central units of the algebra, and those of a sphere without defects the non-zero scalars; the unique uncompleted label of a region is left out. -/
structure SurfaceLabel extends SurfaceAlgebra k where
  /-- The insertion `ψ`. -/
  euler : (Subalgebra.center k carrier)ˣ
  /-- The insertion `φ` of the region on the source side. -/
  source : kˣ
  /-- The insertion `φ` of the region on the target side. -/
  target : kˣ

variable {k}

/-- One entry of the cyclic list of surfaces around a line: a surface label and a sign, which is
`1` if a frame made of the direction away from the line and the direction of the line is
positive in the surface. -/
abbrev Sheet (k : Type u) [Field k] : Type (u + 1) :=
  SurfaceLabel k × ℤˣ

/-- The entry of a surface label and a sign. -/
protected abbrev Sheet.mk (σ : SurfaceLabel k) (ε : ℤˣ) : Sheet k := (σ, ε)

/-- The label of the surface. -/
abbrev Sheet.surface (s : Sheet k) : SurfaceLabel k := s.1

/-- The sign of the surface at the line. -/
abbrev Sheet.sign (s : Sheet k) : ℤˣ := s.2

/-- The sheet without its insertions: its algebra and its sign. -/
abbrev Sheet.uncompleted (s : Sheet k) : SurfaceAlgebra k × ℤˣ :=
  (s.surface.toSurfaceAlgebra, s.sign)

/-- The region before a sheet when the line is circled in the direction that crosses the positive
sheets along their normals, from the source to the target: the direction of the circle, that away
from the line and that of the line form a positive frame. -/
def Sheet.before (s : Sheet k) : kˣ :=
  if s.sign = 1 then s.surface.source else s.surface.target

/-- The region after a sheet when the line is circled in the same direction. -/
def Sheet.after (s : Sheet k) : kˣ :=
  if s.sign = 1 then s.surface.target else s.surface.source

/-- The label of a line of the Euler-completed trivial Reshetikhin–Turaev defect theory, that is
a label of the theory itself with the insertions of the surfaces and regions of its circle: a
cyclic list of labelled surfaces with signs whose regions match, and a finite-dimensional cyclic
multimodule over the list `(A₁, ε₁), …, (Aₙ, εₙ)` of their algebras and signs.  These are
exactly the pairs of a cyclic multimodule of the source, in the category of finite-dimensional vector
spaces, and a family of insertions, each pair once
(`DefectTQFT.LineMultimodule.existsUnique_toCyclic`).  The actions of different sheets commute, and
the sheet `i` acts as an algebra for `εᵢ = +` and as the opposite algebra for `εᵢ = -`; so the
tensor product of the algebras `Aᵢ` and `Aᵢᵒᵖ` acts on the space in exactly one way, as in the
source (`DefectTQFT.LineMultimodule.existsUnique_algHom`).  Every rotation that keeps the
algebras and signs, whatever the insertions, is given an automorphism of the space that carries the
action of a sheet to that of the rotated sheet, compatibly with composition of rotations.  For
`n = 0` it is a vector space with the label `bulk` of the region around it.

See more: crs-orbifolds-reshetikhin-turaev p.13
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.32
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.37
Convention: every space is allowed for `n = 0`, as all twists are trivial; Euler completed: adjacent strata keep their insertions, equal where sheets bound one region, lines have none (p.37); with all insertions one they are the source's labels; `+`: boundary orientation, outward last, along the line. -/
structure LineMultimodule (k : Type u) [Field k] where
  /-- The number of sheets. -/
  size : ℕ
  /-- The sheets in their cyclic order. -/
  sheet : Fin size → Sheet k
  /-- The region before the first sheet, the only region if there is no sheet. -/
  bulk : kˣ
  /-- The bulk region is the one before the first sheet. -/
  bulk_eq : ∀ i : Fin size, (i : ℕ) = 0 → bulk = (sheet i).before
  /-- Consecutive sheets bound the same region. -/
  after_eq : ∀ i, (sheet i).after = (sheet (finRotate size i)).before
  /-- The space of the multimodule. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  [finite : Module.Finite k carrier]
  /-- The action of the algebra of a sheet. -/
  act : ∀ i, (sheet i).surface.carrier →ₗ[k] Module.End k carrier
  /-- The units act by the identity. -/
  act_one : ∀ i, act i 1 = 1
  /-- A positive sheet acts as an algebra, a negative one as the opposite algebra. -/
  act_mul : ∀ i a b,
    act i (a * b) = if (sheet i).sign = 1 then act i a * act i b else act i b * act i a
  /-- Different sheets act by commuting maps. -/
  act_comm : ∀ i j, i ≠ j → ∀ a b, Commute (act i a) (act j b)
  /-- The automorphisms of the rotations that keep the list of algebras and signs. -/
  rotate : ∀ r : ℕ, (∀ i, (sheet ((finRotate size ^ r) i)).uncompleted = (sheet i).uncompleted) →
    carrier ≃ₗ[k] carrier
  /-- The trivial rotation gives the identity. -/
  rotate_eq_refl : ∀ r hr, (finRotate size ^ r) = 1 → rotate r hr = LinearEquiv.refl k carrier
  /-- Composite rotations give composite automorphisms. -/
  rotate_add : ∀ r s hr hs hrs, rotate (r + s) hrs = (rotate s hs).trans (rotate r hr)
  /-- The automorphism of a rotation carries the action of a sheet to that of the rotated
  sheet. -/
  rotate_act : ∀ r hr i a b, HEq a b → ∀ x,
    rotate r hr (act i a x) = act ((finRotate size ^ r) i) b (rotate r hr x)

instance (x : LineMultimodule k) : AddCommGroup x.carrier := x.addCommGroup

instance (x : LineMultimodule k) : Module k x.carrier := x.module

instance (x : LineMultimodule k) : Module.Finite k x.carrier := x.finite

namespace LineMultimodule

variable (x : LineMultimodule k)

/-- The automorphism of a rotation that keeps the list of the sheets with their insertions. -/
def rotation (r : ℕ) (hr : ∀ i, x.sheet ((finRotate x.size ^ r) i) = x.sheet i) :
    x.carrier ≃ₗ[k] x.carrier :=
  x.rotate r fun i => congrArg Sheet.uncompleted (hr i)

theorem rotation_eq_refl (r : ℕ) (hr) (h : finRotate x.size ^ r = 1) :
    x.rotation r hr = LinearEquiv.refl k x.carrier :=
  x.rotate_eq_refl r _ h

theorem rotation_add (r s : ℕ) (hr hs hrs) :
    x.rotation (r + s) hrs = (x.rotation s hs).trans (x.rotation r hr) :=
  x.rotate_add r s _ _ _

theorem rotation_act (r : ℕ) (hr) (i a b) (h : HEq a b) (v : x.carrier) :
    x.rotation r hr (x.act i a v) = x.act ((finRotate x.size ^ r) i) b (x.rotation r hr v) :=
  x.rotate_act r _ i a b h v

end LineMultimodule

end DefectTQFT
