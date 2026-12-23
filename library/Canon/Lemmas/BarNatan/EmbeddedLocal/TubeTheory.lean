/-
Surfaces in an open set of space modulo isotopy, spheres and the four-tube relation.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.HandleSide

/-!
# Tube theories

Let `Ω` be an open subset of the space `ℂ × ℝ`, for instance the inside of a solid cylinder.  A tube
theory consists of surfaces, which may be changed at will inside compact parts of `Ω`, and of a class
for each of them, in an abelian group.  The class does not change under isotopies with compact
support in `Ω`, it is zero if there is a small sphere, and it satisfies the relation `4Tu`.  The
cobordisms between two given curves in `Cob³/l` are of this kind.

A line that crosses a surface transversally has a window in which the surface consists of the planes
`re z = 1, …, m` and the line is the axis.  In this window two consecutive planes may be joined by a
round tube about the axis, and a small handle may be put on one of them.  The sum of the differences
of the two, over all pieces of the line, is the line sum.

## Main definitions

* `RefinedNotions.EmbeddedLocal.TubeTheory Ω V`: surfaces with classes in `V`.
* `RefinedNotions.EmbeddedLocal.planes m`: the planes `re z = 1, …, m`.
* `RefinedNotions.EmbeddedLocal.tubedPlanes m i`: the planes `re z = i + 1, i + 2` joined by a tube.
* `RefinedNotions.EmbeddedLocal.handledPlanes m i`: a small handle on the plane `re z = i + 1`.
* `RefinedNotions.EmbeddedLocal.TubeTheory.lineSum`: the line sum.
-/

open Set Function Filter Metric Topology Manifold FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- Surfaces which may be changed inside the open set `Ω` of space, with classes that respect
isotopies, small spheres and the relation `4Tu` inside `Ω`. -/
structure TubeTheory (Ω : Set (ℂ × ℝ)) (V : Type*) [AddCommGroup V] where
  /-- The surfaces. -/
  IsSurface : Set (ℂ × ℝ) → Prop
  /-- The class of a surface. -/
  cls : Set (ℂ × ℝ) → V
  isOpen : IsOpen Ω
  isClosed : ∀ {U}, IsSurface U → IsClosed U
  isSurfaceAt : ∀ {U}, IsSurface U → ∀ p ∈ U ∩ Ω, IsSurfaceAt U p
  change : ∀ {U F K : Set (ℂ × ℝ)}, IsSurface U → IsClosed F → (∀ p ∈ F ∩ Ω, IsSurfaceAt F p) →
    IsCompact K → K ⊆ Ω → (∀ p ∉ K, p ∈ F ↔ p ∈ U) → IsSurface F
  cls_eq_of_isotopicIn : ∀ {U U' : Set (ℂ × ℝ)}, IsSurface U → IsSurface U' → IsotopicIn Ω U U' →
    cls U = cls U'
  cls_eq_zero_of_sphere : ∀ {U : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ}, IsSurface U → IsWindow Ω e →
    e ⁻¹' U = FurtherNotions.AnnularCobordism.sphere → cls U = 0
  cls_fourTube : ∀ {C : Fin 4 → Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ}, (∀ k, IsSurface (C k)) →
    IsWindow Ω e →
    (∀ k, ∀ q ∈ closedBall (0 : ℂ × ℝ) 4, e (Complex.I ^ (k : ℕ) * q.1, q.2) ∈ C k ↔
      (q.1.re * q.1.im) ^ 2 = 1 - 2 * Real.smoothTransition (2 - (q.1.im - 2) ^ 2 - q.2 ^ 2)) →
    (∀ k, C k \ e '' closedBall 0 4 = C 0 \ e '' closedBall 0 4) →
    cls (C 0) + cls (C 2) = cls (C 1) + cls (C 3)

/-- The planes `re z = 1, …, m` in space. -/
def planes (m : ℕ) : Set (ℂ × ℝ) := {q | ∃ i : Fin m, q.1.re = i + 1}

/-- The planes `re z = 1` and `re z = 2`, joined by a round tube about the line between them. -/
def tube : Set (ℂ × ℝ) :=
  {q | (q.1.re - 1) * (q.1.re - 2) + handleCut (q.1.im ^ 2 + q.2 ^ 2) / 2 = 0}

/-- The planes `re z = 1, …, m`, of which `re z = i + 1` and `re z = i + 2` are joined by a round
tube. -/
def tubedPlanes (m i : ℕ) : Set (ℂ × ℝ) :=
  {q | (∃ j : Fin m, (j : ℕ) ≠ i ∧ (j : ℕ) ≠ i + 1 ∧ q.1.re = j + 1) ∨ (q.1 - i, q.2) ∈ tube}

/-- The planes `re z = 1, …, m`, of which `re z = i + 1` has a small handle. -/
def handledPlanes (m i : ℕ) : Set (ℂ × ℝ) :=
  {q | (∃ j : Fin m, (j : ℕ) ≠ i ∧ q.1.re = j + 1) ∨
    ((⟨2 * q.1.im, 2 * q.2⟩ : ℂ), 2 * (q.1.re - (i + 1))) ∈ handle}

namespace TubeTheory

variable {Ω : Set (ℂ × ℝ)} {V : Type*} [AddCommGroup V] (L : TubeTheory Ω V)

/-- The sum, over the pieces of the axis between the planes `re z = 1, …, m + 1` that the surface `U`
forms in the window `f`, of the class of `U` with a tube about the piece minus the class of `U` with
a small handle where the piece begins. -/
def lineSum (f : ℂ × ℝ → ℂ × ℝ) (U : Set (ℂ × ℝ)) (m : ℕ) : V :=
  ∑ i ∈ Finset.range m, (L.cls (implant f U (tubedPlanes (m + 1) i)) -
    L.cls (implant f U (handledPlanes (m + 1) i)))

end TubeTheory

end RefinedNotions.EmbeddedLocal
