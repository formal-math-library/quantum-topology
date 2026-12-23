import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.UnitInterval


noncomputable section

open scoped MatrixGroups Matrix OnePoint UpperHalfPlane BigOperators

abbrev Matrix.SpecialLinearGroup.AnosovMappingTorus (A : SL(2, ℤ))
    (_ : (A : Matrix (Fin 2) (Fin 2) ℤ).IsHyperbolic) : Type :=
  Quot fun p q : (Fin 2 → ℝ) × ℝ =>
    (∃ n : Fin 2 → ℤ, q = (p.1 + fun i => (n i : ℝ), p.2)) ∨
      q = ((A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ p.1, p.2 - 1)

namespace FigureEightKnot

/-- The four face pairings of the figure-eight knot complement, as bijections of the vertices
`0, 1, 2, 3`: the face of the first tetrahedron opposite the vertex `j` is glued to the second
tetrahedron by `σⱼ`, where `σ₀ = (1 2)`, `σ₁ = (0 2)`, `σ₂ = (0 1 2 3)` and `σ₃ = (0 1 3 2)`. -/
def gluingPerm : Fin 4 → Equiv.Perm (Fin 4) :=
  ![⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩,
    ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩,
    ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
    ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩]

/-- The gluing of two tetrahedra whose quotient, with its vertex removed, is the complement of
the figure-eight knot: the face `j` of the tetrahedron `0` is glued to the face `σⱼ(j)` of the
tetrahedron `1` by `σⱼ = gluingPerm j`, and the faces of the tetrahedron `1` go back by the
inverse maps. -/
def gluing : TetrahedralGluing (Fin 2) where
  partner f := (f.1 + 1, ![0, 1, 3, 2] f.2)
  vertexMap f := if f.1 = 0 then gluingPerm f.2 else (gluingPerm (![0, 1, 3, 2] f.2))⁻¹
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- A point of one of the eight corner triangles: the tetrahedron, one of its vertices `i`, and
barycentric coordinates `μ` with `μ i = 0`. The triangle cut off at the corner `i` is
parametrised by the face opposite `i`, and its three sides lie in the other three faces. -/
abbrev CornerTriangle : Type :=
  {c : Fin 2 × Fin 4 × (Fin 4 → ℝ) // (∀ l, 0 ≤ c.2.2 l) ∧ ∑ l, c.2.2 l = 1 ∧ c.2.2 c.2.1 = 0}

/-- The gluing of the corner triangles along their sides: `c` lies in the tetrahedron `0` on
the side `μ j = 0` of its triangle, and `d` is the point of the tetrahedron `1` to which the
pairing of the face `j` carries it. -/
def SideRel (c d : CornerTriangle) : Prop :=
  c.1.1 = 0 ∧ ∃ j, j ≠ c.1.2.1 ∧ c.1.2.2 j = 0 ∧
    d.1 = ((gluing.partner (c.1.1, j)).1, gluing.vertexMap (c.1.1, j) c.1.2.1,
      c.1.2.2 ∘ (gluing.vertexMap (c.1.1, j)).symm)

/-- The flip on the top level: a point of the corner `i` at which the coordinate `μ j` is
largest is matched with the point of the corner `j` of the same tetrahedron whose coordinates are
those of `c` with the entries `i` and `j` exchanged. Pushed from the two corners into the
tetrahedron, both are the point at which the coordinates `i` and `j` are equal and largest. -/
def FlipRel (c d : CornerTriangle) : Prop :=
  ∃ j, j ≠ c.1.2.1 ∧ (∀ l, c.1.2.2 l ≤ c.1.2.2 j) ∧
    d.1 = (c.1.1, j, c.1.2.2 ∘ Equiv.swap c.1.2.1 j)

/-- The boundary torus `T² × {0}` of the figure-eight knot complement: the eight corner triangles
of the two tetrahedra, glued along their sides by the face pairings. -/
abbrev CuspTorus : Type := Quot SideRel

/-- The identifications on (corner triangles) `× [0, 1]`: the sides are glued at every level, the
flips are made at the level `1` only. -/
def ModelRel (p q : CornerTriangle × unitInterval) : Prop :=
  SideRel p.1 q.1 ∧ p.2 = q.2 ∨ FlipRel p.1 q.1 ∧ p.2 = 1 ∧ q.2 = 1

/-- The figure-eight knot complement as `T² × I` with identifications on `T² × {1}`: the eight
corner triangles times the interval, glued along the sides at every level to a torus times the
interval, and at the level `1` also by the flips. -/
abbrev TorusProductModel : Type := Quot ModelRel

/-- The quotient of the torus `T² × {1}` by the flips. -/
abbrev Spine : Type := Quot fun c d : CornerTriangle => SideRel c d ∨ FlipRel c d

/-- The spine of the figure-eight knot complement in the model `T² × I`: the quotient of the top
torus by the flips, mapped onto the level `1`. -/
def spineInclusion : C(Spine, TorusProductModel) where
  toFun := Quot.lift (fun c => Quot.mk _ (c, 1)) fun _ _ h =>
    Quot.sound (by rcases h with h | h; exacts [Or.inl ⟨h, rfl⟩, Or.inr ⟨h, rfl, rfl⟩])
  continuous_toFun := continuous_quot_lift _ <|
    continuous_quot_mk.comp (continuous_id.prodMk continuous_const)

/-- The torus parallel to the boundary, at the level `1/2` of the model `T² × I`. -/
def peripheralTorus : C(CuspTorus, TorusProductModel) where
  toFun := Quot.lift (fun c => Quot.mk _ (c, ⟨1 / 2, by norm_num, by norm_num⟩)) fun _ _ h =>
    Quot.sound (Or.inl ⟨h, rfl⟩)
  continuous_toFun := continuous_quot_lift _ <|
    continuous_quot_mk.comp (continuous_id.prodMk continuous_const)

end FigureEightKnot

abbrev DehnSurgeryCoefficient : Type := OnePoint (Fin 2 → ℝ)

def DehnSurgeryCoefficient.IsPrimitive (d : DehnSurgeryCoefficient) : Prop :=
  ∃ a b : ℤ, IsCoprime a b ∧ d = ((![(a : ℝ), b] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ))

namespace UpperHalfPlane

def busemann (x₀ : OnePoint ℝ) (w : ℂ) : ℝ :=
  x₀.elim (-Real.log w.im) fun ξ => Real.log ((w.re - ξ) ^ 2 + w.im ^ 2) - Real.log w.im

def horocyclicOneForm (x₀ : OnePoint ℝ) (z : ℍ) : ℂ →L[ℝ] ℝ :=
  fderiv ℝ (busemann x₀) z

end UpperHalfPlane
