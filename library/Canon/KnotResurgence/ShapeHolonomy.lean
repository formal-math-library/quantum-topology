/-
Cusp tori and developing holonomy of ideally triangulated spaces.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.ThreeDIndex.CuspTriangulation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# The developing map of shapes

In an ideal triangulation by glued tetrahedra the truncation triangles form the cusp tori.  Shapes
place each lifted tetrahedron in hyperbolic space, its vertices on the sphere at infinity, so
that neighbours fit across their faces; this developing map is equivariant for a holonomy.

## Main definitions

* `TuraevViro.GluedTetrahedra.cuspTorus`: the boundary component at a cusp.
* `TuraevViro.GluedTetrahedra.HasDevelopingHolonomy`: the developing map of shapes has the given
  holonomy, up to conjugation.
* `TuraevViro.GluedTetrahedra.CuspLoop.Represents`: a cusp loop represents a closed curve.
-/

noncomputable section

open scoped MatrixGroups unitInterval

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The **cusp torus** at the cusp `h`, the boundary component there: the image in the space of the
truncation triangles at the ideal vertices of the tetrahedra that lie at `h`. These are the
components of the boundary, by `SpineCalculus.Peripheral.exists_cuspTorus_eq_iff`, and in an
oriented ideal triangulation they are tori exactly when all cusps have Euler characteristic zero, by
`TuraevViro.GluedTetrahedra.isTorusCusped_iff_cuspTorus`. At a vertex class without ideal vertices
the set is empty.

See more: ghrs-1-efficient-triangulations p.7
Convention: the source's triangulations have only torus cusps, and there this is a torus, as for the figure-eight triangulation; on other gluings the same set is the default outside the source's domain and is the link of the vertex class, whatever surface or complex that is. -/
def cuspTorus (h : T.Cusp) : Set M :=
  {x | ∃ (t : T.Tet) (p : truncatedTetrahedron (T.ideal t)) (a : Fin 4),
    T.ideal t a ∧ T.cuspAt t a = h ∧ (p : Fin 4 → ℝ) a = 2 / 3 ∧ T.homeo (Quot.mk _ ⟨t, p⟩) = x}

/-- The point at the parameter `s` of the segment from the barycentre of a tetrahedron to that of
its side opposite to `a`, in barycentric coordinates. -/
def towardsSide (a : Fin 4) (s : I) : Fin 4 → ℝ :=
  fun b => if b = a then (1 - s) / 4 else (1 - s) / 4 + s / 3

theorem towardsSide_mem (a : Fin 4) (s : I) (J : Fin 4 → Prop) :
    towardsSide a s ∈ truncatedTetrahedron J := by
  have h0 := s.2.1
  have h1 := s.2.2
  refine ⟨⟨fun b => ?_, ?_⟩, fun b _ => ?_⟩
  · simp only [towardsSide]
    split_ifs <;> linarith
  · fin_cases a <;> simp [towardsSide, Fin.sum_univ_four] <;> ring
  · simp only [towardsSide]
    split_ifs <;> linarith

/-- The segment from the centre of `t` to the centre of its side opposite to `a`. -/
def towardsSideMap (t : T.Tet) (a : Fin 4) : C(I, M) where
  toFun s := T.homeo (Quot.mk _ ⟨t, ⟨towardsSide a s, towardsSide_mem a s _⟩⟩)
  continuous_toFun := by
    refine T.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp ?_))
    refine Continuous.subtype_mk (continuous_pi fun b => ?_) _
    simp only [towardsSide]
    split_ifs <;> fun_prop

/-- The centre of a tetrahedron. -/
def centre (t : T.Tet) : M :=
  T.towardsSideMap t 0 0

theorem towardsSideMap_zero (t : T.Tet) (a : Fin 4) : T.towardsSideMap t a 0 = T.centre t := by
  have h : ∀ b, towardsSide b (0 : I) = fun _ => (1 / 4 : ℝ) := fun b => by
    funext c
    simp [towardsSide]
  simp only [centre, towardsSideMap, ContinuousMap.coe_mk, h]

theorem towardsSideMap_one (f : T.Face) :
    T.towardsSideMap (T.side (f, false)).1 (T.side (f, false)).2 1 =
      T.towardsSideMap (T.side (f, true)).1 (T.side (f, true)).2 1 := by
  refine congrArg T.homeo (Quot.sound ⟨f, rfl, by simp [towardsSide], rfl, ?_⟩)
  funext b
  have h : b = (T.side (f, true)).2 ↔ (T.perm f).symm b = (T.side (f, false)).2 := by
    rw [← T.perm_apex f, Equiv.symm_apply_eq]
  simp only [towardsSide, Function.comp_apply, h]

/-- The path through a face, from the centre of the tetrahedron on its first side to the centre
of the one on its second side. -/
def crossingPath (f : T.Face) :
    Path (T.centre (T.side (f, false)).1) (T.centre (T.side (f, true)).1) :=
  Path.trans
    { toContinuousMap := T.towardsSideMap (T.side (f, false)).1 (T.side (f, false)).2
      source' := T.towardsSideMap_zero _ _
      target' := rfl }
    (Path.symm
      { toContinuousMap := T.towardsSideMap (T.side (f, true)).1 (T.side (f, true)).2
        source' := T.towardsSideMap_zero _ _
        target' := (T.towardsSideMap_one f).symm })

variable {x₀ : M}

/-- The class of the loop that runs along `γ` to the first side of a face, through the face and
back along `γ`. -/
def crossingLoop (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (f : T.Face) :
    FundamentalGroup M x₀ :=
  FundamentalGroup.fromPath
    (((γ (T.side (f, false)).1).trans (Path.Homotopic.Quotient.mk (T.crossingPath f))).trans
      (γ (T.side (f, true)).1).symm)

/-- The vertices `∞, 0, 1, z` of the ideal tetrahedron of shape `z`. -/
def idealVertices (z : ℂ) : Fin 4 → OnePoint ℂ :=
  ![OnePoint.infty, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (z : OnePoint ℂ)]

/-- The developing map of the shapes `z` **has holonomy** `ρ` up to conjugation: with a lift of
every tetrahedron, given by a class `γ t` of paths to its centre, the lifted tetrahedra have ideal
vertices `g t • (∞, 0, 1, z t)` for Möbius transformations `g t`, and the neighbour across each
face of the lifted tetrahedron `t` is the translate of the lift of the other one by the holonomy
of the loop between them, so that the vertices glued to each other agree.  By
`TuraevViro.GluedTetrahedra.hasDevelopingHolonomy_iff_exists_developingMap` this says that all lifts
of the tetrahedra to the universal covering can be placed as ideal tetrahedra of these shapes,
equivariantly for `ρ`, neighbours having their common face in common.  In an oriented ideal
triangulation of a path-connected space, shapes have such a `ρ` exactly when they solve the gluing
equations, and the `ρ` are then one class up to conjugation
(`TuraevViro.GluedTetrahedra.gluingEquations_iff_exists_conj`): this is the developing map from the
solutions of the gluing equations to the classes of representations.

See more: dimofte-garoufalidis-quantum-content-gluing p.5
Convention: an equivariant developing map read on one lift of each tetrahedron; other lifts and a conjugate of `ρ` only change the `g t`; Mathlib's product in the fundamental group runs the right factor first, so `ρ` carries positions at the first side to positions at the second. -/
def HasDevelopingHolonomy (z : T.Tet → ℂ)
    (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) : Prop :=
  (∀ t, z t ≠ 0 ∧ z t ≠ 1) ∧
    ∃ (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (g : T.Tet → SL(2, ℂ)),
      ∀ f, ∃ A : SL(2, ℂ),
        (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f) ∧
          ∀ b ≠ (T.side (f, false)).2,
            Hyperbolic.moebiusAtInfinity (A * g (T.side (f, false)).1)
                (idealVertices (z (T.side (f, false)).1) b) =
              Hyperbolic.moebiusAtInfinity (g (T.side (f, true)).1)
                (idealVertices (z (T.side (f, true)).1) (T.perm f b))

variable {T}

/-- The cusp loop `L` **represents** the closed curve `μ` on the boundary: some closed curve
without self-intersections, in general position with the cusp triangulation, runs as `L` and is
freely homotopic to `μ` through loops in the cusp tori. Every simple closed curve on the cusp tori
that is not null-homotopic there is represented
(`TuraevViro.GluedTetrahedra.exists_cuspLoop_represents`), and all loops that represent it have the
same gluing equation and flattenings (`Checks.PeripheralHolonomy.holonomy_eq_of_represents`,
`ComparisonTheorems.PeripheralEquation.isCombinatorialFlattening_iff_of_represents`); the loop run
backwards represents the reversed curve and changes the sign of the one-loop invariant
(`TuraevViro.GluedTetrahedra.CuspLoop.Represents.reverse`,
`TuraevViro.GluedTetrahedra.CuspLoop.oneLoopInvariant_reverse`).

See more: dimofte-garoufalidis-quantum-content-gluing p.10
Convention: loops are maps of the circle, the path `γ` being run as `exp (2 π i s) ↦ γ s`; `μ` counts up to free homotopy on the tori, which for essential simple curves is isotopy; the direction of `μ` counts, which changes the one-loop invariant by a sign only. -/
def CuspLoop.Represents (L : T.CuspLoop) (μ : C(Circle, M)) : Prop :=
  ∃ (x : M) (γ : Path x x) (c : C(Circle, M)), L.IsSimpleRealization γ ∧
    (∀ s : I, c (Circle.exp (2 * Real.pi * s)) = γ s) ∧
      c.HomotopicWith μ fun l => ∀ θ, ∃ h, l θ ∈ T.cuspTorus h

end TuraevViro.GluedTetrahedra

end
