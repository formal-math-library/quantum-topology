/-
Degree-one ideal triangulations and their admissible flattenings.
-/
import Canon.Hyperbolic.BlochInvariant
import Canon.Hyperbolic.IdealSimplex
import Canon.FurtherNotions.GluingFlattening
import Canon.Topology.Triangulation.LocalClass
import Canon.Topology.Triangulation.NormalPath

/-!
# Degree-one ideal triangulations

An oriented ordered gluing `K` with a degree-one map to `H³/Γ`, defined off the vertices, and an
equivariant assignment of points at infinity to its lifted vertices gives a shape for each
tetrahedron. Admissible flattenings `F` of these shapes give elements `∑ εⱼ (zⱼ; pⱼ, qⱼ)` of the
extended pre-Bloch group, written `FlattenedBloch.flatteningClass R.sign F`.

## Main definitions

* `Hyperbolic.projectedSimplex`: a tetrahedron of hyperbolic space in the compactification.
* `Hyperbolic.HasDegreeOne`: maps of degree one to the compactification.
* `Hyperbolic.IdealizationData.coveringDegree`: the degree of the ideal simplices at a point.
* `Hyperbolic.DegreeOneTriangulation`: degree-one ideal triangulations.
* `DegreeOneTriangulation.IsStraightening`: those that arise from a map by moving vertices.
* `DegreeOneTriangulation.IsAdmissible`: admissible choices of flattenings.
* `DegreeOneTriangulation.blochClass`: the class of the shapes in the pre-Bloch group.
-/

noncomputable section

open AlgebraicTopology Filter Topology
open scoped MatrixGroups

namespace Hyperbolic

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- A singular tetrahedron of hyperbolic space projected to the cusp compactification. -/
def projectedSimplex (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (s : C(stdSimplex ℝ (Fin 4), UpperHalfSpace)) :
    C(stdSimplex ℝ (Fin 4), CuspCompactification Γ) where
  toFun u := CuspCompactification.mk (CuspidalHalfSpace.ofPoint (s u))
  continuous_toFun := by
    refine continuous_quot_mk.comp (Continuous.comp (g := CuspidalHalfSpace.ofPoint)
      (continuous_generateFrom_iff.2 ?_) s.continuous)
    rintro U (⟨V, hV, rfl⟩ | ⟨g, p, -, rfl⟩)
    · have hinj : Function.Injective (CuspidalHalfSpace.ofPoint (Γ := Γ)) :=
        fun a b h => Sum.inl_injective h
      show IsOpen (CuspidalHalfSpace.ofPoint (Γ := Γ) ⁻¹' (CuspidalHalfSpace.ofPoint '' V))
      rwa [hinj.preimage_image]
    · show IsOpen (CuspidalHalfSpace.ofPoint (Γ := Γ) ⁻¹'
        insert (CuspidalHalfSpace.ofCusp p) (CuspidalHalfSpace.ofPoint '' horoball g))
      have h : CuspidalHalfSpace.ofPoint (Γ := Γ) ⁻¹' insert (CuspidalHalfSpace.ofCusp p)
          (CuspidalHalfSpace.ofPoint '' horoball g) = horoball g := by
        ext x
        refine ⟨fun hx => ?_, fun hx => Or.inr ⟨x, hx, rfl⟩⟩
        rcases hx with hx | ⟨y, hy, hyx⟩
        · exact nomatch hx
        · rwa [← Sum.inl_injective hyx]
      rw [h]
      exact (IsometryEquiv.constSMul g).toHomeomorph.isOpenMap _
        (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val))

/-- A map `f` from the ordered gluing `K` with the signs `ε` to the cusp compactification of the
oriented hyperbolic manifold `M = H³/Γ` has degree one: the signs are those of an orientation of
`K`, and at each point of `M` the class of the image of the signed tetrahedra is the local
orientation of `M`. This is tested on the tetrahedra `s` of hyperbolic space that embed in the
compactification: at an interior point the class is that of `s` with its orientation sign. For a
manifold of finite volume this says that the ideal simplices cover almost every point once, counted
with signs (`FurtherNotions.IdealDegree.hasDegreeOne_iff_ae_coveringDegree_eq_one`). If `f` is
continuous and sends the vertices to the cusps, this says that it has the degree one over every
point: `Hyperbolic.hasDegreeOne_iff_forall_hasDegreeOver`.

See more: standard textbooks
Convention: degree is the local degree over the orientation from the standard one of hyperbolic space, asked at every point of `M`; `Γ` is a torsion-free Kleinian group, so small tetrahedra embed around each point. -/
structure HasDegreeOne (K : OrderedGluing) (ε : Fin K.numTet → ℤ)
    (f : C(K.Space, CuspCompactification Γ)) : Prop where
  /-- `H³/Γ` is an oriented hyperbolic manifold. -/
  regime : FiniteTypeFoundations.IsTorsionFreeKleinian Γ
  /-- The signs orient the gluing. -/
  isOrientation : K.IsOrientation ε
  /-- The signed tetrahedra cover each point of `M` once, counted with orientation. -/
  localClass_eq : ∀ (s : C(stdSimplex ℝ (Fin 4), UpperHalfSpace)) (v : stdSimplex ℝ (Fin 4)),
    Function.Injective (projectedSimplex Γ s) → (∀ i, 0 < v.1 i) →
      K.localClass ε f (projectedSimplex Γ s v) =
        simplexSign (fun u => (s u).coordinates) •
          relativeHomology.ofSimplex ℤ Set.univ {projectedSimplex Γ s v}ᶜ (Set.subset_univ _) 3
            (projectedSimplex Γ s)

/-- The number of times that the ideal simplices of an idealization cover the image in `H³/Γ` of
the point `p`: the translates of `p` under `Γ` that lie in the simplex with the points of the `t`-th
tetrahedron are counted with the sign `ε t` and with the orientation of the simplex by the order of
its vertices, flat simplices not counting. For almost every `p` there are finitely many. -/
def IdealizationData.coveringDegree {K : OrderedGluing} {f : K.Space → CuspCompactification Γ}
    (D : IdealizationData Γ K f) (ε : Fin K.numTet → ℤ) (p : UpperHalfSpace) : ℤ :=
  ∑ t, ε t * SignType.sign (D.shape t).1.im * {γ : Γ | γ.1 p ∈ idealSimplex (D.point t)}.ncard

/-- A degree-one ideal triangulation of an oriented hyperbolic manifold `M = H³/Γ`, closed or
cusped: tetrahedra with ordered vertices glued in pairs of faces by order-preserving maps to an
oriented pseudomanifold `K`, and a map `f` from `K` without its vertices to `M` that has degree one
almost everywhere in `M`. On each tetrahedron `f` is the projection of hyperbolic space to `M` after
a map to an ideal simplex, which takes the four vertices of the tetrahedron to the four vertices of
the simplex.

The degree is written as a count: almost every point of `M` is covered once by these ideal
simplices, with orientation. By `Hyperbolic.exists_degreeOneTriangulation_iff_localDegree` this says
that `f` has the local degree one over almost every point `y` of `M`: it carries the class of the
oriented tetrahedra along the compact set of the points that go to `y` to the local orientation of
`M` at `y`.

See more: neumann-yang-bloch-invariants-hyperbolic p.3 ; neumann-extended-bloch-group p.42 ; neumann-extended-bloch-group p.41
Convention: for maps of degree one, a triangulation with its homeomorphism, as on the third page, being the special case; vertices ordered, as on the second page; `f` is written as a map to the cusp compactification, its values at the vertices being unused; its degree is that of the ideal simplices it deforms to, the local degree if it is continuous there; it is written as a count over almost every point. -/
structure DegreeOneTriangulation (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) where
  /-- The tetrahedra and their gluing. -/
  gluing : OrderedGluing
  /-- The signs of the tetrahedra. -/
  sign : Fin gluing.numTet → ℤ
  /-- The signs orient the gluing. -/
  isOrientation : gluing.IsOrientation sign
  /-- The map to the manifold. -/
  map : gluing.Space → CuspCompactification Γ
  /-- The lift of the map on each tetrahedron, and the four points at infinity of its vertices. -/
  idealization : IdealizationData Γ gluing map
  /-- The lift goes to the ideal simplex with these four vertices. -/
  lift_mem : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) →
    idealization.lift t x ∈ idealSimplex (idealization.point t)
  /-- It tends to each of them at the vertex of the tetrahedron. -/
  tendsto_lift : ∀ t i, Tendsto (idealization.lift t) (𝓝[≠] stdSimplex.vertex i)
    (idealNhds (idealization.point t i))
  /-- The map has degree one almost everywhere. -/
  degree_one : ∀ᵐ p : UpperHalfSpace, idealization.coveringDegree sign p = 1

/-- The maps `L` of the tetrahedra without their corners to hyperbolic space arise from the lifts of
the idealization `D` by a `Γ`-equivariant deformation: the lifted tetrahedra move from those of `D`
to those of `L`, and at all times one element of `Γ` carries a triangle to the triangle to which it
is glued. -/
def IdealizationData.DeformsTo {K : OrderedGluing} {f : K.Space → CuspCompactification Γ}
    (D : IdealizationData Γ K f) (L : Fin K.numTet → stdSimplex ℝ (Fin 4) → UpperHalfSpace) :
    Prop :=
  ∃ H : unitInterval → Fin K.numTet → stdSimplex ℝ (Fin 4) → UpperHalfSpace,
    H 0 = D.lift ∧ H 1 = L ∧
    (∀ t, ContinuousOn (fun p : unitInterval × stdSimplex ℝ (Fin 4) => H p.1 t p.2)
      {p | ∀ i, p.2 ≠ stdSimplex.vertex i}) ∧
    ∀ a : Fin K.numTet × Fin 4, ∃ g : SL(2, ℂ), moebius g ∈ Γ ∧
      ∀ s (x : stdSimplex ℝ (Fin 3)), (∀ j, x ≠ stdSimplex.vertex j) →
        moebius g (H s a.1 (stdSimplex.map a.2.succAbove x)) =
          H s (K.partner a).1 (stdSimplex.map (K.partner a).2.succAbove x)

namespace DegreeOneTriangulation

/-- The degree-one ideal triangulation `R` arises from the idealization `D` of a map of the gluing
`K`, with the signs `ε`, when the vertices are moved to their points at infinity: it has the same
tetrahedra, glued in the same way, with the same signs and the same points at infinity, and the
lifted tetrahedra of `D` are deformed in a `Γ`-equivariant way into those of `R`, which lie in the
ideal simplices on these points. Every idealization of a map of degree one to a hyperbolic manifold
of finite volume has such a triangulation: `Hyperbolic.HasDegreeOne.isStraightening_toDegreeOne`.

See more: neumann-extended-bloch-group p.41
Convention: the map of `R` is not that of `D`, which may send vertices to points of the manifold; they have the same lifts to points at infinity. -/
def IsStraightening (R : DegreeOneTriangulation Γ) {K : OrderedGluing} (ε : Fin K.numTet → ℤ)
    {f : K.Space → CuspCompactification Γ} (D : IdealizationData Γ K f) : Prop :=
  ∃ L, D.DeformsTo L ∧ (⟨R.gluing, R.sign, R.idealization.point, R.idealization.lift⟩ :
    Σ K : OrderedGluing, (Fin K.numTet → ℤ) × (Fin K.numTet → Fin 4 → OnePoint ℂ) ×
      (Fin K.numTet → stdSimplex ℝ (Fin 4) → UpperHalfSpace)) = ⟨K, ε, D.point, L⟩

/-- The closed normal path `γ` is covered by a closed path in hyperbolic space: there are translates
under `Γ` of the ideal simplices of the tetrahedra that it passes, in cyclic order, of which each
has the triangle that the path crosses in common with the next one. For a path near a vertex at a
filled cusp this says that it is null-homotopic in the added solid torus. -/
def LiftsToLoop (R : DegreeOneTriangulation Γ) {m : ℕ}
    (γ : Fin (m + 1) → Fin R.gluing.numTet × Fin 4 × Fin 4) : Prop :=
  ∃ g : Fin (m + 1) → SL(2, ℂ), (∀ k, moebius (g k) ∈ Γ) ∧ ∀ k j,
    moebiusAtInfinity (g k) (R.idealization.point (γ k).1 ((γ k).2.2.succAbove j)) =
      moebiusAtInfinity (g (k + 1))
        (R.idealization.point (γ (k + 1)).1 ((γ (k + 1)).2.1.succAbove j))

/-- A choice of flattenings of the tetrahedra of a degree-one ideal triangulation is admissible if
it is a flattening of the gluing for their shapes, and if the log-parameter along a closed normal
path in the link of a vertex is zero whenever the vertex is at a cusp of `M`, or the path is
null-homotopic in `M` (`Hyperbolic.DegreeOneTriangulation.isAdmissible_iff_nullhomotopic`). At the
vertices of a filled cusp these are the paths that are null-homotopic in the added solid torus,
whose core is a closed geodesic (`Hyperbolic.DegreeOneTriangulation.nullhomotopic_solidTorus_iff`);
at a vertex over a point of `M` they are all.

See more: neumann-extended-bloch-group p.45 ; neumann-extended-bloch-group p.42 ; neumann-extended-bloch-group p.13
Convention: the vertices at the cusps of `M` are those whose point at infinity is a parabolic fixed point; the condition is the third page's strong one unless some link has loxodromic holonomy, which is the case at a filled cusp. -/
def IsAdmissible (R : DegreeOneTriangulation Γ)
    (F : Fin R.gluing.numTet → FlattenedBloch.Flattening) : Prop :=
  FurtherNotions.IsFlattening R.gluing R.sign R.idealization.shape F ∧
    ∀ (m : ℕ) (γ : Fin (m + 1) → Fin R.gluing.numTet × Fin 4 × Fin 4) (a : Fin (m + 1) → Fin 4),
      R.gluing.IsLinkCurve γ a →
      IsParabolicFixedPoint Γ (R.idealization.point (γ 0).1 (a 0)) ∨ R.LiftsToLoop γ →
        FurtherNotions.linkLogParam R.gluing R.sign F γ a = 0

/-- The element `∑ εⱼ [zⱼ]` of the shapes in the pre-Bloch group, `εⱼ` the sign of the `j`-th
tetrahedron in the orientation of the gluing. It is the sum of the `[zⱼ]` when the vertices of each
simplex are ordered along the orientation, by
`Hyperbolic.DegreeOneTriangulation.blochClass_eq_sum_shape`, and it does not depend on the
triangulation, by `Checks.BlochGroup.blochClass_eq_and_mem`.

See more: neumann-extended-bloch-group p.10 ; neumann-yang-bloch-invariants-hyperbolic p.5
Convention: for any orders of the vertices; the second page orders those of each simplex along the orientation, and `-[z]` is its symbol `[1/z]` of the reordered one. -/
def blochClass (R : DegreeOneTriangulation Γ) : PreBloch.Group :=
  ∑ t, R.sign t • PreBloch.Group.symbol (R.idealization.shape t)

end DegreeOneTriangulation

end Hyperbolic

end
