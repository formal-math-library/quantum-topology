/-
Ribbon graphs dual to ordered triangulations, coloured by a special orbifold datum.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.DefectTQFT.Orbifold.SpecialDatum
import Canon.DefectTQFT.Orbifold.Triangulation

/-!
# The ribbon graph dual to an ordered triangulation

The dual of an ordered triangulation of a 3-manifold is a foam: a surface for every edge, a line
for every triangle and a point for every tetrahedron.  Decorated by a special orbifold datum
`(A, T, α, ᾱ, ψ, φ)` it is ribbonised and its discs and half-discs are removed: a `T`-ribbon
for every triangle and a coupon for every tetrahedron, coloured by `α` or `ᾱ` according to its
sign composed with the weight `ψ` of each surface, pushed onto one of the lines at its boundary.
By the disc property of the source this keeps the value of the theory; the definitions below
take over this reduced graph, and the proof that Reshetikhin–Turaev theories do not see where the
weights are stands apart (`FurtherNotions.DualGraph.map_eq_of_isRibbonisation`).  On a surface the
dual of a triangulation becomes one marked point for every triangle.

For a tetrahedron with vertices `0 < 1 < 2 < 3` and a point in it with coordinates `l₀, …, l₃`,
the coupon runs rightwards with `l₁ + l₂` and upwards with `ε (l₀ + l₂)`, where `ε` is the sign
of the tetrahedron, and its front is that of growing `l₂ + l₃`; the ribbon towards the face
without the vertex `i` stays where `lᵢ + lᵢ₊₂ < 1 / 2` and `lᵢ + l₃₋ᵢ < 1 / 2`, passes neither
over nor under the coupon and meets it with the front up.

## Main definitions

* `DefectTQFT.SpecialOrbifoldDatum.dualSurface D S τ`: the surface with the marked points dual
  to the triangles.
* `DefectTQFT.SpecialOrbifoldDatum.tetrahedronLabel D t w s`: the colour of a coupon.
* `DefectTQFT.SpecialOrbifoldDatum.volumeFactor D t`: the product of the weights `φ`.
* `DefectTQFT.SpecialOrbifoldDatum.IsDualGraph D t G`: `G` is the ribbon graph dual to `t`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe w v u

namespace DefectTQFT

section Points

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The barycentric coordinates of a point of a triangulated space. -/
def coordinates (T : TriangulationB X) (x : X) : Fin T.numVertices → ℝ :=
  (T.toHomeomorph.symm x).1

/-- The point of the triangle `a < b < c` with coordinates `(1/3 - u, 1/3, 1/3 + u)`, the
parameter cut off at `±1/3`: the segment through the barycentre in the direction from `a` to
`c`. -/
def triangleLine (s : T.Simplex 2) (u : ℝ) : X :=
  s.toSingular ⟨![1 / 3 - max (-1 / 3) (min (1 / 3) u), 1 / 3,
      1 / 3 + max (-1 / 3) (min (1 / 3) u)], by
    have h1 : -1 / 3 ≤ max (-1 / 3 : ℝ) (min (1 / 3) u) := le_max_left _ _
    have h2 : max (-1 / 3 : ℝ) (min (1 / 3) u) ≤ 1 / 3 :=
      max_le (by norm_num) (min_le_left _ _)
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · rw [Fin.sum_univ_three]; simp; ring⟩

/-- The coordinates of a point of the standard simplex pushed onto a simplex. -/
theorem map_vertex_apply (s : T.Simplex 2) (x : stdSimplex ℝ (Fin 3)) (j : Fin 3) :
    (stdSimplex.map s.vertex x : Fin T.numVertices → ℝ) (s.vertex j) = x.1 j := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp [Finset.filter_eq']
  rfl

/-- A point pushed onto a simplex has no coordinate outside it. -/
theorem map_vertex_apply_of_notMem (s : T.Simplex 2) (x : stdSimplex ℝ (Fin 3))
    {v : Fin T.numVertices} (hv : v ∉ s.1) :
    (stdSimplex.map s.vertex x : Fin T.numVertices → ℝ) v = 0 :=
  (AbstractSimplicialComplex.map_mem_closedFace s.vertex
    (fun j => Finset.orderEmbOfFin_mem s.1 s.2.2 j) x).2 v hv

/-- The velocity of the line through the barycentre of a triangle is not zero when the
triangulation is of class `C¹`. -/
theorem mfderiv_triangleLine_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X]
    [IsManifold I 1 X] (hT : T.IsOfClass I 1) (s : T.Simplex 2) :
    mfderiv 𝓘(ℝ, ℝ) I (triangleLine s) 0 1 ≠ 0 := by
  classical
  obtain ⟨g, hg, hgC, hinj⟩ := hT.2 s.1 s.2.1
  have hmem : ∀ j, s.vertex j ∈ s.1 := fun j => Finset.orderEmbOfFin_mem _ _ _
  let w : Fin T.numVertices → ℝ := Pi.single (s.vertex 2) 1 - Pi.single (s.vertex 0) 1
  let y₀ : Fin T.numVertices → ℝ := fun v => if v ∈ s.1 then 1 / 3 else 0
  let c : ℝ → Fin T.numVertices → ℝ := fun u => y₀ + u • w
  have hw0 : ∀ v, v ∉ s.1 → w v = 0 := by
    intro v hv
    have h : ∀ j, v ≠ s.vertex j := fun j h => hv (h ▸ hmem j)
    simp [w, h]
  have hline : ∀ u ∈ Ioo (-1 / 3 : ℝ) (1 / 3),
      triangleLine s u = g (c u) ∧ c u ∈ AbstractSimplicialComplex.closedFace s.1 := by
    intro u hu
    have hcl : max (-1 / 3 : ℝ) (min (1 / 3) u) = u := by
      rw [min_eq_right hu.2.le, max_eq_right hu.1.le]
    obtain ⟨x, hx, hpt⟩ : ∃ x : stdSimplex ℝ (Fin 3),
        x.1 = ![1 / 3 - max (-1 / 3) (min (1 / 3) u), 1 / 3,
          1 / 3 + max (-1 / 3) (min (1 / 3) u)] ∧ triangleLine s u = s.toSingular x :=
      ⟨⟨_, _⟩, rfl, rfl⟩
    have he : (stdSimplex.map s.vertex x : Fin T.numVertices → ℝ) = c u := by
      funext v
      by_cases hv : v ∈ s.1
      · obtain ⟨j, rfl⟩ : ∃ j, s.vertex j = v := by
          simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using hv
        rw [map_vertex_apply, hx, hcl]
        fin_cases j <;>
          simp [c, w, y₀, hmem, sub_eq_add_neg, s.vertex.injective.eq_iff]
      · rw [map_vertex_apply_of_notMem s x hv]
        simp [c, y₀, hv, hw0 v hv]
    have hm := AbstractSimplicialComplex.map_mem_closedFace (s.vertex) hmem x
    refine ⟨?_, he ▸ hm⟩
    rw [← he, hpt]
    exact (hg ⟨_, T.complex.map_mem_realization s.vertex s.2.1 hmem x⟩ hm :).symm
  have h0 : (0 : ℝ) ∈ Ioo (-1 / 3 : ℝ) (1 / 3) := by norm_num
  have hL := ((hgC (c 0) (hline 0 h0).2).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin T.numVertices → ℝ) c 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w) := by
    refine HasFDerivAt.hasMFDerivAt ?_
    exact (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y₀).hasFDerivAt.congr_fderiv
      (by ext v; simp; exact (one_mul _).symm)
  have hcomp := HasMFDerivWithinAt.comp (0 : ℝ) hL hc.hasMFDerivWithinAt
    (fun u (hu : u ∈ Ioo (-1 / 3 : ℝ) (1 / 3)) => (hline u hu).2)
  have hat := (hcomp.congr_of_eventuallyEq
    (f₁ := triangleLine s)
    (eventually_nhdsWithin_of_forall fun u hu => (hline u hu).1)
    (hline 0 h0).1).hasMFDerivAt (isOpen_Ioo.mem_nhds h0)
  rw [hat.mfderiv]
  intro hz
  have hw : w = 0 := hinj (c 0) (hline 0 h0).2 _ hL w hw0 (by simp [w]) (by
    rw [← one_smul ℝ w]; exact hz)
  simpa [w, s.vertex.injective.eq_iff] using congrFun hw (s.vertex 2)

/-- The barycentre of a triangle determines the triangle. -/
theorem triangleLine_zero_injective :
    Function.Injective fun s : T.Simplex 2 => triangleLine s 0 := by
  intro s s' h
  have h' := congrArg Subtype.val (T.toHomeomorph.injective h)
  dsimp only at h'
  have hpos : ∀ (q q' : T.Simplex 2) (x : stdSimplex ℝ (Fin 3)), (∀ j, 0 < x.1 j) →
      (stdSimplex.map q.vertex x : Fin T.numVertices → ℝ) = stdSimplex.map q'.vertex x →
        q.1 ⊆ q'.1 := by
    intro q q' x hx hq v hv
    obtain ⟨j, rfl⟩ : ∃ j, q.vertex j = v := by
      simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using hv
    by_contra hn
    have e := congrFun hq (q.vertex j)
    rw [map_vertex_apply, map_vertex_apply_of_notMem q' x hn] at e
    exact (hx j).ne' e
  refine Subtype.ext (Finset.Subset.antisymm (hpos s s' _ ?_ h') (hpos s' s _ ?_ h'.symm)) <;>
    (intro j; fin_cases j <;> norm_num)

end Points

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum

variable (D : SpecialOrbifoldDatum k θ)

/-- The marked point dual to a triangle `a < b < c` of a triangulated oriented surface: the
barycentre, coloured `T`, positive when the triangle is negative, framed towards `c` from `a`. -/
def dualMark {F : ClosedOrientedManifold 2} (τ : OrderedTriangulation F)
    (s : τ.toTriangulation.Simplex 2) : DGGPR.MarkedPoint C F where
  pt := triangleLine s 0
  positive := decide (τ.sign s = -1)
  vec := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine s) 0 1
  vec_ne_zero := mfderiv_triangleLine_ne_zero τ.isOfClass s
  colour := D.T

/-- The ribbonisation `R(Σ, τ)` of the defect surface dual to a triangulation, for the empty
0-skeleta `τ` of its 1-strata: the same surface and Lagrangian subspace with the 0-strata as
punctures, a marked point of colour `T` at the barycentre of every triangle `a < b < c`, framed in
the direction from `a` to `c` and positive exactly when the triangle is negative.

See more: cmrss-reshetikhin-turaev-tqfts p.16; cmrss-reshetikhin-turaev-tqfts p.15; crs-orbifolds-reshetikhin-turaev p.34
Convention: each `A`-line of the dual is an open interval, so `∅` is a 0-skeleton and `R(Σ, τ)` has the punctures `Σ⁽⁰⁾` alone; signs of points, directions of lines are those of carqueville-runkel-schaumann-orbifolds-defect-tqft p.41, order reversed; framings point to the higher vertex. -/
def dualSurface (S : ExtendedSurface) (τ : OrderedTriangulation S.surface) :
    DGGPR.DecoratedSurface C where
  toExtendedSurface := S
  marks := Set.range (D.dualMark τ)
  finite_marks := Set.finite_range _
  injOn_pt := by
    rintro _ ⟨s, rfl⟩ _ ⟨s', rfl⟩ h
    rw [triangleLine_zero_injective h]

variable {X Y : ClosedOrientedManifold 2} {W : BordismB X Y} {τ₁ : OrderedTriangulation X}
  {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂)

open Classical in
/-- The Euler weight of the dual stratum of a simplex of a triangulated bordism: `2` inside and
`1` when the simplex lies in one of the two ends. -/
def dualWeight (e : Finset (Fin t.toTriangulation.numVertices)) : ℕ :=
  if (∃ s ∈ τ₁.toTriangulation.faces, s.image t.inVertex = e) ∨
      ∃ s ∈ τ₂.toTriangulation.faces, s.image t.outVertex = e then 1 else 2

/-- The product of the weights `φ` of the 3-strata of the dual: `φ²` for every inner vertex and
`φ` for every vertex on the boundary.

See more: cmrss-reshetikhin-turaev-tqfts p.21 -/
def volumeFactor : k :=
  ((D.phi ^ ∑ v, dualWeight t {v} : kˣ) : k)

open Classical in
/-- The exponent of `ψ` that the edge `ij` of a tetrahedron receives from its dual surface, when
`owner` chooses one tetrahedron around every edge. -/
def psiExponent (owner : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 3)
    (s : t.toTriangulation.Simplex 3) (i j : Fin 4) (h : i < j) : ℕ :=
  if owner (s.edge i j h) = s then dualWeight t (s.edge i j h).1 else 0

/-- The power `ψⁿ`. -/
def psiPow (n : ℕ) : D.A ⟶ D.A :=
  (End.of D.psi.hom) ^ n

/-- The colour of the coupon of a tetrahedron `0 < 1 < 2 < 3` once the discs around it are
removed: its label `α` or `ᾱ`, chosen by its sign, composed with the powers `ψⁿ` of the discs of
its edges that are moved to the lines `013`, `123`, `023`, `012` at this coupon, where they act
through the actions of those discs. For every disc the source moves its `ψⁿ` to one bounding line
of our choice; the tetrahedron `owner e`, one of those around the edge `e`, tells at which coupon
it ends up.  No choice of tetrahedra changes the map that a Reshetikhin–Turaev theory gives to the
graph (`FurtherNotions.DualGraph.map_eq_of_isDualGraph`).

See more: cmrss-reshetikhin-turaev-tqfts p.19; cmrss-reshetikhin-turaev-tqfts p.20
Convention: removing an `A`-disc moves its `ψⁿ` to any bounding line, for edge `e` at `owner e` (lost off `e`, barred in `IsDualGraph`); coupons on it compose; that no choice changes values is p.19, not proved here but for RT; `φ` apart: `volumeFactor`; positive: `013, 123` in, `023, 012` out, order reversed. -/
def tetrahedronLabel (owner : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 3)
    (s : t.toTriangulation.Simplex 3) : Arrow C :=
  let p (i j : Fin 4) (h : i < j := by decide) := D.psiPow (psiExponent t owner s i j h)
  let low : D.T ⊗ D.T ⟶ D.T ⊗ D.T := D.T ◁ actLeftBy D.bimodule.actLeft (p 1 3)
  let high : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
    (actLeftBy D.bimodule.actLeft (p 0 3) ≫ actRightBy D.actSnd (p 2 3)) ⊗ₘ
      (actLeftBy D.bimodule.actLeft (p 0 2) ≫ actRightBy D.actFst (p 0 1) ≫
        actRightBy D.actSnd (p 1 2))
  if t.sign s = 1 then Arrow.mk (low ≫ D.alpha ≫ high)
  else Arrow.mk (high ≫ D.alphaBar ≫ low)

variable {S S' : ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}

/-- The faces that the lines at the bottom (`top = false`) and at the top of the coupon of a
tetrahedron run to, from left to right, as the numbers of their omitted vertices. -/
def legFaces (ε : ℤˣ) (top : Bool) : List (Fin 4) :=
  if top = decide (ε = 1) then [1, 3] else [2, 0]

/-- The coordinates of the point of the bordism drawn at `p`, at the vertices of the tetrahedron
`s` in increasing order. -/
def localCoord (t : BordismTriangulation W τ τ')
    (G : DGGPR.CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W)
    (h : G.nhd.Nonempty) (s : t.toTriangulation.Simplex 3) (i : Fin 4) (p : ℝ × ℝ × ℝ) : ℝ :=
  coordinates t.toTriangulation (G.chart h p) (s.vertex i)

/-- The coordinates `l` of a coupon drawn over the unit square put it inside a tetrahedron of
sign `ε` with `l₁ + l₂` growing to the right and `ε (l₀ + l₂)` upwards. -/
def IsAcrossTetrahedron (ε : ℤˣ) (l : Fin 4 → ℝ × ℝ → ℝ) : Prop :=
  ∀ q ∈ unitSquare, (∀ i, 0 < l i q) ∧ ∀ z : ℝ × ℝ, z ≠ 0 →
    0 < z.1 * fderiv ℝ (fun q => l 1 q + l 2 q) q z +
      ((ε : ℤ) : ℝ) * z.2 * fderiv ℝ (fun q => l 0 q + l 2 q) q z

/-- A point with coordinates `x`, at which the coordinate of the vertex `i` has the derivative
`v` along the flow of the line, may lie on the line towards the face without the vertex `i`: it is
in the quarter of that face and the line heads into the face or out of it as the sign `ε` says. -/
def IsTowardsFace (ε : ℤˣ) (i : Fin 4) (x : Fin 4 → ℝ) (v : ℝ) : Prop :=
  x i + x (i + 2) < 1 / 2 ∧ x i + x i.rev < 1 / 2 ∧ 0 < ((ε : ℤ) : ℝ) * (-1) ^ (i : ℕ) * v

/-- A velocity `δ` and a framing `f`, in the coordinates of the vertices `1, 2, 3`, frame the line
towards the face without the vertex `i` by its sheets, and with the front up where the line
touches the coupon (`atCoupon`). -/
def IsFramedBySheets (ε : ℤˣ) (i : Fin 4) (atCoupon : Prop) (δ f : ℝ × ℝ × ℝ) : Prop :=
  let r : Fin 4 → ℝ := i.insertNth 0 ![1, -2, 1]
  0 < ((ε : ℤ) : ℝ) * det3 δ (r 1, r 2, r 3) f ∧
    (atCoupon → 0 < ((ε : ℤ) : ℝ) * det3 δ (r 1, r 2, r 3) (-1, 1, 1))

/-- A point with coordinates `x` is off the faces opposite to the vertices in `σ`: it may lie on
the line dual to the simplex `σ`. -/
def IsInStar {n : ℕ} (σ : Finset (Fin n)) (x : Fin n → ℝ) : Prop :=
  ∀ w ∈ σ, 0 < x w

/-- A point with coordinates `x` is neither in front of nor behind the point of the coupon with
coordinates `m`, unless they are one point (`meet`). -/
def IsBesideCoupon (x m : Fin 4 → ℝ) (meet : Prop) : Prop :=
  x 1 + x 2 = m 1 + m 2 → x 0 + x 2 = m 0 + m 2 → meet

/-- The derivative at `p` along `v` of the coordinates of the vertices `1, 2, 3`. -/
def coordVelocity (l : Fin 4 → ℝ × ℝ × ℝ → ℝ) (p v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (fderiv ℝ (l 1) p v, fderiv ℝ (l 2) p v, fderiv ℝ (l 3) p v)

/-- The graph `G` in the bordism is the ribbonisation `R(M, ∅)` of the foam `M` dual to the
triangulation `t`, labelled by `D`, once the points `ψⁿ` of its discs are moved to the lines at
their boundary: the ribbons, of colour `T`, correspond to the triangles and the coupons to the
tetrahedra, each coloured by `α` or `ᾱ` composed with the weights `ψⁿ` moved there. A coupon lies
across its tetrahedron; a ribbon runs from the coupon through its triangle, passes neither over
nor under the coupon, and is framed by the sheets of the foam, at the coupon by its front.

A Reshetikhin–Turaev theory gives `G` the map of every ribbonisation of the foam
(`FurtherNotions.DualGraph.map_eq_of_isRibbonisation`), so any two such graphs have one map.
The points `φⁿ` of the 3-strata, drawn as coupons without legs, multiply it by `volumeFactor`
(`FurtherNotions.DualGraph.map_eq_volumeFactor_smul_map`).

See more: cmrss-reshetikhin-turaev-tqfts p.19; cmrss-reshetikhin-turaev-tqfts p.17
Convention: the scalars `φ`, no part of a graph, are `volumeFactor`; the dual foam has no `C_A`-graph, only discs and half-discs as `A`-strata: by p.19 each goes, `ψ` pushed to a bounding line, action forgotten: `G` is `R(M, ∅)`; inequalities should fix `G` up to isotopy; neither is proved here (RT maps agree). -/
def IsDualGraph (t : BordismTriangulation W τ τ')
    (G : DGGPR.CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W) : Prop :=
  ∃ (ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
    (couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3)
    (owner : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 3),
    (∀ e, e.1 ⊆ (owner e).1) ∧
    (∀ ρ, G.diagram.colouring.ribbon ρ = D.T) ∧
    (∀ c, Arrow.mk (G.diagram.colouring.coupon c) = D.tetrahedronLabel t owner (couponAt c)) ∧
    (∀ c top, (G.diagram.graph.legs c top).map (fun b => ribbonAt b.1) =
        (legFaces (t.sign (couponAt c)) top).map (couponAt c).face ∧
      ∀ b ∈ G.diagram.graph.legs c top, G.diagram.graph.upward b (!top) = true) ∧
    (∀ (h : G.nhd.Nonempty) (c), IsAcrossTetrahedron (t.sign (couponAt c))
        fun i q => D.localCoord t G h (couponAt c) i (G.diagram.plaque c q)) ∧
    (∀ (h : G.nhd.Nonempty) (ρ), ∀ u ∈ Icc (0 : ℝ) 1, G.diagram.strand ρ u ∈ openCube →
      IsInStar (ribbonAt ρ).1
          (coordinates t.toTriangulation (G.chart h (G.diagram.strand ρ u))) ∧
        ∃ s : t.toTriangulation.Simplex 3, (ribbonAt ρ).1 ⊆ s.1 ∧
          G.chart h (G.diagram.strand ρ u) ∈ t.toTriangulation.simplex s.1) ∧
    ∀ (h : G.nhd.Nonempty) (ρ) (s : t.toTriangulation.Simplex 3) (i : Fin 4),
      s.face i = ribbonAt ρ →
      let P := {u | u ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand ρ u ∈ openCube ∧
        G.chart h (G.diagram.strand ρ u) ∈ t.toTriangulation.simplex s.1}
      let l := fun j u => D.localCoord t G h s j (G.diagram.strand ρ u)
      ∀ u ∈ P, IsTowardsFace (t.sign s) i (fun j => l j u)
          (outward (G.diagram.graph.dir ρ) * derivWithin (l i) P u) ∧
        (∀ c, couponAt c = s → ∀ q ∈ unitSquare,
          IsBesideCoupon (fun j => l j u) (fun j => D.localCoord t G h s j (G.diagram.plaque c q))
            (G.diagram.strand ρ u = G.diagram.plaque c q)) ∧
        (IsInStar Finset.univ (fun j => l j u) →
          let d := coordVelocity (D.localCoord t G h s) (G.diagram.strand ρ u)
          IsFramedBySheets (t.sign s) i
            (∃ c, G.diagram.strand ρ u ∈ G.diagram.plaque c '' unitSquare)
            (outward (G.diagram.graph.dir ρ) • d (deriv (G.diagram.strand ρ) u))
            (d (G.diagram.framing ρ u)))

end SpecialOrbifoldDatum

end DefectTQFT
