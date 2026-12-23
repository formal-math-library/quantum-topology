/-
Tests for the decoration of a surface.
-/
import Canon.Bordism.Extended.Sanity
import Canon.CGP.SurfaceDecoration
import Canon.CGP.DecoratedSurface.Sanity
import Canon.Lemmas.CGP.TorusSurface

/-!
# Tests for `CGP.IsDecoratedSurface`

* The quadruples that satisfy the condition are those of the decorated surfaces
  `CGP.DecoratedSurface`: every decorated surface gives one, and every one is given by a
  decorated surface.
* Real examples: the sphere without marked points; the sphere with a positive and a negative
  point coloured by a homogeneous module `V`, with the class that takes the degree of `V` on the
  loops winding once in longitude; the torus without marked points, with any class and any line
  of its first real cohomology, for instance the class that takes a given value on the loop
  around the first circle; the disjoint union of two decorated surfaces; the surface without
  points.
* Failing examples: the sphere with the two points and the opposite class, when the degree of
  `V` is not its own opposite; a sphere with a single marked point of non-zero degree, whatever
  the class; the torus with the zero subspace, which is not Lagrangian.
* The source's form of the meridian law: the class takes the degree of the colour on the
  meridian run in the positive sense at a negative point and in the negative sense at a positive
  point; and the law then holds for every disc around the point.
* The base points are as many as the connected components, one for a connected surface; they
  lie in the complement of the marked points; the marked points are as many as their positions.
-/

namespace CGP.SurfaceDecorationSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 DecoratedSurface.Sanity

variable {r : ℕ}

/-! ### Link with the decorated surfaces -/

/-- The surface, the base points, the marked points, the class and the Lagrangian subspace of a
decorated surface, as one object. -/
noncomputable def data (D : DecoratedSurface r) :
    Σ (S : BordismB.ClosedOrientedManifold 2) (n : ℕ) (base : Fin n → S.carrier)
      (marks : Set (MarkedPoint r S)),
      relativeCohomology ℤ ↥(MarkedPoint.pt '' marks)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (Subtype.val ⁻¹' Set.range base) 1 × Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1) :=
  ⟨D.surface, D.numComponentsB, D.base, D.marks, D.cohomologyClass, D.lagrangian⟩

/-- Link with `CGP.DecoratedSurface`, first half.  The surface of a decorated surface, with its
base points, its marked points, its class and its Lagrangian subspace, satisfies the
condition. -/
theorem isDecoratedSurface (D : DecoratedSurface r) :
    IsDecoratedSurface D.surface D.base D.marks D.cohomologyClass D.lagrangian :=
  ⟨D.existsUnique_base, D.finite_marks, D.injOn_pt, D.base_notMem, D.exists_loop, D.isLagrangian⟩

/-- Link with `CGP.DecoratedSurface`.  A quadruple with base points satisfies the condition if
and only if it is the quadruple of a decorated surface. -/
theorem isDecoratedSurface_iff {S : BordismB.ClosedOrientedManifold 2} {n : ℕ}
    {base : Fin n → S.carrier} {marks : Set (MarkedPoint r S)}
    {w : relativeCohomology ℤ ↥(MarkedPoint.pt '' marks)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' Set.range base) 1}
    {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)} :
    IsDecoratedSurface S base marks w L ↔
      ∃ D : DecoratedSurface r, data D = ⟨S, n, base, marks, w, L⟩ := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨{ surface := S, lagrangian := L, isLagrangian := h6, numComponentsB := n, base := base,
             existsUnique_base := h1, marks := marks, finite_marks := h2, injOn_pt := h3,
             base_notMem := h4, cohomologyClass := w, exists_loop := h5 }, rfl⟩
  · rintro ⟨D, hD⟩
    have h : ∀ t : Σ (S : BordismB.ClosedOrientedManifold 2) (n : ℕ) (base : Fin n → S.carrier)
        (marks : Set (MarkedPoint r S)),
        relativeCohomology ℤ ↥(MarkedPoint.pt '' marks)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (Subtype.val ⁻¹' Set.range base) 1 × Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1),
        data D = t → IsDecoratedSurface t.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 := by
      rintro t rfl
      exact isDecoratedSurface D
    exact h _ hD

/-! ### Real examples -/

/-- Real example.  The sphere without marked points, with one base point, the zero class and the
zero subspace, is a decorated surface: the sphere `S²_∅` of the source. -/
theorem isDecoratedSurface_sphere_empty :
    IsDecoratedSurface (r := r) (ClosedOrientedManifold.sphere 2) (fun _ : Fin 1 => bottomPole)
      ∅ 0 ⊥ :=
  isDecoratedSurface (sphereEmpty r)

/-- Real example.  Let `V` be a weight module homogeneous of degree `d`.  The sphere with a
positive point at `(-1, 0, 0)` and a negative point at `(1, 0, 0)`, both coloured by `V`, one
base point, the class that takes the value `d` on the loops winding once in longitude, and the
zero subspace, is a decorated surface: the sphere `S²_U` of the source for
`U = ((V, +), (V, -))`. -/
theorem isDecoratedSurface_polar (V : WeightModuleB r) (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hV : WeightModuleB.hasDegree r d V) :
    IsDecoratedSurface (ClosedOrientedManifold.sphere 2) (fun _ : Fin 1 => bottomPole)
      (polarMarks V d hV)
      (polarClass _ (rightPole_mem_polarMarks V d hV) (leftPole_mem_polarMarks V d hV) _
        (subsingleton_preimage_range_const bottomPole) d) ⊥ :=
  isDecoratedSurface (polarSphere V d hV)

/-- Real example, the torus.  The torus `ℝ² / ℤ²` without marked points, with the neutral element
as its base point, any class `c` of its first cohomology relative to the base point, and the
line spanned by a non-zero class `u` of its first real cohomology, is a decorated surface. -/
theorem isDecoratedSurface_torus
    (c : relativeCohomology ℤ (TorusCompl r) (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (torusBase r) 1)
    {u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0) :
    IsDecoratedSurface (r := r) flatTorus (fun _ : Fin 1 => (0 : Manifold.FlatTorus 2)) ∅ c
      (Submodule.span ℝ {u}) := by
  have h := isDecoratedSurface (torusSurface r c)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, isLagrangian_flatTorus_span_singleton hu⟩

/-- Real example, a torus with a class that is not zero.  For every `a` in `ℂ / 2ℤ` the torus is
a decorated surface with the class of its first angle with the value `a`, which takes the value
`a` on the loop that runs once around the first circle, and the line of the first winding
class. -/
theorem isDecoratedSurface_torus_torusClass (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    IsDecoratedSurface (r := r) flatTorus (fun _ : Fin 1 => (0 : Manifold.FlatTorus 2)) ∅
        (torusClass r a) (Submodule.span ℝ {Manifold.FlatTorus.windingClassOne ℝ}) ∧
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (torusBase r)
        (torusLoop r) (torusClass r a) = a :=
  ⟨isDecoratedSurface_torus _ (Manifold.FlatTorus.windingClassOne_ne_zero ℝ),
    evalLoop_torusClass r a⟩

/-- Real example.  The disjoint union of two decorated surfaces: the base points of the first
followed by those of the second, the marked points of both, the class that restricts to the two
classes and the direct sum of the two Lagrangian subspaces decorate the disjoint union of the
two surfaces. -/
theorem isDecoratedSurface_sum (D D' : DecoratedSurface r) :
    IsDecoratedSurface (D.surface.sum D'.surface) (D.sumBase D') (D.sumMarks D') (D.sumClass D')
      (sumLagrangian D.lagrangian D'.lagrangian) :=
  isDecoratedSurface (D.sum D')

/-- Value on the surface without points.  It has no base point and no marked point, and with its
only class and any subspace it is a decorated surface. -/
theorem isDecoratedSurface_of_isEmpty (S : BordismB.ClosedOrientedManifold 2) [IsEmpty S.carrier]
    {n : ℕ} (base : Fin n → S.carrier) (marks : Set (MarkedPoint r S))
    (w : relativeCohomology ℤ ↥(MarkedPoint.pt '' marks)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' Set.range base) 1)
    (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) :
    n = 0 ∧ marks = ∅ ∧ IsDecoratedSurface S base marks w L := by
  have hmarks : marks = ∅ := Set.eq_empty_of_forall_notMem fun p _ => isEmptyElim p.pt
  refine ⟨?_, hmarks, fun x => isEmptyElim x, hmarks ▸ Set.finite_empty,
    fun p _ => isEmptyElim p.pt, fun i => isEmptyElim (base i), fun p _ => isEmptyElim p.pt,
    S.isLagrangian_of_isEmpty L⟩
  rcases Nat.eq_zero_or_pos n with h | h
  · exact h
  · exact isEmptyElim (base ⟨0, h⟩)

/-! ### The meridian law -/

variable {S : BordismB.ClosedOrientedManifold 2} {n : ℕ} {base : Fin n → S.carrier}
  {marks : Set (MarkedPoint r S)}
  {w : relativeCohomology ℤ ↥(MarkedPoint.pt '' marks)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Subtype.val ⁻¹' Set.range base) 1}
  {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}

/-- The meridian law in the form of the source.  Every marked point `p` of a decorated surface
has a meridian, the boundary of a disc around `p`, run in the positive sense if `p` is negative
and in the negative sense if `p` is positive, on which the class takes the degree of the colour
of `p`. -/
theorem exists_meridian (h : IsDecoratedSurface S base marks w L) {p : MarkedPoint r S}
    (hp : p ∈ marks) :
    ∃ (y : ↥(MarkedPoint.pt '' marks)ᶜ) (γ : Path y y),
      IsPositiveLoopAround S (MarkedPoint.pt '' marks) p.pt γ ∧
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
          (if p.positive then γ.symm else γ) w = p.degree := by
  obtain ⟨y, γ, hγ, hval⟩ := h.2.2.2.2.1 p hp
  refine ⟨y, γ, hγ, ?_⟩
  cases hpos : p.positive
  · rw [hpos] at hval
    simpa using hval
  · rw [hpos] at hval
    simp only [if_true] at hval ⊢
    rw [relativeCohomology.evalLoop_symm, hval, neg_neg]

/-- The meridian law holds for every disc.  On every loop that runs once, in the positive sense,
along the boundary of a disc around a marked point `p` which contains no other marked point, the
class of a decorated surface takes the value `-α` if `p` is positive and `α` if `p` is negative,
where `α` is the degree of the colour of `p`. -/
theorem evalLoop_of_isPositiveLoopAround (h : IsDecoratedSurface S base marks w L)
    {p : MarkedPoint r S} (hp : p ∈ marks) {y : ↥(MarkedPoint.pt '' marks)ᶜ} {γ : Path y y}
    (hγ : IsPositiveLoopAround S (MarkedPoint.pt '' marks) p.pt γ) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ w =
      if p.positive then -p.degree else p.degree := by
  obtain ⟨y', γ', hγ', hval⟩ := h.2.2.2.2.1 p hp
  rw [← hval]
  exact evalLoop_eq_of_positive_loops hγ hγ' _ _

/-! ### Failing examples -/

/-- Failing example, the wrong sign.  Let `V` be homogeneous of a degree `d` that is not its own
opposite.  The sphere with a positive and a negative point coloured by `V` and the class that
takes the value `-d`, instead of `d`, on the loops winding once in longitude is not a decorated
surface, whatever the subspace. -/
theorem not_isDecoratedSurface_polar_neg (V : WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hV : WeightModuleB.hasDegree r d V) (hd : d ≠ -d)
    (L : Submodule ℝ (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1)) :
    ¬ IsDecoratedSurface (ClosedOrientedManifold.sphere 2) (fun _ : Fin 1 => bottomPole)
      (polarMarks V d hV)
      (polarClass _ (rightPole_mem_polarMarks V d hV) (leftPole_mem_polarMarks V d hV) _
        (subsingleton_preimage_range_const bottomPole) (-d)) L := by
  intro h
  obtain ⟨y, γ, hγ, hval⟩ := h.2.2.2.2.1 (sphereMark r leftPole leftPole_one true V d hV)
    (Or.inl rfl)
  have h1 := IsPositiveLoopAround.evalLoop_polarClass_left (rightPole_mem_polarMarks V d hV)
    (leftPole_mem_polarMarks V d hV) _ (subsingleton_preimage_range_const (ι := Fin 1) bottomPole)
    (-d) hγ
  rw [h1, neg_neg] at hval
  exact hd hval

/-- Failing example, a single point.  A sphere whose only marked point has a colour of non-zero
degree is not a decorated surface, whatever the base points, the class and the subspace: a loop
around the point can be contracted in the complement of the point. -/
theorem not_isDecoratedSurface_sphere_singleton
    (p : MarkedPoint r (ClosedOrientedManifold.sphere 2)) (hp : p.degree ≠ 0) {n : ℕ}
    (base : Fin n → (ClosedOrientedManifold.sphere 2).carrier)
    (w : relativeCohomology ℤ ↥(MarkedPoint.pt '' ({p} : Set (MarkedPoint r _)))ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' Set.range base) 1)
    (L : Submodule ℝ (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1)) :
    ¬ IsDecoratedSurface (ClosedOrientedManifold.sphere 2) base {p} w L := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  exact hp (degree_eq_zero_of_marks_eq_singleton
    { surface := ClosedOrientedManifold.sphere 2, lagrangian := L, isLagrangian := h6,
      numComponentsB := n, base := base, existsUnique_base := h1, marks := {p},
      finite_marks := h2, injOn_pt := h3, base_notMem := h4, cohomologyClass := w,
      exists_loop := h5 } (Homeomorph.refl _) rfl)

/-- Failing example, the subspace.  The zero subspace of the first real cohomology of the torus
is not Lagrangian: with it the torus is not a decorated surface, whatever the base points, the
marked points and the class. -/
theorem not_isDecoratedSurface_torus_bot {n : ℕ} (base : Fin n → flatTorus.carrier)
    (marks : Set (MarkedPoint r flatTorus))
    (w : relativeCohomology ℤ ↥(MarkedPoint.pt '' marks)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' Set.range base) 1) :
    ¬ IsDecoratedSurface flatTorus base marks w ⊥ :=
  fun h => not_isLagrangian_flatTorus_bot h.2.2.2.2.2

/-! ### Base points and marked points -/

/-- The base points of a decorated surface are as many as its connected components. -/
theorem card_connectedComponents (h : IsDecoratedSurface S base marks w L) :
    Nat.card (ConnectedComponents S.carrier) = n := by
  obtain ⟨D, hD⟩ := isDecoratedSurface_iff.1 h
  have key : ∀ t : Σ (S : BordismB.ClosedOrientedManifold 2) (n : ℕ) (base : Fin n → S.carrier)
      (marks : Set (MarkedPoint r S)),
      relativeCohomology ℤ ↥(MarkedPoint.pt '' marks)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (Subtype.val ⁻¹' Set.range base) 1 × Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1),
      data D = t → Nat.card (ConnectedComponents t.1.carrier) = t.2.1 := by
    rintro t rfl
    exact DecoratedSurface.Sanity.card_connectedComponents D
  exact key _ hD

/-- A connected decorated surface has exactly one base point. -/
theorem eq_one_of_connectedSpace (h : IsDecoratedSurface S base marks w L)
    [ConnectedSpace S.carrier] : n = 1 := by
  rw [← card_connectedComponents h, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, inferInstance⟩

/-- The positions of the marked points of a decorated surface are as many as the marked
points. -/
theorem ncard_image_pt (h : IsDecoratedSurface S base marks w L) :
    (MarkedPoint.pt '' marks).ncard = marks.ncard :=
  h.2.2.1.ncard_image

/-- The base points lie in the complement of the marked points: the points of this complement
which are base points are as many as the connected components, so the class of a decorated
surface is a class relative to one point in each component. -/
theorem card_basePoints (h : IsDecoratedSurface S base marks w L) :
    Nat.card ↥(Subtype.val ⁻¹' Set.range base : Set ↥(MarkedPoint.pt '' marks)ᶜ) = n := by
  obtain ⟨D, hD⟩ := isDecoratedSurface_iff.1 h
  have key : ∀ t : Σ (S : BordismB.ClosedOrientedManifold 2) (n : ℕ) (base : Fin n → S.carrier)
      (marks : Set (MarkedPoint r S)),
      relativeCohomology ℤ ↥(MarkedPoint.pt '' marks)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (Subtype.val ⁻¹' Set.range base) 1 × Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1),
      data D = t →
        Nat.card ↥(Subtype.val ⁻¹' Set.range t.2.2.1 :
          Set ↥(MarkedPoint.pt '' t.2.2.2.1)ᶜ) = t.2.1 := by
    rintro t rfl
    exact DecoratedSurface.Sanity.card_basePoints D
  exact key _ hD

end CGP.SurfaceDecorationSanity
