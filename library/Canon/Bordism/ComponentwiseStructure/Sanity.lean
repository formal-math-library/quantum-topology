/-
Tests for componentwise signature structures on bordisms of dimensions one, two and three.
-/
import Canon.Bordism.ComponentwiseStructure
import Canon.Bordism.Signature.Sanity
import Canon.Lemmas.Bordism.CapDecomposition
import Canon.Lemmas.Bordism.SignatureTorus

/-!
# Tests for `Canon.Bordism.ComponentwiseStructure`

1-manifolds: the structures on a closed oriented 1-manifold are exactly its componentwise
bounding surfaces; the disc is a structure on the circle, and the annulus is not a structure on
two circles; the bounding surface has one connected component for each component of the
1-manifold, so it is connected over a connected 1-manifold, empty over the empty one, and never
connected over a 1-manifold with two pieces.

Surfaces: the solid torus is a structure on a torus, and not on the torus with the opposite
orientation; a connected surface with one boundary
circle, which the disc bounding the circle closes up to a torus, has the solid torus as a
structure; the bounding 3-manifold of a structure on a surface `S` bounds the closed surface made
of `S` and of the bounding surfaces of its two ends, and has one connected component for each
component of that surface; a closed 3-manifold with points is no structure on the empty surface.

3-dimensional bordisms: `S¹ × (S¹ × D²)` is a structure on a 3-torus, and not on the 3-torus
with the opposite orientation; a connected 3-manifold
whose boundary is a torus, which the solid torus bounding the torus closes up to a 3-torus, has
`S¹ × (S¹ × D²)` as a structure; the bounding 4-manifold of a structure on a bordism `X` bounds
a closed 3-manifold covered by `X`, the bounding 3-manifolds of its two surfaces and the
cylinders over the bounding surfaces of its ends, and has one connected component for each
component of that 3-manifold; a closed 4-manifold with points is no structure on the empty
3-manifold.
-/

noncomputable section

namespace BordismB.ComponentwiseStructureSanity

open scoped Manifold ContDiff Topology
open Set Function BordismB.SignatureSanity
open ClosedOrientedManifold (empty)

/-! ### 1-manifolds -/

section Curve

/-- The componentwise signature structures on a closed oriented 1-manifold `Y` are exactly its
componentwise bounding surfaces: the compact oriented surfaces with boundary `Y` each of whose
connected components contains exactly one component of `Y`. -/
theorem exists_structureOn_curve_iff (Y : ClosedOrientedManifold 1) (F : BordismB (empty 1) Y) :
    (∃ s : CSig.StructureOn (.curve Y),
      (⟨s.1.manifold, s.1.bounding⟩ : Σ Y, BordismB (empty 1) Y) = ⟨Y, F⟩) ↔
      IsComponentwise F.outEnd := by
  constructor
  · rintro ⟨⟨⟨Y', F', hF⟩, hY⟩, h⟩
    change Y' = Y at hY
    subst hY
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    exact hF
  · exact fun h => ⟨⟨⟨Y, F, h⟩, rfl⟩, rfl⟩

/-- The disc is a componentwise signature structure on the circle. -/
theorem exists_structureOn_circle :
    ∃ s : CSig.StructureOn (.curve circle),
      (⟨s.1.manifold, s.1.bounding⟩ : Σ Y, BordismB (empty 1) Y) = ⟨circle, disc⟩ :=
  (exists_structureOn_curve_iff circle disc).2 isComponentwise_disc_outEnd

/-- The annulus is not a componentwise signature structure on two circles: it is one bounding
surface for both of them. -/
theorem not_exists_structureOn_annulus :
    ¬ ∃ s : CSig.StructureOn (.curve (circle.sum circle.reverse)),
      (⟨s.1.manifold, s.1.bounding⟩ : Σ Y, BordismB (empty 1) Y) =
        ⟨circle.sum circle.reverse, bendIn (cylinder circle)⟩ :=
  fun h => not_isComponentwise_bendIn_cylinder_circle
    ((exists_structureOn_curve_iff _ _).1 h)

/-- The bounding surface of a componentwise signature structure on a 1-manifold `Y` has exactly
one connected component for each connected component of `Y`. -/
theorem nonempty_equiv_connectedComponents_curve (Y : ClosedOrientedManifold 1)
    (s : CSig.StructureOn (.curve Y)) :
    Nonempty (ConnectedComponents Y.carrier ≃ ConnectedComponents s.1.bounding.carrier) := by
  obtain ⟨A, rfl⟩ := s
  obtain ⟨hc, h⟩ := bijective_connectedComponentsMap_outEnd A
  exact ⟨Equiv.ofBijective _ h⟩

/-- The bounding surface of a componentwise signature structure on a connected 1-manifold is
connected. -/
theorem connectedSpace_bounding_curve (Y : ClosedOrientedManifold 1) [ConnectedSpace Y.carrier]
    (s : CSig.StructureOn (.curve Y)) : ConnectedSpace s.1.bounding.carrier := by
  obtain ⟨A, rfl⟩ := s
  exact connectedSpace_bounding A

/-- The bounding surface of a componentwise signature structure on the empty 1-manifold is
empty: a closed surface with points is no structure on it. -/
theorem isEmpty_bounding_curve_empty (s : CSig.StructureOn (.curve (empty 1))) :
    IsEmpty s.1.bounding.carrier := by
  obtain ⟨A, hA⟩ := s
  have : IsEmpty A.manifold.carrier := hA ▸ (inferInstance : IsEmpty (empty 1).carrier)
  exact isEmpty_bounding_of_isEmpty A

/-- The bounding surface of a componentwise signature structure on a 1-manifold with two pieces
which have points is not connected: the pieces get their bounding surfaces independently, and
not one surface for both. -/
theorem not_preconnectedSpace_bounding_curve (Y : ClosedOrientedManifold 1)
    (s : CSig.StructureOn (.curve Y)) {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P']
    [Nonempty P] [Nonempty P'] (e : P ⊕ P' ≃ₜ Y.carrier) :
    ¬ PreconnectedSpace s.1.bounding.carrier := by
  obtain ⟨A, rfl⟩ := s
  intro hc
  refine not_isComponentwise_sum_of_preconnectedSpace (fun p => A.bounding.outEnd (e p))
    ⟨fun w => ?_, fun x y _ => ?_⟩
  · obtain ⟨x, hx⟩ := A.componentwise.1 w
    refine ⟨e.symm x, ?_⟩
    change A.bounding.outEnd (e (e.symm x)) ∈ _
    rw [e.apply_symm_apply]
    exact hx
  · have h1 : e y ∈ connectedComponent (e x) := A.componentwise.2 (e x) (e y) (by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ _)
    have h2 := e.symm.continuous.image_connectedComponent_subset (e x) (mem_image_of_mem _ h1)
    simp only [Homeomorph.symm_apply_apply] at h2
    exact h2

end Curve

/-! ### Surfaces -/

section Surface

variable {A B : CSig.Obj}

/-- The solid torus `S¹ × D²` is a componentwise signature structure on a torus `S¹ × S¹`,
taken as a surface between empty 1-manifolds. -/
theorem exists_structureOn_torus :
    ∃ (A B : CSig.Obj) (S : BordismB A.manifold B.manifold) (s : CSig.StructureOn (.surface S)),
      Nonempty (S.carrier ≃ₜ Circle × Circle) ∧
        Nonempty (s.1.bounding.carrier ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1) :=
  ⟨emptyObj, emptyObj, torusHom.bordism, ⟨torusHom, rfl⟩, torusHom_spec.1, torusHom_spec.2.2⟩

/-- The torus with the solid torus is a componentwise signature structure on the torus, and it
is not one on the torus with the opposite orientation: a structure is a structure on the
oriented surface. -/
theorem not_exists_structureOn_torus_neg [IsEmpty A.manifold.carrier]
    [IsEmpty B.manifold.carrier] :
    ¬ ∃ s : CSig.StructureOn (.surface (A := A) (B := B)
        (BordismB.ofClosed Manifold.TorusOverHalfSpace
          (-Manifold.TorusOverHalfSpace.orientation))), s.1 = SolidTorus.hom A B := by
  rintro ⟨⟨f, hf⟩, rfl⟩
  have h1 : ∀ W : BordismB A.manifold B.manifold,
      W = BordismB.ofClosed Manifold.TorusOverHalfSpace
        (-Manifold.TorusOverHalfSpace.orientation) →
      ∀ o' : Manifold.Orientation (𝓡∂ (1 + 1)) Manifold.TorusOverHalfSpace,
        HEq W.orientation o' → o' = -Manifold.TorusOverHalfSpace.orientation := by
    rintro W rfl o' ho
    exact (eq_of_heq ho).symm
  have h2 := h1 _ hf Manifold.TorusOverHalfSpace.orientation HEq.rfl
  have hx : Manifold.TorusOverHalfSpace.orientation.toFun
        (Classical.arbitrary Manifold.TorusOverHalfSpace) =
      -Manifold.TorusOverHalfSpace.orientation.toFun
        (Classical.arbitrary Manifold.TorusOverHalfSpace) := by
    conv_lhs => rw [h2]
    rfl
  exact Module.Ray.ne_neg_self _ hx

/-- A componentwise signature structure on a surface with boundary.  There is a connected
oriented surface `S` from the empty 1-manifold to the circle, so a surface whose boundary is one
circle, with a structure for the disc as the bounding surface of the circle: the closed surface
of the structure, made of `S` and of the disc, is the torus `S¹ × S¹`, covered by `S` and the
disc, and the bounding 3-manifold is the solid torus `S¹ × D²`. -/
theorem exists_structureOn_surface_circle :
    ∃ (S : BordismB emptyObj.manifold circleObj.manifold) (s : CSig.StructureOn (.surface S)),
      ConnectedSpace S.carrier ∧ ((𝓡∂ (1 + 1)).boundary S.carrier).Nonempty ∧
        Nonempty (s.1.closed.carrier ≃ₜ Circle × Circle) ∧
        range s.1.inclBordism ∪ range s.1.inclOut = univ ∧
        Nonempty (s.1.bounding.carrier ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨f, h⟩ := exists_hom_emptyObj_circleObj
  exact ⟨f.bordism, ⟨f, rfl⟩, h⟩

/-- The bounding 3-manifold of a componentwise signature structure on a surface `S` bounds the
surface closed up by the bounding surfaces of its two ends: the closed surface in the structure
is covered by `S` and these two surfaces, and it is the surface `S` glued to the bounding
surface of its source and to the reversed bounding surface of its target. -/
theorem closed_equiv_glue_surface (S : BordismB A.manifold B.manifold)
    (s : CSig.StructureOn (.surface S)) :
    range s.1.inclIn ∪ range s.1.inclBordism ∪ range s.1.inclOut = univ ∧
      s.1.closed.Equiv (glue (glue A.bounding S) B.bounding.reverse) := by
  obtain ⟨f, rfl⟩ := s
  exact closed_equiv_glue f

/-- The bounding 3-manifold of a componentwise signature structure on a surface has exactly one
connected component for each connected component of the closed-up surface. -/
theorem bijective_connectedComponentsMap_surface (S : BordismB A.manifold B.manifold)
    (s : CSig.StructureOn (.surface S)) :
    ∃ hc : Continuous fun p : s.1.closed.carrier =>
        s.1.bounding.targetCollar (Manifold.halfLineMk 0, p),
      Bijective hc.connectedComponentsMap :=
  bijective_connectedComponentsMap_targetCollar s.1

/-- The bounding 3-manifold of a componentwise signature structure on a surface without points,
between 1-manifolds whose bounding surfaces have no points, has no points: a closed 3-manifold
with points is no structure on the empty surface. -/
theorem isEmpty_bounding_surface_of_isEmpty (S : BordismB A.manifold B.manifold)
    [IsEmpty A.bounding.carrier] [IsEmpty B.bounding.carrier] [IsEmpty S.carrier]
    (s : CSig.StructureOn (.surface S)) : IsEmpty s.1.bounding.carrier := by
  obtain ⟨f, rfl⟩ := s
  have hB : IsEmpty B.bounding.reverse.carrier := ‹IsEmpty B.bounding.carrier›
  have : IsEmpty f.closed.carrier :=
    ⟨fun p => ((range_union_of_isClosedUpSurface f.isClosedUp) ▸ mem_univ p :
      p ∈ range f.inclIn ∪ range f.inclBordism ∪ range f.inclOut).elim
        (fun h => h.elim (fun ⟨q, _⟩ => isEmptyElim q) fun ⟨q, _⟩ => isEmptyElim q)
        fun ⟨q, _⟩ => isEmptyElim q⟩
  exact isEmpty_bounding_of_isEmpty_closed f

/-- The bounding 3-manifold of a componentwise signature structure on a surface with points has
points. -/
theorem nonempty_bounding_surface (S : BordismB A.manifold B.manifold) [Nonempty S.carrier]
    (s : CSig.StructureOn (.surface S)) : Nonempty s.1.bounding.carrier := by
  obtain ⟨f, rfl⟩ := s
  exact nonempty_bounding_of_nonempty f

end Surface

/-! ### 3-dimensional bordisms -/

section Threefold

variable {A B : CSig.Obj} {f g : CSig.Hom A B}

/-- The 4-manifold `S¹ × (S¹ × D²)` is a componentwise signature structure on a 3-torus
`S¹ × (S¹ × S¹)`, taken as a 3-dimensional bordism between empty surfaces. -/
theorem exists_structureOn_threeTorus :
    ∃ (A B : CSig.Obj) (f g : CSig.Hom A B) (X : TwoBordism f.bordism g.bordism)
      (s : CSig.StructureOn (.threefold X)),
      Nonempty (X.carrier ≃ₜ Circle × (Circle × Circle)) ∧
        Nonempty (s.1.bounding.carrier ≃ₜ
          Circle × (Circle × Metric.closedBall (0 : ℂ) 1)) :=
  ⟨emptyObj, emptyObj, emptyHom, emptyHom, threeTorusTwoHom.bordism, ⟨threeTorusTwoHom, rfl⟩,
    threeTorusTwoHom_spec.1, threeTorusTwoHom_spec.2.2⟩

/-- The 3-torus with the 4-manifold `S¹ × (S¹ × D²)` is a componentwise signature structure on
the 3-torus, and it is not one on the 3-torus with the opposite orientation: a structure is a
structure on the oriented bordism. -/
theorem not_exists_structureOn_threeTorus_neg [IsEmpty A.manifold.carrier]
    [IsEmpty B.manifold.carrier] [IsEmpty f.bordism.carrier] [IsEmpty g.bordism.carrier]
    [IsEmpty f.closed.carrier] [IsEmpty g.closed.carrier] :
    ¬ ∃ s : CSig.StructureOn (.threefold
        (TwoBordism.ofClosed f.bordism g.bordism SolidTorus.ThreeTorus
          (-SolidTorus.threeTorusOrientation))), s.1 = SolidTorus.twoHom f g := by
  rintro ⟨⟨x, hx⟩, rfl⟩
  have h1 : ∀ W : TwoBordism f.bordism g.bordism,
      W = TwoBordism.ofClosed f.bordism g.bordism SolidTorus.ThreeTorus
        (-SolidTorus.threeTorusOrientation) →
      ∀ o' : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) SolidTorus.ThreeTorus,
        HEq W.orientation o' → o' = -SolidTorus.threeTorusOrientation := by
    rintro W rfl o' ho
    exact (eq_of_heq ho).symm
  have h2 := h1 _ hx SolidTorus.threeTorusOrientation HEq.rfl
  have hp : SolidTorus.threeTorusOrientation.toFun (Classical.arbitrary SolidTorus.ThreeTorus) =
      -SolidTorus.threeTorusOrientation.toFun (Classical.arbitrary SolidTorus.ThreeTorus) := by
    conv_lhs => rw [h2]
    rfl
  exact Module.Ray.ne_neg_self _ hp

/-- A componentwise signature structure on a 3-dimensional bordism with boundary.  There is a
connected 3-dimensional bordism `X` from the empty surface to the torus, so a compact oriented
3-manifold whose boundary is a torus, with a structure for the solid torus as the bounding
3-manifold of the torus: the closed 3-manifold of the structure is the 3-torus
`S¹ × (S¹ × S¹)`, covered by `X` and the solid torus and not by `X` alone, and the bounding
4-manifold is `S¹ × (S¹ × D²)`. -/
theorem exists_structureOn_threefold_torus :
    ∃ (X : TwoBordism emptyHom.bordism torusHom.bordism) (s : CSig.StructureOn (.threefold X)),
      ConnectedSpace X.carrier ∧
        (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary X.carrier).Nonempty ∧
        Nonempty (s.1.closed.carrier ≃ₜ Circle × (Circle × Circle)) ∧
        range s.1.inclBordism ∪ range s.1.inclTarget = univ ∧ ¬ Surjective s.1.inclBordism ∧
        Nonempty (s.1.bounding.carrier ≃ₜ
          Circle × (Circle × Metric.closedBall (0 : ℂ) 1)) := by
  obtain ⟨x, h1, h2, h3, h4, h5, -, h7⟩ := exists_twoHom_emptyHom_torusHom
  exact ⟨x.bordism, ⟨x, rfl⟩, h1, h2, h3, h4, h5, h7⟩

/-- The bounding 4-manifold of a componentwise signature structure on a 3-dimensional bordism
`X` bounds the bordism closed up by the bounding manifolds of its boundary pieces: the closed
3-manifold in the structure is covered by `X`, the bounding 3-manifolds of its two surfaces and
the cylinders over the bounding surfaces of its two ends; and the bounding 4-manifold has
exactly one connected component for each connected component of this closed 3-manifold. -/
theorem bijective_connectedComponentsMap_threefold (X : TwoBordism f.bordism g.bordism)
    (s : CSig.StructureOn (.threefold X)) :
    range s.1.inclSource ∪ range s.1.inclIn ∪ range s.1.inclBordism ∪
        range s.1.inclOut ∪ range s.1.inclTarget = univ ∧
      ∃ hc : Continuous fun p : s.1.closed.carrier =>
          s.1.bounding.collar (Manifold.halfLineMk 0, p),
        Bijective hc.connectedComponentsMap :=
  ⟨range_union_of_isClosedUpBordism s.1.isClosedUp,
    bijective_connectedComponentsMap_collar s.1⟩

/-- The bounding 4-manifold of a componentwise signature structure on a 3-dimensional bordism
without points, whose boundary pieces have bounding manifolds without points, has no points: a
closed 4-manifold with points is no structure on the empty 3-manifold. -/
theorem isEmpty_bounding_threefold_of_isEmpty (X : TwoBordism f.bordism g.bordism)
    [IsEmpty A.bounding.carrier] [IsEmpty B.bounding.carrier] [IsEmpty f.bounding.carrier]
    [IsEmpty g.bounding.carrier] [IsEmpty X.carrier] (s : CSig.StructureOn (.threefold X)) :
    IsEmpty s.1.bounding.carrier := by
  obtain ⟨x, rfl⟩ := s
  have h := (bijective_of_isClosedUpBordism_of_isEmpty x.isClosedUp).1
  have : IsEmpty x.closed.carrier := ⟨fun p => isEmptyElim (h.2 p).choose⟩
  exact isEmpty_bounding_of_isEmpty_closed' x

end Threefold

end BordismB.ComponentwiseStructureSanity

end
