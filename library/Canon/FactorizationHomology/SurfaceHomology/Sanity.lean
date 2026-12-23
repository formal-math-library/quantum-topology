import Canon.FactorizationHomology.SurfaceHomology
import Canon.FactorizationHomology.SurfaceDisks.Sanity
import Canon.FactorizationHomology.SurfaceOperad.Sanity
import Canon.FactorizationHomology.Models.SurfaceMonoidValues
import Canon.FactorizationHomology.Models.SurfaceSets
import Canon.FactorizationHomology.Models.SurfaceSetsPlane
import Canon.FactorizationHomology.Models.SurfaceUnit
import Canon.Lemmas.FactorizationHomology.LargeSurface
import Canon.Lemmas.FactorizationHomology.SurfaceDisksBoundaryless
import Canon.Lemmas.FactorizationHomology.SurfaceDisksOver
import Canon.Lemmas.FactorizationHomology.SurfaceHomologyFunctor
import Canon.Lemmas.FactorizationHomology.SurfaceInvariant
import Canon.Lemmas.FactorizationHomology.SurfacePointedInvariant
import Canon.Lemmas.FactorizationHomology.SurfaceSmall
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.HomotopicEdges
import Canon.Lemmas.InfinityCat.LeftKanExtensionAlong
import Canon.Lemmas.InfinityCat.LeftKanExtensionLegs
import Canon.Lemmas.InfinityCat.LeftKanExtensionNerve
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# Tests for factorization homology of surfaces

## The objects of the ∞-category of surfaces

* the object of a surface is its vertex (`Mfld2Op.vertex_val`), different surfaces give
  different objects (`Mfld2Op.vertex_injective`), and every object of the ∞-category of
  surfaces is the object of a surface (`Mfld2Op.exists_vertex_eq`);
* the morphisms between the objects of two surfaces are the embeddings: the map that sends a
  morphism of surfaces `M ⟶ N` to its edge from the object of `M` to the object of `N` is a
  bijection (`Mfld2Op.bijective_vertexEdge`, `Mfld2Op.nonempty_edge_vertex_iff`), and there is
  no edge from the object of the half-plane to the object of the plane
  (`Mfld2Op.isEmpty_edge_vertex_halfPlane_plane`);
* two embeddings are the faces of a 2-simplex whose third face is an identity exactly when
  they are isotopic (`Mfld2Op.exists_two_simplex_vertexEdge_iff`), and, for any three sides,
  embeddings `f : M ⟶ N`, `g : N ⟶ P` and `h : M ⟶ P` are the faces of a 2-simplex exactly when
  `h` is isotopic to the composite of `f` and `g` (`Mfld2Op.nonempty_compStruct_vertexEdge_iff`);
  these objects, edges and 2-simplices belong to an ∞-category
  (`Mfld2Op.quasicategory_surfaces`);
* the object of an empty surface has exactly one edge to every object
  (`Mfld2Op.existsUnique_edge_vertex_of_isEmpty`);
* non-example: a family of two surfaces is not an object of the ∞-category of surfaces.

## In every symmetric monoidal ∞-category

* factorization homology has coefficients in a disk algebra
  (`IsSurfaceFactorizationHomology.isDiskAlgebra`);
* value on disks: the factorization homology of a disjoint union of disks `D` is the value of
  the coefficients at `D` (`IsSurfaceFactorizationHomology.app_vertex`);
* value on the morphisms between disks: to an edge of the ∞-category of surfaces that lies in
  the disks, the factorization homology assigns the edge that the coefficients assign to it
  (`IsSurfaceFactorizationHomology.app_edge`);
* value: the factorization homology of a surface `M` with a small set of points is a colimit
  of the diagram that sends an embedding in `M` of a disjoint union `D` of disks to the value
  of the coefficients at `D` (`IsSurfaceFactorizationHomology.exists_isColimitCocone`); every
  second countable surface is such a surface, whatever the universe of the small sets is
  (`IsSurfaceFactorizationHomology.exists_isColimitCocone_of_secondCountableTopology`);
* it is unique up to equivalence: the values at a small surface of two factorization
  homologies with the same coefficients are joined by an invertible edge
  (`IsSurfaceFactorizationHomology.exists_isInvertibleEdge`);
* sizes: when the small sets are those of the universe of the surfaces, the colimit is asked
  at every object of the ∞-category of surfaces, and the functor is a left Kan extension of
  the coefficients along the inclusion of the disks
  (`isSurfaceFactorizationHomology_self_iff`, `isLeftKanExtendedFromDisk2_self_iff`); this
  gives the relations for every universe of small sets
  (`IsSurfaceFactorizationHomology.of_self`, `IsLeftKanExtendedFromDisk2.of_self`), and the
  relations for a larger universe of small sets give those for a smaller one
  (`IsSurfaceFactorizationHomology.of_max`, `IsLeftKanExtendedFromDisk2.of_max`);
* a map over the nerve of pointed finite sets whose restriction to disks is a disk algebra
  gives the factorization homology with these coefficients exactly when it is a left Kan
  extension of its restriction to disks (`isSurfaceFactorizationHomology_underlyingMap_iff`);
* nothing is asked at the disks (Lurie, *Higher Topos Theory*, Remark 4.3.2.3), for every
  target whose underlying ∞-category is the nerve of a category, such as the category of sets:
  the colimit condition holds at every disjoint union of model disks, where the disks over
  it have a last object (`isLeftKanExtendedFromDisk2_iff_of_nerve`,
  `isSurfaceFactorizationHomology_iff_of_nerve`);
* the disks over a surface have a first object, the empty disk, which has an edge to every
  disk over the surface (`exists_forall_nonempty_edge_subcomplexOver_disk2Op`); so, for every
  target whose underlying ∞-category is the nerve of a category, a map that is constant on the
  ∞-category of surfaces is a left Kan extension of its restriction to disks: the colimit of a
  constant diagram over the disks over a surface is its value
  (`isLeftKanExtendedFromDisk2_of_const`);
* uniqueness, for such a target: two morphisms out of the value at a surface with a small set
  of points of a left Kan extension from disks are equal as soon as they agree after the
  morphisms that the functor assigns to the embeddings of the disks
  (`IsLeftKanExtendedFromDisk2.hom_ext_of_nerve`);
* surfaces without boundary: a disk with corners over a surface without boundary point is a
  disjoint union of copies of the plane, so the disks with corners over such a surface are the
  disjoint unions of planes over it (`subcomplexOver_disk2Op_corner_eq_plain`); there the
  kind of the disks does not matter for a left Kan extension
  (`IsLeftKanExtendedFromDisk2.isLeftKanExtendedAt_of_not_isBoundaryPoint`), and the
  factorization homology with coefficients in an algebra `A` on the disks with corners is a
  colimit of the diagram that sends an embedding of a disjoint union `D` of copies of the
  plane to `A(D)` (`IsSurfaceFactorizationHomology.exists_isColimitCocone_plain`);
* non-example: a map that is not a disk algebra has no factorization homology.

## With values in truth values

In the symmetric monoidal ∞-category of truth values the tensor product and the colimits are
disjunctions, and a property `P` of surfaces inherited along morphisms gives the functor
`Mfld2Op.ofInvariant P hP`, and the functor `Mfld2Op.underlyingOfInvariant P hP` between the
underlying ∞-categories.

* value: a functor `F` is the factorization homology with coefficients in the restriction of
  `P` to disks exactly when this restriction is a disk algebra and, at every surface `M` with
  a small set of points, `F(M)` is the truth value of "some disjoint union of model disks with
  the property `P` embeds in `M`" (`isSurfaceFactorizationHomology_ofInvariant_iff`); this
  functor exists (`isSurfaceFactorizationHomology_underlyingOfInvariant`) and, when every
  surface is small, it is the only one (`isSurfaceFactorizationHomology_unique`);
* sizes: nothing is asked at the surfaces whose set of points is not small: with coefficients
  in the algebra "false", the functor "the set of points is not small" is a factorization
  homology (`isSurfaceFactorizationHomology_false_not_small`); when the surfaces are taken in
  the universe above that of the small sets there is such a surface, a disjoint union of as
  many planes as there are small types, and the functors "false" and "the set of points is
  not small" are two factorization homologies with the same coefficients that differ at it
  (`isSurfaceFactorizationHomology_false_not_unique`);
* values: with coefficients in the algebra "false" it is false on every small surface; with
  coefficients in the algebra "non-empty" it is true on the plane and false on the empty
  surface, the value of the unit;
* non-examples: the functor "has a boundary point" is "false" on the disks without boundary,
  but it is not the factorization homology with coefficients in the algebra "false", since
  the half-plane has a boundary point; the functor "false" is not the factorization homology
  with coefficients in the algebra "non-empty";
* the functor of `P` is a left Kan extension from disks exactly when every surface with a
  small set of points and the property `P` contains a disjoint union of model disks with the
  property `P` (`isLeftKanExtendedFromDisk2_ofInvariant_iff`);
* examples: the functors "true", "false" and "some plane embeds";
* non-example: the functor "has a boundary point" is not a left Kan extension of its
  restriction to the disks without boundary, since the half-plane has a boundary point and no
  disjoint union of planes has one.

## With values in sets

The sets with their disjoint unions are a target that is not a poset: there a colimit is
determined up to a bijection, and not only as a least upper bound.  A property `P` of surfaces
inherited along morphisms gives the functor
`Mfld2Op.setOfInvariant P hP` to sets: it sends a surface `M` to the set of the booleans `x`
with `x = true → P M`, which has one point when `M` does not have the property and two points
when it has (`subsingleton_setOf_iff`, `Mfld2Op.setOfInvariant_app_vertex`).

* examples: the functors of the properties "false" and "true", constant at a set with one
  point and at a set with two points, are left Kan extensions of their restrictions to disks
  (`isLeftKanExtendedFromDisk2_set_const`);
* example of a functor that is not constant: the functor of the property "a plane embeds"
  sends the plane to a set with two points and an empty surface to a set with one point, and
  it is a left Kan extension of its restriction to disks: the point `false` of its value at a
  surface `M` comes from the empty disk, and the point `true` from every plane in `M`, two
  planes in `M` being, once shrunk, the two members of a disjoint union of two planes in `M`
  (`isLeftKanExtendedFromDisk2_set_hom_plane`);
* non-example: the functor of the property "has a boundary point" is not a left Kan extension
  of its restriction to the disks without boundary.  On the disks over the half-plane it is
  constant at a set with one point, so the colimit over these disks has one point, while its
  value at the half-plane has two points (`not_isLeftKanExtendedFromDisk2_set_boundary`).

The sets with their products are another target that is not a poset; its unit is the
one-point set, and `Mfld2Op.unitOfTypeProd s` is the functor constant at the one-point set
(`Mfld2Op.unitOfTypeProd_app_vertex`).

* example: the restriction to disks of this functor is a disk algebra, the unit algebra, and
  the functor is the factorization homology with coefficients in it
  (`isSurfaceFactorizationHomology_unit`);
* value: with coefficients in the unit algebra, the factorization homology of every surface
  with a small set of points is a one-point set, whatever functor computes it
  (`IsSurfaceFactorizationHomology.exists_equiv_punit_of_unit`);
* non-example: the functor constant at the set of the two booleans is not the factorization
  homology with coefficients in the unit algebra.

A commutative monoid `A` is a disk algebra in the sets with their products: a disjoint union
of `k` disks goes to `A^k`, and several disks in one disk are sent to the addition of `A`.

* example: the functor `M ↦ (π₀ M →₀ A)`, on the components of the points of `M` covered by
  planes, is the factorization homology with coefficients in this algebra, for framed and
  oriented surfaces and for disks with or without boundary
  (`isSurfaceFactorizationHomology_monoid`);
* values, whatever functor computes it: one copy of `A` for each component
  (`IsSurfaceFactorizationHomology.exists_equiv_of_monoid`), so `A` at a connected open subset
  of the plane (`IsSurfaceFactorizationHomology.exists_equiv_of_monoid_connected`) and an
  infinite set at infinitely many strips
  (`IsSurfaceFactorizationHomology.exists_infinite_of_monoid_strips`);
* value on morphisms: an embedding of two planes in a plane goes to the addition `A × A → A`
  (`IsSurfaceFactorizationHomology.exists_app_edge_eq_add`);
* non-example: for the two monoid structures on the booleans the functors have the same values
  and are both left Kan extensions, and the factorization homology of one is not that of the
  other (`not_isSurfaceFactorizationHomology_monoid_bool`).

## With values in pointed sets

The pointed sets are a third target that is not a poset, and there the one-point set has
exactly one morphism to every object.  A property `P` of surfaces inherited along morphisms
gives the functor `Mfld2Op.pointedOfInvariant P hP` to pointed sets, which sends a surface
without the property to the one-point set and a surface with the property to a pointed set
with two points.

* non-example: the functor of the property "has a boundary point" is not a left Kan extension
  of its restriction to the disks without boundary.  Its cocone on the disks over the
  half-plane has a morphism to every cocone, but this morphism is not unique
  (`not_isLeftKanExtendedFromDisk2_pointed_boundary`).
-/

namespace FactorizationHomology

universe u v w

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

variable {s : Bool} {b : Bool}

section Vertex

/-- Value. The object of a surface is the vertex of the family whose one member is the
surface. -/
theorem Mfld2Op.vertex_val (M : Surface.{u} s) : (Mfld2Op.vertex M).1 = Mfld2Op.pt M :=
  rfl

/-- Different surfaces are different objects of the ∞-category of surfaces. -/
theorem Mfld2Op.vertex_injective :
    Function.Injective (Mfld2Op.vertex : Surface.{u} s → _) := fun _ _ h =>
  Mfld2Op.pt_injective (congrArg Subtype.val h)

/-- Every object of the ∞-category of surfaces is the object of a surface. -/
theorem Mfld2Op.exists_vertex_eq
    (m : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) _⦋0⦌) :
    ∃ M : Surface.{u} s, Mfld2Op.vertex M = m :=
  (Mfld2Op.exists_eq_vertex m).imp fun _ h => h.symm

/-- The morphisms of the ∞-category of surfaces are the embeddings: there is an edge from the
object of a surface `M` to the object of a surface `N` exactly when there is a morphism of
surfaces `M ⟶ N`, a framed or oriented embedding. -/
theorem Mfld2Op.nonempty_edge_vertex_iff (M N : Surface.{u} s) :
    Nonempty (Edge (Mfld2Op.vertex M) (Mfld2Op.vertex N)) ↔ Nonempty (M ⟶ N) := by
  have hinj : ∀ ⦃X Y : Surface.{u} s⦄ (f : X ⟶ Y),
      Function.Injective ((Surface.forget s).map f) := fun _ _ f => Surface.Hom.injective f
  constructor
  · rintro ⟨e⟩
    obtain ⟨N', g, hg⟩ := OperadicNerve.exists_eq_ofNerveUnderlying_app_mk₁ hinj e.edge N
      (congrArg Subtype.val e.tgt_eq)
    have h1 : Mfld2Op.vertex N' = Mfld2Op.vertex M :=
      (OperadicNerve.δ_one_ofNerveUnderlying_app_mk₁ hinj g).symm.trans
        ((congrArg _ hg.symm).trans e.src_eq)
    obtain rfl := Mfld2Op.vertex_injective h1
    exact ⟨g⟩
  · rintro ⟨g⟩
    exact ⟨⟨(OperadicNerve.ofNerveUnderlying hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ g),
      OperadicNerve.δ_one_ofNerveUnderlying_app_mk₁ hinj g,
      OperadicNerve.δ_zero_ofNerveUnderlying_app_mk₁ hinj g⟩⟩

/-- The morphism of surfaces `g`, as an edge between the objects of its source and its
target. -/
noncomputable def Mfld2Op.vertexEdge {M N : Surface.{u} s} (g : M ⟶ N) :
    Edge (Mfld2Op.vertex M) (Mfld2Op.vertex N) :=
  ⟨(OperadicNerve.ofNerveUnderlying (U := Surface.forget.{u} s)
      (hC := Surface.continuous_comp.{u} s) fun _ _ f => Surface.Hom.injective f).app (op ⦋1⦌)
        (ComposableArrows.mk₁ g),
    OperadicNerve.δ_one_ofNerveUnderlying_app_mk₁ _ g,
    OperadicNerve.δ_zero_ofNerveUnderlying_app_mk₁ _ g⟩

/-- The edge of a morphism of surfaces is the edge of the morphism of one-member families with
this component. -/
theorem Mfld2Op.val_vertexEdge {M N : Surface.{u} s} (g : M ⟶ N) :
    (Mfld2Op.vertexEdge g).edge.1 = OperadicNerve.edge ((OperadicNerve.Fam.single
      (U := Surface.forget.{u} s) (hC := Surface.continuous_comp.{u} s)
      fun _ _ f => Surface.Hom.injective f).map g) :=
  OperadicNerve.ofNerveUnderlying_app_mk₁ _ g

/-- The morphisms of surfaces are the edges between their objects: the map that sends an
embedding `M ⟶ N` to its edge from the object of `M` to the object of `N` is a bijection. -/
theorem Mfld2Op.bijective_vertexEdge (M N : Surface.{u} s) :
    Function.Bijective fun g : M ⟶ N => Mfld2Op.vertexEdge g := by
  refine ⟨fun g g' h => ?_, fun e => ?_⟩
  · have h1 := congrArg (fun e : Edge (Mfld2Op.vertex M) (Mfld2Op.vertex N) => e.edge.1) h
    simp only [Mfld2Op.val_vertexEdge] at h1
    have h2 := congrArg (fun F => F.1 (0 : Fin 1)) (OperadicNerve.edge_injective h1)
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h2)).2
  · obtain ⟨N', g, hg⟩ := OperadicNerve.exists_eq_ofNerveUnderlying_app_mk₁
      (fun _ _ f => Surface.Hom.injective f) e.edge N (congrArg Subtype.val e.tgt_eq)
    have h1 : Mfld2Op.vertex N' = Mfld2Op.vertex M :=
      (OperadicNerve.δ_one_ofNerveUnderlying_app_mk₁
        (U := Surface.forget.{u} s) (hC := Surface.continuous_comp.{u} s)
        (fun _ _ f => Surface.Hom.injective f) g).symm.trans
        ((congrArg _ hg.symm).trans e.src_eq)
    obtain rfl := Mfld2Op.vertex_injective h1
    exact ⟨g, Edge.ext hg.symm⟩

/-- Value. The object of an empty surface is initial on edges: it has exactly one edge to the
object of every surface. -/
theorem Mfld2Op.existsUnique_edge_vertex_of_isEmpty (E M : Surface.{u} s) [IsEmpty E] :
    Nonempty (Unique (Edge (Mfld2Op.vertex E) (Mfld2Op.vertex M))) := by
  obtain ⟨h⟩ := Surface.nonempty_unique_hom_of_isEmpty E M
  exact ⟨{ default := Mfld2Op.vertexEdge h.default
           uniq := fun e => by
             obtain ⟨g, rfl⟩ := (Mfld2Op.bijective_vertexEdge E M).2 e
             exact congrArg Mfld2Op.vertexEdge (h.uniq g) }⟩

/-- The 2-simplices between the objects of surfaces are the isotopies: two embeddings `f` and
`g` from `M` to `N` are the faces of a 2-simplex of the ∞-category of surfaces whose third face
is the edge of the identity exactly when a path joins them in the space of embeddings. -/
theorem Mfld2Op.exists_two_simplex_vertexEdge_iff {M N : Surface.{u} s} (f g : M ⟶ N) :
    (∃ σ : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) _⦋2⦌,
      (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}).δ 0 σ = (Mfld2Op.vertexEdge (𝟙 N)).edge ∧
      (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}).δ 1 σ = (Mfld2Op.vertexEdge f).edge ∧
      (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}).δ 2 σ = (Mfld2Op.vertexEdge g).edge) ↔
        Joined f g := by
  let S := OperadicNerve.Fam.single (U := Surface.forget.{u} s)
    (hC := Surface.continuous_comp.{u} s) fun _ _ f => Surface.Hom.injective f
  have hfam := Mfld2Op.exists_two_simplex_iff_isotopic (S.map f) (S.map g)
  constructor
  · rintro ⟨σ, h0, h1, h2⟩
    obtain ⟨γ⟩ := hfam.1 ⟨σ.1,
      (congrArg Subtype.val h0).trans ((Mfld2Op.val_vertexEdge _).trans
        (congrArg OperadicNerve.edge (S.map_id N))),
      (congrArg Subtype.val h1).trans (Mfld2Op.val_vertexEdge f),
      (congrArg Subtype.val h2).trans (Mfld2Op.val_vertexEdge g)⟩
    let r : OperadicNerve.Fam.Component (S.obj M) (S.obj N) (0 : Fin 1) → (M ⟶ N) :=
      Sum.elim (fun _ => f) fun p => p.2
    have hr : Continuous r := Continuous.sumElim continuous_const
      (continuous_sigma fun _ => continuous_id)
    exact ⟨γ.map (f := fun F : S.obj M ⟶ S.obj N => r (F.1 (0 : Fin 1)))
      (hr.comp ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val))⟩
  · rintro ⟨γ⟩
    have hS : Continuous fun g : M ⟶ N => S.map g := Continuous.subtype_mk
      (continuous_pi fun i : Fin 1 => show Continuous fun g : M ⟶ N =>
        (Sum.inr ⟨i, g⟩ : OperadicNerve.Fam.Component (S.obj M) (S.obj N) i) from
          continuous_inr.comp continuous_sigmaMk) _
    obtain ⟨σ, h0, h1, h2⟩ := hfam.2 ⟨γ.map hS⟩
    have hσ : σ ∈ (underlying (Mfld2Op.{u} s).2).obj (op ⦋2⦌) := by
      refine (Subcomplex.mem_ofSimplex_obj_iff (NFin.pt 1) _).2
        ⟨SimplexCategory.const ⦋2⦌ ⦋0⦌ 0, ?_⟩
      have hid : ∀ F : S.obj M ⟶ S.obj N,
          (Mfld2Op.{u} s).2.app _ (OperadicNerve.edge F) = ComposableArrows.mk₁
            (X₀ := FinPtd.of.{u + 1} 1) (X₁ := FinPtd.of 1) (OperadicNerve.Fam.Hom.index F) :=
        fun F => OperadicNerve.proj_app_edge F
      have hidx : OperadicNerve.Fam.Hom.index (S.map g) = 𝟙 (FinPtd.of.{u + 1} 1) :=
        funext fun i => congrArg some (Subsingleton.elim (α := Fin 1) _ i)
      have e2 : NFin.{u + 1}.δ 2 ((Mfld2Op.{u} s).2.app _ σ) =
          ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u + 1} 1)) := by
        rw [← SSet.δ_naturality_apply, h2, hid, hidx]
      have e0 : NFin.{u + 1}.δ 0 ((Mfld2Op.{u} s).2.app _ σ) =
          ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u + 1} 1)) := by
        rw [← SSet.δ_naturality_apply, h0]
        exact (OperadicNerve.proj_app_edge _).trans (congrArg ComposableArrows.mk₁ (funext fun _ => rfl))
      refine Eq.trans ?_ (CoherentNerve.eq_mk₂_of_δ_two_of_δ_zero _ _ _ e2 e0).symm
      exact ComposableArrows.ext₂ rfl rfl rfl rfl rfl
    refine ⟨⟨σ, hσ⟩, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
    · exact h0.trans ((congrArg OperadicNerve.edge (S.map_id N).symm).trans
        (Mfld2Op.val_vertexEdge _).symm)
    · exact h1.trans (Mfld2Op.val_vertexEdge f).symm
    · exact h2.trans (Mfld2Op.val_vertexEdge g).symm

/-- The surfaces and their embeddings form an ∞-category. -/
theorem Mfld2Op.quasicategory_surfaces (s : Bool) :
    Quasicategory (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) := by
  have (X Y : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)) :
      KanComplex (SimplicialCategory.sHom X Y) :=
    TopCat.kanComplex_toSSet_obj (TopCat.of (X ⟶ Y))
  have : Quasicategory (Mfld2Op.{u} s).1 := CoherentNerve.quasicategory_simplicialNerve
  have : InnerFibration (Mfld2Op.{u} s).2 :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _
  exact quasicategory_fibre _ _

/-- The 2-simplices between the objects of surfaces, for any three sides: embeddings
`f : M ⟶ N`, `g : N ⟶ P` and `h : M ⟶ P` are the faces of a 2-simplex of the ∞-category of
surfaces exactly when a path joins `h` to the composite of `f` and `g` in the space of
embeddings. -/
theorem Mfld2Op.nonempty_compStruct_vertexEdge_iff {M N P : Surface.{u} s} (f : M ⟶ N)
    (g : N ⟶ P) (h : M ⟶ P) :
    Nonempty (Edge.CompStruct (Mfld2Op.vertexEdge f) (Mfld2Op.vertexEdge g)
      (Mfld2Op.vertexEdge h)) ↔ Joined h (f ≫ g) := by
  have := Mfld2Op.quasicategory_surfaces.{u} s
  let Φ := OperadicNerve.ofNerveUnderlying (U := Surface.forget.{u} s)
    (hC := Surface.continuous_comp.{u} s) fun _ _ f => Surface.Hom.injective f
  have hcomp {M N P : Surface.{u} s} (f : M ⟶ N) (g : N ⟶ P) (k : M ⟶ P) (hk : f ≫ g = k) :
      Nonempty (Edge.CompStruct (Mfld2Op.vertexEdge f) (Mfld2Op.vertexEdge g)
        (Mfld2Op.vertexEdge k)) := by
    subst hk
    refine ⟨.mk (Φ.app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) ?_ ?_ ?_⟩
    · exact (δ_naturality_apply Φ 2 _).symm.trans (congrArg _ (nerve.δ₂_mk₂_eq f g))
    · exact (δ_naturality_apply Φ 0 _).symm.trans (congrArg _ (nerve.δ₀_mk₂_eq f g))
    · exact (δ_naturality_apply Φ 1 _).symm.trans (congrArg _ (nerve.δ₁_mk₂_eq f g))
  rw [← compStruct_assoc (hcomp f g _ rfl) (hcomp g (𝟙 P) g (Category.comp_id g)),
    ← Mfld2Op.exists_two_simplex_vertexEdge_iff]
  exact ⟨fun ⟨σ⟩ => ⟨σ.simplex, σ.d₀, σ.d₁, σ.d₂⟩, fun ⟨σ, h₀, h₁, h₂⟩ => ⟨.mk σ h₂ h₀ h₁⟩⟩

/-- Non-example. There is no edge from the object of the half-plane to the object of the plane:
the half-plane does not embed in the plane. -/
theorem Mfld2Op.isEmpty_edge_vertex_halfPlane_plane (s : Bool) :
    IsEmpty (Edge (Mfld2Op.vertex (Surface.disk.{u} s {1}))
      (Mfld2Op.vertex (Surface.plane.{u} s))) :=
  ⟨fun e => (Surface.isEmpty_hom_halfPlane_plane s).false
    ((Mfld2Op.nonempty_edge_vertex_iff _ _).1 ⟨e⟩).some⟩

/-- Non-example. A family of two surfaces is not an object of the ∞-category of surfaces: it
lies over `⟨2⟩`. -/
theorem Mfld2Op.vertex_pair_not_mem_underlying (M N : Surface.{u} s) :
    (OperadicNerve.vertex (OperadicNerve.Fam.pair (Surface.forget.{u} s)
      (Surface.continuous_comp.{u} s) M N) : (Mfld2Op.{u} s).1 _⦋0⦌) ∉
        (underlying (Mfld2Op.{u} s).2).obj (op ⦋0⦌) := by
  intro h
  have h1 := ((vertex_mem_fibre_iff _ _ _).1 h).symm.trans (OperadicNerve.proj_app_vertex
    (OperadicNerve.Fam.pair (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) M N))
  have h2 : (1 : ℕ) = 2 := NFin.pt_injective h1
  exact absurd h2 (by decide)

end Vertex

section General

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- Factorization homology has coefficients in a disk algebra, with values in a symmetric
monoidal ∞-category. -/
theorem IsSurfaceFactorizationHomology.isDiskAlgebra
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V}
    {F : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1})}
    (h : IsSurfaceFactorizationHomology.{u, v} s b q A F) : IsDiskAlgebra s b q A :=
  h.1

/-- Value on disks. The factorization homology of a disjoint union `D` of model disks is the
value of the coefficients at `D`. -/
theorem IsSurfaceFactorizationHomology.app_vertex
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V}
    {F : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1})}
    (h : IsSurfaceFactorizationHomology.{u, v} s b q A F) (D : Surface.{u} s)
    (hD : Mfld2Op.pt D ∈ (Disk2Op s b).obj (op ⦋0⦌)) :
    (F.app _ (Mfld2Op.vertex D)).1 = A.app _ ⟨Mfld2Op.pt D, hD⟩ :=
  congrArg (fun φ : ((Disk2Op.{u} s b).preimage (underlying (Mfld2Op.{u} s).2).ι : SSet.{u + 1}) ⟶
    V => φ.app (op ⦋0⦌) ⟨Mfld2Op.vertex D, hD⟩) h.2.1

/-- Value on the morphisms between disks. To an edge of the ∞-category of surfaces that lies
in the disks, such as the edge of an embedding between two disjoint unions of model disks, the
factorization homology assigns the edge that the coefficients assign to it: the functor is the
coefficients on the morphisms between disks, and not only on the disks. -/
theorem IsSurfaceFactorizationHomology.app_edge
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V}
    {F : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1})}
    (h : IsSurfaceFactorizationHomology.{u, v} s b q A F)
    (ε : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) _⦋1⦌)
    (hε : ε.1 ∈ (Disk2Op s b).obj (op ⦋1⦌)) :
    (F.app _ ε).1 = A.app _ ⟨ε.1, hε⟩ :=
  congrArg (fun φ : ((Disk2Op.{u} s b).preimage (underlying (Mfld2Op.{u} s).2).ι : SSet.{u + 1}) ⟶
    V => φ.app (op ⦋1⦌) ⟨ε, hε⟩) h.2.1

/-- Value. The factorization homology of a surface `M` whose set of points is small is a
colimit, in the underlying ∞-category of `V`, of the diagram on the disks over `M` that sends
an embedding in `M` of a disjoint union `D` of disks to the value of the coefficients at
`D`. -/
theorem IsSurfaceFactorizationHomology.exists_isColimitCocone
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V}
    {F : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1})}
    (h : IsSurfaceFactorizationHomology.{u, v} s b q A F) (M : Surface.{u} s)
    [hM : Small.{v} M] :
    ∃ c : (subcomplexOver (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) (Mfld2Op.vertex M) :
        SSet.{u + 1}) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}),
      ι₀ ≫ c ≫ (underlying q).ι = (Disk2Op.{u} s b).fromPreimage _ ≫ A ∧
        IsColimitCocone c (F.app _ (Mfld2Op.vertex M)) :=
  ⟨_, ι₀_subcomplexOverCocone_comp (Mfld2Op.vertex M) h.2.1, h.2.2 M hM⟩

/-- Value. Every second countable surface has a small set of points, whatever the universe of
the small sets is: its factorization homology is the colimit over the disks over it. -/
theorem IsSurfaceFactorizationHomology.exists_isColimitCocone_of_secondCountableTopology
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V}
    {F : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1})}
    (h : IsSurfaceFactorizationHomology.{u, v} s b q A F) (M : Surface.{u} s)
    [SecondCountableTopology M] :
    ∃ c : (subcomplexOver (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) (Mfld2Op.vertex M) :
        SSet.{u + 1}) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}),
      ι₀ ≫ c ≫ (underlying q).ι = (Disk2Op.{u} s b).fromPreimage _ ≫ A ∧
        IsColimitCocone c (F.app _ (Mfld2Op.vertex M)) :=
  haveI := M.small_of_secondCountableTopology
  h.exists_isColimitCocone M

/-- Factorization homology is unique up to equivalence: the values at a surface with a small
set of points of two factorization homologies with the same coefficients are joined by an
invertible edge of the underlying ∞-category of `V`. -/
theorem IsSurfaceFactorizationHomology.exists_isInvertibleEdge
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V}
    {F G : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1})}
    (hF : IsSurfaceFactorizationHomology.{u, v} s b q A F)
    (hG : IsSurfaceFactorizationHomology.{u, v} s b q A G) (M : Surface.{u} s)
    [hM : Small.{v} M] :
    ∃ e : Edge (F.app _ (Mfld2Op.vertex M)) (G.app _ (Mfld2Op.vertex M)),
      IsInvertibleEdge e :=
  exists_isInvertibleEdge_of_isColimitCocone_subcomplexOverCocone (Mfld2Op.vertex M)
    hF.2.1 hG.2.1 (hF.2.2 M hM) (hG.2.2 M hM)

/-- Sizes. When the small sets are those of the universe of the points of the surfaces, the
colimit is asked at every object of the ∞-category of surfaces: the map `F` is `A` on the
disks, and its cocone on the disks over any object `m` is a colimit cocone with vertex
`F(m)`; that is, `F` is a left Kan extension of `A` along the inclusion of the disks. -/
theorem isSurfaceFactorizationHomology_self_iff
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V}
    {F : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1})} :
    IsSurfaceFactorizationHomology.{u, u} s b q A F ↔
      IsDiskAlgebra s b q A ∧
        ((Disk2Op.{u} s b).preimage (underlying (Mfld2Op.{u} s).2).ι).ι ≫ F ≫
            (underlying q).ι = (Disk2Op.{u} s b).fromPreimage _ ≫ A ∧
        ∀ m : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) _⦋0⦌,
          IsColimitCocone (subcomplexOverCocone (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) m ≫ F)
            (F.app _ m) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h m => ?_, fun h M _ => h _⟩
  obtain ⟨M, rfl⟩ := Mfld2Op.exists_vertex_eq m
  exact h M (small_self M)

/-- Sizes. The factorization homology for which the colimit is asked at every surface is a
factorization homology for every universe of small sets. -/
theorem IsSurfaceFactorizationHomology.of_self
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V}
    {F : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1})}
    (h : IsSurfaceFactorizationHomology.{u, u} s b q A F) :
    IsSurfaceFactorizationHomology.{u, v} s b q A F :=
  ⟨h.1, h.2.1, fun M _ => h.2.2 M (small_self M)⟩

/-- Sizes. A factorization homology for a universe of small sets is one for every smaller
universe of small sets: the colimit is asked at fewer surfaces. -/
theorem IsSurfaceFactorizationHomology.of_max
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V}
    {F : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1})}
    (h : IsSurfaceFactorizationHomology.{u, max v w} s b q A F) :
    IsSurfaceFactorizationHomology.{u, v} s b q A F :=
  ⟨h.1, h.2.1, fun M _ => h.2.2 M (small_lift M)⟩

/-- Sizes. When the small sets are those of the universe of the points of the surfaces, a map
`F` from surfaces to `V` is a left Kan extension of its restriction to disks exactly when it
is one at every object of the ∞-category of surfaces. -/
theorem isLeftKanExtendedFromDisk2_self_iff (F : (Mfld2Op.{u} s).1 ⟶ V) :
    IsLeftKanExtendedFromDisk2.{u, u} s b q F ↔
      ∀ m : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) _⦋0⦌,
        IsLeftKanExtendedAt q (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) F m := by
  refine ⟨fun h m => ?_, fun h M _ => h _⟩
  obtain ⟨M, rfl⟩ := Mfld2Op.exists_vertex_eq m
  exact h M (small_self M)

/-- Sizes. A left Kan extension from disks at every surface is one for every universe of
small sets. -/
theorem IsLeftKanExtendedFromDisk2.of_self {F : (Mfld2Op.{u} s).1 ⟶ V}
    (h : IsLeftKanExtendedFromDisk2.{u, u} s b q F) :
    IsLeftKanExtendedFromDisk2.{u, v} s b q F :=
  fun M _ => h M (small_self M)

/-- Sizes. A left Kan extension from disks for a universe of small sets is one for every
smaller universe of small sets. -/
theorem IsLeftKanExtendedFromDisk2.of_max {F : (Mfld2Op.{u} s).1 ⟶ V}
    (h : IsLeftKanExtendedFromDisk2.{u, max v w} s b q F) :
    IsLeftKanExtendedFromDisk2.{u, v} s b q F :=
  fun M _ => h M (small_lift M)

/-- The source's case. For an ∞-category as target and a map `F` over the nerve of pointed
finite sets, restricting to the functor `G` between the underlying ∞-categories, the relation
says that at every small surface `M` the cocone of `G` on the disks over `M` is a colimit
cocone with vertex `G(M)`. -/
theorem isLeftKanExtendedFromDisk2_iff_functor [Quasicategory (underlying q : SSet.{u + 1})]
    (F : (Mfld2Op.{u} s).1 ⟶ V) (hF : F ≫ q = (Mfld2Op.{u} s).2)
    (G : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1}))
    (hG : G ≫ (underlying q).ι = (underlying (Mfld2Op.{u} s).2).ι ≫ F) :
    IsLeftKanExtendedFromDisk2.{u, v} s b q F ↔
      ∀ M : Surface.{u} s, Small.{v} M →
        IsColimitCocone
          (subcomplexOverCocone (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) (Mfld2Op.vertex M) ≫ G)
          (G.app _ (Mfld2Op.vertex M)) := by
  obtain rfl : G = underlyingMap F hF :=
    (cancel_mono (underlying q).ι).1 (hG.trans (underlyingMap_ι F hF).symm)
  exact isLeftKanExtendedFromDisk2_iff b F hF

/-- Outside that case. Whatever the map `F`, the relation puts the value of `F` at a small
surface in the part of the target over `⟨1⟩`. -/
theorem IsLeftKanExtendedFromDisk2.app_mem_underlying {F : (Mfld2Op.{u} s).1 ⟶ V}
    (h : IsLeftKanExtendedFromDisk2.{u, v} s b q F) (M : Surface.{u} s) [Small.{v} M] :
    F.app _ (Mfld2Op.pt M) ∈ (underlying q).obj (op ⦋0⦌) := by
  obtain ⟨-, x, -, hx, -⟩ := h M inferInstance
  exact hx ▸ x.2

/-- A map `F` from surfaces to `V` over the nerve of pointed finite sets, whose restriction to
disks is a disk algebra, gives the factorization homology with coefficients in this
restriction exactly when it is a left Kan extension of its restriction to disks. -/
theorem isSurfaceFactorizationHomology_underlyingMap_iff (F : (Mfld2Op.{u} s).1 ⟶ V)
    (h : F ≫ q = (Mfld2Op.{u} s).2) (hA : IsDiskAlgebra s b q ((Disk2Op s b).ι ≫ F)) :
    IsSurfaceFactorizationHomology.{u, v} s b q ((Disk2Op s b).ι ≫ F) (underlyingMap F h) ↔
      IsLeftKanExtendedFromDisk2.{u, v} s b q F :=
  (and_iff_right hA).trans ((and_iff_right (preimage_ι_comp_underlyingMap F h)).trans
    (isLeftKanExtendedFromDisk2_iff b F h).symm)

/-- Nothing is asked at the disks (Lurie, *Higher Topos Theory*, Remark 4.3.2.3), for a target
whose underlying ∞-category is the nerve of a category, such as the category of sets: a map
`F` over the nerve of pointed finite sets is then a left Kan extension of its restriction to
disks at every disjoint union of model disks, and it is a left Kan extension of its
restriction to disks as soon as it is one at the surfaces with a small set of points that are
not disjoint unions of model disks. -/
theorem isLeftKanExtendedFromDisk2_iff_of_nerve {C : Type (u + 1)} [Category.{u} C]
    (e : nerve C ≅ (underlying q : SSet.{u + 1})) (F : (Mfld2Op.{u} s).1 ⟶ V)
    (hF : F ≫ q = (Mfld2Op.{u} s).2) :
    IsLeftKanExtendedFromDisk2.{u, v} s b q F ↔
      ∀ M : Surface.{u} s, Small.{v} M → ¬ M.IsDiskUnion b →
        IsLeftKanExtendedAt q (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) F (Mfld2Op.vertex M) := by
  refine ⟨fun h M hM _ => h M hM, fun h M hM => ?_⟩
  by_cases hD : M.IsDiskUnion b
  · exact isLeftKanExtendedAt_of_mem mem_disk2Op_of_δ_mem e F hF (Mfld2Op.vertex M)
      ((pt_mem_disk2Op_iff M).2 hD)
  · exact h M hM hD

/-- The two clauses of factorization homology agree on the disks, for a target whose
underlying ∞-category is the nerve of a category, such as the category of sets: a functor `F`
makes a colimit cocone on the disks over a disjoint union `D` of model disks, with vertex
`F(D)`.  So `F` is the factorization homology with coefficients in `A` as soon as `A` is a
disk algebra, `F` is `A` on the disks, and the colimit condition holds at the surfaces with a
small set of points that are not disjoint unions of model disks. -/
theorem isSurfaceFactorizationHomology_iff_of_nerve {C : Type (u + 1)} [Category.{u} C]
    (e : nerve C ≅ (underlying q : SSet.{u + 1}))
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V}
    {F : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1})} :
    IsSurfaceFactorizationHomology.{u, v} s b q A F ↔
      IsDiskAlgebra s b q A ∧
        ((Disk2Op.{u} s b).preimage (underlying (Mfld2Op.{u} s).2).ι).ι ≫ F ≫
            (underlying q).ι = (Disk2Op.{u} s b).fromPreimage _ ≫ A ∧
        ∀ M : Surface.{u} s, Small.{v} M → ¬ M.IsDiskUnion b →
          IsColimitCocone
            (subcomplexOverCocone (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) (Mfld2Op.vertex M) ≫ F)
            (F.app _ (Mfld2Op.vertex M)) := by
  refine and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h M hM _ => h M hM, fun h M hM => ?_⟩
  by_cases hD : M.IsDiskUnion b
  · exact isColimitCocone_subcomplexOverCocone_comp_of_mem mem_disk2Op_of_δ_mem e F
      (Mfld2Op.vertex M) ((pt_mem_disk2Op_iff M).2 hD)
  · exact h M hM hD

/-- The disks over a surface have a first object: among the disks over a surface `M`, the
objects of the part of `Disk2Op s b` over `M`, the empty disk has an edge to every other; the
edge to an embedding in `M` of a disjoint union `D` of model disks is given by the triangle of
the embeddings of the empty surface in `D` and of `D` in `M`. -/
theorem exists_forall_nonempty_edge_subcomplexOver_disk2Op (b : Bool) (M : Surface.{u} s) :
    ∃ k₀ : (subcomplexOver (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) (Mfld2Op.vertex M) :
        SSet.{u + 1}) _⦋0⦌,
      ∀ k : (subcomplexOver (Mfld2Op.{u} s).2 (Disk2Op.{u} s b) (Mfld2Op.vertex M) :
        SSet.{u + 1}) _⦋0⦌, Nonempty (Edge k₀ k) :=
  exists_forall_nonempty_edge_disksOver b M

/-- Example, for a target whose underlying ∞-category is the nerve of a category, such as the
category of sets.  A map over the nerve of pointed finite sets that is constant on the
∞-category of surfaces is a left Kan extension of its restriction to disks: the colimit of a
constant diagram over the disks over a surface is its value, and not a sum of copies of it,
because the disks over a surface are joined by edges. -/
theorem isLeftKanExtendedFromDisk2_of_const {C : Type (u + 1)} [Category.{u} C]
    (e : nerve C ≅ (underlying q : SSet.{u + 1})) (F : (Mfld2Op.{u} s).1 ⟶ V)
    (hF : F ≫ q = (Mfld2Op.{u} s).2) (y : (underlying q : SSet.{u + 1}) _⦋0⦌)
    (hy : underlyingMap F hF = SSet.const y) : IsLeftKanExtendedFromDisk2.{u, v} s b q F :=
  isLeftKanExtendedFromDisk2_of_underlyingMap_eq_const e b F hF y hy

/-- Uniqueness in the universal property of the colimit, for a target whose underlying
∞-category is the nerve of a category `C`, such as the category of sets.  Let `F` be a left
Kan extension of its restriction to disks, `M` a surface with a small set of points, and `a`
the object of `C` that is the value of `F` at `M`.  Two morphisms out of `a` are equal as soon
as they agree after the morphism `g` that `F` assigns to `ε`, for every morphism `ε` to `M`
from a disjoint union of disks: the value at `M` is a colimit, and not only an object through
which the cocones factor. -/
theorem IsLeftKanExtendedFromDisk2.hom_ext_of_nerve {C : Type (u + 1)} [Category.{u} C]
    (e : nerve C ≅ (underlying q : SSet.{u + 1})) {F : (Mfld2Op.{u} s).1 ⟶ V}
    (hF : F ≫ q = (Mfld2Op.{u} s).2) (h : IsLeftKanExtendedFromDisk2.{u, v} s b q F)
    (M : Surface.{u} s) [Small.{v} M] {a t : C}
    (ha : e.inv.app _ ((underlyingMap F hF).app _ (Mfld2Op.vertex M)) = nerveEquiv.symm a)
    {f₁ f₂ : a ⟶ t}
    (H : ∀ ε : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) _⦋1⦌,
      (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}).δ 0 ε = Mfld2Op.vertex M →
      ((underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}).δ 1 ε).1 ∈ (Disk2Op.{u} s b).obj (op ⦋0⦌) →
      ∀ (c : C) (g : c ⟶ a),
        e.inv.app _ ((underlyingMap F hF).app _ ε) = ComposableArrows.mk₁ g →
          g ≫ f₁ = g ≫ f₂) :
    f₁ = f₂ :=
  (h M inferInstance).hom_ext_of_nerve e hF ha H

/-- Surfaces without boundary. A disk with corners over a surface without boundary point is
a disjoint union of copies of the plane, because a morphism of surfaces sends boundary points
to boundary points: the disks with corners over the surface are the disjoint unions of planes
over it. -/
theorem subcomplexOver_disk2Op_corner_eq_plain (M : Surface.{u} s)
    (hM : ∀ x : M, ¬ M.corners.IsBoundaryPoint x) :
    subcomplexOver (Mfld2Op.{u} s).2 (Disk2Op.{u} s true) (Mfld2Op.vertex M) =
      subcomplexOver (Mfld2Op.{u} s).2 (Disk2Op.{u} s false) (Mfld2Op.vertex M) :=
  le_antisymm (subcomplexOver_disk2Op_true_le_false M hM)
    fun _ _ hx => disk2Op_plain_le_corner s _ hx

/-- Surfaces without boundary. There the kind of the disks does not matter: a left Kan
extension from the disks of the kind `b` is, at every surface without boundary point whose
set of points is small, a left Kan extension from the disks of the other kind as well; so it
is one from the disjoint unions of copies of the plane. -/
theorem IsLeftKanExtendedFromDisk2.isLeftKanExtendedAt_of_not_isBoundaryPoint (b' : Bool)
    {F : (Mfld2Op.{u} s).1 ⟶ V} (h : IsLeftKanExtendedFromDisk2.{u, v} s b q F)
    (M : Surface.{u} s) [hM : Small.{v} M] (hM' : ∀ x : M, ¬ M.corners.IsBoundaryPoint x) :
    IsLeftKanExtendedAt q (Mfld2Op.{u} s).2 (Disk2Op.{u} s b') F (Mfld2Op.vertex M) := by
  have key := isLeftKanExtendedAt_congr q (Mfld2Op.{u} s).2
    (subcomplexOver_disk2Op_corner_eq_plain M hM') F
  have h' := h M hM
  cases b <;> cases b'
  · exact h'
  · exact key.2 h'
  · exact key.1 h'
  · exact h'

/-- Surfaces without boundary. The factorization homology, with coefficients in an algebra
`A` on the disks with corners, of a surface `M` without boundary point whose set of points is
small is a colimit, in the underlying ∞-category of `V`, of the diagram on the disjoint unions
of planes over `M` that sends an embedding in `M` of a disjoint union `D` of copies of the
plane to `A(D)`. -/
theorem IsSurfaceFactorizationHomology.exists_isColimitCocone_plain
    {A : (Disk2Op.{u} s true : SSet.{u + 1}) ⟶ V}
    {F : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1})}
    (h : IsSurfaceFactorizationHomology.{u, v} s true q A F) (M : Surface.{u} s)
    [hM : Small.{v} M] (hM' : ∀ x : M, ¬ M.corners.IsBoundaryPoint x) :
    ∃ c : (subcomplexOver (Mfld2Op.{u} s).2 (Disk2Op.{u} s false) (Mfld2Op.vertex M) :
        SSet.{u + 1}) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}),
      ι₀ ≫ c ≫ (underlying q).ι =
          (Disk2Op.{u} s false).fromPreimage _ ≫
            Subcomplex.homOfLE (disk2Op_plain_le_corner s) ≫ A ∧
        IsColimitCocone c (F.app _ (Mfld2Op.vertex M)) :=
  ⟨_, ι₀_subcomplexOverCocone_comp (Mfld2Op.vertex M)
      (restrict_comp_eq_fromPreimage_homOfLE _ (disk2Op_plain_le_corner s) h.2.1),
    (isColimitCocone_subcomplexOverCocone_congr
      (subcomplexOver_disk2Op_corner_eq_plain M hM') F _).1 (h.2.2 M hM)⟩

/-- Non-example. A map that is not a disk algebra, such as a constant map to the nerve of
pointed finite sets, has no factorization homology. -/
theorem not_isSurfaceFactorizationHomology_const (k : ℕ)
    (F : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶
      (underlying (𝟙 NFin.{u + 1}) : SSet.{u + 1})) :
    ¬ IsSurfaceFactorizationHomology.{u, v} s b (𝟙 NFin.{u + 1})
      (SSet.const (NFin.pt k) : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ NFin.{u + 1}) F :=
  fun h => not_isDiskAlgebra_const s b k h.1

end General

section TruthValues

variable (P : Surface.{u} s → Prop) (hP : ∀ ⦃M N : Surface.{u} s⦄, (M ⟶ N) → P M → P N)

/-- Value. A functor `F` from the ∞-category of surfaces to truth values is the factorization
homology with coefficients in the restriction to disks of an invariant `P` exactly when this
restriction is a disk algebra and, for every surface `M` with a small set of points, the value
`F(M)` is the truth value of: some disjoint union of model disks with the property `P` embeds
in `M`. -/
theorem isSurfaceFactorizationHomology_ofInvariant_iff (b : Bool)
    (F : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶
      (underlying PropFam.proj.{u + 1} : SSet.{u + 1})) :
    IsSurfaceFactorizationHomology.{u, v} s b PropFam.proj
        ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant P hP) F ↔
      IsDiskAlgebra s b PropFam.proj ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant P hP) ∧
        ∀ M : Surface.{u} s, Small.{v} M → (PropFam.val (F.app _ (Mfld2Op.vertex M)) ↔
          ∃ N : Surface.{u} s, N.IsDiskUnion b ∧ Nonempty (N ⟶ M) ∧ P N) :=
  isSurfaceFactorizationHomology_ofInvariant_iff' P hP b F

/-- Example. When the restriction to disks of an invariant `P` is a disk algebra, the functor
of the invariant "some disjoint union of model disks with the property `P` embeds" is the
factorization homology with coefficients in it. -/
theorem isSurfaceFactorizationHomology_underlyingOfInvariant (b : Bool)
    (hA : IsDiskAlgebra s b PropFam.proj ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant P hP)) :
    IsSurfaceFactorizationHomology.{u, v} s b PropFam.proj
      ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant P hP)
      (Mfld2Op.underlyingOfInvariant
        (fun M : Surface.{u} s => ∃ N : Surface.{u} s, N.IsDiskUnion b ∧ Nonempty (N ⟶ M) ∧ P N)
        fun _ _ g ⟨N, hN, ⟨f⟩, h⟩ => ⟨N, hN, ⟨f ≫ g⟩, h⟩) :=
  (isSurfaceFactorizationHomology_ofInvariant_iff P hP b _).2
    ⟨hA, fun M _ => Mfld2Op.val_underlyingOfInvariant_app_vertex _ _ M⟩

/-- With values in truth values, and the colimit asked at every surface, there is only one
factorization homology with given coefficients. -/
theorem isSurfaceFactorizationHomology_unique (b : Bool)
    {F G : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶
      (underlying PropFam.proj.{u + 1} : SSet.{u + 1})}
    (hF : IsSurfaceFactorizationHomology.{u, u} s b PropFam.proj
      ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant P hP) F)
    (hG : IsSurfaceFactorizationHomology.{u, u} s b PropFam.proj
      ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant P hP) G) : F = G := by
  refine PropFam.hom_ext fun v => ?_
  obtain ⟨M, rfl⟩ := Mfld2Op.exists_vertex_eq v
  exact (((isSurfaceFactorizationHomology_ofInvariant_iff P hP b F).1 hF).2 M
      (small_self M)).trans
    (((isSurfaceFactorizationHomology_ofInvariant_iff P hP b G).1 hG).2 M (small_self M)).symm

/-- Value. With coefficients in the algebra "false" the factorization homology of every
surface with a small set of points is false. -/
theorem isSurfaceFactorizationHomology_false_iff (b : Bool)
    (F : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶
      (underlying PropFam.proj.{u + 1} : SSet.{u + 1})) :
    IsSurfaceFactorizationHomology.{u, v} s b PropFam.proj
        ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant (fun _ => False) fun _ _ _ h => h) F ↔
      ∀ M : Surface.{u} s, Small.{v} M → ¬ PropFam.val (F.app _ (Mfld2Op.vertex M)) := by
  rw [isSurfaceFactorizationHomology_ofInvariant_iff,
    and_iff_right (isDiskAlgebra_false s b)]
  exact forall₂_congr fun M _ => ⟨fun h hv => ((h.1 hv).elim fun _ h' => h'.2.2),
    fun h => ⟨fun hv => (h hv).elim, fun ⟨_, _, _, h'⟩ => h'.elim⟩⟩

/-- Example. The functor "false" is the factorization homology with coefficients in the
algebra "false". -/
theorem isSurfaceFactorizationHomology_false (s b : Bool) :
    IsSurfaceFactorizationHomology.{u, v} s b PropFam.proj
      ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant (fun _ : Surface.{u} s => False) fun _ _ _ h => h)
      (Mfld2Op.underlyingOfInvariant (fun _ : Surface.{u} s => False) fun _ _ _ h => h) :=
  (isSurfaceFactorizationHomology_false_iff b _).2 fun M _ =>
    (Mfld2Op.val_underlyingOfInvariant_app_vertex _ _ M).not.2 id

/-- Sizes. Nothing is asked at the surfaces whose set of points is not small: the functor
"the set of points is not small", which is false on every small surface, is a factorization
homology with coefficients in the algebra "false", as the functor "false" is. -/
theorem isSurfaceFactorizationHomology_false_not_small (s b : Bool) :
    IsSurfaceFactorizationHomology.{u, v} s b PropFam.proj
      ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant (fun _ : Surface.{u} s => False) fun _ _ _ h => h)
      (Mfld2Op.underlyingOfInvariant (fun M : Surface.{u} s => ¬ Small.{v} M)
        fun _ _ g h _ => h (Surface.small_of_hom g)) :=
  (isSurfaceFactorizationHomology_false_iff b _).2 fun M hM =>
    (Mfld2Op.val_underlyingOfInvariant_app_vertex _ _ M).not.2 fun h => h hM

/-- Sizes. Among the oriented surfaces of the universe above that of the small sets, the
disjoint union of as many planes as there are small types has a set of points that is not
small: the functor "the set of points is not small" is true at its object. -/
theorem val_underlyingOfInvariant_not_small_copies :
    PropFam.val ((Mfld2Op.underlyingOfInvariant (fun M : Surface.{v + 1} false => ¬ Small.{v} M)
      fun _ _ g h _ => h (Surface.small_of_hom g)).app _
        (Mfld2Op.vertex (Surface.copies (Type v)))) :=
  (Mfld2Op.val_underlyingOfInvariant_app_vertex _ _ _).2
    (Surface.not_small_copies not_small_type.{v, v})

/-- Sizes. When the surfaces are taken in the universe above that of the small sets, the
relation determines the functor on the small surfaces only: the functors "false" and "the set
of points is not small" are two factorization homologies with coefficients in the algebra
"false", and they take different values at a surface whose set of points is not small. -/
theorem isSurfaceFactorizationHomology_false_not_unique (b : Bool) :
    ∃ F G, ∃ M : Surface.{v + 1} false,
      IsSurfaceFactorizationHomology.{v + 1, v} false b PropFam.proj
        ((Disk2Op false b).ι ≫
          Mfld2Op.ofInvariant (fun _ : Surface.{v + 1} false => False) fun _ _ _ h => h) F ∧
      IsSurfaceFactorizationHomology.{v + 1, v} false b PropFam.proj
        ((Disk2Op false b).ι ≫
          Mfld2Op.ofInvariant (fun _ : Surface.{v + 1} false => False) fun _ _ _ h => h) G ∧
      ¬ Small.{v} M ∧ F.app _ (Mfld2Op.vertex M) ≠ G.app _ (Mfld2Op.vertex M) :=
  ⟨_, _, Surface.copies (Type v), isSurfaceFactorizationHomology_false false b,
    isSurfaceFactorizationHomology_false_not_small false b,
    Surface.not_small_copies not_small_type.{v, v}, fun h =>
      (Mfld2Op.val_underlyingOfInvariant_app_vertex _ _ (Surface.copies (Type v))).1
        (h ▸ val_underlyingOfInvariant_not_small_copies)⟩

/-- Value. With coefficients in the algebra "non-empty" the factorization homology of the
plane is true. -/
theorem isSurfaceFactorizationHomology_nonempty_plane (b : Bool)
    {F : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶
      (underlying PropFam.proj.{u + 1} : SSet.{u + 1})}
    (hF : IsSurfaceFactorizationHomology.{u, v} s b PropFam.proj
      ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant (fun M : Surface.{u} s => Nonempty M)
        fun _ _ g h => h.map (Surface.Hom.toContinuousMap g)) F) :
    PropFam.val (F.app _ (Mfld2Op.vertex (Surface.plane s))) :=
  (((isSurfaceFactorizationHomology_ofInvariant_iff _ _ b F).1 hF).2 _ inferInstance).2
    ⟨Surface.plane s, Surface.isDiskUnion_plane b, ⟨𝟙 _⟩, Surface.nonempty_disk ∅⟩

/-- Value. With coefficients in the algebra "non-empty" the factorization homology of the
empty surface is false, the unit of the disjunction. -/
theorem isSurfaceFactorizationHomology_nonempty_restrict_bot (b : Bool)
    {F : (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶
      (underlying PropFam.proj.{u + 1} : SSet.{u + 1})}
    (hF : IsSurfaceFactorizationHomology.{u, v} s b PropFam.proj
      ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant (fun M : Surface.{u} s => Nonempty M)
        fun _ _ g h => h.map (Surface.Hom.toContinuousMap g)) F) (M : Surface.{u} s) :
    ¬ PropFam.val (F.app _ (Mfld2Op.vertex (M.restrict ⊥))) := fun hv => by
  obtain ⟨_, _, ⟨g⟩, ⟨y⟩⟩ :=
    (((isSurfaceFactorizationHomology_ofInvariant_iff _ _ b F).1 hF).2 _
      (Surface.IsDiskUnion.of_isEmpty b _).small).1 hv
  exact isEmptyElim (Surface.Hom.toContinuousMap g y)

/-- Example. The algebra "non-empty" has a factorization homology. -/
theorem exists_isSurfaceFactorizationHomology_nonempty (s b : Bool) :
    ∃ F, IsSurfaceFactorizationHomology.{u, v} s b PropFam.proj
      ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant (fun M : Surface.{u} s => Nonempty M)
        fun _ _ g h => h.map (Surface.Hom.toContinuousMap g)) F :=
  ⟨_, isSurfaceFactorizationHomology_underlyingOfInvariant _ _ b (isDiskAlgebra_nonempty s b)⟩

/-- Non-example. The functor "false" is not the factorization homology with coefficients in
the algebra "non-empty": on the plane this is true. -/
theorem not_isSurfaceFactorizationHomology_nonempty_false (s b : Bool) :
    ¬ IsSurfaceFactorizationHomology.{u, v} s b PropFam.proj
      ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant (fun M : Surface.{u} s => Nonempty M)
        fun _ _ g h => h.map (Surface.Hom.toContinuousMap g))
      (Mfld2Op.underlyingOfInvariant (fun _ : Surface.{u} s => False) fun _ _ _ h => h) :=
  fun h => (Mfld2Op.val_underlyingOfInvariant_app_vertex _ _ _).1
    (isSurfaceFactorizationHomology_nonempty_plane b h)

/-- Non-example. The functor "has a boundary point" is "false" on the disks without boundary,
as the factorization homology with coefficients in the algebra "false" is; but it is not this
factorization homology, which is false on the half-plane. -/
theorem not_isSurfaceFactorizationHomology_false_boundary (s : Bool) :
    ¬ IsSurfaceFactorizationHomology.{u, v} s false PropFam.proj
      ((Disk2Op s false).ι ≫
        Mfld2Op.ofInvariant (fun _ : Surface.{u} s => False) fun _ _ _ h => h)
      (Mfld2Op.underlyingOfInvariant
        (fun M : Surface.{u} s => ∃ x : M, M.corners.IsBoundaryPoint x)
        fun _ _ g => Surface.exists_isBoundaryPoint_of_hom g) := fun h =>
  (isSurfaceFactorizationHomology_false_iff false _).1 h (Surface.disk s {1}) inferInstance
    ((Mfld2Op.val_underlyingOfInvariant_app_vertex _ _ _).2
      ⟨_, ModelDisk.isBoundaryPoint_orthant_zero (Finset.mem_singleton_self 1)⟩)

/-- The functor of an invariant `P` is a left Kan extension of its restriction to disks
exactly when every surface with a small set of points and the property `P` contains a disjoint
union of model disks with the property `P`. -/
theorem isLeftKanExtendedFromDisk2_ofInvariant_iff (b : Bool) :
    IsLeftKanExtendedFromDisk2.{u, v} s b PropFam.proj (Mfld2Op.ofInvariant P hP) ↔
      ∀ M : Surface.{u} s, Small.{v} M → P M →
        ∃ N : Surface.{u} s, N.IsDiskUnion b ∧ Nonempty (N ⟶ M) ∧ P N :=
  forall₂_congr fun M _ =>
    exists_isColimitCocone_coconeOver_iff P hP b M (Mfld2Op.vertex M) rfl

/-- Example. The functor "true" is a left Kan extension of its restriction to disks. -/
theorem isLeftKanExtendedFromDisk2_true (s : Bool) (b : Bool) :
    IsLeftKanExtendedFromDisk2.{u, v} s b PropFam.proj
      (Mfld2Op.ofInvariant (fun _ : Surface.{u} s => True) fun _ _ _ h => h) :=
  (isLeftKanExtendedFromDisk2_ofInvariant_iff _ _ b).2 fun M _ _ =>
    ⟨M.restrict ⊥, Surface.IsDiskUnion.of_isEmpty b _, ⟨M.ofRestrict ⊥⟩, trivial⟩

/-- Example. The functor "false" is a left Kan extension of its restriction to disks. -/
theorem isLeftKanExtendedFromDisk2_false (s : Bool) (b : Bool) :
    IsLeftKanExtendedFromDisk2.{u, v} s b PropFam.proj
      (Mfld2Op.ofInvariant (fun _ : Surface.{u} s => False) fun _ _ _ h => h) :=
  (isLeftKanExtendedFromDisk2_ofInvariant_iff _ _ b).2 fun _ _ h => h.elim

/-- Example. The functor "some plane embeds" is a left Kan extension of its restriction to
disks: a plane that embeds in `M` is a disk over `M`. -/
theorem isLeftKanExtendedFromDisk2_hom_plane (s : Bool) (b : Bool) :
    IsLeftKanExtendedFromDisk2.{u, v} s b PropFam.proj
      (Mfld2Op.ofInvariant (fun M : Surface.{u} s => Nonempty (Surface.plane s ⟶ M))
        fun _ _ g h => h.map fun f => f ≫ g) :=
  (isLeftKanExtendedFromDisk2_ofInvariant_iff _ _ b).2 fun _ _ h =>
    ⟨Surface.plane s, Surface.isDiskUnion_plane b, h, ⟨𝟙 _⟩⟩

/-- Non-example. The functor "has a boundary point" is not a left Kan extension of its
restriction to the disks without boundary: the half-plane has a boundary point, and no
disjoint union of planes has one. -/
theorem not_isLeftKanExtendedFromDisk2_boundary (s : Bool) :
    ¬ IsLeftKanExtendedFromDisk2.{u, v} s false PropFam.proj
      (Mfld2Op.ofInvariant (fun M : Surface.{u} s => ∃ x : M, M.corners.IsBoundaryPoint x)
        fun _ _ g => Surface.exists_isBoundaryPoint_of_hom g) := by
  rw [isLeftKanExtendedFromDisk2_ofInvariant_iff]
  intro h
  obtain ⟨N, hN, -, x, hx⟩ := h (Surface.disk s {1}) inferInstance
    ⟨_, ModelDisk.isBoundaryPoint_orthant_zero (Finset.mem_singleton_self 1)⟩
  exact hN.not_isBoundaryPoint x hx

end TruthValues

section Sets

/-- The set of a truth value `p`, the set of the booleans `x` with `x = true → p`, has one
point when `p` does not hold, and the two points `false` and `true` when it holds. -/
theorem subsingleton_setOf_iff (p : Prop) : Subsingleton {x : Bool // x = true → p} ↔ ¬ p := by
  constructor
  · intro h hp
    exact Bool.noConfusion (congrArg Subtype.val
      (Subsingleton.elim (⟨true, fun _ => hp⟩ : {x : Bool // x = true → p})
        ⟨false, fun h => Bool.noConfusion h⟩))
  · intro hp
    exact ⟨fun z z' => Subtype.ext ((Bool.eq_false_iff.2 fun h => hp (z.2 h)).trans
      (Bool.eq_false_iff.2 fun h => hp (z'.2 h)).symm)⟩

/-- Value. The functor with values in sets of a property `P` sends a surface `M` to the
family whose one member is the set of the booleans `x` with `x = true → P M`. -/
theorem Mfld2Op.setOfInvariant_app_vertex (P : Surface.{0} s → Prop)
    (hP : ∀ ⦃M N : Surface.{0} s⦄, (M ⟶ N) → P M → P N) (M : Surface.{0} s) :
    (Mfld2Op.setOfInvariant P hP).app _ (Mfld2Op.vertex M).1 =
      nerveEquiv.symm (TypeFam.single.obj {x : Bool // x = true → P M}) :=
  Mfld2Op.setOfInvariant_app_pt P hP M

/-- Examples, with values in sets.  The functor with values in sets of a property `c` that
does not depend on the surface, which is constant at a set with one point when `c` does not
hold and at a set with two points when it holds, is a left Kan extension of its restriction
to disks. -/
theorem isLeftKanExtendedFromDisk2_set_const (b : Bool) (c : Prop) :
    IsLeftKanExtendedFromDisk2.{0, v} s b TypeFam.proj
      (Mfld2Op.setOfInvariant (fun _ : Surface.{0} s => c) fun _ _ _ h => h) :=
  isLeftKanExtendedFromDisk2_setOfInvariant_const b c

/-- Example, with values in sets, of a functor that is not constant.  The functor with values
in sets of the property "a plane embeds" sends the plane to a set with two points, the set of
the booleans `x` with `x = true → True`, and an empty surface `E` to a set with one point, the
set of the booleans `x` with `x = true → False`.  It is a left Kan extension of its
restriction to disks, of either kind: its value at a surface `M` is the colimit of its values
at the disks over `M`.  The point `false` comes from the empty disk and the point `true` from
every plane in `M`; two planes in `M` give the same point of the colimit because, once
shrunk, they are the two members of a disjoint union of two planes in `M`. -/
theorem isLeftKanExtendedFromDisk2_set_hom_plane (s b : Bool) (E : Surface.{0} s) [IsEmpty E] :
    IsLeftKanExtendedFromDisk2.{0, v} s b TypeFam.proj
        (Mfld2Op.setOfInvariant (fun M : Surface.{0} s => Nonempty (Surface.plane.{0} s ⟶ M))
          fun _ _ f h => h.map (· ≫ f)) ∧
      (Mfld2Op.setOfInvariant (fun M : Surface.{0} s => Nonempty (Surface.plane.{0} s ⟶ M))
          fun _ _ f h => h.map (· ≫ f)).app _ (Mfld2Op.vertex (Surface.plane.{0} s)).1 =
        nerveEquiv.symm (TypeFam.single.obj {x : Bool // x = true → True}) ∧
      (Mfld2Op.setOfInvariant (fun M : Surface.{0} s => Nonempty (Surface.plane.{0} s ⟶ M))
          fun _ _ f h => h.map (· ≫ f)).app _ (Mfld2Op.vertex E).1 =
        nerveEquiv.symm (TypeFam.single.obj {x : Bool // x = true → False}) :=
  ⟨isLeftKanExtendedFromDisk2_setOfInvariant_hom_plane s b,
    (Mfld2Op.setOfInvariant_app_vertex _ _ _).trans
      (congrArg (fun p : Prop => nerveEquiv.symm (TypeFam.single.obj {x : Bool // x = true → p}))
        (eq_true ⟨𝟙 _⟩)),
    (Mfld2Op.setOfInvariant_app_vertex _ _ _).trans
      (congrArg (fun p : Prop => nerveEquiv.symm (TypeFam.single.obj {x : Bool // x = true → p}))
        (eq_false fun ⟨f⟩ => IsEmpty.false (Surface.Hom.toContinuousMap f (ModelDisk.ofPlane 0))))⟩

/-- Non-example, with values in sets.  The functor with values in sets of the property "has a
boundary point" is not a left Kan extension of its restriction to the disks without boundary.
On the disks over the half-plane it is constant at a set with one point, so the colimit over
these disks has one point, while its value at the half-plane has two points. -/
theorem not_isLeftKanExtendedFromDisk2_set_boundary (s : Bool) :
    ¬ IsLeftKanExtendedFromDisk2.{0, v} s false TypeFam.proj
      (Mfld2Op.setOfInvariant (fun M : Surface.{0} s => ∃ x : M, M.corners.IsBoundaryPoint x)
        fun _ _ g => Surface.exists_isBoundaryPoint_of_hom g) :=
  not_isLeftKanExtendedFromDisk2_setOfInvariant _ _ false
    (fun _ hN ⟨x, hx⟩ => hN.not_isBoundaryPoint x hx) (Surface.disk s {1})
    ⟨_, ModelDisk.isBoundaryPoint_orthant_zero (Finset.mem_singleton_self 1)⟩

/-- Value. The functor constant at the one-point set, with values in the sets with the
cartesian product, sends every surface to the family whose one member is the one-point
set. -/
theorem Mfld2Op.unitOfTypeProd_app_vertex (M : Surface.{0} s) :
    (Mfld2Op.unitOfTypeProd s).app _ (Mfld2Op.vertex M).1 =
      nerveEquiv.symm (TypeProd.single.obj PUnit) :=
  Mfld2Op.unitOfTypeProd_app_pt s M

/-- Example, with values in sets.  The sets with the cartesian product are a symmetric
monoidal ∞-category that is not a poset; its unit is the one-point set.  The restriction to
disks of the functor constant at the one-point set is a disk algebra, the unit algebra, and
this functor is the factorization homology with coefficients in it: the colimit over the
disks over a surface of the constant diagram at the one-point set is the one-point set,
because the disks over a surface are joined by edges. -/
theorem isSurfaceFactorizationHomology_unit (s b : Bool) :
    IsSurfaceFactorizationHomology.{0, v} s b TypeProd.proj
      ((Disk2Op.{0} s b).ι ≫ Mfld2Op.unitOfTypeProd s)
      (underlyingMap (Mfld2Op.unitOfTypeProd s) (Mfld2Op.unitOfTypeProd_comp_proj s)) :=
  isSurfaceFactorizationHomology_unitOfTypeProd s b

/-- Value, with values in sets.  With coefficients in the unit algebra of the sets with the
cartesian product, the factorization homology of a surface with a small set of points is a
one-point set, whatever functor computes it: its value is a family with one member, and this
member is in bijection with the one-point set. -/
theorem IsSurfaceFactorizationHomology.exists_equiv_punit_of_unit
    {F : (underlying (Mfld2Op.{0} s).2 : SSet.{1}) ⟶ (underlying TypeProd.proj : SSet.{1})}
    (hF : IsSurfaceFactorizationHomology.{0, v} s b TypeProd.proj
      ((Disk2Op.{0} s b).ι ≫ Mfld2Op.unitOfTypeProd s) F) (M : Surface.{0} s) [Small.{v} M] :
    ∃ T : Type, (F.app _ (Mfld2Op.vertex M)).1 = nerveEquiv.symm (TypeProd.single.obj T) ∧
      Nonempty (T ≃ PUnit.{1}) :=
  exists_equiv_punit_of_isSurfaceFactorizationHomology_unitOfTypeProd s hF M

/-- Non-example, with values in sets.  The functor constant at the set of the two booleans is
not the factorization homology with coefficients in the unit algebra of the sets with the
cartesian product: its value at the plane has two points. -/
theorem not_isSurfaceFactorizationHomology_unit_const_bool (s b : Bool) :
    ¬ IsSurfaceFactorizationHomology.{0, v} s b TypeProd.proj
      ((Disk2Op.{0} s b).ι ≫ Mfld2Op.unitOfTypeProd s)
      (SSet.const (TypeProd.underlyingIso.hom.app _ (nerveEquiv.symm Bool))) := fun h => by
  obtain ⟨T, hT, ⟨e⟩⟩ := h.exists_equiv_punit_of_unit (Surface.plane s)
  rw [const_app_vertex] at hT
  have h1 : TypeProd.single.obj Bool = TypeProd.single.obj T :=
    nerveEquiv.symm.injective ((ComposableArrows.ext₀ rfl :
      nerveEquiv.symm (TypeProd.single.obj Bool) =
        (nerveMap TypeProd.single).app (op ⦋0⦌) (nerveEquiv.symm Bool)).trans hT)
  obtain rfl : Bool = T := TypeProd.single_obj_injective h1
  exact absurd (e.injective (Subsingleton.elim (e true) (e false))) (by decide)

end Sets

section Monoid

variable (A : Type) [AddCommMonoid A]

/-- Example, with values in sets with the cartesian product, of coefficients that see the
product of disks.  A commutative monoid `A` is a disk algebra, which sends a disjoint union of
`k` disks to `A^k` and adds along an embedding of several disks in one; its factorization
homology sends a surface `M` to the finitely supported functions to `A` on the components of
the points of `M` covered by planes. -/
theorem isSurfaceFactorizationHomology_monoid (s b : Bool) :
    IsSurfaceFactorizationHomology.{0, v} s b TypeProd.proj
      ((Disk2Op.{0} s b).ι ≫ Mfld2Op.ofMonoid s A)
      (underlyingMap (Mfld2Op.ofMonoid s A) (Mfld2Op.ofMonoid_comp_proj A)) :=
  isSurfaceFactorizationHomology_ofMonoid A b

/-- Value. Whatever functor computes it, the factorization homology with coefficients in a
commutative monoid `A` of a surface `M` with a small set of points is one copy of `A` for
every component, finitely supported. -/
theorem IsSurfaceFactorizationHomology.exists_equiv_of_monoid
    {F : (underlying (Mfld2Op.{0} s).2 : SSet.{1}) ⟶ (underlying TypeProd.proj : SSet.{1})}
    (hF : IsSurfaceFactorizationHomology.{0, v} s b TypeProd.proj
      ((Disk2Op.{0} s b).ι ≫ Mfld2Op.ofMonoid s A) F) (M : Surface.{0} s) [Small.{v} M] :
    ∃ T : Type, (F.app _ (Mfld2Op.vertex M)).1 = nerveEquiv.symm (TypeProd.single.obj T) ∧
      Nonempty (T ≃ (ConnectedComponents M.planePoints →₀ A)) :=
  exists_equiv_of_isSurfaceFactorizationHomology_ofMonoid A hF M

/-- Value. At a connected non-empty open subset of the plane, such as the plane, an annulus or
a punctured plane, the factorization homology with coefficients in `A` is `A`. -/
theorem IsSurfaceFactorizationHomology.exists_equiv_of_monoid_connected
    {F : (underlying (Mfld2Op.{0} s).2 : SSet.{1}) ⟶ (underlying TypeProd.proj : SSet.{1})}
    (hF : IsSurfaceFactorizationHomology.{0, v} s b TypeProd.proj
      ((Disk2Op.{0} s b).ι ≫ Mfld2Op.ofMonoid s A) F)
    (U : TopologicalSpace.Opens (Surface.plane.{0} s))
    (hne : (U : Set (Surface.plane.{0} s)).Nonempty)
    (hU : _root_.IsPreconnected (U : Set (Surface.plane.{0} s))) :
    ∃ T : Type, (F.app _ (Mfld2Op.vertex ((Surface.plane.{0} s).restrict U))).1 =
      nerveEquiv.symm (TypeProd.single.obj T) ∧ Nonempty (T ≃ A) := by
  have : Small.{v} (Surface.plane.{0} s) := Surface.small_disk ∅
  have : Small.{v} ((Surface.plane.{0} s).restrict U) :=
    small_of_injective (f := fun x : U => x.1) Subtype.val_injective
  obtain ⟨T, hT, ⟨e⟩⟩ := hF.exists_equiv_of_monoid A ((Surface.plane.{0} s).restrict U)
  obtain ⟨e'⟩ := nonempty_equiv_of_preconnected_opens_plane A U hne hU
  exact ⟨T, hT, ⟨e.trans e'⟩⟩

/-- Value. At the strips, a surface with infinitely many components, the factorization
homology with coefficients in a non-trivial monoid is infinite, even for a monoid with two
elements: the colimit is over all finite collections of disks in the surface. -/
theorem IsSurfaceFactorizationHomology.exists_infinite_of_monoid_strips [Nontrivial A]
    {F : (underlying (Mfld2Op.{0} s).2 : SSet.{1}) ⟶ (underlying TypeProd.proj : SSet.{1})}
    (hF : IsSurfaceFactorizationHomology.{0, v} s b TypeProd.proj
      ((Disk2Op.{0} s b).ι ≫ Mfld2Op.ofMonoid s A) F) :
    ∃ T : Type, (F.app _ (Mfld2Op.vertex
      ((Surface.plane.{0} s).restrict (Surface.strips s)))).1 =
        nerveEquiv.symm (TypeProd.single.obj T) ∧ Infinite T := by
  have : Small.{v} (Surface.plane.{0} s) := Surface.small_disk ∅
  have : Small.{v} ((Surface.plane.{0} s).restrict (Surface.strips s)) :=
    small_of_injective (f := fun x : Surface.strips.{0} s => x.1) Subtype.val_injective
  obtain ⟨T, hT, ⟨e⟩⟩ := hF.exists_equiv_of_monoid A
    ((Surface.plane.{0} s).restrict (Surface.strips s))
  have := infinite_planeComponents_strips (s := s) A
  exact ⟨T, hT, Infinite.of_injective e.symm e.symm.injective⟩

/-- Value on morphisms. There is an embedding `g` of two planes in a plane to whose edge every
factorization homology with coefficients in `A` assigns the addition `A × A → A`: the functor
is the multiplication of the algebra there. -/
theorem IsSurfaceFactorizationHomology.exists_app_edge_eq_add (s b : Bool) :
    ∃ (S : Surface.{0} s) (g : S ⟶ Surface.plane.{0} s)
      (e : (ConnectedComponents S.planePoints →₀ A) ≃ A × A)
      (e' : (ConnectedComponents (Surface.plane.{0} s).planePoints →₀ A) ≃ A)
      (f : (ConnectedComponents S.planePoints →₀ A) →
        ConnectedComponents (Surface.plane.{0} s).planePoints →₀ A),
      (∀ c, e' (f c) = (e c).1 + (e c).2) ∧
      ∀ F : (underlying (Mfld2Op.{0} s).2 : SSet.{1}) ⟶ (underlying TypeProd.proj : SSet.{1}),
        IsSurfaceFactorizationHomology.{0, v} s b TypeProd.proj
            ((Disk2Op.{0} s b).ι ≫ Mfld2Op.ofMonoid s A) F →
          (F.app _ (Mfld2Op.vertexEdge g).edge).1 =
            ComposableArrows.mk₁ (TypeProd.single.map (↾f)) := by
  obtain ⟨S, hS, g, e, e', h⟩ := exists_two_planes_add (s := s) A b
  refine ⟨S, g, e, e', _, h, fun F hF => ?_⟩
  have hg : (Mfld2Op.vertexEdge g).edge.1 ∈ (Disk2Op.{0} s b).obj (op ⦋1⦌) :=
    (Mfld2Op.val_vertexEdge g).symm ▸ edge_mem_disk2Op _ (fun _ => hS) fun _ =>
      Surface.isDiskUnion_plane b
  exact (hF.app_edge _ hg).trans ((Mfld2Op.ofMonoid_app_edge A g).trans (nerveMap_app_mk₁ _ _))

/-- Non-example. The booleans are a monoid in two ways, by exclusive disjunction and by
disjunction; the two algebras and their factorization homologies have the same values, but the
factorization homology of the second is not that of the first: on the embeddings between
disks it is not the coefficients. -/
theorem not_isSurfaceFactorizationHomology_monoid_bool (s b : Bool) :
    (∀ M : Surface.{0} s, (@Mfld2Op.ofMonoid s Bool boolXorMonoid).app _ (Mfld2Op.pt M) =
      (@Mfld2Op.ofMonoid s Bool boolOrMonoid).app _ (Mfld2Op.pt M)) ∧
    IsLeftKanExtendedFromDisk2.{0, v} s b TypeProd.proj
      (@Mfld2Op.ofMonoid s Bool boolOrMonoid) ∧
    ¬ IsSurfaceFactorizationHomology.{0, v} s b TypeProd.proj
      ((Disk2Op.{0} s b).ι ≫ @Mfld2Op.ofMonoid s Bool boolXorMonoid)
      (underlyingMap (@Mfld2Op.ofMonoid s Bool boolOrMonoid)
        (@Mfld2Op.ofMonoid_comp_proj s Bool boolOrMonoid)) :=
  ⟨ofMonoid_bool_app_pt_eq, @isLeftKanExtendedFromDisk2_ofMonoid s Bool boolOrMonoid b,
    fun h => not_forall_ofMonoid_bool_app_edge_eq s b fun ε hε => (h.app_edge ε hε).symm⟩

end Monoid

section PointedSets

/-- Non-example, with values in pointed sets.  The functor with values in pointed sets of the
property "has a boundary point" sends the disjoint unions of planes to the one-point set and
the half-plane to a pointed set with two points.  It is not a left Kan extension of its
restriction to the disks without boundary: the one-point set has one morphism to every pointed
set, so the cocone on the disks over the half-plane has a morphism to every cocone, but the
value at the half-plane has two morphisms to itself that agree on these disks, the identity
and the map to the base point; a colimit cocone has one only. -/
theorem not_isLeftKanExtendedFromDisk2_pointed_boundary :
    ¬ IsLeftKanExtendedFromDisk2.{0, 0} false false
        (CartesianMonoidalCategory.fst NFin.{1} (nerve Pointed.{0}))
      (Mfld2Op.pointedOfInvariant
        (fun M : Surface.{0} false => ∃ x : M, M.corners.IsBoundaryPoint x)
        fun _ _ g => Surface.exists_isBoundaryPoint_of_hom g) := fun h => by
  have hd : ∀ N : Surface.{0} false, N.IsDiskUnion false →
      ¬ ∃ x : N, N.corners.IsBoundaryPoint x := fun N hN ⟨x, hx⟩ => hN.not_isBoundaryPoint x hx
  obtain ⟨f, g, hfg, hne⟩ := exists_hom_ne_pointedOfInvariant
    (fun M : Surface.{0} false => ∃ x : M, M.corners.IsBoundaryPoint x)
    (fun _ _ g => Surface.exists_isBoundaryPoint_of_hom g) false hd
    (Mfld2Op.vertex (Surface.disk.{0} false {1})) (Surface.disk.{0} false {1}) rfl
    ⟨_, ModelDisk.isBoundaryPoint_orthant_zero (Finset.mem_singleton_self 1)⟩
  exact hne (IsLeftKanExtendedFromDisk2.hom_ext_of_nerve pointedUnderlyingIso
    (Mfld2Op.pointedOfInvariant_comp_fst _ _) h
    (Surface.disk.{0} false {1}) (Equiv.symm_apply_apply nerveEquiv _).symm
    fun ε h0 h1 c i hi => hfg c i ε h1 h0 hi)

end PointedSets

end FactorizationHomology
