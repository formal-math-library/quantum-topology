import Canon.Geometry.Manifold.Bordism.Halation.Sanity
import Canon.Geometry.Manifold.Bordism.HalationCategory

/-!
# Tests for the categories of manifolds with halation

The category `Man^` of manifolds with halation (`ManifoldWithHalation`) and its subcategory
`Man_d` of `d`-dimensional manifolds with halation and restrictions
(`ManifoldWithHalationOfDim`): the real line with its neighbourhoods in itself and the point
with the germ of the real line at the origin as objects, the empty manifold under the real line
as a pro-manifold which is not a halation, the real line under the constant map into its own
neighbourhoods as an arrow which is not a halation although its target is one, the halation
as an arrow that separates points, the constant map of the real line as a map of `Man^`
which is not a map of `Man_1`, maps of `Man_d` over the identity as isomorphisms of
halations, the inclusion of the empty manifold into the real line as a map of `Man_1` which
is not an isomorphism, every isomorphism of a manifold with halation with itself as a map of
`Man_d`, the translation of the real line as a map of `Man_1` which is not an identity, the
inclusion of an open subset of a manifold with a trivial halation, so of the open unit interval
into the real line, as a map of `Man_d` which is not onto, the doubling of the germ of the real
line at the origin as a map of `Man_0` over the identity of the point which is not an identity,
and the closed half-line with its collar in the real line as a manifold with boundary whose
halation is not an isomorphism, with the doubling as a map of `Man_1` which is not an identity.
-/

namespace HalationAnyDim

open CategoryTheory SmoothManifoldCat

/-- A pro-manifold under `X` is a halation of some dimension exactly when it is isomorphic
under `X` to the neighbourhoods of an embedding of `X` into the interior of a manifold: the
dimension asked in `ManifoldWithHalation` is no condition. -/
theorem exists_isHalationOfDim_iff {X : SmoothManifoldCat} {P : ProManifold}
    (f : ProManifold.of X ⟶ P) :
    (∃ n, ProManifold.IsHalationOfDim f n) ↔
      ∃ (Y : SmoothManifoldCat) (e : X.InteriorEmbedding Y),
        Nonempty (Under.mk f ≅ Under.mk e.toNbhd) :=
  ⟨fun ⟨_, Y, e, _, h⟩ => ⟨Y, e, h⟩, fun ⟨Y, e, h⟩ => ⟨e.dim, Y, e, rfl, h⟩⟩

/-- The halation of a manifold with halation has a representative. -/
theorem exists_representative (A : ManifoldWithHalation) :
    ∃ (Y : SmoothManifoldCat) (e : A.manifold.InteriorEmbedding Y),
      Nonempty (Under.mk A.halation ≅ Under.mk e.toNbhd) :=
  (exists_isHalationOfDim_iff (X := A.obj.left) A.obj.hom).mp A.property

end HalationAnyDim

namespace HalationInterior

open CategoryTheory Manifold TopologicalSpace SmoothManifoldCat
open scoped ContDiff

/-- For a map `f : X → Y` and an open subset `Z` of `Y`, a manifold with the model of `Y`: `Z`
contains `f(X)` and is without boundary exactly when `Z` contains `f(X)` and lies in the interior
of `Y`. So the printed codimension zero submanifolds `Z ⊇ X` without boundary are the open
neighbourhoods of `X` inside the interior of `Y`.

See more: Schommer-Pries, thesis (2D extended TQFT), Example 3.27.
Catalogue: qt-def-halation. -/
theorem nbhd_iff_boundaryless {X Y : SmoothManifoldCat} (f : X.M → Y.M) (Z : Opens Y.M) :
    (Set.range f ⊆ Z ∧ BoundarylessManifold Y.I Z) ↔
      (Set.range f ⊆ Z ∧ (Z : Set Y.M) ⊆ Y.I.interior Y.M) := by
  refine and_congr_right fun _ => ⟨fun h x hx => ?_, fun h => ⟨fun x => ?_⟩⟩
  · exact Y.I.isInteriorPoint_iff_isInteriorPoint_val.mp
      (BoundarylessManifold.isInteriorPoint (I := Y.I) (x := (⟨x, hx⟩ : Z)))
  · exact Y.I.isInteriorPoint_iff_isInteriorPoint_val.mpr (h x.2)

/-- A map `f : X → Y` whose image does not lie in the interior of `Y` has no codimension zero
submanifold `Z ⊆ Y` without boundary containing `f(X)`: the printed index of `(X ⊆ Y)^` is empty.

See more: Schommer-Pries, thesis (2D extended TQFT), Example 3.27.
Catalogue: qt-def-halation. -/
theorem not_exists_boundaryless_of_not_subset_interior {X Y : SmoothManifoldCat}
    (f : X.M → Y.M) (hf : ¬ Set.range f ⊆ Y.I.interior Y.M) :
    ¬ ∃ Z : Opens Y.M, Set.range f ⊆ Z ∧ BoundarylessManifold Y.I Z := by
  rintro ⟨Z, hfZ, hZ⟩
  exact hf (hfZ.trans ((nbhd_iff_boundaryless f Z).mp ⟨hfZ, hZ⟩).2)

/-- For an embedding `e : X → Y` into the interior of `Y`, the neighbourhoods indexing the halation
`(X ⊆ Y)^` are exactly the printed ones: the open `Z ⊆ Y` without boundary containing `e(X)`.

See more: Schommer-Pries, thesis (2D extended TQFT), Example 3.27.
Catalogue: qt-def-halation. -/
theorem nbhdIndex_iff_boundaryless {X Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y)
    (Z : Opens Y.M) :
    (∃ U : e.NbhdIndex, U.1 = Z) ↔ Set.range e.toFun ⊆ Z ∧ BoundarylessManifold Y.I Z := by
  rw [nbhd_iff_boundaryless]
  constructor
  · rintro ⟨U, rfl⟩
    exact U.2
  · intro h
    exact ⟨⟨Z, h⟩, rfl⟩

/-- A smooth embedding `f : X → Y` has a codimension zero submanifold `Z ⊆ Y` without boundary
containing `f(X)` (its printed index is nonempty, as the index of a pro-manifold must be) exactly
when it is an embedding into the interior of `Y`; the halations of the two readings are then
indexed by the same neighbourhoods (`nbhdIndex_iff_boundaryless`).

See more: Schommer-Pries, thesis (2D extended TQFT), Example 3.27.
Catalogue: qt-def-halation. -/
theorem exists_boundaryless_iff_exists_interiorEmbedding {X Y : SmoothManifoldCat}
    (f : X.M → Y.M) (hf : IsSmoothEmbedding X.I Y.I ∞ f) :
    (∃ Z : Opens Y.M, Set.range f ⊆ Z ∧ BoundarylessManifold Y.I Z) ↔
      ∃ e : X.InteriorEmbedding Y, e.toFun = f := by
  constructor
  · rintro ⟨Z, hfZ, hZ⟩
    exact ⟨⟨f, hf, hfZ.trans ((nbhd_iff_boundaryless f Z).mp ⟨hfZ, hZ⟩).2⟩, rfl⟩
  · rintro ⟨e, rfl⟩
    obtain ⟨U⟩ := IsCofiltered.nonempty (C := e.NbhdIndex)
    exact ⟨U.1, (nbhdIndex_iff_boundaryless e U.1).mp ⟨U, rfl⟩⟩

/-- The identity of the unit interval is a smooth embedding whose image meets the boundary: no
codimension zero submanifold without boundary contains it.

See more: Schommer-Pries, thesis (2D extended TQFT), Example 3.27.
Catalogue: qt-def-halation. -/
theorem exists_boundary_embedding :
    ∃ (X Y : SmoothManifoldCat) (f : X.M → Y.M), IsSmoothEmbedding X.I Y.I ∞ f ∧
      ¬ Set.range f ⊆ Y.I.interior Y.M ∧
        ¬ ∃ Z : Opens Y.M, Set.range f ⊆ Z ∧ BoundarylessManifold Y.I Z := by
  let Y : SmoothManifoldCat :=
    SmoothManifoldCat.mk (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1) (𝓡∂ 1)
      (Set.Icc (0 : ℝ) 1)
  have hY : ¬ Set.range (id : Y.M → Y.M) ⊆ Y.I.interior Y.M := fun h =>
    ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _).mp (h ⟨⊥, rfl⟩)
      (Icc_isBoundaryPoint_bot (x := (0 : ℝ)) (y := 1))
  exact ⟨Y, Y, id, IsSmoothEmbedding.id, hY,
    not_exists_boundaryless_of_not_subset_interior _ hY⟩

end HalationInterior

namespace HalationCategoryChecks

open CategoryTheory Limits Opposite Manifold Module TopologicalSpace SmoothManifoldCat
open scoped ContDiff

/-- The real line, as a manifold modelled on itself. -/
noncomputable abbrev real : SmoothManifoldCat where
  E := ℝ
  H := ℝ
  I := 𝓘(ℝ, ℝ)
  M := ℝ

/-- The empty manifold, as the empty open subset of the real line. -/
noncomputable abbrev empty : SmoothManifoldCat := real.ofOpens ⊥

/-- The empty manifold has no points. -/
instance : IsEmpty empty.M := ⟨fun x => by obtain ⟨v, hv⟩ := x; simp at hv⟩

/-- The identity of the real line, an embedding into the interior. -/
noncomputable def idReal : real.InteriorEmbedding real :=
  ⟨id, IsSmoothEmbedding.id, by simp [ModelWithCorners.interior_eq_univ]⟩

/-- The manifold with halation of an embedding `X ⊆ Y` into the interior of a manifold: the
manifold `X` with the inclusion into the pro-manifold of its neighbourhoods in `Y`. -/
noncomputable def ofEmbedding {X Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y) : ManifoldWithHalation :=
  ⟨⟨X, e.nbhd, e.toNbhd⟩, ⟨e.dim, Y, e, rfl, ⟨Iso.refl _⟩⟩⟩

/-- The manifold of a manifold with halation is the source of its arrow of pro-manifolds. -/
theorem manifold_eq (A : ManifoldWithHalation) : A.manifold = A.obj.left :=
  rfl

/-- The pro-manifold of a manifold with halation is the target of its arrow of pro-manifolds. -/
theorem proManifold_eq (A : ManifoldWithHalation) : A.proManifold = A.obj.right :=
  rfl

/-- The halation of a manifold with halation is its arrow of pro-manifolds. -/
theorem halation_eq (A : ManifoldWithHalation) : A.halation = A.obj.hom :=
  rfl

/-- The manifold of the manifold with halation of an embedding `X ⊆ Y` is `X`. -/
theorem manifold_ofEmbedding {X Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y) :
    (ofEmbedding e).manifold = X :=
  rfl

/-- The pro-manifold of the manifold with halation of an embedding `X ⊆ Y` is the pro-manifold of
the neighbourhoods of `X` in `Y`. -/
theorem proManifold_ofEmbedding {X Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y) :
    (ofEmbedding e).proManifold = e.nbhd :=
  rfl

/-- The halation of the manifold with halation of an embedding `X ⊆ Y` is the inclusion of `X`
into the pro-manifold of its neighbourhoods in `Y`. -/
theorem halation_ofEmbedding {X Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y) :
    (ofEmbedding e).halation = e.toNbhd :=
  rfl

/-- The real line with its neighbourhoods in itself, as a manifold with halation. -/
noncomputable def realHalation : ManifoldWithHalation := ofEmbedding idReal

/-- The point with the germ of the real line at the origin, as a manifold with halation. -/
noncomputable def originHalation : ManifoldWithHalation := ofEmbedding HalationChecks.origin

/-- The halation of the point in the real line is not an isomorphism of pro-manifolds: two
germs of functions at the origin can differ and agree at the origin. -/
theorem not_isIso_halation_originHalation : ¬ IsIso originHalation.halation := by
  intro hiso
  have : IsIso HalationChecks.origin.toNbhd := hiso
  obtain ⟨s, t, hne, hst⟩ := HalationChecks.exists_germ_ne_and_toNbhd_eq
  have h2 : inv HalationChecks.origin.toNbhd ≫ HalationChecks.origin.toNbhd = 𝟙 _ :=
    IsIso.inv_hom_id _
  have h3 : HalationChecks.origin.toNbhd.hom.unop ≫ (inv HalationChecks.origin.toNbhd).hom.unop =
      𝟙 _ := congrArg (fun k => k.hom.unop) h2
  have hs := ConcreteCategory.congr_hom (NatTrans.congr_app h3 HalationChecks.line) s
  have ht := ConcreteCategory.congr_hom (NatTrans.congr_app h3 HalationChecks.line) t
  exact hne (hs.symm.trans ((congrArg
    ((inv HalationChecks.origin.toNbhd).hom.unop.app HalationChecks.line) hst).trans ht))

/-- No smooth map goes from the real line to the empty manifold: the copresheaf of the
pro-manifold of `ℝ` has no element at `∅`. -/
theorem isEmpty_copresheaf_of_real : IsEmpty ((ProManifold.of real).copresheaf.obj empty) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, y, -⟩ := Types.jointly_surjective'
    ((colimitObjIsoColimitCompEvaluation ((ProManifold.of real).diagram.op ⋙ coyoneda) empty).hom x)
  exact isEmptyElim (y.1 (0 : ℝ))

/-- The pro-manifold of a halation of a manifold without points has a map to every manifold:
the empty set is one of the neighbourhoods of a representative. -/
theorem nonempty_copresheaf_of_isEmpty (A : ManifoldWithHalation) [IsEmpty A.manifold.M]
    (Z : SmoothManifoldCat) : Nonempty (A.proManifold.copresheaf.obj Z) := by
  obtain ⟨n, Y, e, -, ⟨φ⟩⟩ := A.property
  let U : e.NbhdIndex :=
    ⟨⊥, by rintro _ ⟨x, rfl⟩; exact isEmptyElim (α := A.manifold.M) x, by simp⟩
  have hU : IsEmpty (e.nbhd.diagram.obj U).M := ⟨fun y => by obtain ⟨v, hv⟩ := y; simp [U] at hv⟩
  exact ⟨φ.hom.right.hom.unop.app Z ((colimit.ι (e.nbhd.diagram.op ⋙ coyoneda) (op U)).app Z
    ⟨fun y => (hU.false y).elim, fun y => (hU.false y).elim⟩)⟩

/-- No manifold with halation has a manifold without points and the real line as its
pro-manifold: a pro-manifold under a manifold need not be a halation of it. -/
theorem not_exists_isEmpty_real :
    ¬ ∃ A : ManifoldWithHalation, IsEmpty A.manifold.M ∧ A.proManifold = ProManifold.of real := by
  rintro ⟨A, hL, hR⟩
  obtain ⟨x⟩ := nonempty_copresheaf_of_isEmpty A empty
  rw [hR] at x
  exact isEmpty_copresheaf_of_real.false x

/-- Every manifold with halation is isomorphic, by an isomorphism which is the identity on the
manifold, to the manifold with halation of an embedding into the interior of a manifold. -/
theorem exists_iso_ofEmbedding (A : ManifoldWithHalation) :
    ∃ (Y : SmoothManifoldCat) (e : A.obj.left.InteriorEmbedding Y) (φ : A ≅ ofEmbedding e),
      φ.hom.hom.left = 𝟙 A.obj.left := by
  obtain ⟨n, Y, e, -, ⟨φ⟩⟩ := A.property
  have hw : ProManifold.ofFunctor.map (𝟙 A.obj.left) ≫ e.toNbhd = A.obj.hom ≫ φ.hom.right := by
    rw [ProManifold.ofFunctor.map_id]
    exact (Category.id_comp _).trans (Under.w φ.hom).symm
  let ψ : A.obj ≅ (ofEmbedding e).obj :=
    Comma.isoMk (Iso.refl A.obj.left) ((Under.forget _).mapIso φ) hw
  exact ⟨Y, e, (ObjectProperty.fullyFaithfulι _).preimageIso ψ, rfl⟩

/-- A map of manifolds with halation is a commutative square of pro-manifolds. -/
theorem hom_square {A B : ManifoldWithHalation} (φ : A ⟶ B) :
    ProManifold.ofFunctor.map φ.hom.left ≫ B.obj.hom = A.obj.hom ≫ φ.hom.right :=
  φ.hom.w

/-- Two maps of manifolds with halation with the same map of manifolds and the same map of
pro-manifolds are equal. -/
theorem hom_ext {A B : ManifoldWithHalation} (φ ψ : A ⟶ B) (h₁ : φ.hom.left = ψ.hom.left)
    (h₂ : φ.hom.right = ψ.hom.right) : φ = ψ :=
  InducedCategory.hom_ext (CommaMorphism.ext h₁ h₂)

/-- The pro-map induced by a smooth map `f : M → N` sends the class of `g : N → Z` to the class
of `g ∘ f`. -/
theorem ofFunctor_map_app {M N : SmoothManifoldCat} (f : M ⟶ N) (Z : SmoothManifoldCat)
    (g : N ⟶ Z) :
    (ProManifold.ofFunctor.map f).hom.unop.app Z
        ((colimit.ι ((ProManifold.of N).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩)).app Z g) =
      (colimit.ι ((ProManifold.of M).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩)).app Z (f ≫ g) := by
  have h : colimit.ι ((ProManifold.of N).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩) ≫
      (ProManifold.ofFunctor.map f).hom.unop =
      coyoneda.map f.op ≫ colimit.ι ((ProManifold.of M).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩) :=
    colimit.ι_desc _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h Z) g

/-- The constant map of a neighbourhood of the real line in itself at the point `0`. -/
noncomputable def constNbhd (U : idReal.nbhd.Index) : idReal.nbhd.diagram.obj U ⟶ idReal.nbhd.diagram.obj U :=
  ⟨fun _ => ⟨0, U.2.1 ⟨0, rfl⟩⟩, contMDiff_const⟩

/-- The pro-map of the neighbourhoods of the real line in itself induced by the constant maps at
`0`: the class of `g : U → Z` goes to the class of the constant map at `g 0`. -/
noncomputable def constNbhdMap : idReal.nbhd ⟶ idReal.nbhd :=
  ⟨(colimit.desc (idReal.nbhd.diagram.op ⋙ coyoneda)
    { pt := idReal.nbhd.copresheaf
      ι := { app := fun U => coyoneda.map (constNbhd U.unop).op ≫
                colimit.ι (idReal.nbhd.diagram.op ⋙ coyoneda) U
             naturality := fun U V h => by
               have hc : (idReal.nbhd.diagram.op ⋙ coyoneda).map h ≫
                   coyoneda.map (constNbhd V.unop).op =
                   coyoneda.map (constNbhd U.unop).op ≫
                     (idReal.nbhd.diagram.op ⋙ coyoneda).map h := by
                 ext Z g
                 rfl
               exact ((Category.assoc _ _ _).symm.trans
                 ((congrArg (· ≫ colimit.ι (idReal.nbhd.diagram.op ⋙ coyoneda) V) hc).trans
                   ((Category.assoc _ _ _).trans
                     (congrArg (coyoneda.map (constNbhd U.unop).op ≫ ·)
                       (colimit.w (idReal.nbhd.diagram.op ⋙ coyoneda) h))))).trans
                 (Category.comp_id _).symm } }).op⟩

/-- The constant map of the real line at `0`. -/
noncomputable def constZero : real ⟶ real := ⟨fun _ => (0 : ℝ), contMDiff_const⟩

/-- The constant maps at `0` commute with the inclusion of the real line into its
neighbourhoods. -/
theorem constZero_square :
    ProManifold.ofFunctor.map constZero ≫ idReal.toNbhd = idReal.toNbhd ≫ constNbhdMap := by
  apply InducedCategory.hom_ext
  apply Quiver.Hom.unop_inj
  apply colimit.hom_ext
  intro U
  have hL : colimit.ι (idReal.nbhd.diagram.op ⋙ coyoneda) U ≫ idReal.toNbhd.hom.unop =
      coyoneda.map (idReal.corestrict U.unop).op ≫
        colimit.ι ((ProManifold.of real).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩) := colimit.ι_desc _ _
  have hF : colimit.ι ((ProManifold.of real).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩) ≫
      (ProManifold.ofFunctor.map constZero).hom.unop =
      coyoneda.map constZero.op ≫
        colimit.ι ((ProManifold.of real).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩) := colimit.ι_desc _ _
  have hC : colimit.ι (idReal.nbhd.diagram.op ⋙ coyoneda) U ≫ constNbhdMap.hom.unop =
      coyoneda.map (constNbhd U.unop).op ≫ colimit.ι (idReal.nbhd.diagram.op ⋙ coyoneda) U :=
    colimit.ι_desc _ _
  have hmaps : coyoneda.map (idReal.corestrict U.unop).op ≫ coyoneda.map constZero.op =
      coyoneda.map (constNbhd U.unop).op ≫ coyoneda.map (idReal.corestrict U.unop).op := by
    ext Z g
    rfl
  have h1 : colimit.ι (idReal.nbhd.diagram.op ⋙ coyoneda) U ≫
      (ProManifold.ofFunctor.map constZero ≫ idReal.toNbhd).hom.unop =
      (colimit.ι (idReal.nbhd.diagram.op ⋙ coyoneda) U ≫ idReal.toNbhd.hom.unop) ≫
        (ProManifold.ofFunctor.map constZero).hom.unop := (Category.assoc _ _ _).symm
  have h2 : (colimit.ι (idReal.nbhd.diagram.op ⋙ coyoneda) U ≫ idReal.toNbhd.hom.unop) ≫
        (ProManifold.ofFunctor.map constZero).hom.unop =
      (coyoneda.map (idReal.corestrict U.unop).op ≫ coyoneda.map constZero.op) ≫
        colimit.ι ((ProManifold.of real).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩) :=
    (congrArg (· ≫ (ProManifold.ofFunctor.map constZero).hom.unop) hL).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (coyoneda.map (idReal.corestrict U.unop).op ≫ ·) hF).trans
          (Category.assoc _ _ _).symm))
  have h3 : (coyoneda.map (idReal.corestrict U.unop).op ≫ coyoneda.map constZero.op) ≫
        colimit.ι ((ProManifold.of real).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩) =
      coyoneda.map (constNbhd U.unop).op ≫
        (colimit.ι (idReal.nbhd.diagram.op ⋙ coyoneda) U ≫ idReal.toNbhd.hom.unop) :=
    (congrArg (· ≫ colimit.ι ((ProManifold.of real).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩)) hmaps).trans
      ((Category.assoc _ _ _).trans
        (congrArg (coyoneda.map (constNbhd U.unop).op ≫ ·) hL.symm))
  have h4 : coyoneda.map (constNbhd U.unop).op ≫
        (colimit.ι (idReal.nbhd.diagram.op ⋙ coyoneda) U ≫ idReal.toNbhd.hom.unop) =
      (colimit.ι (idReal.nbhd.diagram.op ⋙ coyoneda) U ≫ constNbhdMap.hom.unop) ≫
        idReal.toNbhd.hom.unop :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ idReal.toNbhd.hom.unop) hC.symm)
  have h5 : (colimit.ι (idReal.nbhd.diagram.op ⋙ coyoneda) U ≫ constNbhdMap.hom.unop) ≫
        idReal.toNbhd.hom.unop =
      colimit.ι (idReal.nbhd.diagram.op ⋙ coyoneda) U ≫
        (idReal.toNbhd ≫ constNbhdMap).hom.unop := Category.assoc _ _ _
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))


/-- The map of manifolds with halation of the real line with its neighbourhoods in itself over
the constant map at `0`. -/
noncomputable def constHom : realHalation ⟶ realHalation :=
  ⟨⟨constZero, constNbhdMap, constZero_square⟩⟩

/-- The constant map of the real line is not a restriction of halations: it is not an
embedding. -/
theorem not_isRestriction_constHom : ¬ ManifoldWithHalation.IsRestriction constHom := by
  intro h
  obtain ⟨hemb, -, -⟩ := h real idReal (Iso.refl _)
  have h01 : (0 : ℝ) = 1 := hemb.isEmbedding.injective (a₁ := (0 : ℝ)) (a₂ := (1 : ℝ)) rfl
  norm_num at h01

/-- The identity of a manifold with halation restricts the halation. -/
theorem isRestriction_id (A : ManifoldWithHalation) : ManifoldWithHalation.IsRestriction (𝟙 A) :=
  MorphismProperty.id_mem _ A

/-! ### `d`-dimensional manifolds with halation -/

/-- The real line with its neighbourhoods in itself, as a `1`-dimensional manifold with
halation. -/
noncomputable def realObj : ManifoldWithHalationOfDim 1 := ⟨⟨realHalation, Module.finrank_self ℝ⟩⟩

/-- The manifold with halation of an object of `Man_d` is the object of the full subcategory
under it. -/
theorem toManifoldWithHalation_eq {d : ℕ} (A : ManifoldWithHalationOfDim d) :
    A.toManifoldWithHalation = A.obj.obj :=
  rfl

/-- The manifold with halation of the real line as an object of `Man_1`. -/
theorem toManifoldWithHalation_realObj : realObj.toManifoldWithHalation = realHalation :=
  rfl

/-- The manifold of an object of `Man_d` has dimension `d`. -/
theorem finrank_eq {d : ℕ} (A : ManifoldWithHalationOfDim d) :
    finrank ℝ A.toManifoldWithHalation.manifold.E = d :=
  A.obj.property

/-- The real line with its neighbourhoods in itself is not a `2`-dimensional manifold with
halation. -/
theorem not_exists_realHalation_two :
    ¬ ∃ A : ManifoldWithHalationOfDim 2, A.toManifoldWithHalation = realHalation := by
  rintro ⟨A, hA⟩
  have h := finrank_eq A
  rw [hA] at h
  have h1 : finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have h2 : finrank ℝ ℝ = 2 := h
  omega

/-- A manifold with halation is an object of `Man_d` for at most one `d`. -/
theorem eq_of_toManifoldWithHalation_eq {d d' : ℕ} (A : ManifoldWithHalationOfDim d)
    (B : ManifoldWithHalationOfDim d')
    (h : A.toManifoldWithHalation = B.toManifoldWithHalation) : d = d' := by
  rw [← finrank_eq A, ← finrank_eq B, h]

/-- A map of `Man_d` restricts the halation. -/
theorem isRestriction_hom {d : ℕ} {A B : ManifoldWithHalationOfDim d} (φ : A ⟶ B) :
    ManifoldWithHalation.IsRestriction φ.hom.hom :=
  φ.property

/-- The map of manifolds under a map of `Man_d`, followed by a representative of the halation of
the target, is a smooth embedding. -/
theorem isSmoothEmbedding_comp {d : ℕ} {A B : ManifoldWithHalationOfDim d} (φ : A ⟶ B)
    (W : SmoothManifoldCat) (e : B.obj.obj.obj.left.InteriorEmbedding W)
    (β : Under.mk B.obj.obj.obj.hom ≅ Under.mk e.toNbhd) :
    IsSmoothEmbedding A.obj.obj.obj.left.I W.I ∞ (e.toFun ∘
      ⇑(show C^∞⟮A.obj.obj.obj.left.I, A.obj.obj.obj.left.M;
        B.obj.obj.obj.left.I, B.obj.obj.obj.left.M⟯ from φ.hom.hom.hom.left)) :=
  (φ.property W e β).1

/-- The map of manifolds under a map of `Man_d` is injective. -/
theorem injective_left {d : ℕ} {A B : ManifoldWithHalationOfDim d} (φ : A ⟶ B) :
    Function.Injective ⇑(show C^∞⟮A.obj.obj.obj.left.I, A.obj.obj.obj.left.M;
      B.obj.obj.obj.left.I, B.obj.obj.obj.left.M⟯ from φ.hom.hom.hom.left) := by
  obtain ⟨W, e, ⟨β⟩⟩ := HalationAnyDim.exists_representative B.obj.obj
  exact Function.Injective.of_comp (isSmoothEmbedding_comp φ W e β).isEmbedding.injective

/-- The identity of an object of `Man_d` is the identity of its manifold. -/
theorem id_left {d : ℕ} (A : ManifoldWithHalationOfDim d) :
    (𝟙 A : A ⟶ A).hom.hom.hom.left = 𝟙 A.obj.obj.obj.left :=
  rfl

/-- The point with the germ of the real line at the origin, as a `0`-dimensional manifold with
halation. -/
noncomputable def originObj : ManifoldWithHalationOfDim 0 :=
  ⟨⟨originHalation, finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)⟩⟩

/-- A map of `Man_d` from an object to itself over the identity of the manifold is an
isomorphism of the pro-manifolds: the map of halations is the restriction isomorphism. -/
theorem isIso_right_of_left_eq_id {d : ℕ} {A : ManifoldWithHalationOfDim d} (φ : A ⟶ A)
    (h : φ.hom.hom.hom.left = 𝟙 A.obj.obj.obj.left) : IsIso φ.hom.hom.hom.right := by
  obtain ⟨W, e, ⟨β⟩⟩ := HalationAnyDim.exists_representative A.obj.obj
  obtain ⟨hemb, α, hα⟩ := φ.property W e β
  have hρ : ∀ (j : A.obj.obj.obj.left ⟶ A.obj.obj.obj.left)
      (hj : IsSmoothEmbedding A.obj.obj.obj.left.I W.I ∞ (e.toFun ∘ ⇑(show
        C^∞⟮A.obj.obj.obj.left.I, A.obj.obj.obj.left.M;
          A.obj.obj.obj.left.I, A.obj.obj.obj.left.M⟯ from j))),
      j = 𝟙 A.obj.obj.obj.left → IsIso (e.restrictNbhdMap j hj) := by
    intro j hj hj1
    subst hj1
    have h1 : e.restrictNbhdMap (𝟙 A.obj.obj.obj.left) hj = 𝟙 e.nbhd := by
      apply InducedCategory.hom_ext
      apply Quiver.Hom.unop_inj
      apply colimit.hom_ext
      intro U
      erw [colimit.ι_desc]
      exact (Category.comp_id _).symm
    rw [h1]
    exact IsIso.id e.nbhd
  have h1 := hρ φ.hom.hom.hom.left hemb h
  have h2 : IsIso β.hom.right := (inferInstance : IsIso ((Under.forget _).mapIso β).hom)
  have h3 : IsIso α.hom.right := (inferInstance : IsIso ((Under.forget _).mapIso α).hom)
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ h2 (@IsIso.comp_isIso _ _ _ _ _ _ _ h3 h1) hα

/-- No map of `Man_1` from the real line to itself lies over the constant map at `0`: a map of
manifolds with halation need not be a map of `Man_d`. -/
theorem not_exists_hom_constHom : ¬ ∃ φ : realObj ⟶ realObj, φ.hom.hom = constHom := by
  rintro ⟨φ, hφ⟩
  exact not_isRestriction_constHom (hφ ▸ φ.property)

/-! ### A map of `Man_1` that is not an isomorphism -/

/-- Every map from a manifold without points is a smooth embedding. -/
theorem isSmoothEmbedding_of_isEmpty {X W : SmoothManifoldCat} [IsEmpty X.M] (f : X.M → W.M) :
    IsSmoothEmbedding X.I W.I ∞ f :=
  ⟨⟨PUnit, inferInstance, inferInstance, fun x => isEmptyElim x⟩, .of_subsingleton _⟩

/-- Two smooth maps from a manifold without points are equal. -/
theorem hom_eq_of_isEmpty {X Z : SmoothManifoldCat} [IsEmpty X.M] (f g : X ⟶ Z) : f = g :=
  ContMDiffMap.ext fun x => isEmptyElim x

/-- Two maps of pro-manifolds from a pro-manifold whose copresheaf has at most one element at
every manifold are equal. -/
theorem proHom_ext_of_subsingleton {P Q : ProManifold}
    (hP : ∀ Z, Subsingleton (P.copresheaf.obj Z)) (f g : P ⟶ Q) : f = g := by
  apply InducedCategory.hom_ext
  apply Quiver.Hom.unop_inj
  ext Z x
  exact (hP Z).elim _ _

/-- The copresheaf of a manifold without points has at most one element at every manifold. -/
theorem subsingleton_copresheaf_of (X : SmoothManifoldCat) [IsEmpty X.M] (Z : SmoothManifoldCat) :
    Subsingleton ((ProManifold.of X).copresheaf.obj Z) := by
  refine ⟨fun x y => ?_⟩
  let i := colimitObjIsoColimitCompEvaluation ((ProManifold.of X).diagram.op ⋙ coyoneda) Z
  obtain ⟨⟨⟨⟨⟩⟩⟩, a, ha⟩ := Types.jointly_surjective' (i.hom x)
  obtain ⟨⟨⟨⟨⟩⟩⟩, b, hb⟩ := Types.jointly_surjective' (i.hom y)
  have hab : a = b := hom_eq_of_isEmpty (X := X) (Z := Z) a b
  have h : i.hom x = i.hom y := ha.symm.trans ((congrArg _ hab).trans hb)
  exact i.toEquiv.injective h

/-- The copresheaf of the pro-manifold of neighbourhoods of a manifold without points has at most
one element at every manifold: every class is the class of the map from the empty
neighbourhood. -/
theorem subsingleton_copresheaf_nbhd {X Y : SmoothManifoldCat} [IsEmpty X.M]
    (e : X.InteriorEmbedding Y) (Z : SmoothManifoldCat) :
    Subsingleton (e.nbhd.copresheaf.obj Z) := by
  refine ⟨fun x y => ?_⟩
  let G := (e.nbhd.diagram.op ⋙ coyoneda) ⋙ (evaluation _ _).obj Z
  let i := colimitObjIsoColimitCompEvaluation (e.nbhd.diagram.op ⋙ coyoneda) Z
  let U₀ : e.NbhdIndex := ⟨⊥, by rintro _ ⟨x, rfl⟩; exact isEmptyElim x, by simp⟩
  have hU₀ : IsEmpty (e.nbhd.diagram.obj U₀).M :=
    ⟨fun y => by obtain ⟨v, hv⟩ := y; simp [U₀] at hv⟩
  let c : G.obj (op U₀) := ⟨fun y => (hU₀.false y).elim, fun y => (hU₀.false y).elim⟩
  have key : ∀ t : colimit G, t = colimit.ι G (op U₀) c := by
    intro t
    obtain ⟨U, a, rfl⟩ := Types.jointly_surjective' t
    have hle : U₀ ≤ U.unop := bot_le (a := U.unop.1)
    exact Types.colimit_sound (homOfLE hle).op (@hom_eq_of_isEmpty _ _ hU₀ _ _)
  exact i.toEquiv.injective ((key (i.hom x)).trans (key (i.hom y)).symm)

/-- An isomorphism of two pro-manifolds whose copresheaves have exactly one element at every
manifold. -/
noncomputable def proIsoOfUnique {P Q : ProManifold}
    (hP : ∀ Z, Subsingleton (P.copresheaf.obj Z)) (hP' : ∀ Z, Nonempty (P.copresheaf.obj Z))
    (hQ : ∀ Z, Subsingleton (Q.copresheaf.obj Z)) (hQ' : ∀ Z, Nonempty (Q.copresheaf.obj Z)) :
    P ≅ Q where
  hom := ⟨Quiver.Hom.op
    { app := fun Z => TypeCat.ofHom fun _ => (hP' Z).some
      naturality := fun _ Z _ => by ext; exact (hP Z).elim _ _ }⟩
  inv := ⟨Quiver.Hom.op
    { app := fun Z => TypeCat.ofHom fun _ => (hQ' Z).some
      naturality := fun _ Z _ => by ext; exact (hQ Z).elim _ _ }⟩
  hom_inv_id := proHom_ext_of_subsingleton hP _ _
  inv_hom_id := proHom_ext_of_subsingleton hQ _ _

/-- The copresheaf of the pro-manifold of neighbourhoods of a manifold without points has an
element at every manifold. -/
theorem nonempty_copresheaf_nbhd {X Y : SmoothManifoldCat} [hX : IsEmpty X.M]
    (e : X.InteriorEmbedding Y) (Z : SmoothManifoldCat) :
    Nonempty (e.nbhd.copresheaf.obj Z) :=
  @nonempty_copresheaf_of_isEmpty (ofEmbedding e) hX Z

/-- The inclusion of the empty manifold into the real line. -/
noncomputable def emptyIncl : empty ⟶ real := ⟨Subtype.val, contMDiff_subtype_val⟩

/-- The empty manifold in the real line, an embedding into the interior: the identity of the
real line restricted to the empty manifold. -/
noncomputable def emptyEmbedding : empty.InteriorEmbedding real :=
  idReal.restrict emptyIncl (isSmoothEmbedding_of_isEmpty _)

/-- The empty manifold with its neighbourhoods in the real line, as a manifold with halation. -/
noncomputable def emptyHalation : ManifoldWithHalation := ofEmbedding emptyEmbedding

/-- The map of manifolds with halation from the empty manifold to the real line: the inclusion,
with the restriction map of the neighbourhoods. -/
noncomputable def emptyHom : emptyHalation ⟶ realHalation :=
  ⟨⟨emptyIncl, idReal.restrictNbhdMap emptyIncl (isSmoothEmbedding_of_isEmpty _),
    proHom_ext_of_subsingleton (subsingleton_copresheaf_of empty) _ _⟩⟩

/-- The inclusion of the empty manifold into the real line restricts the halation: at every
representative of the halation of the real line, the empty manifold has one halation up to a
unique isomorphism. -/
theorem isRestriction_emptyHom : ManifoldWithHalation.IsRestriction emptyHom := by
  intro W e β
  have hemb : IsSmoothEmbedding empty.I W.I ∞ (e.toFun ∘
      ⇑(show C^∞⟮empty.I, empty.M; real.I, real.M⟯ from emptyIncl)) :=
    isSmoothEmbedding_of_isEmpty _
  exact ⟨hemb,
    Under.isoMk (proIsoOfUnique (subsingleton_copresheaf_nbhd emptyEmbedding)
        (nonempty_copresheaf_nbhd emptyEmbedding)
        (subsingleton_copresheaf_nbhd (e.restrict emptyIncl hemb))
        (nonempty_copresheaf_nbhd (e.restrict emptyIncl hemb)))
      (proHom_ext_of_subsingleton (subsingleton_copresheaf_of empty) _ _),
    proHom_ext_of_subsingleton (subsingleton_copresheaf_nbhd emptyEmbedding) _ _⟩

/-- The empty manifold with its neighbourhoods in the real line, as a `1`-dimensional manifold
with halation. -/
noncomputable def emptyObj : ManifoldWithHalationOfDim 1 := ⟨⟨emptyHalation, Module.finrank_self ℝ⟩⟩

/-- The inclusion of the empty manifold into the real line, as a map of `Man_1`. -/
noncomputable def emptyToReal : emptyObj ⟶ realObj := ⟨⟨emptyHom⟩, isRestriction_emptyHom⟩

/-- The map of manifolds under the map of `Man_1` from the empty manifold to the real line is the
inclusion. -/
theorem emptyToReal_left : emptyToReal.hom.hom.hom.left = emptyIncl :=
  rfl

/-- The map of pro-manifolds under the map of `Man_1` from the empty manifold to the real line
is the restriction map of the neighbourhoods. -/
theorem emptyToReal_right : emptyToReal.hom.hom.hom.right =
    idReal.restrictNbhdMap emptyIncl (isSmoothEmbedding_of_isEmpty _) :=
  rfl

/-- `Man_1` has no map from the real line to the empty manifold. -/
theorem isEmpty_hom_realObj_emptyObj : IsEmpty (realObj ⟶ emptyObj) :=
  ⟨fun g => isEmptyElim (α := empty.M)
    ((show C^∞⟮real.I, real.M; empty.I, empty.M⟯ from g.hom.hom.hom.left) (0 : ℝ))⟩

/-- The inclusion of the empty manifold into the real line is a map of `Man_1` that is not an
isomorphism: the maps of `Man_d` are not only the isomorphisms. -/
theorem not_isIso_emptyToReal : ¬ IsIso emptyToReal :=
  fun _ => isEmpty_hom_realObj_emptyObj.false (inv emptyToReal)

/-- Some map of `Man_1` lies over a smooth map that is not surjective: the maps of `Man_d` are
not only the maps over diffeomorphisms. -/
theorem exists_hom_not_surjective :
    ∃ (A B : ManifoldWithHalationOfDim 1) (φ : A ⟶ B),
      ¬ Function.Surjective ⇑(show C^∞⟮A.obj.obj.obj.left.I, A.obj.obj.obj.left.M;
        B.obj.obj.obj.left.I, B.obj.obj.obj.left.M⟯ from φ.hom.hom.hom.left) :=
  ⟨emptyObj, realObj, emptyToReal, fun h => by
    obtain ⟨x, -⟩ := h (0 : ℝ)
    exact isEmptyElim (α := empty.M) x⟩

/-! ### Isomorphisms restrict halations -/

section Diffeomorph

variable {E E' H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ E' G} {M M' N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M'] [TopologicalSpace N] [ChartedSpace G N]

/-- A smooth embedding after a diffeomorphism is a smooth embedding: the charts of the source
are carried along the diffeomorphism. -/
theorem isSmoothEmbedding_comp_diffeomorph [IsManifold I ∞ M] [IsManifold I ∞ M'] {f : M → N}
    (hf : IsSmoothEmbedding I J ∞ f) (g : Diffeomorph I I M' M ∞) :
    IsSmoothEmbedding I J ∞ (f ∘ g) := by
  obtain ⟨⟨F, _, _, hF⟩, hemb⟩ := hf
  refine ⟨⟨F, inferInstance, inferInstance, fun x => ?_⟩,
    hemb.comp g.toHomeomorph.isEmbedding⟩
  have h := hF (g x)
  have hmem : g.toHomeomorph.toOpenPartialHomeomorph.trans h.domChart ∈
      IsManifold.maximalAtlas I ∞ M' := by
    rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    have h1 := contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
    have h2 := contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
    constructor
    · exact h1.comp g.contMDiff.contMDiffOn (fun y hy => by simpa using hy)
    · exact g.symm.contMDiff.comp_contMDiffOn (h2.mono (fun y hy => by simpa using hy.1))
  refine IsImmersionAtOfComplement.mk_of_charts h.equiv
    (g.toHomeomorph.toOpenPartialHomeomorph.trans h.domChart) h.codChart
    (by simpa using h.mem_domChart_source) h.mem_codChart_source hmem h.codChart_mem_maximalAtlas
    (fun y hy => h.source_subset_preimage_source (by simpa using hy)) ?_
  intro z hz
  have hz' : z ∈ (h.domChart.extend I).target := by simpa using hz
  have := h.writtenInCharts hz'
  simp only [Function.comp_apply] at this ⊢
  rw [← this]
  simp

end Diffeomorph

section Restrict

variable {X X' Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y)
  (j : C^∞⟮X'.I, X'.M; X.I, X.M⟯) (hj : IsSmoothEmbedding X'.I Y.I ∞ (e.toFun ∘ j))

/-- The restriction map of the neighbourhoods is compatible with the inclusions of the
manifolds: the inclusion of `X'` into its neighbourhoods in `Y`, followed by the restriction
map, is the map `X' → X` followed by the inclusion of `X` into its neighbourhoods. -/
theorem toNbhd_restrictNbhdMap :
    (e.restrict j hj).toNbhd ≫ e.restrictNbhdMap j hj =
      ProManifold.ofFunctor.map (show X' ⟶ X from j) ≫ e.toNbhd := by
  apply InducedCategory.hom_ext
  apply Quiver.Hom.unop_inj
  apply colimit.hom_ext
  intro U
  erw [colimit.ι_desc_assoc, colimit.ι_desc, colimit.ι_desc_assoc]
  erw [Category.assoc, colimit.ι_desc]
  rfl

/-- The map of the neighbourhoods of `X` in `Y` to those of `X'` when `X' → X` is onto: every
neighbourhood of the image of `X'` is one of `X`, and the class at it of a map goes to its
class at it. -/
noncomputable def extendNbhdMap (hs : Function.Surjective j) : e.nbhd ⟶ (e.restrict j hj).nbhd :=
  let R : (e.restrict j hj).NbhdIndex ⥤ e.NbhdIndex := Monotone.functor
    (f := fun U => ⟨U.1, by
      rintro _ ⟨x, rfl⟩
      obtain ⟨x', rfl⟩ := hs x
      exact U.2.1 ⟨x', rfl⟩, U.2.2⟩) fun _ _ h => h
  ⟨(colimit.desc ((e.restrict j hj).nbhd.diagram.op ⋙ coyoneda)
    { pt := e.nbhd.copresheaf
      ι := { app := fun U => colimit.ι (e.nbhd.diagram.op ⋙ coyoneda) (op (R.obj U.unop))
             naturality := fun _ _ h => (colimit.w (e.nbhd.diagram.op ⋙ coyoneda)
                (R.map h.unop).op).trans (Category.comp_id _).symm } }).op⟩

/-- The restriction map of the neighbourhoods along a map `X' → X` that is onto is an
isomorphism: `X'` and `X` have the same neighbourhoods in `Y`. -/
theorem isIso_restrictNbhdMap (hs : Function.Surjective j) : IsIso (e.restrictNbhdMap j hj) := by
  refine ⟨extendNbhdMap e j hj hs, ?_, ?_⟩
  · apply InducedCategory.hom_ext
    apply Quiver.Hom.unop_inj
    apply colimit.hom_ext
    intro U
    erw [colimit.ι_desc_assoc, colimit.ι_desc]
    exact (Category.comp_id _).symm
  · apply InducedCategory.hom_ext
    apply Quiver.Hom.unop_inj
    apply colimit.hom_ext
    intro U
    erw [colimit.ι_desc_assoc, colimit.ι_desc]
    exact (Category.comp_id _).symm

end Restrict

/-- A map `(f, f̂)` of manifolds with halation with `f` onto and `f̂` an isomorphism restricts the
halation, as soon as `f` followed by every embedding of the target is a smooth embedding: at
every representative of the halation of the target the source and the target have the same
neighbourhoods. -/
theorem isRestriction_of_isIso_right {A B : ManifoldWithHalation} (φ : A ⟶ B)
    [IsIso φ.hom.right]
    (hs : Function.Surjective ⇑(show C^∞⟮A.obj.left.I, A.obj.left.M;
      B.obj.left.I, B.obj.left.M⟯ from φ.hom.left))
    (hemb : ∀ (W : SmoothManifoldCat) (e : B.obj.left.InteriorEmbedding W),
      IsSmoothEmbedding A.obj.left.I W.I ∞ (e.toFun ∘
        ⇑(show C^∞⟮A.obj.left.I, A.obj.left.M; B.obj.left.I, B.obj.left.M⟯ from
          φ.hom.left))) :
    ManifoldWithHalation.IsRestriction φ := by
  intro W e β
  have h := hemb W e
  have hρ := isIso_restrictNbhdMap e φ.hom.left h hs
  let a : A.obj.right ≅ (e.restrict φ.hom.left h).nbhd :=
    asIso φ.hom.right ≪≫ (Under.forget _).mapIso β ≪≫
      (asIso (e.restrictNbhdMap φ.hom.left h)).symm
  have ha : a.hom = φ.hom.right ≫ β.hom.right ≫ inv (e.restrictNbhdMap φ.hom.left h) := rfl
  have h4 : A.obj.hom ≫ φ.hom.right ≫ β.hom.right =
      (e.restrict φ.hom.left h).toNbhd ≫ e.restrictNbhdMap φ.hom.left h :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ β.hom.right) (hom_square φ).symm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (ProManifold.ofFunctor.map φ.hom.left ≫ ·) (Under.w β.hom)).trans
            (toNbhd_restrictNbhdMap e φ.hom.left h).symm)))
  have hw : A.obj.hom ≫ a.hom = (e.restrict φ.hom.left h).toNbhd := by
    rw [ha]
    refine ((Category.assoc _ _ _).symm.trans ?_).trans
      ((congrArg (· ≫ inv (e.restrictNbhdMap φ.hom.left h)) h4).trans ?_)
    · exact (Category.assoc _ _ _).symm
    · exact (Category.assoc _ _ _).trans ((congrArg ((e.restrict φ.hom.left h).toNbhd ≫ ·)
        (IsIso.hom_inv_id (e.restrictNbhdMap φ.hom.left h))).trans (Category.comp_id _))
  refine ⟨h, Under.isoMk a hw, ?_⟩
  change φ.hom.right ≫ β.hom.right = a.hom ≫ e.restrictNbhdMap φ.hom.left h
  rw [ha]
  exact ((Category.assoc _ _ _).trans ((congrArg (φ.hom.right ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (β.hom.right ≫ ·)
      (IsIso.inv_hom_id (e.restrictNbhdMap φ.hom.left h))).trans (Category.comp_id _)))))).symm

/-- The diffeomorphism of an isomorphism of a manifold with itself in the category of
manifolds. -/
noncomputable def diffeomorphOfIso {X : SmoothManifoldCat} (g : X ≅ X) :
    Diffeomorph X.I X.I X.M X.M ∞ where
  toFun := (show C^∞⟮X.I, X.M; X.I, X.M⟯ from g.hom)
  invFun := (show C^∞⟮X.I, X.M; X.I, X.M⟯ from g.inv)
  left_inv x :=
    congrArg (fun f : X ⟶ X => (show C^∞⟮X.I, X.M; X.I, X.M⟯ from f) x) g.hom_inv_id
  right_inv x :=
    congrArg (fun f : X ⟶ X => (show C^∞⟮X.I, X.M; X.I, X.M⟯ from f) x) g.inv_hom_id
  contMDiff_toFun := (show C^∞⟮X.I, X.M; X.I, X.M⟯ from g.hom).2
  contMDiff_invFun := (show C^∞⟮X.I, X.M; X.I, X.M⟯ from g.inv).2

/-- Every isomorphism of a manifold with halation with itself restricts the halation. -/
theorem isRestriction_of_isIso {A : ManifoldWithHalation} (φ : A ⟶ A) [IsIso φ] :
    ManifoldWithHalation.IsRestriction φ := by
  let ψ : A.obj ≅ A.obj := (ObjectProperty.ι _).mapIso (asIso φ)
  let g : A.obj.left ≅ A.obj.left := (Comma.fst _ _).mapIso ψ
  have hr : IsIso φ.hom.right := (inferInstance : IsIso ((Comma.snd _ _).mapIso ψ).hom)
  refine isRestriction_of_isIso_right φ (diffeomorphOfIso g).surjective fun W e => ?_
  exact isSmoothEmbedding_comp_diffeomorph e.isSmoothEmbedding (diffeomorphOfIso g)

/-! ### Manifolds that are their own pro-manifold of neighbourhoods -/

section OpenImage

variable {X W : SmoothManifoldCat} (e : X.InteriorEmbedding W) (N : e.NbhdIndex)
  (s : e.nbhdDiagram.obj N ⟶ X)

/-- The map of the neighbourhoods of `X` in `W` to `X` given by a smooth map `s` from a
neighbourhood `N` of `X` to `X`: the class of `g : X → Z` goes to the class of `g ∘ s`. -/
noncomputable def nbhdRetraction : e.nbhd ⟶ ProManifold.of X :=
  ⟨(colimit.desc ((ProManifold.of X).diagram.op ⋙ coyoneda)
    { pt := e.nbhd.copresheaf
      ι := { app := fun _ => coyoneda.map s.op ≫
                colimit.ι (e.nbhd.diagram.op ⋙ coyoneda) (op N)
             naturality := fun _ _ _ => by ext; rfl } }).op⟩

/-- A manifold `X` which is a neighbourhood of itself in `W`, with a smooth inverse `s` of the
embedding defined on it, is its own pro-manifold of neighbourhoods: the inclusion of `X` into
its neighbourhoods is an isomorphism. -/
theorem isIso_toNbhd_of_inverse (hs : ∀ x, s.1 ((e.corestrict N).1 x) = x)
    (hs' : ∀ v : (e.nbhdDiagram.obj N).M, e.toFun (s.1 v) = v.1) : IsIso e.toNbhd := by
  refine ⟨nbhdRetraction e N s, ?_, ?_⟩
  · apply InducedCategory.hom_ext
    apply Quiver.Hom.unop_inj
    apply colimit.hom_ext
    intro U
    have h1 : e.corestrict N ≫ s = 𝟙 X := Subtype.ext (funext hs)
    erw [colimit.ι_desc_assoc, Category.assoc, colimit.ι_desc]
    erw [← Category.assoc, ← Functor.map_comp, ← op_comp, h1]
    rfl
  · apply InducedCategory.hom_ext
    apply Quiver.Hom.unop_inj
    apply colimit.hom_ext
    intro U
    have hle : N ≤ U.unop := fun v hv => by
      have := U.unop.2.1 ⟨s.1 ⟨v, hv⟩, rfl⟩
      rwa [hs' ⟨v, hv⟩] at this
    have h2 : s ≫ e.corestrict U.unop = e.nbhdDiagram.map (homOfLE hle) :=
      Subtype.ext (funext fun v => Subtype.ext (hs' v))
    erw [colimit.ι_desc_assoc, Category.assoc, colimit.ι_desc]
    erw [← Category.assoc, ← Functor.map_comp, ← op_comp, h2]
    exact (colimit.w (e.nbhd.diagram.op ⋙ coyoneda) (homOfLE hle).op).trans
      (Category.comp_id _).symm

end OpenImage

/-! ### A map of `Man_1` that is not an identity: the translation of the real line -/

/-- The real line as a neighbourhood of itself. -/
noncomputable def realTop : idReal.NbhdIndex :=
  ⟨⊤, by simp, by simp [ModelWithCorners.interior_eq_univ]⟩

/-- The inclusion of the real line, as a neighbourhood of itself, into the real line. -/
noncomputable def realTopIncl : real.ofOpens realTop.1 ⟶ real :=
  ⟨Subtype.val, contMDiff_subtype_val⟩

/-- The real line is its own pro-manifold of neighbourhoods in itself: the inclusion of the real
line into its neighbourhoods is an isomorphism. -/
instance isIso_toNbhd_idReal : IsIso idReal.toNbhd :=
  isIso_toNbhd_of_inverse idReal realTop realTopIncl (fun _ => rfl) (fun _ => rfl)

/-- The map of the neighbourhoods of the real line in itself induced by a smooth map `g` of the
real line: `g`, read through the isomorphism of the real line with its neighbourhoods. -/
noncomputable def lineNbhdMap (g : real ⟶ real) : idReal.nbhd ⟶ idReal.nbhd :=
  inv idReal.toNbhd ≫ ProManifold.ofFunctor.map g ≫ idReal.toNbhd

/-- The map of the neighbourhoods induced by `g` carries the inclusion of the real line into its
neighbourhoods to `g` followed by that inclusion. -/
theorem toNbhd_lineNbhdMap (g : real ⟶ real) :
    idReal.toNbhd ≫ lineNbhdMap g = ProManifold.ofFunctor.map g ≫ idReal.toNbhd :=
  IsIso.hom_inv_id_assoc idReal.toNbhd _

/-- Conjugation by an isomorphism respects composition. -/
theorem conj_comp {C : Type*} [Category C] {X Y : C} (t : X ⟶ Y) [IsIso t] (a b : X ⟶ X) :
    (inv t ≫ a ≫ t) ≫ inv t ≫ b ≫ t = inv t ≫ (a ≫ b) ≫ t := by
  simp

/-- Conjugation by an isomorphism respects the identity. -/
theorem conj_id {C : Type*} [Category C] {X Y : C} (t : X ⟶ Y) [IsIso t] :
    inv t ≫ 𝟙 X ≫ t = 𝟙 Y := by
  simp

/-- The maps of the neighbourhoods induced by smooth maps of the real line compose as the
smooth maps. -/
theorem lineNbhdMap_comp (g g' : real ⟶ real) :
    lineNbhdMap g ≫ lineNbhdMap g' = lineNbhdMap (g ≫ g') :=
  (conj_comp idReal.toNbhd (ProManifold.ofFunctor.map g) (ProManifold.ofFunctor.map g')).trans
    (congrArg (fun a => inv idReal.toNbhd ≫ a ≫ idReal.toNbhd)
      (ProManifold.ofFunctor.map_comp g g').symm)

/-- The map of the neighbourhoods induced by the identity of the real line is the identity. -/
theorem lineNbhdMap_id : lineNbhdMap (𝟙 real) = 𝟙 idReal.nbhd :=
  (congrArg (fun a => inv idReal.toNbhd ≫ a ≫ idReal.toNbhd)
    (ProManifold.ofFunctor.map_id real)).trans (conj_id idReal.toNbhd)

/-- The map of manifolds with halation of the real line, with its neighbourhoods in itself, over
a smooth map `g` of the real line. -/
noncomputable def lineHom (g : real ⟶ real) : realHalation ⟶ realHalation :=
  ⟨⟨g, lineNbhdMap g, (toNbhd_lineNbhdMap g).symm⟩⟩

/-- The map of manifolds under `lineHom g` is `g`. -/
theorem lineHom_left (g : real ⟶ real) : (lineHom g).hom.left = g :=
  rfl

/-- The map of pro-manifolds under `lineHom g` is the map of the neighbourhoods induced by
`g`. -/
theorem lineHom_right (g : real ⟶ real) : (lineHom g).hom.right = lineNbhdMap g :=
  rfl

/-- The map `lineHom` of the identity is the identity. -/
theorem lineHom_id : lineHom (𝟙 real) = 𝟙 realHalation :=
  hom_ext _ _ rfl lineNbhdMap_id

/-- The map of manifolds under a composite of maps of manifolds with halation is the composite
of the maps of manifolds. -/
theorem comp_left {A B C : ManifoldWithHalation} (φ : A ⟶ B) (ψ : B ⟶ C) :
    (φ ≫ ψ).hom.left = φ.hom.left ≫ ψ.hom.left :=
  rfl

/-- The map of pro-manifolds under a composite of maps of manifolds with halation is the
composite of the maps of pro-manifolds. -/
theorem comp_right {A B C : ManifoldWithHalation} (φ : A ⟶ B) (ψ : B ⟶ C) :
    (φ ≫ ψ).hom.right = φ.hom.right ≫ ψ.hom.right :=
  rfl

/-- The maps `lineHom g` compose as the maps `g`. -/
theorem lineHom_comp (g g' : real ⟶ real) : lineHom g ≫ lineHom g' = lineHom (g ≫ g') :=
  hom_ext _ _ ((comp_left _ _).trans (lineHom_left (g ≫ g')).symm)
    ((comp_right _ _).trans (lineNbhdMap_comp g g'))

/-- The isomorphism of the real line, with its neighbourhoods in itself, over a diffeomorphism
of the real line. -/
noncomputable def lineIso (g : real ≅ real) : realHalation ≅ realHalation where
  hom := lineHom g.hom
  inv := lineHom g.inv
  hom_inv_id := by rw [lineHom_comp, g.hom_inv_id, lineHom_id]
  inv_hom_id := by rw [lineHom_comp, g.inv_hom_id, lineHom_id]

/-- The isomorphism of the real line in `Man_1` over a diffeomorphism of the real line. -/
noncomputable def lineAut (g : real ≅ real) : realObj ≅ realObj :=
  WideSubcategory.isoMk ((ObjectProperty.fullyFaithfulι _).preimageIso (lineIso g))
    (isRestriction_of_isIso (lineIso g).hom) (isRestriction_of_isIso (lineIso g).inv)

/-- The map of manifolds under the isomorphism of `Man_1` over a diffeomorphism `g` of the real
line is `g`. -/
theorem lineAut_hom_left (g : real ≅ real) : (lineAut g).hom.hom.hom.hom.left = g.hom :=
  rfl

/-- The map of pro-manifolds under the isomorphism of `Man_1` over a diffeomorphism `g` of the
real line carries the inclusion of the real line into its neighbourhoods to `g` followed by
that inclusion: it is the map of the neighbourhoods induced by `g`. -/
theorem toNbhd_lineAut_hom_right (g : real ≅ real) :
    idReal.toNbhd ≫ (lineAut g).hom.hom.hom.hom.right =
      ProManifold.ofFunctor.map g.hom ≫ idReal.toNbhd :=
  toNbhd_lineNbhdMap g.hom

/-- The translation `x ↦ x + 1` of the real line, a diffeomorphism. -/
noncomputable def shift : real ≅ real where
  hom := ⟨fun x : ℝ => x + 1, (contDiff_id.add contDiff_const).contMDiff⟩
  inv := ⟨fun x : ℝ => x - 1, (contDiff_id.sub contDiff_const).contMDiff⟩
  hom_inv_id := ContMDiffMap.ext fun x => add_sub_cancel_right (x : ℝ) 1
  inv_hom_id := ContMDiffMap.ext fun x => sub_add_cancel (x : ℝ) 1

/-- The translation of the real line is a map of `Man_1` from the real line to itself that is
not the identity: the maps of `Man_d` of a non-empty manifold are not only the identities. -/
theorem lineAut_shift_hom_ne_id : (lineAut shift).hom ≠ 𝟙 realObj := by
  intro h
  have h1 : (lineAut shift).hom.hom.hom.hom.left =
      (𝟙 realObj : realObj ⟶ realObj).hom.hom.hom.left :=
    congrArg (fun φ : realObj ⟶ realObj => φ.hom.hom.hom.left) h
  rw [lineAut_hom_left, id_left] at h1
  have h2 : (0 : ℝ) + 1 = 0 :=
    congrArg (fun f : real ⟶ real =>
      (show C^∞⟮real.I, real.M; real.I, real.M⟯ from f) (0 : ℝ)) h1
  norm_num at h2

/-- The map of pro-manifolds under the translation of the real line, as a map of `Man_1`, is
not the identity either: it carries the class of the identity of the real line to the class of
the translation. -/
theorem lineAut_shift_hom_right_ne_id :
    (lineAut shift).hom.hom.hom.hom.right ≠ 𝟙 idReal.nbhd := by
  intro h
  have h1 : ProManifold.ofFunctor.map shift.hom ≫ idReal.toNbhd =
      𝟙 (ProManifold.of real) ≫ idReal.toNbhd :=
    (toNbhd_lineAut_hom_right shift).symm.trans
      ((congrArg (idReal.toNbhd ≫ ·) h).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  have h2 : ProManifold.ofFunctor.map shift.hom = 𝟙 (ProManifold.of real) :=
    (cancel_mono idReal.toNbhd).1 h1
  have h3 : HalationChecks.constGerm real (shift.hom ≫ 𝟙 real) =
      HalationChecks.constGerm real (𝟙 real) :=
    (ofFunctor_map_app shift.hom real (𝟙 real)).symm.trans
      (congrArg (fun φ : ProManifold.of real ⟶ ProManifold.of real =>
        φ.hom.unop.app real (HalationChecks.constGerm real (𝟙 real))) h2)
  have h4 : shift.hom ≫ 𝟙 real = 𝟙 real :=
    (HalationChecks.constGerm_bijective real real).1 h3
  have h5 : (0 : ℝ) + 1 = 0 :=
    congrArg (fun f : real ⟶ real =>
      (show C^∞⟮real.I, real.M; real.I, real.M⟯ from f) (0 : ℝ)) h4
  norm_num at h5

/-! ### Open subsets of a manifold with a trivial halation -/

section Opens

variable {E E' H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ E' G} {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]

/-- The restriction of a chart of the maximal atlas to an open subset is a chart of the maximal
atlas of the open subset. -/
theorem subtypeRestr_mem_maximalAtlas [IsManifold I ∞ M] (U : Opens M) (hU : Nonempty U)
    {c : OpenPartialHomeomorph M H} (hc : c ∈ IsManifold.maximalAtlas I ∞ M) :
    c.subtypeRestr hU ∈ IsManifold.maximalAtlas I ∞ U := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  have h1 := contMDiffOn_of_mem_maximalAtlas hc
  have h2 := contMDiffOn_symm_of_mem_maximalAtlas hc
  constructor
  · rw [c.subtypeRestr_coe hU, c.subtypeRestr_source hU]
    exact h1.comp contMDiff_subtype_val.contMDiffOn fun y hy => hy
  · intro y hy
    refine (ContMDiffWithinAt.subtypeVal_comp_iff U _ _ y).mp ?_
    exact ((h2 y (c.subtypeRestr_target_subset hU hy)).mono
      (c.subtypeRestr_target_subset hU)).congr
        (fun z hz => c.subtypeRestr_symm_apply hU hz) (c.subtypeRestr_symm_apply hU hy)

/-- A smooth embedding restricted to an open subset is a smooth embedding. -/
theorem isSmoothEmbedding_comp_subtype_val [IsManifold I ∞ M] {f : M → N}
    (hf : IsSmoothEmbedding I J ∞ f) (U : Opens M) :
    IsSmoothEmbedding I J ∞ (f ∘ (Subtype.val : U → M)) := by
  obtain ⟨⟨F, _, _, hF⟩, hemb⟩ := hf
  refine ⟨⟨F, inferInstance, inferInstance, fun x => ?_⟩, hemb.comp .subtypeVal⟩
  have h := hF x
  have hU : Nonempty U := ⟨x⟩
  refine IsImmersionAtOfComplement.mk_of_charts h.equiv (h.domChart.subtypeRestr hU) h.codChart
    ?_ h.mem_codChart_source (subtypeRestr_mem_maximalAtlas U hU h.domChart_mem_maximalAtlas)
    h.codChart_mem_maximalAtlas ?_ ?_
  · rw [h.domChart.subtypeRestr_source hU]
    exact h.mem_domChart_source
  · rw [h.domChart.subtypeRestr_source hU]
    exact fun y hy => h.source_subset_preimage_source hy
  · intro z hz
    rw [OpenPartialHomeomorph.extend_target] at hz
    have hz1 : I.symm z ∈ (h.domChart.subtypeRestr hU).target := hz.1
    have hz' : z ∈ (h.domChart.extend I).target := by
      rw [OpenPartialHomeomorph.extend_target]
      exact ⟨h.domChart.subtypeRestr_target_subset hU hz1, hz.2⟩
    have key := h.writtenInCharts hz'
    have hval : ((h.domChart.subtypeRestr hU).symm (I.symm z) : M) = h.domChart.symm (I.symm z) :=
      h.domChart.subtypeRestr_symm_apply hU hz1
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe_symm] at key ⊢
    rw [hval]
    exact key

end Opens

/-- When the inclusion of `X` into its neighbourhoods in `W` is an isomorphism, restriction to
`X` is a bijection from the classes of smooth maps on neighbourhoods of `X` to the smooth maps
on `X`. -/
theorem bijective_toNbhd_app {X W : SmoothManifoldCat} (e : X.InteriorEmbedding W)
    [IsIso e.toNbhd] (Z : SmoothManifoldCat) :
    Function.Bijective (e.toNbhd.hom.unop.app Z) := by
  have h1 : e.toNbhd ≫ inv e.toNbhd = 𝟙 _ := IsIso.hom_inv_id _
  have h2 : inv e.toNbhd ≫ e.toNbhd = 𝟙 _ := IsIso.inv_hom_id _
  refine ⟨Function.LeftInverse.injective (g := (inv e.toNbhd).hom.unop.app Z) fun x => ?_,
    Function.RightInverse.surjective (g := (inv e.toNbhd).hom.unop.app Z) fun y => ?_⟩
  · exact congrArg (fun φ : e.nbhd ⟶ e.nbhd => φ.hom.unop.app Z x) h2
  · exact congrArg (fun φ : ProManifold.of X ⟶ ProManifold.of X => φ.hom.unop.app Z y) h1

/-- When the inclusion of `X` into its neighbourhoods in `W` is an isomorphism, `X` is open in
`W`: some neighbourhood `V` of `X` has a smooth map `r : V → X` which is inverse to the
embedding `X → V`. -/
theorem exists_inverse_of_isIso_toNbhd {X W : SmoothManifoldCat} (e : X.InteriorEmbedding W)
    [IsIso e.toNbhd] :
    ∃ (V : e.NbhdIndex) (r : e.nbhdDiagram.obj V ⟶ X),
      (∀ x, r.1 ((e.corestrict V).1 x) = x) ∧
        ∀ v : (e.nbhdDiagram.obj V).M, e.toFun (r.1 v) = v.1 := by
  obtain ⟨s, hs⟩ := (bijective_toNbhd_app e X).2 (HalationChecks.constGerm X (𝟙 X))
  obtain ⟨V, r, rfl⟩ := HalationChecks.exists_germ_eq e s
  rw [HalationChecks.toNbhd_germ] at hs
  have hr : e.corestrict V ≫ r = 𝟙 X := (HalationChecks.constGerm_bijective X X).1 hs
  have h2 : HalationChecks.germ e V (𝟙 (e.nbhdDiagram.obj V)) =
      HalationChecks.germ e V (r ≫ e.corestrict V) := by
    have heq : e.corestrict V ≫ 𝟙 (e.nbhdDiagram.obj V) =
        e.corestrict V ≫ r ≫ e.corestrict V :=
      (Category.comp_id _).trans ((Category.id_comp _).symm.trans
        ((congrArg (· ≫ e.corestrict V) hr.symm).trans (Category.assoc _ _ _)))
    exact (bijective_toNbhd_app e _).1 ((HalationChecks.toNbhd_germ e V (𝟙 _)).trans
      ((congrArg (HalationChecks.constGerm X) heq).trans
        (HalationChecks.toNbhd_germ e V (r ≫ e.corestrict V)).symm))
  obtain ⟨V', a, b, hab⟩ := (HalationChecks.germ_eq_germ_iff e _ _).1 h2
  refine ⟨V', e.nbhdDiagram.map b ≫ r, fun x => ?_, fun v => ?_⟩
  · exact congrArg (fun f : X ⟶ X => f.1 x) hr
  · exact (congrArg (fun f : e.nbhdDiagram.obj V' ⟶ e.nbhdDiagram.obj V => (f.1 v).1) hab).symm

/-- When `X` is its own pro-manifold of neighbourhoods in `W`, so is every open subset `U` of
`X`: the image of `U` is open in `W`, and the inverse of the embedding of `X` restricts to
it. -/
theorem isIso_toNbhd_restrict_ofOpensIncl {X W : SmoothManifoldCat} (e : X.InteriorEmbedding W)
    [IsIso e.toNbhd] (U : Opens X.M)
    (h : IsSmoothEmbedding X.I W.I ∞ (e.toFun ∘ (Subtype.val : U → X.M))) :
    IsIso (e.restrict (HalationChecks.ofOpensIncl X U) h).toNbhd := by
  obtain ⟨V, r, hr1, hr2⟩ := exists_inverse_of_isIso_toNbhd e
  let := (W.ofOpens V.1).chartedSpace
  have := (W.ofOpens V.1).isManifold
  have hcont : Continuous r.1 := r.2.continuous
  let N : (e.restrict (HalationChecks.ofOpensIncl X U) h).NbhdIndex :=
    ⟨⟨Subtype.val '' (r.1 ⁻¹' (U : Set X.M)),
      V.1.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage hcont)⟩,
      fun _ ⟨u, hu⟩ => hu ▸ ⟨(e.corestrict V).1 u.1,
        show r.1 ((e.corestrict V).1 u.1) ∈ (U : Set X.M) from (hr1 u.1).symm ▸ u.2, rfl⟩,
      by rintro _ ⟨v, -, rfl⟩; exact V.2.2 v.2⟩
  have memV : ∀ p : W.M, p ∈ (N.1 : Set W.M) → p ∈ (V.1 : Set W.M) := by
    rintro _ ⟨v, -, rfl⟩; exact v.2
  have memU : ∀ (p : W.M) (hp : p ∈ (N.1 : Set W.M)),
      r.1 ⟨p, memV p hp⟩ ∈ (U : Set X.M) := by
    rintro _ ⟨v, hv, rfl⟩; exact hv
  have hNV : N.1 ≤ V.1 := fun p hp => memV p hp
  let s : W.ofOpens N.1 ⟶ X.ofOpens U :=
    ⟨fun p => ⟨r.1 ⟨p.1, memV p.1 p.2⟩, memU p.1 p.2⟩,
      (ContMDiff.subtypeVal_comp_iff (I := W.I) (I' := X.I) U _).mp
        (r.2.comp (contMDiff_inclusion (I := W.I) hNV))⟩
  exact isIso_toNbhd_of_inverse _ N s (fun u => Subtype.ext (hr1 u.1))
    (fun p => hr2 ⟨p.1, memV p.1 p.2⟩)

section OpensHom

variable {X Y : SmoothManifoldCat} (e₀ : X.InteriorEmbedding Y) (U : Opens X.M)

/-- An open subset `U` of `X`, embedded into the interior of `Y` by the embedding of `X`. -/
noncomputable def opensEmbedding : (X.ofOpens U).InteriorEmbedding Y :=
  e₀.restrict (HalationChecks.ofOpensIncl X U)
    (isSmoothEmbedding_comp_subtype_val e₀.isSmoothEmbedding U)

/-- The map of manifolds with halation from an open subset `U` of `X` to `X`, both with their
neighbourhoods in `Y`: the inclusion, with the restriction map of the neighbourhoods. -/
noncomputable def opensHom : ofEmbedding (opensEmbedding e₀ U) ⟶ ofEmbedding e₀ :=
  ⟨⟨HalationChecks.ofOpensIncl X U, e₀.restrictNbhdMap (HalationChecks.ofOpensIncl X U)
      (isSmoothEmbedding_comp_subtype_val e₀.isSmoothEmbedding U),
    (toNbhd_restrictNbhdMap e₀ (HalationChecks.ofOpensIncl X U)
      (isSmoothEmbedding_comp_subtype_val e₀.isSmoothEmbedding U)).symm⟩⟩

/-- The inclusion of an open subset `U` of `X` into `X` restricts the halation, when `X` is its
own pro-manifold of neighbourhoods: at every representative `X ⊆ W` of the halation of `X` the
image of `U` is open in `W`, so `U` is its own pro-manifold of neighbourhoods in `W`. -/
theorem isRestriction_opensHom [IsIso e₀.toNbhd] :
    ManifoldWithHalation.IsRestriction (opensHom e₀ U) := by
  intro W e β
  change X.InteriorEmbedding W at e
  change Under.mk e₀.toNbhd ≅ Under.mk e.toNbhd at β
  have hβ : IsIso β.hom.right := (inferInstance : IsIso ((Under.forget _).mapIso β).hom)
  have hw : e₀.toNbhd ≫ β.hom.right = e.toNbhd := Under.w β.hom
  have he : IsIso e.toNbhd := hw ▸ @IsIso.comp_isIso _ _ _ _ _ e₀.toNbhd β.hom.right _ hβ
  have h₀ := isSmoothEmbedding_comp_subtype_val e₀.isSmoothEmbedding U
  have h := isSmoothEmbedding_comp_subtype_val e.isSmoothEmbedding U
  have hJ₀ := isIso_toNbhd_restrict_ofOpensIncl e₀ U h₀
  have hJ := isIso_toNbhd_restrict_ofOpensIncl e U h
  have n₀ := toNbhd_restrictNbhdMap e₀ (HalationChecks.ofOpensIncl X U) h₀
  have n := toNbhd_restrictNbhdMap e (HalationChecks.ofOpensIncl X U) h
  let a : (e₀.restrict (HalationChecks.ofOpensIncl X U) h₀).nbhd ≅
      (e.restrict (HalationChecks.ofOpensIncl X U) h).nbhd :=
    (asIso (e₀.restrict (HalationChecks.ofOpensIncl X U) h₀).toNbhd).symm ≪≫
      asIso (e.restrict (HalationChecks.ofOpensIncl X U) h).toNbhd
  have ha : a.hom = inv (e₀.restrict (HalationChecks.ofOpensIncl X U) h₀).toNbhd ≫
      (e.restrict (HalationChecks.ofOpensIncl X U) h).toNbhd := rfl
  have hwa : (e₀.restrict (HalationChecks.ofOpensIncl X U) h₀).toNbhd ≫ a.hom =
      (e.restrict (HalationChecks.ofOpensIncl X U) h).toNbhd := by
    rw [ha]
    exact IsIso.hom_inv_id_assoc _ _
  refine ⟨h, Under.isoMk a hwa, ?_⟩
  change e₀.restrictNbhdMap (HalationChecks.ofOpensIncl X U) h₀ ≫ β.hom.right =
    a.hom ≫ e.restrictNbhdMap (HalationChecks.ofOpensIncl X U) h
  refine (cancel_epi (e₀.restrict (HalationChecks.ofOpensIncl X U) h₀).toNbhd).1 ?_
  have l1 : (e₀.restrict (HalationChecks.ofOpensIncl X U) h₀).toNbhd ≫
      e₀.restrictNbhdMap (HalationChecks.ofOpensIncl X U) h₀ ≫ β.hom.right =
      ProManifold.ofFunctor.map (HalationChecks.ofOpensIncl X U) ≫ e.toNbhd :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β.hom.right) n₀).trans
      ((Category.assoc _ _ _).trans
        (congrArg (ProManifold.ofFunctor.map (HalationChecks.ofOpensIncl X U) ≫ ·) hw)))
  have l2 : (e₀.restrict (HalationChecks.ofOpensIncl X U) h₀).toNbhd ≫
      a.hom ≫ e.restrictNbhdMap (HalationChecks.ofOpensIncl X U) h =
      ProManifold.ofFunctor.map (HalationChecks.ofOpensIncl X U) ≫ e.toNbhd :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ e.restrictNbhdMap (HalationChecks.ofOpensIncl X U) h) hwa).trans n)
  exact l1.trans l2.symm

end OpensHom

/-! ### The inclusion of an interval into the real line as a map of `Man_1` -/

/-- The open unit interval, as an open subset of the real line. -/
noncomputable def openInterval : Opens real.M := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- The open unit interval with its neighbourhoods in the real line, as a `1`-dimensional
manifold with halation. -/
noncomputable def intervalObj : ManifoldWithHalationOfDim 1 :=
  ⟨⟨ofEmbedding (opensEmbedding idReal openInterval), Module.finrank_self ℝ⟩⟩

/-- The inclusion of the open unit interval into the real line, as a map of `Man_1`. -/
noncomputable def intervalToReal : intervalObj ⟶ realObj :=
  ⟨⟨opensHom idReal openInterval⟩, isRestriction_opensHom idReal openInterval⟩

/-- The map of manifolds under the map of `Man_1` from the open unit interval to the real line
is the inclusion. -/
theorem intervalToReal_left_apply (x : openInterval) :
    (show C^∞⟮(real.ofOpens openInterval).I, (real.ofOpens openInterval).M;
      real.I, real.M⟯ from intervalToReal.hom.hom.hom.left) x = (x : ℝ) :=
  rfl

/-- The map of pro-manifolds under the map of `Man_1` from the open unit interval to the real
line is the restriction map of the neighbourhoods. -/
theorem intervalToReal_right : intervalToReal.hom.hom.hom.right =
    idReal.restrictNbhdMap (HalationChecks.ofOpensIncl real openInterval)
      (isSmoothEmbedding_comp_subtype_val idReal.isSmoothEmbedding openInterval) :=
  rfl

/-- The open unit interval has a point. -/
theorem nonempty_intervalObj : Nonempty intervalObj.toManifoldWithHalation.manifold.M :=
  ⟨⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩⟩

/-- The inclusion of the open unit interval into the real line is a map of `Man_1` from a
manifold with a point that is not onto: the maps of `Man_d` are not only the isomorphisms and
the maps from the empty manifold. -/
theorem not_surjective_intervalToReal :
    ¬ Function.Surjective ⇑(show C^∞⟮(real.ofOpens openInterval).I,
      (real.ofOpens openInterval).M; real.I, real.M⟯ from intervalToReal.hom.hom.hom.left) := by
  intro h
  obtain ⟨x, hx⟩ := h (2 : ℝ)
  have h2 : (x : ℝ) = 2 := hx
  have h1 : (x : ℝ) < 1 := x.2.2
  linarith

/-- The inclusion of the open unit interval into the real line is not an isomorphism of
`Man_1`. -/
theorem not_isIso_intervalToReal : ¬ IsIso intervalToReal := by
  intro h
  apply not_surjective_intervalToReal
  intro y
  refine ⟨(show C^∞⟮real.I, real.M; (real.ofOpens openInterval).I,
    (real.ofOpens openInterval).M⟯ from (inv intervalToReal).hom.hom.hom.left) y, ?_⟩
  have h1 : inv intervalToReal ≫ intervalToReal = 𝟙 realObj := IsIso.inv_hom_id _
  exact congrArg (fun φ : realObj ⟶ realObj =>
    (show C^∞⟮real.I, real.M; real.I, real.M⟯ from φ.hom.hom.hom.left) y) h1

/-! ### The halation separates the points of the manifold -/

section Separation

variable {X W : SmoothManifoldCat} (e : X.InteriorEmbedding W) (N : e.NbhdIndex)

/-- The map of the neighbourhoods of `X` in `W` to a manifold `Z` given by a smooth map `s` from
a neighbourhood `N` of `X` to `Z`: the class of `g : Z → Z'` goes to the class of `g ∘ s`. -/
noncomputable def nbhdToManifold {Z : SmoothManifoldCat} (s : e.nbhdDiagram.obj N ⟶ Z) :
    e.nbhd ⟶ ProManifold.of Z :=
  ⟨(colimit.desc ((ProManifold.of Z).diagram.op ⋙ coyoneda)
    { pt := e.nbhd.copresheaf
      ι := { app := fun _ => coyoneda.map s.op ≫
                colimit.ι (e.nbhd.diagram.op ⋙ coyoneda) (op N)
             naturality := fun _ _ _ => by ext; rfl } }).op⟩

/-- A smooth map `s` from a neighbourhood of `X` to `Z`, restricted along the inclusion of `X`
into its neighbourhoods, is the restriction of `s` to `X`. -/
theorem toNbhd_nbhdToManifold {Z : SmoothManifoldCat} (s : e.nbhdDiagram.obj N ⟶ Z) :
    e.toNbhd ≫ nbhdToManifold e N s = ProManifold.ofFunctor.map (e.corestrict N ≫ s) := by
  apply InducedCategory.hom_ext
  apply Quiver.Hom.unop_inj
  apply colimit.hom_ext
  intro U
  erw [colimit.ι_desc_assoc, Category.assoc, colimit.ι_desc]
  erw [colimit.ι_desc]
  erw [← Category.assoc, ← Functor.map_comp, ← op_comp]
  rfl

end Separation

/-- A halation of `X` separates the points of `X`: for points `x ≠ y` of `X` some map of the
pro-manifold to a manifold restricts along the halation to a smooth map with different values
at `x` and `y`. -/
theorem exists_map_ne_of_isHalationOfDim {X : SmoothManifoldCat} {P : ProManifold}
    (f : ProManifold.of X ⟶ P) {n : ℕ} (hf : ProManifold.IsHalationOfDim f n) {x y : X.M}
    (hxy : x ≠ y) :
    ∃ (Z : SmoothManifoldCat) (g : P ⟶ ProManifold.of Z) (k : X ⟶ Z),
      f ≫ g = ProManifold.ofFunctor.map k ∧ k.1 x ≠ k.1 y := by
  obtain ⟨Y, e, -, ⟨φ⟩⟩ := hf
  obtain ⟨U⟩ := IsCofiltered.nonempty (C := e.NbhdIndex)
  refine ⟨e.nbhdDiagram.obj U, φ.hom.right ≫ nbhdToManifold e U (𝟙 _), e.corestrict U, ?_, ?_⟩
  · have hw : f ≫ φ.hom.right = e.toNbhd := Under.w φ.hom
    rw [← Category.assoc, hw, toNbhd_nbhdToManifold]
    exact congrArg _ (Category.comp_id _)
  · intro h
    exact hxy (e.isSmoothEmbedding.isEmbedding.injective (congrArg Subtype.val h))

/-- The halation of a manifold with halation separates the points of the manifold: for points
`x ≠ y` some map of the pro-manifold to a manifold restricts along the halation to a smooth map
with different values at `x` and `y`. -/
theorem exists_map_ne (A : ManifoldWithHalation) {x y : A.manifold.M} (hxy : x ≠ y) :
    ∃ (Z : SmoothManifoldCat) (g : A.proManifold ⟶ ProManifold.of Z) (k : A.manifold ⟶ Z),
      A.halation ≫ g = ProManifold.ofFunctor.map k ∧ k.1 x ≠ k.1 y := by
  obtain ⟨n, hn⟩ := A.property
  exact exists_map_ne_of_isHalationOfDim A.obj.hom hn hxy

/-- Smooth maps that induce the same map of pro-manifolds are equal. -/
theorem ofFunctor_map_injective {M Z : SmoothManifoldCat} {k k' : M ⟶ Z}
    (h : ProManifold.ofFunctor.map k = ProManifold.ofFunctor.map k') : k = k' := by
  have h1 := ofFunctor_map_app k Z (𝟙 Z)
  have h2 := ofFunctor_map_app k' Z (𝟙 Z)
  rw [h] at h1
  have h3 := (HalationChecks.constGerm_bijective M Z).1 (h1.symm.trans h2)
  exact (Category.comp_id k).symm.trans (h3.trans (Category.comp_id k'))

/-- A smooth map `k` of the real line whose map of pro-manifolds factors through that of the
constant map at `0` takes the same value at `0` and at `1`. -/
theorem eq_of_ofFunctor_map_constZero_comp {Z : SmoothManifoldCat}
    (h : ProManifold.of real ⟶ ProManifold.of Z) (k : real ⟶ Z)
    (hk : ProManifold.ofFunctor.map constZero ≫ h = ProManifold.ofFunctor.map k) :
    k.1 (0 : ℝ) = k.1 (1 : ℝ) := by
  obtain ⟨k', hk'⟩ := (HalationChecks.constGerm_bijective real Z).2
    (h.hom.unop.app Z (HalationChecks.constGerm Z (𝟙 Z)))
  have h1 : (ProManifold.ofFunctor.map constZero).hom.unop.app Z
      (h.hom.unop.app Z (HalationChecks.constGerm Z (𝟙 Z))) =
      (ProManifold.ofFunctor.map k).hom.unop.app Z (HalationChecks.constGerm Z (𝟙 Z)) :=
    congrArg (fun m : ProManifold.of real ⟶ ProManifold.of Z =>
      m.hom.unop.app Z (HalationChecks.constGerm Z (𝟙 Z))) hk
  rw [← hk'] at h1
  have h2 : constZero ≫ k' = k ≫ 𝟙 Z := (HalationChecks.constGerm_bijective real Z).1
    ((ofFunctor_map_app constZero Z k').symm.trans (h1.trans (ofFunctor_map_app k Z (𝟙 Z))))
  have h3 : ∀ x : ℝ, k'.1 (0 : ℝ) = k.1 x := fun x => congrArg (fun m : real ⟶ Z => m.1 x) h2
  exact (h3 0).symm.trans (h3 1)

/-- The real line with the pro-manifold of its neighbourhoods in itself is no manifold with
halation under the arrow that the constant map at `0` induces: an isomorphism of the
pro-manifold with the neighbourhoods of an embedding is not enough, it has to carry the arrow to
the inclusion. -/
theorem not_exists_halation_eq_constZero :
    ¬ ∃ A : ManifoldWithHalation,
      (⟨A.manifold, A.proManifold, A.halation⟩ : Comma ProManifold.ofFunctor (𝟭 ProManifold)) =
        ⟨real, idReal.nbhd, ProManifold.ofFunctor.map constZero ≫ idReal.toNbhd⟩ := by
  rintro ⟨⟨C, n, hn⟩, hC⟩
  have hC' : C = ⟨real, idReal.nbhd, ProManifold.ofFunctor.map constZero ≫ idReal.toNbhd⟩ := hC
  subst hC'
  obtain ⟨Z, g, k, hk, hne⟩ := exists_map_ne_of_isHalationOfDim _ hn
    (x := (0 : ℝ)) (y := (1 : ℝ)) (by norm_num)
  exact hne (eq_of_ofFunctor_map_constZero_comp (idReal.toNbhd ≫ g) k
    ((Category.assoc _ _ _).symm.trans hk))

/-! ### The dimension of the halation -/

/-- The halation of a manifold with halation can have a larger dimension than the manifold: the
point, of dimension `0`, with the germ of the real line at the origin, of dimension `1`. -/
theorem exists_finrank_lt_isHalationOfDim :
    ∃ (A : ManifoldWithHalation) (n : ℕ), Nonempty A.manifold.M ∧
      finrank ℝ A.manifold.E < n ∧ ProManifold.IsHalationOfDim A.halation n :=
  ⟨originHalation, 1, ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩,
    by
      have h : finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := by simp
      exact h.trans_lt Nat.zero_lt_one,
    HalationChecks.line, HalationChecks.origin, HalationChecks.dim_origin, ⟨Iso.refl _⟩⟩

/-- The halation of the point with the germ of the real line at the origin is not a halation of
the dimension of the point. -/
theorem not_isHalationOfDim_originHalation_zero :
    ¬ ProManifold.IsHalationOfDim originHalation.halation 0 :=
  HalationChecks.not_isHalationOfDim_origin_zero

/-! ### Maps of germs in the real line induced by smooth maps of the real line -/

/-- Two maps of pro-manifolds into the neighbourhoods of an embedding are equal when they agree
on the class of every smooth map defined on a neighbourhood. -/
theorem hom_nbhd_ext {X Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y) {P : ProManifold}
    (φ ψ : P ⟶ e.nbhd)
    (h : ∀ (U : e.NbhdIndex) (Z : SmoothManifoldCat) (g : e.nbhdDiagram.obj U ⟶ Z),
      φ.hom.unop.app Z (HalationChecks.germ e U g) =
        ψ.hom.unop.app Z (HalationChecks.germ e U g)) :
    φ = ψ := by
  apply InducedCategory.hom_ext
  apply Quiver.Hom.unop_inj
  ext Z s
  obtain ⟨U, g, rfl⟩ := HalationChecks.exists_germ_eq e s
  exact h U Z g

section GermMap

variable {X : SmoothManifoldCat} (e : X.InteriorEmbedding HalationChecks.line) (f : X ⟶ X)
  (G : HalationChecks.line ⟶ HalationChecks.line)

/-- The preimage under `G` of a neighbourhood of `X` in the real line, for a smooth map `G` of
the real line that restricts to the map `f` of `X`: a neighbourhood of `X`. -/
noncomputable def preimageNbhd (hG : ∀ x, G.1 (e.toFun x) = e.toFun (f.1 x)) (U : e.NbhdIndex) :
    e.NbhdIndex :=
  ⟨⟨G.1 ⁻¹' (U.1 : Set ℝ), U.1.isOpen.preimage G.2.continuous⟩,
    by
      rintro _ ⟨x, rfl⟩
      show G.1 (e.toFun x) ∈ (U.1 : Set ℝ)
      rw [hG]
      exact U.2.1 ⟨f.1 x, rfl⟩,
    by simp [ModelWithCorners.interior_eq_univ]⟩

/-- The map `G` from the preimage of a neighbourhood `U` of `X` to `U`. -/
noncomputable def restrictNbhd (hG : ∀ x, G.1 (e.toFun x) = e.toFun (f.1 x)) (U : e.NbhdIndex) :
    HalationChecks.line.ofOpens (preimageNbhd e f G hG U).1 ⟶ HalationChecks.line.ofOpens U.1 :=
  ⟨fun v => ⟨G.1 v.1, v.2⟩,
    (ContMDiff.subtypeVal_comp_iff (I := HalationChecks.line.I) (I' := HalationChecks.line.I)
      U.1 _).mp (G.2.comp contMDiff_subtype_val)⟩

/-- The map of the neighbourhoods of `X` in the real line induced by a smooth map `G` of the
real line that restricts to the map `f` of `X`: the class of `g : U → Z` goes to the class of
`g ∘ G` on the preimage of `U`. -/
noncomputable def inducedNbhdMap (hG : ∀ x, G.1 (e.toFun x) = e.toFun (f.1 x)) :
    e.nbhd ⟶ e.nbhd :=
  ⟨(colimit.desc (e.nbhd.diagram.op ⋙ coyoneda)
    { pt := e.nbhd.copresheaf
      ι := { app := fun U => coyoneda.map (restrictNbhd e f G hG U.unop).op ≫
                colimit.ι (e.nbhd.diagram.op ⋙ coyoneda) (op (preimageNbhd e f G hG U.unop))
             naturality := fun U V h => by
               have hVU : @LE.le e.NbhdIndex _ V.unop U.unop :=
                 @leOfHom e.NbhdIndex _ V.unop U.unop h.unop
               have hle : preimageNbhd e f G hG V.unop ≤ preimageNbhd e f G hG U.unop :=
                 fun x hx => hVU hx
               have hc : (e.nbhd.diagram.op ⋙ coyoneda).map h ≫
                   coyoneda.map (restrictNbhd e f G hG V.unop).op =
                   coyoneda.map (restrictNbhd e f G hG U.unop).op ≫
                     (e.nbhd.diagram.op ⋙ coyoneda).map (homOfLE hle).op := by
                 ext Z g
                 rfl
               exact ((Category.assoc _ _ _).symm.trans
                 ((congrArg (· ≫ colimit.ι (e.nbhd.diagram.op ⋙ coyoneda)
                     (op (preimageNbhd e f G hG V.unop))) hc).trans
                   ((Category.assoc _ _ _).trans
                     (congrArg (coyoneda.map (restrictNbhd e f G hG U.unop).op ≫ ·)
                       (colimit.w (e.nbhd.diagram.op ⋙ coyoneda) (homOfLE hle).op))))).trans
                 (Category.comp_id _).symm } }).op⟩

/-- The map of the neighbourhoods induced by `G` carries the class of `g : U → Z` to the class
of `g ∘ G` on the preimage of `U`. -/
theorem inducedNbhdMap_germ (hG : ∀ x, G.1 (e.toFun x) = e.toFun (f.1 x)) (U : e.NbhdIndex)
    {Z : SmoothManifoldCat} (g : e.nbhdDiagram.obj U ⟶ Z) :
    (inducedNbhdMap e f G hG).hom.unop.app Z (HalationChecks.germ e U g) =
      HalationChecks.germ e (preimageNbhd e f G hG U) (restrictNbhd e f G hG U ≫ g) := by
  have h : colimit.ι (e.nbhd.diagram.op ⋙ coyoneda) (op U) ≫
      (inducedNbhdMap e f G hG).hom.unop =
      coyoneda.map (restrictNbhd e f G hG U).op ≫
        colimit.ι (e.nbhd.diagram.op ⋙ coyoneda) (op (preimageNbhd e f G hG U)) :=
    colimit.ι_desc _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h Z) g

/-- The map `f` of `X` and the map of the neighbourhoods induced by `G` form a commutative
square with the inclusions of `X` into its neighbourhoods. -/
theorem inducedNbhdMap_square (hG : ∀ x, G.1 (e.toFun x) = e.toFun (f.1 x)) :
    ProManifold.ofFunctor.map f ≫ e.toNbhd = e.toNbhd ≫ inducedNbhdMap e f G hG := by
  refine hom_nbhd_ext e _ _ fun U Z g => ?_
  have h1 : (e.toNbhd ≫ inducedNbhdMap e f G hG).hom.unop.app Z (HalationChecks.germ e U g) =
      e.toNbhd.hom.unop.app Z ((inducedNbhdMap e f G hG).hom.unop.app Z
        (HalationChecks.germ e U g)) := rfl
  have h2 : (ProManifold.ofFunctor.map f ≫ e.toNbhd).hom.unop.app Z
      (HalationChecks.germ e U g) =
      (ProManifold.ofFunctor.map f).hom.unop.app Z (e.toNbhd.hom.unop.app Z
        (HalationChecks.germ e U g)) := rfl
  have h3 := congrArg (fun s => e.toNbhd.hom.unop.app Z s) (inducedNbhdMap_germ e f G hG U g)
  have h4 := HalationChecks.toNbhd_germ e (preimageNbhd e f G hG U)
    (restrictNbhd e f G hG U ≫ g)
  have h5 := congrArg (fun s => (ProManifold.ofFunctor.map f).hom.unop.app Z s)
    (HalationChecks.toNbhd_germ e U g)
  refine h2.trans (h5.trans (Eq.trans ?_ (h1.trans (h3.trans h4)).symm))
  refine (ofFunctor_map_app f Z _).trans (congrArg (HalationChecks.constGerm X) ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) ?_).trans (Category.assoc _ _ _))
  exact Subtype.ext (funext fun x => Subtype.ext (hG x).symm)

/-- The maps of the neighbourhoods induced by smooth maps `G` and `G'` with `G' ∘ G` the
identity compose to the identity. -/
theorem inducedNbhdMap_comp_eq_id (f' : X ⟶ X) (G' : HalationChecks.line ⟶ HalationChecks.line)
    (hG : ∀ x, G.1 (e.toFun x) = e.toFun (f.1 x))
    (hG' : ∀ x, G'.1 (e.toFun x) = e.toFun (f'.1 x)) (h : ∀ x : ℝ, G'.1 (G.1 x) = x) :
    inducedNbhdMap e f G hG ≫ inducedNbhdMap e f' G' hG' = 𝟙 e.nbhd := by
  refine hom_nbhd_ext e _ _ fun U Z g => ?_
  have h1 : (inducedNbhdMap e f G hG ≫ inducedNbhdMap e f' G' hG').hom.unop.app Z
      (HalationChecks.germ e U g) =
      (inducedNbhdMap e f G hG).hom.unop.app Z ((inducedNbhdMap e f' G' hG').hom.unop.app Z
        (HalationChecks.germ e U g)) := rfl
  have h2 : (𝟙 e.nbhd : e.nbhd ⟶ _).hom.unop.app Z (HalationChecks.germ e U g) =
      HalationChecks.germ e U g := rfl
  rw [h1, h2, inducedNbhdMap_germ, inducedNbhdMap_germ]
  have hle : preimageNbhd e f G hG (preimageNbhd e f' G' hG' U) ≤ U := fun x hx => by
    have hx' : G'.1 (G.1 x) ∈ (U.1 : Set ℝ) := hx
    rwa [h x] at hx'
  rw [← HalationChecks.germ_nbhdDiagram_map_comp e (homOfLE hle) g]
  refine congrArg (HalationChecks.germ e _) ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) ?_)
  exact Subtype.ext (funext fun v => Subtype.ext (h v.1))

/-- The map of the manifold with halation of `X` in the real line over the map `f` of `X`, with
the map of the neighbourhoods induced by a smooth map `G` of the real line that restricts to
`f`. -/
noncomputable def inducedHom (hG : ∀ x, G.1 (e.toFun x) = e.toFun (f.1 x)) :
    ofEmbedding e ⟶ ofEmbedding e :=
  ⟨⟨f, inducedNbhdMap e f G hG, inducedNbhdMap_square e f G hG⟩⟩

/-- The isomorphism of the manifold with halation of `X` in the real line over a diffeomorphism
`f` of `X`, with the map of the neighbourhoods induced by a diffeomorphism `G` of the real line
that restricts to `f`; `f'` and `G'` are the inverses. -/
noncomputable def inducedIso (f' : X ⟶ X) (G' : HalationChecks.line ⟶ HalationChecks.line)
    (hG : ∀ x, G.1 (e.toFun x) = e.toFun (f.1 x))
    (hG' : ∀ x, G'.1 (e.toFun x) = e.toFun (f'.1 x)) (hf : f ≫ f' = 𝟙 X) (hf' : f' ≫ f = 𝟙 X)
    (h : ∀ x : ℝ, G'.1 (G.1 x) = x) (h' : ∀ x : ℝ, G.1 (G'.1 x) = x) :
    ofEmbedding e ≅ ofEmbedding e where
  hom := inducedHom e f G hG
  inv := inducedHom e f' G' hG'
  hom_inv_id := hom_ext _ _ ((comp_left _ _).trans hf)
    ((comp_right _ _).trans (inducedNbhdMap_comp_eq_id e f G f' G' hG hG' h))
  inv_hom_id := hom_ext _ _ ((comp_left _ _).trans hf')
    ((comp_right _ _).trans (inducedNbhdMap_comp_eq_id e f' G' f G hG' hG h'))

end GermMap

/-- The doubling `x ↦ 2 x` of the real line. -/
noncomputable def double : HalationChecks.line ⟶ HalationChecks.line :=
  ⟨fun x : ℝ => 2 * x, (contDiff_const.mul contDiff_id).contMDiff⟩

/-- The halving `x ↦ x / 2` of the real line. -/
noncomputable def half : HalationChecks.line ⟶ HalationChecks.line :=
  ⟨fun x : ℝ => x / 2, (contDiff_id.div_const 2).contMDiff⟩

/-- Halving undoes doubling. -/
theorem half_double (x : ℝ) : half.1 (double.1 x) = x :=
  mul_div_cancel_left₀ x (two_ne_zero' ℝ)

/-- Doubling undoes halving. -/
theorem double_half (x : ℝ) : double.1 (half.1 x) = x :=
  mul_div_cancel₀ x (two_ne_zero' ℝ)

/-- The map of the neighbourhoods of `X` in the real line induced by the doubling is not the
identity when `X` contains the origin: it carries the germ of the identity of the real line to
the germ of the doubling, and these differ on every neighbourhood of the origin. -/
theorem inducedNbhdMap_double_ne_id {X : SmoothManifoldCat}
    (e : X.InteriorEmbedding HalationChecks.line) (f : X ⟶ X)
    (hG : ∀ x, double.1 (e.toFun x) = e.toFun (f.1 x)) (x₀ : X.M) (hx₀ : e.toFun x₀ = 0) :
    inducedNbhdMap e f double hG ≠ 𝟙 e.nbhd := by
  intro h
  let W : e.NbhdIndex := ⟨⊤, by simp, by simp [ModelWithCorners.interior_eq_univ]⟩
  let k : e.nbhdDiagram.obj W ⟶ HalationChecks.line :=
    HalationChecks.ofOpensIncl HalationChecks.line W.1
  have h1 : (inducedNbhdMap e f double hG).hom.unop.app HalationChecks.line
      (HalationChecks.germ e W k) = HalationChecks.germ e W k :=
    congrArg (fun m : e.nbhd ⟶ e.nbhd =>
      m.hom.unop.app HalationChecks.line (HalationChecks.germ e W k)) h
  obtain ⟨V, a, b, hab⟩ := (HalationChecks.germ_eq_germ_iff e _ _).1
    ((inducedNbhdMap_germ e f double hG W k).symm.trans h1)
  have h0 : (0 : ℝ) ∈ (V.1 : Set ℝ) := V.2.1 ⟨x₀, hx₀⟩
  obtain ⟨ε, hε, hV⟩ := Metric.isOpen_iff.1 V.1.isOpen 0 h0
  have hx : ε / 2 ∈ (V.1 : Set ℝ) := hV (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  have hval : (2 * (ε / 2) : ℝ) = ε / 2 := congrArg (fun m => m.1 ⟨ε / 2, hx⟩) hab
  linarith

/-! ### A map of `Man_0` over the identity that is not an identity: doubling a germ -/

/-- The automorphism of the point with the germ of the real line at the origin, as a manifold
with halation, over the identity of the point and the doubling of the germ. -/
noncomputable def doubleOriginIso : originHalation ≅ originHalation :=
  inducedIso HalationChecks.origin (𝟙 HalationChecks.point) double (𝟙 HalationChecks.point) half
    (fun _ => mul_zero (2 : ℝ)) (fun _ => zero_div (2 : ℝ)) (Category.id_comp _)
    (Category.id_comp _) half_double double_half

/-- The automorphism of the point with the germ of the real line in `Man_0` given by the
doubling of the real line. -/
noncomputable def doubleOriginAut : originObj ≅ originObj :=
  WideSubcategory.isoMk ((ObjectProperty.fullyFaithfulι _).preimageIso doubleOriginIso)
    (isRestriction_of_isIso doubleOriginIso.hom) (isRestriction_of_isIso doubleOriginIso.inv)

/-- The doubling automorphism of the point with the germ of the real line lies over the
identity of the point. -/
theorem doubleOriginAut_hom_left :
    doubleOriginAut.hom.hom.hom.hom.left = 𝟙 HalationChecks.point :=
  rfl

/-- The doubling automorphism of the point with the germ of the real line is a map of `Man_0`
over the identity of the point that is not the identity: the map of pro-manifolds of a map of
`Man_d` is not determined by the map of manifolds. -/
theorem doubleOriginAut_hom_ne_id : doubleOriginAut.hom ≠ 𝟙 originObj := by
  intro h
  exact inducedNbhdMap_double_ne_id HalationChecks.origin (𝟙 HalationChecks.point)
    (fun _ => mul_zero (2 : ℝ)) (0 : EuclideanSpace ℝ (Fin 0)) rfl
    (congrArg (fun φ : originObj ⟶ originObj => φ.hom.hom.hom.right) h)

/-- Some map of `Man_0` from the point with the germ of the real line to itself lies over the
identity of the point and is not the identity. -/
theorem exists_hom_left_eq_id_ne_id :
    ∃ φ : originObj ⟶ originObj,
      φ.hom.hom.hom.left = 𝟙 originObj.toManifoldWithHalation.manifold ∧
        φ ≠ 𝟙 originObj :=
  ⟨doubleOriginAut.hom, doubleOriginAut_hom_left, doubleOriginAut_hom_ne_id⟩

/-! ### A manifold with boundary: the closed half-line with its collar in the real line -/

/-- The coordinate of the closed half-line, a homeomorphism onto its image in the real line. -/
theorem isEmbedding_halfLine_coord :
    Topology.IsEmbedding (fun x : EuclideanHalfSpace 1 => x.1 0) := by
  have h1 : Topology.IsEmbedding (fun v : EuclideanSpace ℝ (Fin 1) => v 0) :=
    ((Homeomorph.funUnique (Fin 1) ℝ).isEmbedding).comp
      (PiLp.homeomorph 2 (fun _ : Fin 1 => ℝ)).isEmbedding
  exact h1.comp Topology.IsEmbedding.subtypeVal

/-- The closed half-line `[0, ∞)` in the real line. -/
noncomputable def halfLineInLine :
    HalationChecks.halfLine.InteriorEmbedding HalationChecks.line where
  toFun x := x.1 0
  isSmoothEmbedding := by
    refine ⟨⟨PUnit.{1}, inferInstance, inferInstance, fun x => ?_⟩, isEmbedding_halfLine_coord⟩
    refine IsImmersionAtOfComplement.mk_of_charts
      ((ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin 1)) PUnit.{1}).trans
        ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)))
      (chartAt _ x) (chartAt ℝ _) (mem_chart_source _ x) (mem_chart_source ℝ _)
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas _)
      (by simp [chartAt_self_eq]) ?_
    intro u hu
    simp [chartAt_self_eq] at hu ⊢
    obtain ⟨y, rfl⟩ := hu
    have h : (𝓡∂ 1).symm y.1 = y := (𝓡∂ 1).left_inv y
    rw [h]
  range_subset_interior := by simp [ModelWithCorners.interior_eq_univ]

/-- The closed half-line with the germ of the real line along it, as a manifold with
halation. -/
noncomputable def halfLineHalation : ManifoldWithHalation := ofEmbedding halfLineInLine

/-- The closed half-line with the germ of the real line along it, as a `1`-dimensional manifold
with halation. -/
noncomputable def halfLineObj : ManifoldWithHalationOfDim 1 :=
  ⟨⟨halfLineHalation, finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)⟩⟩

/-- The manifold of the closed half-line with its halation has a boundary. -/
theorem not_boundaryless_halfLineHalation :
    ¬ BoundarylessManifold halfLineHalation.manifold.I halfLineHalation.manifold.M := by
  intro h
  have h' : BoundarylessManifold (𝓡∂ 1) (EuclideanHalfSpace 1) := h
  have h1 : extChartAt (𝓡∂ 1) HalationChecks.halfOrigin HalationChecks.halfOrigin ∈
      interior (Set.range (𝓡∂ 1)) :=
    h'.isInteriorPoint (x := HalationChecks.halfOrigin)
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h1
  rw [extChartAt_coe, chartAt_self_eq] at h1
  simp [HalationChecks.halfOrigin] at h1

/-- Two germs of functions along the closed half-line in the real line can differ and agree on
the half-line: the zero function and a smooth function that vanishes exactly on the
half-line. -/
theorem exists_germ_ne_and_toNbhd_eq_halfLine :
    ∃ s t : halfLineInLine.nbhd.copresheaf.obj HalationChecks.line, s ≠ t ∧
      halfLineInLine.toNbhd.hom.unop.app HalationChecks.line s =
        halfLineInLine.toNbhd.hom.unop.app HalationChecks.line t := by
  let W : halfLineInLine.NbhdIndex := ⟨⊤, by simp, by simp [ModelWithCorners.interior_eq_univ]⟩
  let k : halfLineInLine.nbhdDiagram.obj W ⟶ HalationChecks.line := ⟨fun _ => 0, contMDiff_const⟩
  let t : HalationChecks.line ⟶ HalationChecks.line :=
    ⟨fun x : ℝ => Real.smoothTransition (-x),
      (Real.smoothTransition.contDiff.comp contDiff_neg).contMDiff⟩
  let g : halfLineInLine.nbhdDiagram.obj W ⟶ HalationChecks.line :=
    HalationChecks.ofOpensIncl HalationChecks.line W.1 ≫ t
  refine ⟨HalationChecks.germ halfLineInLine W k, HalationChecks.germ halfLineInLine W g, ?_, ?_⟩
  · rw [Ne, HalationChecks.germ_eq_germ_iff]
    rintro ⟨V, a, b, h⟩
    have h0 : (0 : ℝ) ∈ (V.1 : Set ℝ) := V.2.1 ⟨HalationChecks.halfOrigin, rfl⟩
    obtain ⟨ε, hε, hV⟩ := Metric.isOpen_iff.1 V.1.isOpen 0 h0
    have hx : -(ε / 2) ∈ (V.1 : Set ℝ) := hV (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
      linarith)
    have hval : (0 : ℝ) = Real.smoothTransition (-(-(ε / 2))) :=
      congrArg (fun m => m.1 ⟨-(ε / 2), hx⟩) h
    have hpos : 0 < Real.smoothTransition (-(-(ε / 2))) :=
      Real.smoothTransition.pos_of_pos (by linarith)
    linarith
  · rw [HalationChecks.toNbhd_germ, HalationChecks.toNbhd_germ]
    refine congrArg (HalationChecks.constGerm HalationChecks.halfLine)
      (Subtype.ext (funext fun x => ?_))
    have hx : (0 : ℝ) ≤ x.1 0 := x.2
    exact (Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hx)).symm

/-- The halation of the closed half-line in the real line is not an isomorphism of
pro-manifolds: the germ of the real line along the half-line is more than the half-line. -/
theorem not_isIso_halation_halfLineHalation : ¬ IsIso halfLineHalation.halation := by
  intro hiso
  have : IsIso halfLineInLine.toNbhd := hiso
  obtain ⟨s, t, hne, hst⟩ := exists_germ_ne_and_toNbhd_eq_halfLine
  have h2 : inv halfLineInLine.toNbhd ≫ halfLineInLine.toNbhd = 𝟙 _ := IsIso.inv_hom_id _
  have h3 : halfLineInLine.toNbhd.hom.unop ≫ (inv halfLineInLine.toNbhd).hom.unop = 𝟙 _ :=
    congrArg (fun m => m.hom.unop) h2
  have hs := ConcreteCategory.congr_hom (NatTrans.congr_app h3 HalationChecks.line) s
  have ht := ConcreteCategory.congr_hom (NatTrans.congr_app h3 HalationChecks.line) t
  exact hne (hs.symm.trans ((congrArg
    ((inv halfLineInLine.toNbhd).hom.unop.app HalationChecks.line) hst).trans ht))

/-- The multiplication by a number `c ≥ 0` on the closed half-line. -/
def halfLineSmul (c : ℝ) (hc : 0 ≤ c) : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 :=
  fun x => ⟨c • x.1, by simpa using mul_nonneg hc x.2⟩

/-- The multiplication by a number `c ≥ 0` on the closed half-line is smooth. -/
theorem contMDiff_halfLineSmul (c : ℝ) (hc : 0 ≤ c) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (halfLineSmul c hc) := by
  rw [contMDiff_iff]
  have hcont : Continuous (halfLineSmul c hc) :=
    Continuous.subtype_mk ((continuous_const (y := c)).smul continuous_subtype_val) _
  refine ⟨hcont, fun x y => ?_⟩
  refine ((contDiff_const_smul c).contDiffOn).congr ?_
  rintro u ⟨hu, -⟩
  simp [chartAt_self_eq] at hu
  obtain ⟨z, rfl⟩ := hu
  have h : (𝓡∂ 1).symm z.1 = z := (𝓡∂ 1).left_inv z
  simp [chartAt_self_eq]
  rw [h]
  rfl

/-- The multiplication by a number `c ≥ 0`, as a smooth map of the closed half-line. -/
noncomputable def halfLineScale (c : ℝ) (hc : 0 ≤ c) :
    HalationChecks.halfLine ⟶ HalationChecks.halfLine :=
  ⟨halfLineSmul c hc, contMDiff_halfLineSmul c hc⟩

/-- The automorphism of the closed half-line with the germ of the real line along it, as a
manifold with halation, over the doubling of the half-line and the doubling of the germ. -/
noncomputable def doubleHalfLineIso : halfLineHalation ≅ halfLineHalation :=
  inducedIso halfLineInLine (halfLineScale 2 zero_le_two) double
    (halfLineScale (1 / 2) (by norm_num)) half
    (fun _ => rfl) (fun x => by
      show x.1 0 / 2 = (1 / 2 : ℝ) * x.1 0
      ring)
    (Subtype.ext (funext fun x => Subtype.ext (by
      show (1 / 2 : ℝ) • ((2 : ℝ) • x.1) = x.1
      rw [smul_smul]; norm_num)))
    (Subtype.ext (funext fun x => Subtype.ext (by
      show (2 : ℝ) • ((1 / 2 : ℝ) • x.1) = x.1
      rw [smul_smul]; norm_num)))
    half_double double_half

/-- The automorphism of the closed half-line with its collar in `Man_1` given by the doubling
of the real line. -/
noncomputable def doubleHalfLineAut : halfLineObj ≅ halfLineObj :=
  WideSubcategory.isoMk ((ObjectProperty.fullyFaithfulι _).preimageIso doubleHalfLineIso)
    (isRestriction_of_isIso doubleHalfLineIso.hom) (isRestriction_of_isIso doubleHalfLineIso.inv)

/-- The map of manifolds under the doubling automorphism of the closed half-line doubles the
coordinate. -/
theorem doubleHalfLineAut_hom_left_apply (x : EuclideanHalfSpace 1) :
    ((show C^∞⟮𝓡∂ 1, EuclideanHalfSpace 1; 𝓡∂ 1, EuclideanHalfSpace 1⟯ from
      doubleHalfLineAut.hom.hom.hom.hom.left) x).1 0 = 2 * x.1 0 :=
  rfl

/-- The map of pro-manifolds under the doubling automorphism of the closed half-line is not the
identity. -/
theorem doubleHalfLineAut_hom_right_ne_id :
    doubleHalfLineAut.hom.hom.hom.hom.right ≠ 𝟙 halfLineInLine.nbhd :=
  inducedNbhdMap_double_ne_id halfLineInLine (halfLineScale 2 zero_le_two) (fun _ => rfl)
    HalationChecks.halfOrigin rfl

/-- The doubling of the closed half-line with its collar is a map of `Man_1` that is not the
identity, on a manifold with boundary whose halation is not an isomorphism. -/
theorem doubleHalfLineAut_hom_ne_id : doubleHalfLineAut.hom ≠ 𝟙 halfLineObj := by
  intro h
  exact doubleHalfLineAut_hom_right_ne_id
    (congrArg (fun φ : halfLineObj ⟶ halfLineObj => φ.hom.hom.hom.right) h)

/-- Some `1`-dimensional manifold with halation has a boundary, a halation that is not an
isomorphism, and a map of `Man_1` to itself that is not the identity. -/
theorem exists_boundary_hom_ne_id :
    ∃ (A : ManifoldWithHalationOfDim 1) (φ : A ⟶ A),
      ¬ BoundarylessManifold A.toManifoldWithHalation.manifold.I
        A.toManifoldWithHalation.manifold.M ∧
      ¬ IsIso A.toManifoldWithHalation.halation ∧ φ ≠ 𝟙 A :=
  ⟨halfLineObj, doubleHalfLineAut.hom, not_boundaryless_halfLineHalation,
    not_isIso_halation_halfLineHalation, doubleHalfLineAut_hom_ne_id⟩

end HalationCategoryChecks
