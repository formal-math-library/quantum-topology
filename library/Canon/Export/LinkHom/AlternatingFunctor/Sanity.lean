/-
Tests for alternately oriented cobordisms.
-/
import Canon.Export.LinkHom.AlternatingFunctor
import Canon.Lemmas.ClarkMorrisonWalker.Components
import Canon.Lemmas.ClarkMorrisonWalker.EmptyObject
import Canon.Lemmas.Export.LinkHom.ClosedCurlComparison
import Canon.Lemmas.Export.LinkHom.ComparisonComplex
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.AlternatingCobordisms

/-!
# Tests for `Export.alternatingFunctor`

* a smoothing goes to as many circles as it has loops, none with a mark;
* a dotted cobordism goes to the surface without seams with its dots, an undotted one keeps its
  degree, and a product goes to a product;
* the functor is linear over the ring, kills a sphere and removes a dotted sphere;
* on Bar-Natan's cobordisms modulo `S`, `T` and `4Tu`, read without dots, it is defined as well;
* over a ring with `ω ^ 2 = -1` it is bijective on morphisms;
* the functor that it induces on complexes carries the unoriented complex of a curl to one that is
  isomorphic to the disoriented complex.
-/

namespace Export.AlternatingFunctorSanity

open CategoryTheory BarNatan ClarkMorrisonWalker

/-- A single circle stays a circle: one circle and no marks. -/
theorem obj_circle : ∀ (R : Type) [CommRing R] (ω : Rˣ),
    Nonempty ((DisCob.smoothing ((alternatingFunctor R ω).obj (Cob3Dotl.of R (k := 0)
      { pair := Fin.elim0, pair_pair := fun i => i.elim0, pair_ne := fun i => i.elim0,
        noncrossing := fun i => i.elim0, Loop := Fin 1 }))).Circle) :=
  fun _ _ _ => ⟨(0 : Fin 1)⟩

/-- A smoothing goes to as many circles as it has loops. -/
theorem obj_natCard (R : Type) [CommRing R] (ω : Rˣ) (O : Smoothing 0) :
    Nat.card (DisCob.smoothing ((alternatingFunctor R ω).obj (Cob3Dotl.of R O))).Circle =
      Nat.card O.Loop ∧
      IsEmpty (DisCob.smoothing ((alternatingFunctor R ω).obj (Cob3Dotl.of R O))).Mark :=
  ⟨rfl, LinkHom.isEmpty_mark_circles O⟩

/-- A dotted cobordism goes to the surface without seams that has its dots. -/
theorem map_homMk (R : Type) [CommRing R] (ω : Rˣ) {O O' : Smoothing 0}
    (C : DottedCobordism O O') :
    (alternatingFunctor R ω).map (Cob3Dotl.homMk R C) =
      DisCob.ofSurface (LinkHom.seamlessSurface C) :=
  LinkHom.seamlessDotl_map_homMk R ω C

/-- No scalars come in: if a surface and another that closes it up make up the product and a sphere
with one dot, so do the image of the first and the second without seams, which is the identity.  For
example a disc goes to a disc and to no other multiple of it. -/
theorem map_comp_eq_id (R : Type) [CommRing R] (ω : Rˣ) {O O' : Smoothing 0}
    (C : DottedCobordism O O') (C' : DottedCobordism O' O)
    (h : C.comp C' = (DottedCobordism.id O).addClosed 0 1) :
    (alternatingFunctor R ω).map (Cob3Dotl.homMk R C) ≫
        DisCob.ofSurface (LinkHom.seamlessSurface C') = 𝟙 (DisCob.of (LinkHom.circles O)) := by
  refine (congrArg (· ≫ _) (map_homMk R ω C)).trans
    ((LinkHom.seamlessClass_comp R ω C C').trans ?_)
  rw [h, LinkHom.seamlessClass_addClosed, LinkHom.seamlessClass_id]

/-- A cobordism without dots goes to a combination of surfaces of the same degree. -/
theorem map_mem_ofDegree (R : Type) [CommRing R] (ω : Rˣ) {O O' : Smoothing 0}
    (C : Cobordism O O') :
    (alternatingFunctor R ω).map (Cob3Dotl.homMk R (DottedCobordism.ofCobordism C)) ∈
      DisCob.ofDegree R ω C.deg (LinkHom.circles O) (LinkHom.circles O') :=
  (map_homMk R ω _).symm ▸ Submodule.subset_span
    ⟨DisorientedCobordism.mk (LinkHom.seamlessSurface (DottedCobordism.ofCobordism C)),
      LinkHom.degree_seamlessSurface C, rfl⟩

/-- A product cobordism goes to the product of the circles with an interval. -/
theorem map_product (R : Type) [CommRing R] (ω : Rˣ) (O : Smoothing 0) :
    (alternatingFunctor R ω).map (Cob3Dotl.homMk R (DottedCobordism.id O)) =
      DisCob.ofSurface (DisorientedSurface.product (LinkHom.circles O)) :=
  (map_homMk R ω _).trans
    (congrArg DisCob.ofCobordism
      (Quotient.sound (LinkHom.isHomeomorphic_seamlessSurface_id O).symm))

/-- A sphere without dots goes to zero. -/
theorem map_sphere (R : Type) [CommRing R] (ω : Rˣ) {O O' : Smoothing 0}
    (C : DottedCobordism O O') :
    (alternatingFunctor R ω).map (Cob3Dotl.homMk R (C.addClosed 0 0)) = 0 :=
  (map_homMk R ω _).trans
    (LinkHom.seamlessClass_eq_zero_of_sphere R ω _ (Multiset.mem_cons_self _ _))

/-- A sphere with one dot may be removed. -/
theorem map_dottedSphere (R : Type) [CommRing R] (ω : Rˣ) {O O' : Smoothing 0}
    (C : DottedCobordism O O') :
    (alternatingFunctor R ω).map (Cob3Dotl.homMk R (C.addClosed 0 1)) =
      (alternatingFunctor R ω).map (Cob3Dotl.homMk R C) :=
  (map_homMk R ω _).trans
    ((LinkHom.seamlessClass_addClosed R ω C).trans (map_homMk R ω C).symm)

/-- Over the integers modulo two the dotted sphere, unlike the sphere,
does not go to zero. -/
theorem map_dottedSphere_ne_zero :
    let O : Smoothing 0 :=
      { pair := Fin.elim0, pair_pair := fun i => i.elim0, pair_ne := fun i => i.elim0,
        noncrossing := fun i => i.elim0, Loop := Fin 0 }
    (alternatingFunctor (ZMod 2) 1).map
      (Cob3Dotl.homMk (ZMod 2) ((DottedCobordism.id O).addClosed 0 1)) ≠ 0 := by
  intro O h
  rw [map_dottedSphere, Cob3Dotl.homMk_id] at h
  have : IsEmpty (LinkHom.circles O).Circle := inferInstanceAs (IsEmpty (Fin 0))
  have : IsEmpty (LinkHom.circles O).Source := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty (LinkHom.circles O).Sink := inferInstanceAs (IsEmpty PEmpty)
  exact DisCob.id_ne_zero_of_isEmpty (R := ZMod 2) 1 (LinkHom.circles O)
    (((alternatingFunctor (ZMod 2) 1).map_id _).symm.trans h)

/-- The coefficients are those of the ring: a multiple goes to that multiple. -/
theorem map_smul_homMk (R : Type) [CommRing R] (ω : Rˣ) {O O' : Smoothing 0}
    (C : DottedCobordism O O') (r : R) :
    (alternatingFunctor R ω).map (r • Cob3Dotl.homMk R C) =
      r • DisCob.ofSurface (LinkHom.seamlessSurface C) := by
  refine Eq.trans ?_ (LinkHom.seamlessLinear_single R ω (X := Cob3Dot.freeOf R O)
    (Y := Cob3Dot.freeOf R O') C r)
  have e : r • Cob3Dot.freeMk R C =
      (Finsupp.single C r : Cob3Dot.freeOf R O ⟶ Cob3Dot.freeOf R O') :=
    (Finsupp.smul_single r C (1 : R)).trans (congrArg _ (mul_one r))
  exact congrArg (LinkHom.seamlessLinear R ω) e

/-- After Bar-Natan's cobordisms are read without dots, a cobordism goes to its surface
without seams. -/
theorem toDotted_map_homMk (R : Type) [CommRing R] (ω : Rˣ) {O O' : Smoothing 0}
    (C : Cobordism O O') :
    (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map (Cob3l.homMk C) =
      DisCob.ofSurface (LinkHom.seamlessSurface (DottedCobordism.ofCobordism C)) :=
  LinkHom.seamlessCob_map_homMk R ω C

/-- **The original theory is kept.** Over a ring with `ω ^ 2 = -1` no two morphisms of the unoriented
category are identified. -/
theorem faithful (R : Type) [CommRing R] (ω : Rˣ) (hω : (ω : R) ^ 2 = -1) :
    (alternatingFunctor R ω).Faithful :=
  FurtherTheory.AltCob.seamlessDotl_faithful R ω hω

/-- Every disoriented cobordism between circles without marks, seams and all, is a combination of
surfaces without seams. -/
theorem full (R : Type) [CommRing R] (ω : Rˣ) : (alternatingFunctor R ω).Full :=
  FurtherTheory.AltCob.seamlessDotl_full R ω

/-- **Theorem 4.1 for the curl.** The functor induced on complexes carries the unoriented complex of
the closed curl to a complex isomorphic to the disoriented one. For all diagrams drawn in the plane
this is the theorem `Export.exists_drawnComparison`. -/
theorem nonempty_iso_closedCurl : ∀ (R : Type) [CommRing R] (ω : Rˣ)
    (so : LinearOrder (ClosedCurl.diagram false).State),
    Nonempty (alternatingComplex R ω (ClosedCurl.diagram false) so ≅
      recordComplex R ω (ClosedCurl.diagram false)) :=
  fun R _ ω so => ⟨(ClosedCurl.comparison R ω).complexIso so⟩

/-- The surface of a cobordism is given no seam. -/
theorem isEmpty_seam {O O' : Smoothing 0} (C : DottedCobordism O O') :
    IsEmpty (LinkHom.seamlessSurface C).Seam :=
  inferInstanceAs (IsEmpty PEmpty)

end Export.AlternatingFunctorSanity
