/-
The functor of admissible lattices is ind-projective and a sheaf.
-/
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.LatticeFunctor
import Canon.Lemmas.ClassicalLanglands.IndScheme.OfExhaustion
import Canon.Lemmas.ClassicalLanglands.IndScheme.Sheaf

/-!
# Ind-projectivity of the functor of admissible lattices

The bands exhaust the admissible lattices and each is a projective scheme, so the functor of
admissible lattices is an ind-projective ind-scheme over `k` and hence an fppf sheaf.

## Main results

* `AlgebraicGeometry.IsIndPresentation.comp_iso`: presentations pass along isomorphisms.
* `HopfAlgebra.MatrixModel.exists_isIndPresentation_latticeFunctor`: a sequence of projective
  schemes presents the admissible lattices.
* `HopfAlgebra.MatrixModel.isSheaf_latticeFunctor`
-/

noncomputable section

universe u w

open CategoryTheory Opposite PowerSeries AlgebraicGeometry

namespace AlgebraicGeometry

variable {k : CommRingCat.{u}}

/-- A presentation passes along isomorphisms. -/
theorem IsIndPresentation.comp_iso {F G : CommAlgCat.{u} k ⥤ Type (max u w)} (e : F ≅ G)
    {J : Type u} [SmallCategory J] [IsFiltered J] {Z : J ⥤ Over (Spec k)}
    {ι : ∀ j, (Scheme.schemePoints k).obj (Z.obj j) ⋙ uliftFunctor.{w} ⟶ F}
    (hι : IsIndPresentation Z ι) : IsIndPresentation Z fun j ↦ ι j ≫ e.hom := by
  refine ⟨hι.isClosedImmersion, fun i j f ↦ ?_, fun j R ↦ ?_, fun R x ↦ ?_⟩
  · rw [← Category.assoc, hι.naturality f]
  · exact (ConcreteCategory.bijective_of_isIso (C := Type (max u w)) (e.hom.app R)).1.comp
      (hι.injective j R)
  · obtain ⟨j, z, hz⟩ := hι.exists_preimage R (e.inv.app R x)
    refine ⟨j, z, (congrArg (e.hom.app R) hz).trans ?_⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id R) x

/-- There is one point of the base in each algebra. -/
theorem points_ground_ext {R : CommAlgCat.{u} k}
    (a b : ((Scheme.schemePoints k).obj (Over.mk (𝟙 (Spec k))) ⋙ uliftFunctor.{w}).obj R) :
    a = b :=
  ULift.down_injective (Over.OverMorphism.ext (((Category.comp_id _).symm.trans
    (Over.w a.down)).trans ((Category.comp_id _).symm.trans (Over.w b.down)).symm))

variable (k) in
/-- The map of a functor to the points of the base. -/
def toGroundPoints (F : CommAlgCat.{u} k ⥤ Type (max u w)) :
    F ⟶ (Scheme.schemePoints k).obj (Over.mk (𝟙 (Spec k))) ⋙ uliftFunctor.{w} where
  app R := TypeCat.ofHom fun _ ↦ ULift.up
    (Over.homMk ((algSpec k).obj (op R)).hom (Category.comp_id _))
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ points_ground_ext _ _

end AlgebraicGeometry

namespace HopfAlgebra.MatrixModel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (M : MatrixModel k H)

/-- A sequence of projective schemes presents the functor of admissible lattices. -/
theorem exists_isIndPresentation_latticeFunctor
    (p : M.latticeFunctor ⋙ uliftFunctor.{w} ⟶
      (Scheme.schemePoints (CommRingCat.of k)).obj (Over.mk (𝟙 _)) ⋙ uliftFunctor.{w}) :
    ∃ (D : ULift.{u} ℕ ⥤ Over (Spec (CommRingCat.of k)))
      (ι : ∀ j, (Scheme.schemePoints (CommRingCat.of k)).obj (D.obj j) ⋙ uliftFunctor.{w} ⟶
        M.latticeFunctor ⋙ uliftFunctor.{w}),
      IsIndPresentation.{u, w} D ι ∧ ∀ j, ∃ q : D.obj j ⟶ Over.mk (𝟙 _), IsProjectiveOver q ∧
        Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map q) uliftFunctor.{w} =
          ι j ≫ p := by
  choose Z hZ he using M.exists_bandScheme
  let e := fun N ↦ (he N).some
  let ι : ∀ N, (Scheme.schemePoints (CommRingCat.of k)).obj (Z N) ⋙ uliftFunctor.{w} ⟶
      M.latticeFunctor ⋙ uliftFunctor.{w} := fun N ↦
    Functor.whiskerRight ((e N).hom ≫ (M.bandSubfunctor N).ι) uliftFunctor.{w}
  refine exists_isIndPresentation_of_exhaustion p Z ι (fun N ↦ Over.homMk (Z N).hom (Category.comp_id _))
    (fun N ↦ hZ N _) (fun N ↦ ?_) (fun N R a b h ↦ ?_) (fun N R z ↦ ?_) fun R x ↦ ?_
  · exact NatTrans.ext (funext fun R ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ points_ground_ext _ _)
  · have h' : ((e N).hom.app R a.down).1 = ((e N).hom.app R b.down).1 := congrArg ULift.down h
    exact ULift.down_injective
      ((ConcreteCategory.bijective_of_isIso (C := Type u) ((e N).hom.app R)).1 (Subtype.ext h'))
  · obtain ⟨y, hy⟩ :=
      (ConcreteCategory.bijective_of_isIso (C := Type u) ((e (N + 1)).hom.app R)).2
        ⟨((e N).hom.app R z.down).1, InBand.mono _ N.le_succ ((e N).hom.app R z.down).2⟩
    exact ⟨ULift.up y, ULift.down_injective (congrArg Subtype.val hy)⟩
  · obtain ⟨N, hN⟩ := x.down.2.1.exists_inBand (X : (R : Type u)⟦X⟧)
    obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso (C := Type u) ((e N).hom.app R)).2 ⟨x.down, hN⟩
    exact ⟨N, ULift.up y, ULift.down_injective (congrArg Subtype.val hy)⟩

/-- **The admissible lattices form an fppf sheaf.** -/
theorem isSheaf_latticeFunctor :
    Presieve.IsSheaf (affineFppfTopology (CommRingCat.of k))
      (unopUnop _ ⋙ M.latticeFunctor ⋙ uliftFunctor.{u + 1}) := by
  obtain ⟨Z, ι, hι, -⟩ := M.exists_isIndPresentation_latticeFunctor.{u, u + 1}
    (toGroundPoints (CommRingCat.of k) _)
  exact hι.isSheaf

end HopfAlgebra.MatrixModel

end
