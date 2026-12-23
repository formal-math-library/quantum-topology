import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.FiniteTypeSubalgebras
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Points of schemes locally of finite presentation come from subalgebras of finite type

The spectrum of an algebra is the limit of those of its subalgebras of finite type, so a point of
a scheme locally of finite presentation over the ground ring with values in the algebra comes
from one of them, and two points over one of them that agree on the algebra agree at a later one.
The same holds for filtered colimits of such functors of points.

## Main results

* `AlgebraicGeometry.Scheme.exists_subalgebra_point`, `exists_subalgebra_point_eq`.
* `AlgebraicGeometry.Scheme.exists_subalgebra_colimit_point`,
  `exists_subalgebra_colimit_point_eq`: filtered colimits.
-/

universe u

open CategoryTheory Limits Opposite ReducedPoints

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The rings of the subalgebras of finite type. -/
def subalgebraRings : FGSubalgebra A ⥤ CommRingCat.{u} where
  obj S := CommRingCat.of S.1
  map h := CommRingCat.ofHom ((diagram A).map h).hom.toRingHom

/-- The inclusions of the subalgebras of finite type, as maps of rings. -/
def subalgebraRingsCocone : Cocone (subalgebraRings A) where
  pt := CommRingCat.of A
  ι := { app := fun S => CommRingCat.ofHom S.1.val.toRingHom }

/-- An algebra is the colimit of the rings of its subalgebras of finite type. -/
def isColimitSubalgebraRingsCocone : IsColimit (subalgebraRingsCocone A) := by
  have := reflectsColimit_of_reflectsIsomorphisms (subalgebraRings A)
    (CategoryTheory.forget CommRingCat.{u})
  refine isColimitOfReflects (CategoryTheory.forget CommRingCat.{u})
    (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)
  · exact fun (x : A) => ⟨⟨Algebra.adjoin k {x}, ⟨{x}, by simp⟩⟩,
      ⟨x, Algebra.self_mem_adjoin_singleton k x⟩, rfl⟩
  · exact fun i x y h => ⟨i, 𝟙 i, congr((subalgebraRings A).map (𝟙 i) $(Subtype.ext h))⟩

/-- The spectra of the subalgebras of finite type. -/
abbrev subalgebraSpectra : (FGSubalgebra A)ᵒᵖ ⥤ Scheme.{u} :=
  (subalgebraRings A).op ⋙ Scheme.Spec

/-- The spectrum of an algebra over those of its subalgebras. -/
abbrev subalgebraSpectraCone : Cone (subalgebraSpectra A) :=
  Scheme.Spec.mapCone (subalgebraRingsCocone A).op

/-- The spectrum of an algebra is the limit of those of its subalgebras of finite type. -/
def isLimitSubalgebraSpectraCone : IsLimit (subalgebraSpectraCone A) :=
  isLimitOfPreserves Scheme.Spec (isColimitSubalgebraRingsCocone A).op

instance (S : (FGSubalgebra A)ᵒᵖ) : IsAffine ((subalgebraSpectra A).obj S) := by
  dsimp [subalgebraSpectra]
  infer_instance

instance {S T : (FGSubalgebra A)ᵒᵖ} (h : S ⟶ T) : IsAffineHom ((subalgebraSpectra A).map h) :=
  isAffineHom_of_isAffine _

/-- The structure maps of the spectra. -/
def subalgebraStructureMaps :
    subalgebraSpectra A ⟶ (Functor.const _).obj (AlgebraicGeometry.Spec (CommRingCat.of k)) where
  app S := ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k S.unop.1))).hom
  naturality _ _ h := (Over.w ((algSpec (CommRingCat.of k)).map
    ((diagram A).map h.unop).op)).trans (Category.comp_id _).symm

variable {A}

/-- **A point with values in an algebra comes from a subalgebra of finite type.** -/
theorem exists_subalgebra_point {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    [LocallyOfFinitePresentation X.hom]
    (g : ((schemePoints (CommRingCat.of k)).obj X).obj A) :
    ∃ (S : FGSubalgebra A)
      (a : ((schemePoints (CommRingCat.of k)).obj X).obj (CommAlgCat.of k S.1)),
      ((schemePoints (CommRingCat.of k)).obj X).map (CommAlgCat.ofHom S.1.val) a = g := by
  obtain ⟨S, b, hb, hbf⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (subalgebraSpectra A) (subalgebraStructureMaps A) X.hom (subalgebraSpectraCone A)
    (isLimitSubalgebraSpectraCone A) g.left (by
      refine NatTrans.ext (funext fun S => ?_)
      exact (Over.w ((algSpec (CommRingCat.of k)).map
        (CommAlgCat.ofHom S.unop.1.val).op)).trans (Over.w g).symm)
  exact ⟨S.unop, Over.homMk b hbf, Over.OverMorphism.ext hb⟩

/-- **Two points over a subalgebra of finite type that agree on the algebra agree at a later
one.** -/
theorem exists_subalgebra_point_eq {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    [LocallyOfFiniteType X.hom] {S : FGSubalgebra A}
    (a b : ((schemePoints (CommRingCat.of k)).obj X).obj (CommAlgCat.of k S.1))
    (h : ((schemePoints (CommRingCat.of k)).obj X).map (CommAlgCat.ofHom S.1.val) a =
      ((schemePoints (CommRingCat.of k)).obj X).map (CommAlgCat.ofHom S.1.val) b) :
    ∃ (T : FGSubalgebra A) (hST : S ≤ T),
      ((schemePoints (CommRingCat.of k)).obj X).map ((diagram A).map (homOfLE hST)) a =
        ((schemePoints (CommRingCat.of k)).obj X).map ((diagram A).map (homOfLE hST)) b := by
  obtain ⟨T, hTS, hT⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (subalgebraSpectra A) (subalgebraStructureMaps A) X.hom (subalgebraSpectraCone A)
    (isLimitSubalgebraSpectraCone A) (i := op S) a.left b.left (Over.w a).symm (Over.w b).symm
    congr(($h).left)
  exact ⟨T.unop, leOfHom hTS.unop, Over.OverMorphism.ext hT⟩

variable {J : Type u} [SmallCategory J] [IsFiltered J]
  (D : J ⥤ Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
  [∀ j, LocallyOfFinitePresentation (D.obj j).hom]

/-- The values of a colimit of functors of points are the colimits of the values. -/
def isColimitColimitPoints (B : CommAlgCat.{u} k) :
    IsColimit (((CategoryTheory.evaluation (CommAlgCat.{u} k) (Type u)).obj B).mapCocone
      (colimit.cocone (D ⋙ schemePoints (CommRingCat.of k)))) :=
  isColimitOfPreserves _ (colimit.isColimit _)

omit [IsFiltered J] in
/-- A point of a filtered colimit with values in an algebra comes from a subalgebra of finite
type. -/
theorem exists_subalgebra_colimit_point
    (g : (colimit (D ⋙ schemePoints (CommRingCat.of k))).obj A) :
    ∃ (S : FGSubalgebra A)
      (a : (colimit (D ⋙ schemePoints (CommRingCat.of k))).obj (CommAlgCat.of k S.1)),
      (colimit (D ⋙ schemePoints (CommRingCat.of k))).map (CommAlgCat.ofHom S.1.val) a = g := by
  obtain ⟨j, x, rfl⟩ := Types.jointly_surjective_of_isColimit (isColimitColimitPoints D A) g
  obtain ⟨S, a, rfl⟩ := exists_subalgebra_point (X := D.obj j) x
  exact ⟨S, (colimit.ι (D ⋙ schemePoints (CommRingCat.of k)) j).app _ a,
    (NatTrans.naturality_apply (colimit.ι (D ⋙ schemePoints (CommRingCat.of k)) j)
      (CommAlgCat.ofHom S.1.val) a).symm⟩

/-- Two points of a filtered colimit over a subalgebra that agree on the algebra agree at a later
one. -/
theorem exists_subalgebra_colimit_point_eq {S : FGSubalgebra A}
    (a b : (colimit (D ⋙ schemePoints (CommRingCat.of k))).obj (CommAlgCat.of k S.1))
    (h : (colimit (D ⋙ schemePoints (CommRingCat.of k))).map (CommAlgCat.ofHom S.1.val) a =
      (colimit (D ⋙ schemePoints (CommRingCat.of k))).map (CommAlgCat.ofHom S.1.val) b) :
    ∃ (T : FGSubalgebra A) (hST : S ≤ T),
      (colimit (D ⋙ schemePoints (CommRingCat.of k))).map ((diagram A).map (homOfLE hST)) a =
        (colimit (D ⋙ schemePoints (CommRingCat.of k))).map ((diagram A).map (homOfLE hST)) b := by
  let G := D ⋙ schemePoints (CommRingCat.of k)
  obtain ⟨i, x, rfl⟩ := Types.jointly_surjective_of_isColimit (isColimitColimitPoints D _) a
  obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit (isColimitColimitPoints D _) b
  change (colimit G).map _ ((colimit.ι G i).app _ x) = (colimit G).map _ ((colimit.ι G j).app _ y)
    at h
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at h
  obtain ⟨l, fi, fj, hl⟩ := (Types.FilteredColimit.isColimit_eq_iff _
    (isColimitColimitPoints D A)).1 h
  change (G.map fi).app _ ((G.obj i).map _ x) = (G.map fj).app _ ((G.obj j).map _ y) at hl
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at hl
  obtain ⟨T, hST, hT⟩ := exists_subalgebra_point_eq (X := D.obj l) _ _ hl
  refine ⟨T, hST, ?_⟩
  change (colimit G).map _ ((colimit.ι G i).app _ x) = (colimit G).map _ ((colimit.ι G j).app _ y)
  rw [← colimit.w G fi, ← colimit.w G fj, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  exact (NatTrans.naturality_apply (colimit.ι G l) _ _).symm.trans
    ((congrArg ((colimit.ι G l).app _) hT).trans (NatTrans.naturality_apply (colimit.ι G l) _ _))

end AlgebraicGeometry.Scheme

end
