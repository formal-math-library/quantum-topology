import Canon.DerivedGeometry.MappingPrestack.Proofs.FibreProductWeakEquivalence
import Canon.DerivedGeometry.MappingPrestack.Proofs.StrictCone
import Canon.DerivedGeometry.MappingPrestack.Proofs.StrictSquareMaps
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingWhisker
import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverModels

/-!
# Maps out of a semifree algebra into the square of a cover

Over a field of characteristic zero let the first corner of a commutative square of semifree
algebras surject with acyclic kernel onto the fibre product of the other two, one of whose maps to
the last corner is surjective in positive degrees.  Then maps from the square to the arrows out of
a semifree algebra are compatible pairs of maps from the two arms.

## Main results

* `DerivedGeometry.isWeakEquivalence_square_precomp_dg`: the homotopy pullback.
-/

universe u

open CategoryTheory Limits Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory Opposite SSet HomotopicalAlgebra InfinityCat
  InfinityCat.LeftLocalization CoherentNerve
open SSet.modelCategoryQuillen
open SSet.coneSlice (point homSpace)
open CommDGAlgCat (fibreLift)

noncomputable section

namespace DerivedGeometry

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [Field k] [CharZero k] {A X Y Z : (semifreeAlgebras k).Obj}
  (p : A.1 ⟶ X.1) (q : A.1 ⟶ Y.1) (u : X.1 ⟶ Z.1) (v : Y.1 ⟶ Z.1)

/-- The square of a commutative square of maps of semifree algebras. -/
def modelSquare (hpq : p ≫ u = q ≫ v) : Fin 2 × Fin 2 ⥤ (semifreeAlgebras k).Obj :=
  commSquareFunctor (homOfMap p : A ⟶ X) (homOfMap q : A ⟶ Y) (homOfMap u : X ⟶ Z)
    (homOfMap v : Y ⟶ Z)
    ((homOfMap_comp p u).symm.trans ((congrArg homOfMap hpq).trans (homOfMap_comp q v)))

variable {p q u v} (hpq : p ≫ u = q ≫ v)

/-- The edge from the second corner to the last. -/
theorem modelSquare_map_upper (h : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1)) :
    (modelSquare p q u v hpq).map (homOfLE h) = (homOfMap u : X ⟶ Z) :=
  (Category.id_comp _).trans rfl

/-- The edge from the third corner to the last. -/
theorem modelSquare_map_lower (h : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1)) :
    (modelSquare p q u v hpq).map (homOfLE h) = (homOfMap v : Y ⟶ Z) :=
  Category.comp_id _

/-- The edge from the first corner to the second. -/
theorem modelSquare_map_first (h : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)) :
    (modelSquare p q u v hpq).map (homOfLE h) = (homOfMap p : A ⟶ X) :=
  Category.comp_id _

/-- The edge from the first corner to the third. -/
theorem modelSquare_map_second (h : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)) :
    (modelSquare p q u v hpq).map (homOfLE h) = (homOfMap q : A ⟶ Y) :=
  (Category.id_comp _).trans rfl

/-- **The square of a cover is a homotopy pullback of mapping spaces.** -/
theorem isWeakEquivalence_square_precomp_dg (T : (semifreeAlgebras k).Obj)
    (hu : ∀ (m : ℕ), ∀ t ∈ Z.1.obj.deg ((m : ℤ) + 1), ∃ s, u.hom.toAlgHom s = t)
    (hsurj : Function.Surjective (fibreLift p q hpq).hom.toAlgHom)
    (hker : ∀ x, (fibreLift p q hpq).hom.toAlgHom x = 0 → A.1.obj.d x = 0 →
      ∃ c, (fibreLift p q hpq).hom.toAlgHom c = 0 ∧ A.1.obj.d c = x)
    (g : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) ⟶ DGAlgebra k)
    (hg : g = strictSquare (modelSquare p q u v hpq)) :
    HigherCat.IsWeakEquivalence
      (pullback.lift (mapOver.precomp upperArm rfl (sliceEnd (dgVertex T)))
        (mapOver.precomp lowerArm rfl (sliceEnd (dgVertex T)))
        (by
          rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]
          apply precomp_congr
          exact δ_zero_upperArm) :
        mapOver g (sliceEnd (dgVertex T)) ⟶ pullback
          (mapOver.precomp (stdSimplex.δ (0 : Fin 2))
            (rfl : stdSimplex.δ (0 : Fin 2) ≫ upperArm ≫ g = _) (sliceEnd (dgVertex T)))
          (mapOver.precomp (stdSimplex.δ (0 : Fin 2))
            (by rw [reassoc_of% δ_zero_upperArm] :
              stdSimplex.δ (0 : Fin 2) ≫ lowerArm ≫ g = stdSimplex.δ (0 : Fin 2) ≫ upperArm ≫ g)
            (sliceEnd (dgVertex T)))) := by
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y ↦ kanComplex_mapsUnderForms Y.1 X.2
  have h₀ : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) := by decide
  have h₁ : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) := by decide
  have eu := (congrArg (eHomWhiskerLeft SSet T) (modelSquare_map_upper hpq h₀)).trans
    (eHomWhiskerLeft_homOfMap T u)
  have ev := (congrArg (eHomWhiskerLeft SSet T) (modelSquare_map_lower hpq h₁)).trans
    (eHomWhiskerLeft_homOfMap T v)
  let φ : sHom T A ⟶ pullback (eHomWhiskerLeft SSet T
      ((modelSquare p q u v hpq).map (homOfLE h₀)))
      (eHomWhiskerLeft SSet T ((modelSquare p q u v hpq).map (homOfLE h₁))) :=
    pullback.lift (mapsPostcomp T.1 p) (mapsPostcomp T.1 q) (by
      rw [eu, ev]
      exact (mapsPostcomp_comp _ _).symm.trans
        ((congrArg (mapsPostcomp T.1) hpq).trans (mapsPostcomp_comp _ _)))
  refine isWeakEquivalence_square_precomp (modelSquare p q u v hpq) (dgVertex T) g hg ?_
    (φ := φ) ?_ ?_ ?_
  · exact (eu ▸ fibration_mapsPostcomp_of_surjective_pos u T.2 hu : _)
  · exact (pullback.lift_fst _ _ _).trans ((congrArg (eHomWhiskerLeft SSet T)
      (modelSquare_map_first hpq _)).trans (eHomWhiskerLeft_homOfMap T p)).symm
  · exact (pullback.lift_snd _ _ _).trans ((congrArg (eHomWhiskerLeft SSet T)
      (modelSquare_map_second hpq _)).trans (eHomWhiskerLeft_homOfMap T q)).symm
  · have key : ∀ (a : (sHom T X : SSet.{u}) ⟶ sHom T Z) (b : (sHom T Y : SSet.{u}) ⟶ sHom T Z),
        a = mapsPostcomp T.1 u → b = mapsPostcomp T.1 v → ∀ h,
        HigherCat.IsWeakEquivalence
          (pullback.lift (mapsPostcomp T.1 p) (mapsPostcomp T.1 q) h : _ ⟶ pullback a b) := by
      rintro a b rfl rfl h
      exact isWeakEquivalence_pullback_lift_mapsPostcomp u v T.2 p q hpq hsurj hker
    exact key _ _ eu ev _

end DerivedGeometry

end
