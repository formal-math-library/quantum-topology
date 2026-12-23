import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Topology
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.ClosedSubscheme
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Shear
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# A closed part of the twisted product as a projective scheme over the target of convolution

Let `C` be a closed subfunctor of `Gr ×̃ Gr` that projects to `A` and maps to `B` under the
convolution map, with `A` represented by a projective scheme and `B` by any scheme.  By shearing,
`C` is a closed subscheme of the product of the two schemes, so it is represented by a scheme that
is projective over `B` through the convolution map.

## Main results

* `AlgebraicGeometry.exists_scheme_of_closed_subset_range`: a closed subfunctor inside an injective
  image of a scheme is a scheme.
* `AlgebraicGeometry.exists_projective_of_twisted`: projectivity of the convolution map.
-/

noncomputable section

universe u w

open CategoryTheory Opposite Limits

namespace AlgebraicGeometry

section General

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type (max u w)}

/-- The map of points of a map of schemes over `k`. -/
abbrev schemePointsMap {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) :
    schemePointsUlift.{u, w} X ⟶ schemePointsUlift.{u, w} Y :=
  Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map f) uliftFunctor.{w}

theorem schemePointsMap_app {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
    (R : CommAlgCat.{u} k) (x : (schemePointsUlift.{u, w} X).obj R) :
    ((schemePointsMap.{u, w} f).app R x).down = x.down ≫ f :=
  rfl

/-- The map of points of a composite. -/
theorem schemePointsMap_comp_app {X Y Z : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) (g : Y ⟶ Z)
    (R : CommAlgCat.{u} k) (x : (schemePointsUlift.{u, w} X).obj R) :
    (schemePointsMap.{u, w} g).app R ((schemePointsMap.{u, w} f).app R x) =
      (schemePointsMap.{u, w} (f ≫ g)).app R x :=
  ULift.down_injective (Category.assoc x.down f g)

/-- A closed subfunctor contained in the injective image of the points of a scheme is represented
by a closed subscheme. -/
theorem exists_scheme_of_closed_subset_range {P : Over (Spec (CommRingCat.of k))}
    (η : schemePointsUlift.{u, w} P ⟶ F) (hη : ∀ R, Function.Injective (η.app R))
    {C : Subfunctor F} (hC : IsClosedSubfunctor C)
    (hrange : ∀ R, ∀ c ∈ C.obj R, ∃ z, η.app R z = c) :
    ∃ (X : Over (Spec (CommRingCat.of k))) (i : X ⟶ P)
      (e : schemePointsUlift.{u, w} X ≅ C.toFunctor),
      IsClosedImmersion i.left ∧ e.hom ≫ Subfunctor.ι C = schemePointsMap.{u, w} i ≫ η := by
  obtain ⟨Z, hZ, hZ'⟩ := hC.exists_comap (fun R => η.app R)
    fun φ z => NatTrans.naturality_apply η φ z
  obtain ⟨X, i, hi, hX⟩ := exists_isClosedImmersion_range_points_eq Z hZ
  have hmem : ∀ (R : CommAlgCat.{u} k) (x : (schemePointsUlift.{u, w} X).obj R),
      (schemePointsMap.{u, w} i ≫ η).app R x ∈ C.obj R := fun R x => by
    have := (hX R ((schemePointsMap.{u, w} i).app R x)).2
      ⟨x, (schemePointsMap_app i R x).symm⟩
    rwa [hZ' R] at this
  let t : schemePointsUlift.{u, w} X ⟶ C.toFunctor := Subfunctor.lift
    (schemePointsMap.{u, w} i ≫ η) (fun R => by
      rintro _ ⟨x, rfl⟩
      exact hmem R x)
  have : ∀ R, IsIso (t.app R) := fun R => (isIso_iff_bijective _).2 ⟨fun x x' h => by
      have h' := congrArg ULift.down (hη R (congrArg Subtype.val h :))
      replace h' : x.down ≫ i = x'.down ≫ i := h'
      exact ULift.down_injective (Over.OverMorphism.ext
        ((cancel_mono i.left).1 (congrArg (fun m => m.left) h'))), fun c => by
      obtain ⟨z, hz⟩ := hrange R c.1 c.2
      obtain ⟨x, hx⟩ := (hX R z).1 (by rw [hZ' R]; exact (congrArg (· ∈ C.obj R) hz).mpr c.2)
      refine ⟨x, Subtype.ext ?_⟩
      exact (congrArg (η.app R) (ULift.down_injective
        ((schemePointsMap_app i R x).trans hx) :
          (schemePointsMap.{u, w} i).app R x = z)).trans hz⟩
  have := NatIso.isIso_of_isIso_app t
  exact ⟨X, i, asIso t, hi, rfl⟩

end General

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The product of two schemes over `k` maps to the twisted product, by shearing, when its factors
map to `Gr`. -/
theorem exists_pairing_twistedSquare {XA XB P : Over (Spec (CommRingCat.of k))} (p₁ : P ⟶ XA)
    (p₂ : P ⟶ XB) (a : schemePointsUlift.{u, u + 1} XA ⟶ loopQuotient k H)
    (b : schemePointsUlift.{u, u + 1} XB ⟶ loopQuotient k H) :
    ∃ η : schemePointsUlift.{u, u + 1} P ⟶ twistedSquare k H, ∀ R z,
      (twistedFst k H).app R (η.app R z) = a.app R ((schemePointsMap.{u, u + 1} p₁).app R z) ∧
      (convolutionMul k H).app R (η.app R z) =
        b.app R ((schemePointsMap.{u, u + 1} p₂).app R z) := by
  refine ⟨FunctorToTypes.prod.lift (schemePointsMap.{u, u + 1} p₁ ≫ a)
    (schemePointsMap.{u, u + 1} p₂ ≫ b) ≫ (twistedShear k H).inv, fun R z => ?_⟩
  have h := (twistedShear k H).inv_hom_id_app_apply R ((FunctorToTypes.prod.lift
    (schemePointsMap.{u, u + 1} p₁ ≫ a) (schemePointsMap.{u, u + 1} p₂ ≫ b)).app R z)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- A closed subfunctor of `Gr ×̃ Gr` over a projective scheme and a scheme is represented by a
scheme, projective over the second through the convolution map. -/
theorem exists_projective_of_twisted {C : Subfunctor (twistedSquare k H)}
    (hC : IsClosedSubfunctor C) {A B : Subfunctor (loopQuotient k H)}
    (hfst : ∀ (R : CommAlgCat.{u} k), ∀ p ∈ C.obj R, (twistedFst k H).app R p ∈ A.obj R)
    (hmul : ∀ (R : CommAlgCat.{u} k), ∀ p ∈ C.obj R, (convolutionMul k H).app R p ∈ B.obj R)
    {XA XB : Over (Spec (CommRingCat.of k))}
    (eA : schemePointsUlift.{u, u + 1} XA ≅ A.toFunctor)
    (eB : schemePointsUlift.{u, u + 1} XB ≅ B.toFunctor)
    {n : ℕ} (j : XA.left ⟶ projectiveSpaceRing n (CommRingCat.of k)) [IsClosedImmersion j]
    (hj : j ≫ projectiveSpaceToBase n (CommRingCat.of k) = XA.hom) :
    ∃ (X : Over (Spec (CommRingCat.of k))) (f : X ⟶ XB)
      (e : schemePointsUlift.{u, u + 1} X ≅ C.toFunctor),
      Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map f) uliftFunctor.{u + 1} ≫
          eB.hom ≫ Subfunctor.ι _ = e.hom ≫ Subfunctor.ι _ ≫ convolutionMul k H ∧
        IsProjectiveOver f := by
  let P : Over (Spec (CommRingCat.of k)) := Over.mk (pullback.fst XA.hom XB.hom ≫ XA.hom)
  let p₁ : P ⟶ XA := Over.homMk (pullback.fst XA.hom XB.hom) rfl
  let p₂ : P ⟶ XB := Over.homMk (pullback.snd XA.hom XB.hom) pullback.condition.symm
  obtain ⟨η, hη⟩ := exists_pairing_twistedSquare p₁ p₂ (eA.hom ≫ Subfunctor.ι A)
    (eB.hom ≫ Subfunctor.ι B)
  have hAinj : ∀ R, Function.Injective ((eA.hom ≫ Subfunctor.ι A).app R) := fun R z z' h =>
    ((isIso_iff_bijective _).1 (inferInstance : IsIso (eA.hom.app R))).1 (Subtype.ext h)
  have hBinj : ∀ R, Function.Injective ((eB.hom ≫ Subfunctor.ι B).app R) := fun R z z' h =>
    ((isIso_iff_bijective _).1 (inferInstance : IsIso (eB.hom.app R))).1 (Subtype.ext h)
  have hinj : ∀ R, Function.Injective (η.app R) := by
    intro R z z' h
    have ha := congrArg ((twistedFst k H).app R) h
    rw [(hη R z).1, (hη R z').1] at ha
    have ha' := congrArg (fun m => m.down.left) (hAinj R ha)
    have hb := congrArg ((convolutionMul k H).app R) h
    rw [(hη R z).2, (hη R z').2] at hb
    have hb' := congrArg (fun m => m.down.left) (hBinj R hb)
    exact ULift.down_injective (Over.OverMorphism.ext (pullback.hom_ext ha' hb'))
  have hrange : ∀ R, ∀ c ∈ C.obj R, ∃ z, η.app R z = c := by
    intro R c hc
    obtain ⟨a, ha⟩ := ((isIso_iff_bijective _).1 (inferInstance : IsIso (eA.hom.app R))).2
      ⟨_, hfst R c hc⟩
    obtain ⟨b, hb⟩ := ((isIso_iff_bijective _).1 (inferInstance : IsIso (eB.hom.app R))).2
      ⟨_, hmul R c hc⟩
    refine ⟨ULift.up (Over.homMk (pullback.lift a.down.left b.down.left
      ((Over.w a.down).trans (Over.w b.down).symm))
      ((pullback.lift_fst_assoc _ _ _ _).trans (Over.w a.down))), twistedSquare_ext ?_ ?_⟩
    · refine (hη R _).1.trans ((congrArg ((eA.hom ≫ Subfunctor.ι A).app R) ?_).trans
        (congrArg Subtype.val ha))
      exact ULift.down_injective (Over.OverMorphism.ext (pullback.lift_fst _ _ _))
    · refine (hη R _).2.trans ((congrArg ((eB.hom ≫ Subfunctor.ι B).app R) ?_).trans
        (congrArg Subtype.val hb))
      exact ULift.down_injective (Over.OverMorphism.ext (pullback.lift_snd _ _ _))
  obtain ⟨X, i, e, hi, he⟩ := exists_scheme_of_closed_subset_range η hinj hC hrange
  refine ⟨X, i ≫ p₂, e, ?_, n,
    i.left ≫ pullback.map XA.hom XB.hom (projectiveSpaceToBase n (CommRingCat.of k)) XB.hom
      j (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hj]) (by rw [Category.comp_id, Category.id_comp]) ≫
        (pullbackSymmetry _ _).hom, ?_, ?_⟩
  · rw [← Category.assoc e.hom, he]
    ext R x
    refine Eq.trans ?_ (hη R ((schemePointsMap.{u, u + 1} i).app R x)).2.symm
    exact congrArg ((eB.hom ≫ Subfunctor.ι B).app R) (schemePointsMap_comp_app i p₂ R x).symm
  · have hcomp : MorphismProperty.IsStableUnderComposition
        (@IsClosedImmersion : MorphismProperty Scheme.{u}) :=
      ⟨fun f g _ _ => inferInstanceAs (IsClosedImmersion (f ≫ g))⟩
    have : IsClosedImmersion (pullback.map XA.hom XB.hom
        (projectiveSpaceToBase n (CommRingCat.of k)) XB.hom j (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, hj]) (by rw [Category.comp_id, Category.id_comp])) :=
      MorphismProperty.pullbackMap (P := (@IsClosedImmersion : MorphismProperty Scheme.{u}))
        inferInstance inferInstance hj.symm (Category.id_comp _).symm
    infer_instance
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, Over.comp_left, p₂, Over.homMk_left]
    exact congrArg (i.left ≫ ·) ((pullback.lift_snd _ _ _).trans (Category.comp_id _))

end AlgebraicGeometry
