import Canon.ClassicalLanglands.ClosedSubfunctor
import Canon.ClassicalLanglands.IndScheme
import Canon.Lemmas.AlgebraicGeometry.ClosedCondition

/-!
# Closed subfunctors of the points of a scheme

A closed subfunctor of the functor of points of a scheme consists of the points of a closed
subscheme.

## Main result

* `AlgebraicGeometry.exists_isClosedImmersion_range_points_eq`
-/

noncomputable section

universe u w

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k]

/-- The points of a scheme over `k` in a lift of the universe. -/
abbrev schemePointsUlift (Y : Over (Spec (CommRingCat.of k))) : CommAlgCat.{u} k ⥤ Type (max u w) :=
  (Scheme.schemePoints (CommRingCat.of k)).obj Y ⋙ uliftFunctor.{w}

/-- The spectrum of an algebra as a scheme over `k`. -/
abbrev algSpecObj (R : CommAlgCat.{u} k) : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op R)

theorem algSpecObj_hom (R : CommAlgCat.{u} k) :
    (algSpecObj R).hom = Spec.map (CommRingCat.ofHom (algebraMap k R)) :=
  rfl

/-- A morphism over `k` from the spectrum of an algebra, as a point. -/
def schemePoint {Y : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
    (g : Spec (CommRingCat.of R) ⟶ Y.left)
    (hg : g ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap k R))) :
    (schemePointsUlift.{u, w} Y).obj R :=
  ULift.up (Over.homMk (U := algSpecObj R) g (hg.trans (algSpecObj_hom R).symm))

theorem schemePoint_map {Y : Over (Spec (CommRingCat.of k))} {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (g : Spec (CommRingCat.of R) ⟶ Y.left)
    (hg : g ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (hg' : (Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫ g) ≫ Y.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k S))) :
    (schemePointsUlift.{u, w} Y).map φ (schemePoint g hg) =
      schemePoint (Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫ g) hg' :=
  ULift.down_injective (Over.OverMorphism.ext rfl)

theorem schemePoint_eta {Y : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
    (y : (schemePointsUlift.{u, w} Y).obj R) :
    ∃ h, schemePoint (Y := Y) (R := R) y.down.left h = y :=
  ⟨(Over.w y.down).trans (algSpecObj_hom R), rfl⟩

/-- A closed subfunctor of the functor of points of a scheme over `k` is the image of the points
of a closed subscheme. -/
theorem exists_isClosedImmersion_range_points_eq {Y : Over (Spec (CommRingCat.of k))}
    (Z : Subfunctor (schemePointsUlift.{u, w} Y)) (hZ : IsClosedSubfunctor Z) :
    ∃ (X : Over (Spec (CommRingCat.of k))) (i : X ⟶ Y), IsClosedImmersion i.left ∧
      ∀ (R : CommAlgCat.{u} k) (y : (schemePointsUlift.{u, w} Y).obj R),
        y ∈ Z.obj R ↔ ∃ x : (schemePointsUlift.{u, w} X).obj R, x.down ≫ i = y.down := by
  let C : ∀ A : CommRingCat.{u}, (Spec A ⟶ Y.left) → Prop := fun A g =>
    letI : Algebra k A := (Spec.preimage (g ≫ Y.hom)).hom.toAlgebra
    ∀ h, schemePoint (R := CommAlgCat.of k A) g h ∈ Z.obj (CommAlgCat.of k A)
  have hC : ∀ (A : CommRingCat.{u}) (g : Spec A ⟶ Y.left), ∃ I : Ideal A,
      ∀ (B : CommRingCat.{u}) (f : A ⟶ B), C B (Spec.map f ≫ g) ↔ I ≤ RingHom.ker f.hom := by
    intro A g
    let : Algebra k A := (Spec.preimage (g ≫ Y.hom)).hom.toAlgebra
    have hg : g ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap k A)) :=
      (Spec.map_preimage (g ≫ Y.hom)).symm
    obtain ⟨I, hI⟩ := hZ (CommAlgCat.of k A) (schemePoint (R := CommAlgCat.of k A) g hg)
    refine ⟨I, fun B f => ?_⟩
    let aB : Algebra k B := (Spec.preimage ((Spec.map f ≫ g) ≫ Y.hom)).hom.toAlgebra
    have hcomm : algebraMap k B = f.hom.comp (algebraMap k A) := by
      refine congrArg CommRingCat.Hom.hom
        (a₁ := Spec.preimage ((Spec.map f ≫ g) ≫ Y.hom))
        (a₂ := Spec.preimage (g ≫ Y.hom) ≫ f) (Spec.map_injective ?_)
      rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, Category.assoc]
    have hB : (Spec.map f ≫ g) ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap k B)) :=
      (Spec.map_preimage ((Spec.map f ≫ g) ≫ Y.hom)).symm
    let φ : CommAlgCat.of k A ⟶ CommAlgCat.of k B :=
      CommAlgCat.ofHom { f.hom with commutes' := fun r => (RingHom.congr_fun hcomm r).symm }
    refine Iff.trans ?_ (Iff.trans (hI _ φ) ⟨fun h a ha => h a ha, fun h a ha => h ha⟩)
    rw [schemePoint_map φ g hg hB]
    exact ⟨fun h => h hB, fun h _ => h⟩
  obtain ⟨X, i, hi, hX⟩ := exists_isClosedImmersion_forall_factors_iff C hC
  refine ⟨Over.mk (i ≫ Y.hom), Over.homMk i rfl, hi, fun R y => ?_⟩
  obtain ⟨hy, hy'⟩ := schemePoint_eta y
  have halg : (Spec.preimage (y.down.left ≫ Y.hom)).hom.toAlgebra =
      (inferInstance : Algebra k R) := by
    refine Algebra.algebra_ext _ _ fun r => ?_
    show (Spec.preimage (y.down.left ≫ Y.hom)).hom r = algebraMap k R r
    rw [show Spec.preimage (y.down.left ≫ Y.hom) = CommRingCat.ofHom (algebraMap k R) from
      Spec.map_injective ((Spec.map_preimage _).trans hy)]
    rfl
  have hC' : C (CommRingCat.of R) y.down.left ↔ y ∈ Z.obj R := by
    show (letI : Algebra k R := (Spec.preimage (y.down.left ≫ Y.hom)).hom.toAlgebra
      ∀ h, schemePoint (R := CommAlgCat.of k R) y.down.left h ∈ Z.obj (CommAlgCat.of k R)) ↔ _
    rw [halg]
    exact ⟨fun h => (congrArg (· ∈ Z.obj R) hy').mp (h hy),
      fun h _ => (congrArg (· ∈ Z.obj R) hy').mpr h⟩
  refine hC'.symm.trans ((hX _ _).symm.trans ?_)
  refine ⟨fun ⟨h, e⟩ => ?_, fun ⟨x, e⟩ => ⟨x.down.left, congrArg (fun m => m.left) e⟩⟩
  have hw : h ≫ (Over.mk (i ≫ Y.hom)).hom = Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
    exact (Category.assoc h i Y.hom).symm.trans ((congrArg (· ≫ Y.hom) e).trans hy)
  exact ⟨schemePoint h hw, Over.OverMorphism.ext e⟩

end AlgebraicGeometry
