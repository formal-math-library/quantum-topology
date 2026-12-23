import Canon.Lemmas.ClassicalLanglands.DModule.StructureHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImageHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointModules
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily

/-!
# Holonomic complexes on the point

The structure module in degree zero is an object of `Hol(pt)` whose non-zero endomorphisms of
shifts are invertible and which generates `Hol(pt)`.

## Main definitions

* `ClassicalLanglands.ProperComparison.holUnit`: the structure module of the point in `Hol(pt)`.

## Main results

* `ClassicalLanglands.ProperComparison.isIso_of_ne_zero_holUnit`
* `ClassicalLanglands.ProperComparison.prop_holUnit_generates`
-/

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry DerivedCategory

noncomputable section

namespace ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] sectionsAlgebra operatorsRing

theorem holonomicComplexes_single (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M) :
    holonomicComplexes X ((singleFunctor _ 0).obj M) := by
  refine ⟨⟨⟨0, inferInstanceAs (IsGE ((singleFunctor _ 0).obj M) 0)⟩,
    ⟨0, inferInstanceAs (IsLE ((singleFunctor _ 0).obj M) 0)⟩⟩, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    exact ObjectProperty.prop_of_iso _ ((singleFunctorCompHomologyFunctorIso _ 0).app M).symm hM
  · exact ObjectProperty.prop_of_isZero _ (isZero_homology_singleFunctor_obj M hn)

omit [CharZero k] in
theorem isIso_of_eq_smul_id {C : Type*} [Category C] [Preadditive C] [Linear k C] {A : C}
    {f : A ⟶ A} {c : k} (hf : f = c • 𝟙 A) (hc : c ≠ 0) : IsIso f :=
  ⟨c⁻¹ • 𝟙 A, by rw [hf]; simp [smul_smul, inv_mul_cancel₀ hc],
    by rw [hf]; simp [smul_smul, mul_inv_cancel₀ hc]⟩

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The structure module of the point, in degree zero, in `Hol(pt)`. -/
def holUnit : Hol.{w} (point (k := k)) :=
  ⟨(singleFunctor _ 0).obj (structureModule (point (k := k)).obj),
    holonomicComplexes_single _ isHolonomicDModule_structureModule⟩

omit [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The scheme of the point as a smooth variety. The facts about the point are stated below for
any scheme equal to it: read through this equation they need no unfolding of derived functors. -/
theorem obj_point : (point (k := k)).obj = Point.point k := rfl

omit [CharZero k] in
theorem eq_zero_or_isIso_single {X : Over (Spec (CommRingCat.of k))} (hX : X = Point.point k)
    (f : (singleFunctor _ 0).obj (structureModule X) ⟶
      (singleFunctor _ 0).obj (structureModule X)) : f = 0 ∨ IsIso f := by
  subst hX
  obtain ⟨c, hc⟩ := Point.exists_eq_smul_id_single f
  rcases eq_or_ne c 0 with rfl | hc0
  · exact .inl (hc.trans (zero_smul k _))
  · exact .inr (isIso_of_eq_smul_id hc hc0)

omit [CharZero k] in
theorem subsingleton_hom_shift_single {X : Over (Spec (CommRingCat.of k))}
    (hX : X = Point.point k) {m : ℤ} (hm : m ≠ 0) :
    Subsingleton ((singleFunctor _ 0).obj (structureModule X) ⟶
      ((singleFunctor _ 0).obj (structureModule X))⟦m⟧) := by
  subst hX
  exact Point.subsingleton_hom_shift hm

omit [CharZero k] in
theorem id_single_ne_zero {X : Over (Spec (CommRingCat.of k))} (hX : X = Point.point k) :
    𝟙 ((singleFunctor _ 0).obj (structureModule X)) ≠ 0 := by
  subst hX
  exact Point.id_single_ne_zero

omit [CharZero k] in
theorem prop_of_holonomicComplexes_point {X : Over (Spec (CommRingCat.of k))}
    (hX : X = Point.point k)
    (Q : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))))
    [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    (hQ : Q ((singleFunctor _ 0).obj (structureModule X)))
    (N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (hN : holonomicComplexes X N) : Q N := by
  subst hX
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hH⟩ := hN
  exact Point.prop_of_bounded Q hQ N a b hH

/-- A non-zero endomorphism of a shift of the unit object is invertible. -/
theorem isIso_of_ne_zero_holUnit (n : ℤ)
    (g : (holUnit (k := k))⟦n⟧ ⟶ (holUnit (k := k))⟦n⟧) (hg : g ≠ 0) : IsIso g := by
  obtain ⟨g₀, rfl⟩ := (shiftFunctor (Hol.{w} (point (k := k))) n).map_surjective g
  rcases eq_zero_or_isIso_single (obj_point (k := k)) g₀.hom with h0 | hiso
  · refine absurd ?_ hg
    have : g₀ = 0 := ObjectProperty.hom_ext _ h0
    rw [this, Functor.map_zero]
  · have : IsIso ((holonomicComplexes (point (k := k)).obj).ι.map g₀) := hiso
    have := isIso_of_reflects_iso g₀ (holonomicComplexes (point (k := k)).obj).ι
    infer_instance

/-- The unit object generates `Hol(pt)`. -/
theorem prop_holUnit_generates (Q : ObjectProperty (Hol.{w} (point (k := k)))) [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] (hQ : Q holUnit) (N : Hol.{w} (point (k := k))) : Q N := by
  let Q' := Q.map (holonomicComplexes (point (k := k)).obj).ι
  have htri : Q'.IsTriangulated := inferInstance
  have hiso : Q'.IsClosedUnderIsomorphisms := inferInstance
  obtain ⟨N', hN', ⟨e⟩⟩ := @prop_of_holonomicComplexes_point k _ _ _ obj_point Q' htri hiso
    ⟨holUnit, hQ, ⟨Iso.refl _⟩⟩ N.obj N.property
  exact Q.prop_of_iso ((holonomicComplexes (point (k := k)).obj).fullyFaithfulι.preimageIso e) hN'

end ClassicalLanglands.ProperComparison
