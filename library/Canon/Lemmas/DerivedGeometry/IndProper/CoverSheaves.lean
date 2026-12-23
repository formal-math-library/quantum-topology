import Canon.Lemmas.CategoryTheory.Triangulated.GluedPair
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCover

/-!
# Sheaves on a prestack covered by two subprestacks

Let the points of a prestack be covered by those of two subprestacks whose intersection is given.
Then quasi-coherent sheaves glue from the two in homotopy categories: sheaves with an isomorphism
on the intersection glue, compatible morphisms lift, and isomorphisms are detected on the parts.

## Main results

* `DerivedGeometry.Prestack.exists_gluedPair`: pullbacks to the parts form a glued pair.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

/-- The restrictions of sections to the parts of a cover form a glued pair. -/
theorem InfinityCat.MarkedPair.IsSectionsCover.exists_gluedPair {X S T K KA KC P : SSet.{u}}
    {q : X ⟶ S} {g : K ⊗ T ⟶ S} {gA : KA ⊗ T ⟶ S} {gC : KC ⊗ T ⟶ S} {gP : P ⊗ T ⟶ S}
    {t : T _⦋0⦌} {i : KA ⟶ K} {j : KC ⟶ K} {a : P ⟶ KA} {b : P ⟶ KC} [Mono i] [Mono j] [Mono b]
    [Quasicategory S] [Quasicategory T]
    {RA : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q gA t : SSet.{u})}
    {RC : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q gC t : SSet.{u})}
    {FA : (sectionsAt q gA t : SSet.{u}) ⟶ (sectionsAt q gP t : SSet.{u})}
    {FC : (sectionsAt q gC t : SSet.{u}) ⟶ (sectionsAt q gP t : SSet.{u})}
    (H : IsSectionsCover q i j a b RA RC FA FC) (hq : IsCoCartesianFibration q)
    {R₀ R₁ S₀ S₁} (hRA : (hoFunctor.map RA).toFunctor = R₀)
    (hRC : (hoFunctor.map RC).toFunctor = R₁) (hFA : (hoFunctor.map FA).toFunctor = S₀)
    (hFC : (hoFunctor.map FC).toFunctor = S₁) (hw : R₀ ⋙ S₀ = R₁ ⋙ S₁) :
    ∃ P : Triangulated.GluedPair R₀ R₁ S₀ S₁,
      ∀ M, P.iso M = eqToIso (CategoryTheory.Functor.congr_obj hw M) := by
  subst hRA hRC hFA hFC
  refine ⟨{
    iso := fun M => eqToIso (CategoryTheory.Functor.congr_obj hw M)
    natural := fun f => ?_
    lift := fun f₀ f₁ h => H.exists_map_eq hq f₀ f₁ hw h
    detect := fun f _ _ => H.isIso_of_isIso hq f
    glue := fun X₀ X₁ φ => H.exists_obj hq φ hw }, fun M => rfl⟩
  have e := CategoryTheory.Functor.congr_hom hw f
  simp only [Functor.comp_map] at e
  rw [e]
  simp

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- A monomorphism on points is one on dg points. -/
theorem mono_dgPointsMap {X Y : Prestack k} (f : X ⟶ Y) [Mono (Hom.points f)] :
    Mono (dgPointsMap f) :=
  (NatTrans.mono_iff_mono_app _).2 fun Δ => (mono_iff_injective _).2 fun _ _ h => Subtype.ext
    (Prod.ext ((mono_iff_injective ((Hom.points f).app Δ)).1 inferInstance
      (congrArg (fun z => z.1.1) h :)) (congrArg (fun z => z.1.2) h :))

/-- A map of prestacks keeps the algebra of a point. -/
theorem proj_app_points {X Y : Prestack k} (f : X ⟶ Y) (Δ : SimplexCategoryᵒᵖ)
    (x : X.points.obj Δ) : Y.proj.app Δ ((Hom.points f).app Δ x) = X.proj.app Δ x := by
  rw [← NatTrans.comp_app_apply, Hom.points_proj]

variable [Algebra ℚ k] {X U₀ U₁ V : Prestack k}

/-- Pullback of sheaves restricts their families along the map of dg points. -/
theorem whiskerLeft_underlyingPullback_family {Y : Prestack k} (f : X ⟶ Y) :
    (dgPoints X : SSet.{u + 1}) ◁ underlyingPullback f ≫
        MarkedPair.sectionFamily (moduleFamilyProj k)
          (dgPoints.algebra X ▷ InfinityCat.NFin.{u + 1}) (InfinityCat.NFin.pt.{u + 1} 1) =
      dgPointsMap f ▷ _ ≫ MarkedPair.sectionFamily (moduleFamilyProj k)
        (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}) (InfinityCat.NFin.pt.{u + 1} 1) :=
  MarkedPair.whiskerLeft_sectionFamily_of_pre rfl

/-- The pullback of sheaves is the functor of the restriction of sections. -/
private theorem toFunctor_map_underlyingPullback {Y : Prestack k} (f : X ⟶ Y) :
    (hoFunctor.map (underlyingPullback f)).toFunctor = sheafPullback f :=
  rfl

variable (i : U₀ ⟶ X) (j : U₁ ⟶ X) (a : V ⟶ U₀) (b : V ⟶ U₁) (w : a ≫ i = b ≫ j)

include w in
/-- The pullbacks of sheaves to the parts of a cover and on to the intersection restrict
sections. -/
theorem isSectionsCover_underlyingPullback
    (hcov : ∀ (Δ : SimplexCategoryᵒᵖ) (x : X.points.obj Δ),
      (∃ y, (Hom.points i).app Δ y = x) ∨ ∃ y, (Hom.points j).app Δ y = x)
    (hint : ∀ (Δ : SimplexCategoryᵒᵖ) (x : U₀.points.obj Δ) (y : U₁.points.obj Δ),
      (Hom.points i).app Δ x = (Hom.points j).app Δ y →
        ∃ p, (Hom.points a).app Δ p = x ∧ (Hom.points b).app Δ p = y) :
    MarkedPair.IsSectionsCover (moduleFamilyProj k) (dgPointsMap i) (dgPointsMap j)
      (dgPointsMap a) (dgPointsMap b) (underlyingPullback i) (underlyingPullback j)
      (underlyingPullback a) (underlyingPullback b) where
  cover Δ := by
    rintro ⟨⟨x, R⟩, hx⟩
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hcov Δ x
    · refine Or.inl ⟨⟨(y, R), ?_⟩, rfl⟩
      exact (proj_app_points i Δ y).symm.trans hx
    · refine Or.inr ⟨⟨(y, R), ?_⟩, rfl⟩
      exact (proj_app_points j Δ y).symm.trans hx
  inter Δ := by
    rintro ⟨⟨x, R⟩, hx⟩ ⟨⟨y, R'⟩, hy⟩ h
    obtain rfl : R = R' := (congrArg (fun z => z.1.2) h :)
    obtain ⟨p, rfl, rfl⟩ := hint Δ x y (congrArg (fun z => z.1.1) h :)
    refine ⟨⟨(p, R), ?_⟩, rfl, rfl⟩
    exact (proj_app_points a Δ p).symm.trans hx
  comm := by rw [← dgPointsMap_comp, ← dgPointsMap_comp, w]
  baseA := by rw [← comp_whiskerRight, dgPointsMap_algebra]
  baseC := by rw [← comp_whiskerRight, dgPointsMap_algebra]
  baseP := by rw [← comp_whiskerRight, dgPointsMap_algebra]
  familyA := whiskerLeft_underlyingPullback_family i
  familyC := whiskerLeft_underlyingPullback_family j
  familyA' := whiskerLeft_underlyingPullback_family a
  familyC' := whiskerLeft_underlyingPullback_family b

include w in
/-- **Sheaves on a covered prestack glue**, the agreement being the strict one. -/
theorem exists_gluedPair [Mono (Hom.points i)] [Mono (Hom.points j)] [Mono (Hom.points b)]
    (hcov : ∀ (Δ : SimplexCategoryᵒᵖ) (x : X.points.obj Δ),
      (∃ y, (Hom.points i).app Δ y = x) ∨ ∃ y, (Hom.points j).app Δ y = x)
    (hint : ∀ (Δ : SimplexCategoryᵒᵖ) (x : U₀.points.obj Δ) (y : U₁.points.obj Δ),
      (Hom.points i).app Δ x = (Hom.points j).app Δ y →
        ∃ p, (Hom.points a).app Δ p = x ∧ (Hom.points b).app Δ p = y) :
    ∃ P : Triangulated.GluedPair (sheafPullback i) (sheafPullback j) (sheafPullback a)
      (sheafPullback b), ∀ M,
        P.iso M = eqToIso (CategoryTheory.Functor.congr_obj (sheafPullback_square w) M) := by
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := mono_dgPointsMap i
  have := mono_dgPointsMap j
  have := mono_dgPointsMap b
  exact (isSectionsCover_underlyingPullback i j a b w hcov hint).exists_gluedPair hq
    (toFunctor_map_underlyingPullback i) (toFunctor_map_underlyingPullback j)
    (toFunctor_map_underlyingPullback a) (toFunctor_map_underlyingPullback b)
    (sheafPullback_square w)

end DerivedGeometry.Prestack
