import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Operations for the comparison of direct images along proper maps

The proof that `f_!` and `f_*` agree for proper `f` uses only formal properties of the operations
on holonomic complexes: adjunctions, compositions, base change, closed and open immersions, the
projective line, and detection of zero by points. They are collected in a structure over any
assignment of triangulated categories to smooth separated schemes of finite type over a field, so
that the proof does not depend on the construction of the operations. This file draws the first
consequences: restriction to opens, supports and excision.

## Main definitions

* `ClassicalLanglands.ProperComparison.SmoothVariety`
* `ClassicalLanglands.ProperComparison.Operations`
* `ClassicalLanglands.ProperComparison.Operations.vanishesOn`

## Main results

* `ClassicalLanglands.ProperComparison.Operations.isZero_of_cover`
* `ClassicalLanglands.ProperComparison.Operations.isIso_unit_app_of_vanishesOn`: excision.
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ClassicalLanglands.ProperComparison

variable (k : Type u) [Field k]

/-- Smooth separated schemes of finite type over a field. -/
abbrev smoothSeparated : ObjectProperty (Over (Spec (CommRingCat.of k))) := fun X =>
  Smooth X.hom ∧ IsSeparated X.hom ∧ QuasiCompact X.hom

/-- The category of smooth separated schemes of finite type over a field. -/
abbrev SmoothVariety := (smoothSeparated k).FullSubcategory

variable {k}

/-- The point. -/
def point : SmoothVariety k :=
  ⟨Over.mk (𝟙 _), inferInstanceAs (Smooth (𝟙 _)), inferInstanceAs (IsSeparated (𝟙 _)),
    inferInstanceAs (QuasiCompact (𝟙 _))⟩

/-- An open subscheme. -/
def restrictOpen (X : SmoothVariety k) (U : X.obj.left.Opens) : SmoothVariety k :=
  haveI := X.property.1
  haveI := X.property.2.1
  haveI := X.property.2.2
  ⟨Over.mk (U.ι ≫ X.obj.hom), inferInstanceAs (Smooth (U.ι ≫ X.obj.hom)),
    inferInstanceAs (IsSeparated (U.ι ≫ X.obj.hom)),
    haveI := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
    inferInstanceAs (QuasiCompact (U.ι ≫ X.obj.hom))⟩

/-- The inclusion of an open subscheme. -/
def openInclusion (X : SmoothVariety k) (U : X.obj.left.Opens) : restrictOpen X U ⟶ X :=
  ObjectProperty.homMk (Over.homMk U.ι)

/-- The underlying morphism of schemes. -/
abbrev toSchemeHom {X Y : SmoothVariety k} (f : X ⟶ Y) : X.obj.left ⟶ Y.obj.left := f.hom.left

/-- The morphism between open subschemes. -/
def restrictHom {X Y : SmoothVariety k} (f : X ⟶ Y) (W : Y.obj.left.Opens) (U : X.obj.left.Opens)
    (h : U ≤ toSchemeHom f ⁻¹ᵁ W) : restrictOpen X U ⟶ restrictOpen Y W :=
  ObjectProperty.homMk (Over.homMk ((toSchemeHom f).resLE W U h)
    (by simp [restrictOpen, Scheme.Hom.resLE_comp_ι_assoc]))

theorem restrictHom_comp {X Y : SmoothVariety k} (f : X ⟶ Y) (W : Y.obj.left.Opens)
    (U : X.obj.left.Opens) (h : U ≤ toSchemeHom f ⁻¹ᵁ W) :
    restrictHom f W U h ≫ openInclusion Y W = openInclusion X U ≫ f :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Scheme.Hom.resLE_comp_ι _ h))

/-- The inclusion between open subschemes. -/
def restrictLE (X : SmoothVariety k) {U U' : X.obj.left.Opens} (h : U' ≤ U) :
    restrictOpen X U' ⟶ restrictOpen X U :=
  ObjectProperty.homMk (Over.homMk (X.obj.left.homOfLE h) (Scheme.homOfLE_ι_assoc _ h _))

theorem restrictLE_comp (X : SmoothVariety k) {U U' : X.obj.left.Opens} (h : U' ≤ U) :
    restrictLE X h ≫ openInclusion X U = openInclusion X U' :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Scheme.homOfLE_ι _ h))

variable (H : SmoothVariety k → Type v) [∀ X, Category.{w} (H X)] [∀ X, HasShift (H X) ℤ]
  [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]

/-- The formal properties of direct and inverse images used for proper maps. Here `pull` is
`f^!`, `push` is `f_*`, `bang` is `f_!` and `star` is `f^*`. -/
structure Operations where
  /-- Extraordinary inverse image. -/
  pull {X Y : SmoothVariety k} (f : X ⟶ Y) : H Y ⥤ H X
  /-- Direct image. -/
  push {X Y : SmoothVariety k} (f : X ⟶ Y) : H X ⥤ H Y
  /-- Proper direct image. -/
  bang {X Y : SmoothVariety k} (f : X ⟶ Y) : H X ⥤ H Y
  /-- Inverse image. -/
  star {X Y : SmoothVariety k} (f : X ⟶ Y) : H Y ⥤ H X
  /-- Shifts commute with inverse images. -/
  pullCommShift {X Y : SmoothVariety k} (f : X ⟶ Y) : (pull f).CommShift ℤ
  /-- Shifts commute with direct images. -/
  pushCommShift {X Y : SmoothVariety k} (f : X ⟶ Y) : (push f).CommShift ℤ
  isTriangulated_pull {X Y : SmoothVariety k} (f : X ⟶ Y) :
    letI := pullCommShift f
    (pull f).IsTriangulated
  isTriangulated_push {X Y : SmoothVariety k} (f : X ⟶ Y) :
    letI := pushCommShift f
    (push f).IsTriangulated
  /-- `f_! ⊣ f^!`. -/
  bangAdj {X Y : SmoothVariety k} (f : X ⟶ Y) : bang f ⊣ pull f
  /-- `f^* ⊣ f_*`. -/
  starAdj {X Y : SmoothVariety k} (f : X ⟶ Y) : star f ⊣ push f
  pullComp {X Y Z : SmoothVariety k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (pull g ⋙ pull f ≅ pull (f ≫ g))
  pushComp {X Y Z : SmoothVariety k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (push f ⋙ push g ≅ push (f ≫ g))
  push_id (X : SmoothVariety k) : Nonempty (push (𝟙 X) ≅ 𝟭 _)
  baseChange {X Y W V : SmoothVariety k} (g' : V ⟶ X) (f' : V ⟶ W) (f : X ⟶ Y) (g : W ⟶ Y)
    (h : IsPullback (toSchemeHom g') (toSchemeHom f') (toSchemeHom f) (toSchemeHom g)) :
    Nonempty (push f ⋙ pull g ≅ pull g' ⋙ push f')
  bangIsoPush_of_isClosedImmersion {X Y : SmoothVariety k} (f : X ⟶ Y)
    [IsClosedImmersion (toSchemeHom f)] : Nonempty (bang f ≅ push f)
  /-- Direct image along a closed immersion is fully faithful. -/
  pushFullyFaithful_of_isClosedImmersion {X Y : SmoothVariety k} (f : X ⟶ Y)
    [IsClosedImmersion (toSchemeHom f)] : (push f).FullyFaithful
  /-- Along an open immersion `f^!` is left adjoint to `f_*`. -/
  openAdj {X Y : SmoothVariety k} (f : X ⟶ Y) [IsOpenImmersion (toSchemeHom f)] : pull f ⊣ push f
  isIso_openAdj_counit {X Y : SmoothVariety k} (f : X ⟶ Y) [IsOpenImmersion (toSchemeHom f)] :
    IsIso (openAdj f).counit
  /-- Objects are detected by points. -/
  isZero_of_point {X : SmoothVariety k} (M : H X)
    (h : ∀ x : point ⟶ X, IsZero ((star x).obj M)) : IsZero M
  /-- The inclusion of the objects vanishing on an open has a left adjoint. -/
  exists_support_leftAdjoint {X : SmoothVariety k} (U : X.obj.left.Opens) :
    ∃ L : H X ⥤ (pull (openInclusion X U)).kernel.FullSubcategory,
      Nonempty (L ⊣ (pull (openInclusion X U)).kernel.ι)
  /-- The constant object on the point. -/
  unitObject : H point
  isIso_of_ne_zero (n : ℤ) (g : unitObject⟦n⟧ ⟶ unitObject⟦n⟧) : g ≠ 0 → IsIso g
  prop_point (P : ObjectProperty (H point)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] :
    P unitObject → ∀ N, P N

namespace Operations

variable {H} (O : Operations H) {X Y Z : SmoothVariety k}

instance (f : X ⟶ Y) : (O.pull f).CommShift ℤ := O.pullCommShift f

instance (f : X ⟶ Y) : (O.push f).CommShift ℤ := O.pushCommShift f

instance (f : X ⟶ Y) : (O.pull f).IsTriangulated := O.isTriangulated_pull f

instance (f : X ⟶ Y) : (O.push f).IsTriangulated := O.isTriangulated_push f

instance (f : X ⟶ Y) : (O.bang f).CommShift ℤ := (O.bangAdj f).leftAdjointCommShift ℤ

instance (f : X ⟶ Y) : (O.star f).CommShift ℤ := (O.starAdj f).leftAdjointCommShift ℤ

instance (f : X ⟶ Y) : (O.bang f).IsTriangulated :=
  haveI := (O.bangAdj f).commShift_of_rightAdjoint ℤ
  (O.bangAdj f).isTriangulated_leftAdjoint

instance (f : X ⟶ Y) : (O.star f).IsTriangulated :=
  haveI := (O.starAdj f).commShift_of_rightAdjoint ℤ
  (O.starAdj f).isTriangulated_leftAdjoint

theorem bangComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (O.bang f ⋙ O.bang g ≅ O.bang (f ≫ g)) :=
  ⟨(((O.bangAdj f).comp (O.bangAdj g)).ofNatIsoRight (O.pullComp f g).some).leftAdjointUniq
    (O.bangAdj _)⟩

theorem starComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (O.star g ⋙ O.star f ≅ O.star (f ≫ g)) :=
  ⟨(((O.starAdj g).comp (O.starAdj f)).ofNatIsoRight (O.pushComp f g).some).leftAdjointUniq
    (O.starAdj _)⟩

/-- Along an open immersion `f^*` is `f^!`. -/
theorem nonempty_star_iso_pull (j : X ⟶ Y) [IsOpenImmersion (toSchemeHom j)] :
    Nonempty (O.star j ≅ O.pull j) :=
  ⟨(O.starAdj j).leftAdjointUniq (O.openAdj j)⟩

instance (U : X.obj.left.Opens) : IsOpenImmersion (toSchemeHom (openInclusion X U)) :=
  inferInstanceAs (IsOpenImmersion U.ι)

/-- The objects vanishing on an open. -/
abbrev vanishesOn (X : SmoothVariety k) (U : X.obj.left.Opens) : ObjectProperty (H X) :=
  (O.pull (openInclusion X U)).kernel

theorem vanishesOn_mono {U U' : X.obj.left.Opens} (h : U' ≤ U) {M : H X}
    (hM : O.vanishesOn X U M) : O.vanishesOn X U' M := by
  exact ((O.pull (restrictLE X h)).map_isZero hM).of_iso
    ((O.pullComp (restrictLE X h) (openInclusion X U)).some ≪≫
      eqToIso (congrArg O.pull (restrictLE_comp X h)) |>.app M).symm

/-- An object vanishing on an open has zero fibre at the points in it. -/
theorem isZero_star_of_vanishesOn {U : X.obj.left.Opens} {M : H X} (hM : O.vanishesOn X U M)
    (x : point ⟶ X) (hx : ∀ p, toSchemeHom x p ∈ U) : IsZero ((O.star x).obj M) := by
  have hsub : Set.range (toSchemeHom x) ⊆ Set.range U.ι := by
    rintro _ ⟨p, rfl⟩
    exact U.range_ι.ge (hx p)
  let l : point.obj.left ⟶ U.toScheme := IsOpenImmersion.lift U.ι (toSchemeHom x) hsub
  let x' : point ⟶ restrictOpen X U := ObjectProperty.homMk (Over.homMk l
    ((IsOpenImmersion.lift_fac_assoc U.ι (toSchemeHom x) hsub X.obj.hom).trans (Over.w x.hom)))
  have hx' : x' ≫ openInclusion X U = x :=
    ObjectProperty.hom_ext _
      (Over.OverMorphism.ext (IsOpenImmersion.lift_fac U.ι (toSchemeHom x) hsub))
  have e := (O.starComp x' (openInclusion X U)).some.app M
  rw [hx'] at e
  exact ((O.star x').map_isZero
    (hM.of_iso ((O.nonempty_star_iso_pull (openInclusion X U)).some.app M))).of_iso e.symm

instance : Unique (point (k := k)).obj.left :=
  inferInstanceAs (Unique (PrimeSpectrum k))

/-- An object vanishing on the members of a cover is zero. -/
theorem isZero_of_cover {ι : Type*} (U : ι → X.obj.left.Opens) (hU : ∀ p, ∃ i, p ∈ U i)
    {M : H X} (hM : ∀ i, O.vanishesOn X (U i) M) : IsZero M := by
  refine O.isZero_of_point M fun x => ?_
  obtain ⟨i, hi⟩ := hU (toSchemeHom x default)
  exact O.isZero_star_of_vanishesOn (hM i) x fun p => Subsingleton.elim default p ▸ hi

/-- A morphism invertible on the members of a cover is invertible. -/
theorem isIso_of_cover {ι : Type*} (U : ι → X.obj.left.Opens) (hU : ∀ p, ∃ i, p ∈ U i)
    {M N : H X} (φ : M ⟶ N) (h : ∀ i, IsIso ((O.pull (openInclusion X (U i))).map φ)) :
    IsIso φ := by
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle φ
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (O.isZero_of_cover U hU fun i =>
    Triangle.isZero₃_of_isIso₁ _ ((O.pull _).map_distinguished _ hT) (h i))

/-- Base change to the part over an open of the target. -/
theorem isPullback_restrictHom (f : X ⟶ Y) (W : Y.obj.left.Opens) :
    IsPullback (toSchemeHom (openInclusion X (toSchemeHom f ⁻¹ᵁ W)))
      (toSchemeHom (restrictHom f W _ le_rfl)) (toSchemeHom f)
      (toSchemeHom (openInclusion Y W)) := by
  have h := (isPullback_morphismRestrict (toSchemeHom f) W).flip
  rwa [← Scheme.Hom.resLE_eq_morphismRestrict] at h

theorem nonempty_push_pull (f : X ⟶ Y) (W : Y.obj.left.Opens) :
    Nonempty (O.push f ⋙ O.pull (openInclusion Y W) ≅
      O.pull (openInclusion X (toSchemeHom f ⁻¹ᵁ W)) ⋙ O.push (restrictHom f W _ le_rfl)) :=
  O.baseChange _ _ _ _ (isPullback_restrictHom f W)

theorem nonempty_bang_pull (f : X ⟶ Y) (W : Y.obj.left.Opens) :
    Nonempty (O.bang f ⋙ O.pull (openInclusion Y W) ≅
      O.pull (openInclusion X (toSchemeHom f ⁻¹ᵁ W)) ⋙ O.bang (restrictHom f W _ le_rfl)) :=
  ⟨((((O.bangAdj f).comp (O.openAdj (openInclusion Y W))).ofNatIsoRight
    (O.baseChange _ _ _ _ (isPullback_restrictHom f W).flip).some).leftAdjointUniq
      ((O.openAdj (openInclusion X _)).comp (O.bangAdj (restrictHom f W _ le_rfl))))⟩

theorem vanishesOn_push (f : X ⟶ Y) {W : Y.obj.left.Opens} {M : H X}
    (hM : O.vanishesOn X (toSchemeHom f ⁻¹ᵁ W) M) : O.vanishesOn Y W ((O.push f).obj M) :=
  ((O.push _).map_isZero hM).of_iso ((O.nonempty_push_pull f W).some.app M)

theorem vanishesOn_pull (f : X ⟶ Y) {W : Y.obj.left.Opens} {M : H Y}
    (hM : O.vanishesOn Y W M) : O.vanishesOn X (toSchemeHom f ⁻¹ᵁ W) ((O.pull f).obj M) := by
  have e := (O.pullComp (restrictHom f W _ le_rfl) (openInclusion Y W)).some ≪≫
    eqToIso (congrArg O.pull (restrictHom_comp f W _ le_rfl)) |>.app M
  exact (((O.pull _).map_isZero hM).of_iso e.symm).of_iso
    ((O.pullComp (openInclusion X _) f).some.app M)

theorem vanishesOn_bot (M : H X) : O.vanishesOn X ⊥ M :=
  O.isZero_of_point _ fun x =>
    ((toSchemeHom x ≫ toSchemeHom (openInclusion X ⊥)) default |> fun _ =>
      ((toSchemeHom x default).2 : False)).elim

/-- **Excision.** An object vanishing outside an open is the direct image of its restriction. -/
theorem isIso_unit_app_of_vanishesOn {U W : X.obj.left.Opens} (hUW : ∀ p, p ∈ U ∨ p ∈ W) {M : H X}
    (hM : O.vanishesOn X U M) : IsIso ((O.openAdj (openInclusion X W)).unit.app M) := by
  refine O.isIso_of_cover (fun b : Bool => cond b U W)
    (fun p => (hUW p).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩) _ fun b => ?_
  cases b
  · have := O.isIso_openAdj_counit (openInclusion X W)
    have h := (O.openAdj (openInclusion X W)).left_triangle_components M
    have : IsIso ((O.pull (openInclusion X W)).map ((O.openAdj (openInclusion X W)).unit.app M) ≫
        (O.openAdj (openInclusion X W)).counit.app ((O.pull (openInclusion X W)).obj M)) := by
      rw [h]; exact IsIso.id _
    exact IsIso.of_isIso_comp_right (((O.pull (openInclusion X W)).map _))
      ((O.openAdj (openInclusion X W)).counit.app ((O.pull (openInclusion X W)).obj M))
  · have h : O.vanishesOn X U ((O.push (openInclusion X W)).obj
        ((O.pull (openInclusion X W)).obj M)) :=
      O.vanishesOn_push _ (O.vanishesOn_pull _ hM)
    exact ⟨0, hM.eq_of_src _ _, h.eq_of_src _ _⟩

end Operations

end ClassicalLanglands.ProperComparison
