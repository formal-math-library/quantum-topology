import Canon.Lemmas.DerivedGeometry.IndProper.ChartCoordinates
import Canon.Lemmas.DerivedGeometry.IndProper.CoverFibreProducts
import Canon.Lemmas.DerivedGeometry.IndProper.HomotopyPullbackArrows

/-!
# Prestacks over a base with an atlas shaped like a projective line

Let `Y ⟶ Z` be covered by two subprestacks, each the target of a left adjointable map from a
chart, such that the two charts meet in a common chart of the intersection, and let the sheaves on
the charts over each point of `Z` look like those on an affine line with coordinates inverse to one
another on the common chart.  Then `Y ⟶ Z` is universally left adjointable: the twists `O` and
`O(-1)` generate, and their universal arrows are kept by changes of the point.

## Main definitions and results

* `DerivedGeometry.Prestack.LineAtlas`: the cover and the charts.
* `DerivedGeometry.Prestack.LineAtlas.Values`: sheaves on the charts over a point.
* `DerivedGeometry.Prestack.LineAtlas.isUniversallyLeftAdjointable`: the adjointability.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite Triangulated

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- A cover of a prestack over `Z` by two subprestacks, with charts of both and a common chart of
their intersection. -/
structure LineAtlas {Y Z : Prestack k} (p : Y ⟶ Z) where
  {U₀ U₁ U₀₁ V₀ V₁ V₀₁ : Prestack k}
  p₀ : U₀ ⟶ Z
  p₁ : U₁ ⟶ Z
  p₀₁ : U₀₁ ⟶ Z
  r₀ : V₀ ⟶ Z
  r₁ : V₁ ⟶ Z
  r₀₁ : V₀₁ ⟶ Z
  i : U₀ ⟶ Y
  j : U₁ ⟶ Y
  a : U₀₁ ⟶ U₀
  b : U₀₁ ⟶ U₁
  q₀ : V₀ ⟶ U₀
  q₁ : V₁ ⟶ U₁
  q₀₁ : V₀₁ ⟶ U₀₁
  α : V₀₁ ⟶ V₀
  β : V₀₁ ⟶ V₁
  hi : i ≫ p = p₀
  hj : j ≫ p = p₁
  ha : a ≫ p₀ = p₀₁
  hb : b ≫ p₁ = p₀₁
  hq₀ : q₀ ≫ p₀ = r₀
  hq₁ : q₁ ≫ p₁ = r₁
  hq₀₁ : q₀₁ ≫ p₀₁ = r₀₁
  hα : α ≫ r₀ = r₀₁
  hβ : β ≫ r₁ = r₀₁
  w : a ≫ i = b ≫ j
  w₀ : α ≫ q₀ = q₀₁ ≫ a
  w₁ : β ≫ q₁ = q₀₁ ≫ b
  mono_i : Mono (Hom.points i)
  mono_j : Mono (Hom.points j)
  mono_b : Mono (Hom.points b)
  cover : ∀ (Δ : SimplexCategoryᵒᵖ) (x : Y.points.obj Δ),
    (∃ y, (Hom.points i).app Δ y = x) ∨ ∃ y, (Hom.points j).app Δ y = x
  inter : ∀ (Δ : SimplexCategoryᵒᵖ) (x : U₀.points.obj Δ) (y : U₁.points.obj Δ),
    (Hom.points i).app Δ x = (Hom.points j).app Δ y →
      ∃ z, (Hom.points a).app Δ z = x ∧ (Hom.points b).app Δ z = y
  preimage₀ : IsPointwiseEquivalence (fibreProduct.lift α q₀₁ w₀)
  preimage₁ : IsPointwiseEquivalence (fibreProduct.lift β q₀₁ w₁)

variable [Algebra ℚ k] {Y Z S : Prestack k} {p : Y ⟶ Z}

/-- The two ways of pulling sheaves on the base back to a fibre product agree. -/
theorem unit_eq {V : Prestack k} (r : V ⟶ Z) (t : S ⟶ Z) (U : qcohHo.obj (op Z)) :
    (sheafPullback (fibreProduct.toPathReplacement r t)).obj
        ((sheafPullback (pathReplacement.proj t)).obj U) =
      (sheafPullback (fibreProduct.fst r t)).obj ((sheafPullback r).obj U) :=
  CategoryTheory.Functor.congr_obj
    (sheafPullback_square (fibreProduct.toPathReplacement_proj r t)) U

/-- Pullback of sheaves along a composite, on objects. -/
theorem sheafPullback_obj_eq {R T W : Prestack k} {f : R ⟶ T} {g : T ⟶ W} {φ : R ⟶ W}
    (h : f ≫ g = φ) (M : qcohHo.obj (op W)) :
    (sheafPullback f).obj ((sheafPullback g).obj M) = (sheafPullback φ).obj M :=
  CategoryTheory.Functor.congr_obj
    ((sheafPullback_comp f g).symm.trans (congrArg sheafPullback h)) M

/-- Universal arrows to pullback along a change of the first factor by a left adjointable map. -/
theorem exists_universalArrow_of_hom_eq [InnerFibration (moduleFamilyProj k)]
    [SSet.Quasicategory (moduleFamily k)] {X W V : Prestack k} {f : X ⟶ W} {g : W ⟶ V}
    {pX : X ⟶ V} (hX : f ≫ g = pX) {t : S ⟶ V}
    (hf : IsLeftAdjointableAt f (fibreProduct.fst g t)) (M : qcohHo.obj (op (fibreProduct pX t))) :
    ∃ (P : qcohHo.obj (op (fibreProduct g t)))
      (σ : M ⟶ (sheafPullback (fibreProduct.mapLeft f hX)).obj P),
      (sheafPullback (fibreProduct.mapLeft f hX)).IsUniversalArrowTo σ := by
  subst hX
  obtain ⟨P, σ, hσ, -⟩ := hf.exists_universalArrow_mapLeft M
  exact ⟨P, σ, hσ⟩

/-- A functor which detects zero objects on translates detects them. -/
theorem _root_.CategoryTheory.Functor.isZero_obj_of_forall_eq_zero {C D : Type*} [Category* C]
    [Category* D] [HasShift C ℤ]
    [HasShift D ℤ] [HasZeroMorphisms D] {R : C ⥤ D} [R.CommShift ℤ] {O O' : D} (hO : O' = O)
    (hd : ∀ X, (∀ (n : ℤ) (x : O' ⟶ X⟦n⟧), x = 0) → IsZero X) (X : C)
    (h : ∀ (n : ℤ) (x : O ⟶ R.obj (X⟦n⟧)), x = 0) : IsZero (R.obj X) := by
  subst hO
  refine hd _ fun n x => ?_
  rw [← cancel_mono ((R.commShiftIso n).inv.app X), zero_comp]
  exact h n _

namespace LineAtlas

variable (L : LineAtlas p) (t : S ⟶ Z)

/-- The values at the first chart of the pullbacks from the base. -/
theorem comp_eq₀ : sheafPullback (fibreProduct.toPathReplacement p t) ⋙
      sheafPullback (fibreProduct.mapLeft (g := t) L.i L.hi) ⋙
      sheafPullback (fibreProduct.mapLeft (g := t) L.q₀ L.hq₀) =
    sheafPullback (fibreProduct.toPathReplacement L.r₀ t) := by
  rw [← Functor.assoc, ← sheafPullback_comp, mapLeft_comp_toPathReplacement,
    ← sheafPullback_comp, mapLeft_comp_toPathReplacement]

/-- The values at the second chart of the pullbacks from the base. -/
theorem comp_eq₁ : sheafPullback (fibreProduct.toPathReplacement p t) ⋙
      sheafPullback (fibreProduct.mapLeft (g := t) L.j L.hj) ⋙
      sheafPullback (fibreProduct.mapLeft (g := t) L.q₁ L.hq₁) =
    sheafPullback (fibreProduct.toPathReplacement L.r₁ t) := by
  rw [← Functor.assoc, ← sheafPullback_comp, mapLeft_comp_toPathReplacement,
    ← sheafPullback_comp, mapLeft_comp_toPathReplacement]

variable {t} {U : qcohHo.obj (op Z)} {A : qcohHo.obj (op (pathReplacement t))}
  (hA : (sheafPullback (pathReplacement.proj t)).obj U = A)

include hA

/-- The structure sheaf at the first chart. -/
theorem obj_eq₀ : (sheafPullback (fibreProduct.fst L.r₀ t)).obj ((sheafPullback L.r₀).obj U) =
    (sheafPullback (fibreProduct.toPathReplacement p t) ⋙
        sheafPullback (fibreProduct.mapLeft (g := t) L.i L.hi) ⋙
        sheafPullback (fibreProduct.mapLeft (g := t) L.q₀ L.hq₀)).obj A := by
  rw [L.comp_eq₀ t, ← hA]
  exact (unit_eq L.r₀ t U).symm

/-- The structure sheaf at the second chart. -/
theorem obj_eq₁ : (sheafPullback (fibreProduct.fst L.r₁ t)).obj ((sheafPullback L.r₁).obj U) =
    (sheafPullback (fibreProduct.toPathReplacement p t) ⋙
        sheafPullback (fibreProduct.mapLeft (g := t) L.j L.hj) ⋙
        sheafPullback (fibreProduct.mapLeft (g := t) L.q₁ L.hq₁)).obj A := by
  rw [L.comp_eq₁ t, ← hA]
  exact (unit_eq L.r₁ t U).symm

omit hA

/-- The structure sheaf at the common chart, from the first. -/
theorem obj_eq₀₁ (hA : (sheafPullback (pathReplacement.proj t)).obj U = A) :
    (sheafPullback (fibreProduct.mapLeft (g := t) L.α L.hα)).obj
        ((sheafPullback (fibreProduct.toPathReplacement p t) ⋙
        sheafPullback (fibreProduct.mapLeft (g := t) L.i L.hi) ⋙
        sheafPullback (fibreProduct.mapLeft (g := t) L.q₀ L.hq₀)).obj A) =
      (sheafPullback (fibreProduct.fst L.r₀₁ t)).obj ((sheafPullback L.r₀₁).obj U) :=
  (congrArg (sheafPullback (fibreProduct.mapLeft (g := t) L.α L.hα)).obj (L.obj_eq₀ hA).symm).trans
    ((sheafPullback_obj_eq (fibreProduct.mapLeft_fst L.α L.hα) _).trans
      ((sheafPullback_obj_eq rfl _).symm.trans (congrArg _ (sheafPullback_obj_eq L.hα U))))

/-- The structure sheaf at the common chart, from the second. -/
theorem obj_eq₁₀ (hA : (sheafPullback (pathReplacement.proj t)).obj U = A) :
    (sheafPullback (fibreProduct.mapLeft (g := t) L.β L.hβ)).obj
        ((sheafPullback (fibreProduct.toPathReplacement p t) ⋙
        sheafPullback (fibreProduct.mapLeft (g := t) L.j L.hj) ⋙
        sheafPullback (fibreProduct.mapLeft (g := t) L.q₁ L.hq₁)).obj A) =
      (sheafPullback (fibreProduct.fst L.r₀₁ t)).obj ((sheafPullback L.r₀₁).obj U) :=
  (congrArg (sheafPullback (fibreProduct.mapLeft (g := t) L.β L.hβ)).obj (L.obj_eq₁ hA).symm).trans
    ((sheafPullback_obj_eq (fibreProduct.mapLeft_fst L.β L.hβ) _).trans
      ((sheafPullback_obj_eq rfl _).symm.trans (congrArg _ (sheafPullback_obj_eq L.hβ U))))

section Charts

variable [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]

/-- Left adjointability of the first chart map keeps universal arrows on the common chart. -/
theorem isUniversalArrowTo_map_α (hq : IsLeftAdjointableAt L.q₀ (fibreProduct.fst L.p₀ t))
    {M : qcohHo.obj (op (fibreProduct L.r₀ t))} {X : qcohHo.obj (op (fibreProduct L.p₀ t))}
    {g : M ⟶ (sheafPullback (fibreProduct.mapLeft (g := t) L.q₀ L.hq₀)).obj X}
    (hg : (sheafPullback (fibreProduct.mapLeft (g := t) L.q₀ L.hq₀)).IsUniversalArrowTo g) :
    (sheafPullback (fibreProduct.mapLeft (g := t) L.q₀₁ L.hq₀₁)).IsUniversalArrowTo
        ((sheafPullback (fibreProduct.mapLeft (g := t) L.α L.hα)).map g ≫
        (eqToIso (sheafPullback_square (mapLeft_square L.hα L.hq₀ L.hq₀₁ L.ha L.w₀)).symm).inv.app
        X) := by
  rw [eqToIso.inv, eqToHom_app]
  exact hq.isKeptUniversal_mapLeft L.preimage₀
    (mapLeft_square L.hα L.hq₀ L.hq₀₁ L.ha L.w₀) hg

/-- Left adjointability of the second chart map keeps universal arrows on the common chart. -/
theorem isUniversalArrowTo_map_β (hq : IsLeftAdjointableAt L.q₁ (fibreProduct.fst L.p₁ t))
    {M : qcohHo.obj (op (fibreProduct L.r₁ t))} {X : qcohHo.obj (op (fibreProduct L.p₁ t))}
    {g : M ⟶ (sheafPullback (fibreProduct.mapLeft (g := t) L.q₁ L.hq₁)).obj X}
    (hg : (sheafPullback (fibreProduct.mapLeft (g := t) L.q₁ L.hq₁)).IsUniversalArrowTo g) :
    (sheafPullback (fibreProduct.mapLeft (g := t) L.q₀₁ L.hq₀₁)).IsUniversalArrowTo
        ((sheafPullback (fibreProduct.mapLeft (g := t) L.β L.hβ)).map g ≫
        (eqToIso (sheafPullback_square (mapLeft_square L.hβ L.hq₁ L.hq₀₁ L.hb L.w₁)).symm).inv.app
        X) := by
  rw [eqToIso.inv, eqToHom_app]
  exact hq.isKeptUniversal_mapLeft L.preimage₁
    (mapLeft_square L.hβ L.hq₁ L.hq₀₁ L.hb L.w₁) hg

end Charts

variable [∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  [∀ T : Prestack k, CategoryTheory.IsTriangulated (qcohHo.obj (op T))]
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (J : Type u),
    PreservesColimitsOfShape (Discrete J) (sheafPullback φ)]

/-- Sheaves on the charts over `t` look like those on affine lines. -/
structure Values (t₀ : End ((sheafPullback L.r₀).obj U)) (t₁ : End ((sheafPullback L.r₁).obj U))
    (t : S ⟶ Z) : Prop where
  poly₀ : (sheafPullback (fibreProduct.toPathReplacement L.r₀ t)).PolynomialAt
    (U := (sheafPullback (pathReplacement.proj t)).obj U)
    (pullEnd (fibreProduct.fst L.r₀ t) (unit_eq L.r₀ t U).symm t₀)
  poly₁ : (sheafPullback (fibreProduct.toPathReplacement L.r₁ t)).PolynomialAt
    (U := (sheafPullback (pathReplacement.proj t)).obj U)
    (pullEnd (fibreProduct.fst L.r₁ t) (unit_eq L.r₁ t U).symm t₁)
  localizes₀ : (sheafPullback (fibreProduct.mapLeft (g := t) L.α L.hα)).LocalizesAt
      (pullEnd (fibreProduct.fst L.r₀ t) rfl t₀)
  localizes₁ : (sheafPullback (fibreProduct.mapLeft (g := t) L.β L.hβ)).LocalizesAt
      (pullEnd (fibreProduct.fst L.r₁ t) rfl t₁)
  compact₀ : CompactThick.factorsFiniteSums.{u} _
    ((sheafPullback (fibreProduct.fst L.r₀ t)).obj ((sheafPullback L.r₀).obj U))
  compact₁ : CompactThick.factorsFiniteSums.{u} _
    ((sheafPullback (fibreProduct.fst L.r₁ t)).obj ((sheafPullback L.r₁).obj U))
  compact₀₁ : CompactThick.factorsFiniteSums.{u} _
    ((sheafPullback (fibreProduct.fst L.r₀₁ t)).obj ((sheafPullback L.r₀₁).obj U))
  small₀ : LocallySmall.{u} (qcohHo.obj (op (fibreProduct L.r₀ t)))
  small₁ : LocallySmall.{u} (qcohHo.obj (op (fibreProduct L.r₁ t)))
  small₀₁ : LocallySmall.{u} (qcohHo.obj (op (fibreProduct L.r₀₁ t)))
  detect₀ : ∀ X : qcohHo.obj (op (fibreProduct L.r₀ t)),
    (∀ (n : ℤ) (x : (sheafPullback (fibreProduct.fst L.r₀ t)).obj ((sheafPullback L.r₀).obj U) ⟶
      X⟦n⟧), x = 0) → IsZero X
  detect₁ : ∀ X : qcohHo.obj (op (fibreProduct L.r₁ t)),
    (∀ (n : ℤ) (x : (sheafPullback (fibreProduct.fst L.r₁ t)).obj ((sheafPullback L.r₁).obj U) ⟶
      X⟦n⟧), x = 0) → IsZero X
  conservative₀ : ∀ M, IsZero ((sheafPullback (fibreProduct.mapLeft (g := t) L.q₀ L.hq₀)).obj M) →
      IsZero M
  conservative₁ : ∀ M, IsZero ((sheafPullback (fibreProduct.mapLeft (g := t) L.q₁ L.hq₁)).obj M) →
      IsZero M

variable {t₀ : End ((sheafPullback L.r₀).obj U)} {t₁ : End ((sheafPullback L.r₁).obj U)}

omit [∀ T : Prestack k, CategoryTheory.IsTriangulated (qcohHo.obj (op T))]
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (J : Type u),
    PreservesColimitsOfShape (Discrete J) (sheafPullback φ)] in
/-- The values give a line at a point of the base. -/
theorem exists_isLineAt (h01 : (pullEnd L.α (sheafPullback_obj_eq L.hα U) t₀ : _ ⟶ _) ≫
      pullEnd L.β (sheafPullback_obj_eq L.hβ U) t₁ = 𝟙 _)
    (hA : (sheafPullback (pathReplacement.proj t)).obj U = A) (hv : L.Values t₀ t₁ t) :
    ∃ P : GluedPair (sheafPullback (fibreProduct.mapLeft (g := t) L.i L.hi))
        (sheafPullback (fibreProduct.mapLeft (g := t) L.j L.hj))
        (sheafPullback (fibreProduct.mapLeft (g := t) L.a L.ha))
        (sheafPullback (fibreProduct.mapLeft (g := t) L.b L.hb)),
      P.IsLineAt (eqToIso (sheafPullback_square (mapLeft_square L.hα L.hq₀ L.hq₀₁ L.ha L.w₀)).symm)
          (eqToIso (sheafPullback_square (mapLeft_square L.hβ L.hq₁ L.hq₀₁ L.hb L.w₁)).symm)
          (sheafPullback (fibreProduct.toPathReplacement p t)) A
        (pullEnd (fibreProduct.fst L.r₀ t) (L.obj_eq₀ hA) t₀)
        (pullEnd (fibreProduct.fst L.r₁ t) (L.obj_eq₁ hA) t₁) := by
  have := L.mono_i
  have := L.mono_j
  have := L.mono_b
  obtain ⟨P, hP⟩ := exists_gluedPair_fibreProduct L.w L.cover L.inter L.hi L.hj L.ha L.hb t
  have f₀ : (sheafPullback (fibreProduct.fst L.r₀₁ t ≫ L.α)).obj ((sheafPullback L.r₀).obj U) =
      (sheafPullback (fibreProduct.fst L.r₀₁ t)).obj ((sheafPullback L.r₀₁).obj U) :=
    (sheafPullback_obj_eq rfl _).symm.trans (congrArg _ (sheafPullback_obj_eq L.hα U))
  have f₁ : (sheafPullback (fibreProduct.fst L.r₀₁ t ≫ L.β)).obj ((sheafPullback L.r₁).obj U) =
      (sheafPullback (fibreProduct.fst L.r₀₁ t)).obj ((sheafPullback L.r₀₁).obj U) :=
    (sheafPullback_obj_eq rfl _).symm.trans (congrArg _ (sheafPullback_obj_eq L.hβ U))
  refine ⟨P, GluedPair.IsLineAt.of_comp_eq_id P _ _
    (P.exists_chartIso_eqToHom (fun M => ⟨_, hP M⟩)
      (sheafPullback_square (mapLeft_square L.hα L.hq₀ L.hq₀₁ L.ha L.w₀)).symm
      (sheafPullback_square (mapLeft_square L.hβ L.hq₁ L.hq₀₁ L.hb L.w₁)).symm)
    (hv.poly₀.of_eq (L.comp_eq₀ t).symm hA (pullEnd_cast _ _ t₀))
    (hv.poly₁.of_eq (L.comp_eq₁ t).symm hA (pullEnd_cast _ _ t₁))
    (hv.localizes₀.of_eq (L.obj_eq₀ hA) (pullEnd_cast rfl _ t₀))
    (hv.localizes₁.of_eq (L.obj_eq₁ hA) (pullEnd_cast rfl _ t₁))
    (L.obj_eq₀₁ hA) (L.obj_eq₁₀ hA)
    (map_pullEnd _ (L.obj_eq₀ hA) t₀ (fibreProduct.mapLeft_fst L.α L.hα) f₀ (L.obj_eq₀₁ hA))
    (map_pullEnd _ (L.obj_eq₁ hA) t₁ (fibreProduct.mapLeft_fst L.β L.hβ) f₁ (L.obj_eq₁₀ hA)) ?_⟩
  rw [← pullEnd_pullEnd (fibreProduct.fst L.r₀₁ t) (sheafPullback_obj_eq L.hα U) t₀ rfl f₀ rfl,
      ← pullEnd_pullEnd (fibreProduct.fst L.r₀₁ t) (sheafPullback_obj_eq L.hβ U) t₁ rfl f₁ rfl,
      pullEnd_comp, h01, pullEnd_id]

omit [∀ T : Prestack k, CategoryTheory.IsTriangulated (qcohHo.obj (op T))]
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (J : Type u),
    PreservesColimitsOfShape (Discrete J) (sheafPullback φ)] in
/-- The values give compact detecting objects of classes. -/
theorem Values.isCompactDetecting (hA : (sheafPullback (pathReplacement.proj t)).obj U = A)
    (hv : L.Values t₀ t₁ t) {P : GluedPair (sheafPullback (fibreProduct.mapLeft (g := t) L.i L.hi))
        (sheafPullback (fibreProduct.mapLeft (g := t) L.j L.hj))
        (sheafPullback (fibreProduct.mapLeft (g := t) L.a L.ha))
        (sheafPullback (fibreProduct.mapLeft (g := t) L.b L.hb))} :
    GluedPair.IsCompactDetecting.{u} (Q₁ := sheafPullback
        (fibreProduct.mapLeft (g := t) L.q₁ L.hq₁)) A P
        (eqToIso (sheafPullback_square (mapLeft_square L.hα L.hq₀ L.hq₀₁ L.ha L.w₀)).symm)
      (sheafPullback (fibreProduct.toPathReplacement p t)) where
  compact₀ := L.obj_eq₀ hA ▸ hv.compact₀
  compact₁ := L.obj_eq₁ hA ▸ hv.compact₁
  compact₀₁ := (L.obj_eq₀₁ hA).symm ▸ hv.compact₀₁
  detect₀ X h := hv.conservative₀ _
    (CategoryTheory.Functor.isZero_obj_of_forall_eq_zero
        (R := sheafPullback (fibreProduct.mapLeft (g := t) L.i L.hi) ⋙
        sheafPullback (fibreProduct.mapLeft (g := t) L.q₀ L.hq₀)) (L.obj_eq₀ hA) hv.detect₀ X h)
  detect₁ X h := hv.conservative₁ _
    (CategoryTheory.Functor.isZero_obj_of_forall_eq_zero
        (R := sheafPullback (fibreProduct.mapLeft (g := t) L.j L.hj) ⋙
        sheafPullback (fibreProduct.mapLeft (g := t) L.q₁ L.hq₁)) (L.obj_eq₁ hA) hv.detect₁ X h)

variable [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]

/-- The generators and the left adjoint at a point of the base. -/
theorem exists_generators (hA : (sheafPullback (pathReplacement.proj t)).obj U = A)
    (hq₀ : IsLeftAdjointableAt L.q₀ (fibreProduct.fst L.p₀ t))
    (hq₁ : IsLeftAdjointableAt L.q₁ (fibreProduct.fst L.p₁ t)) (hv : L.Values t₀ t₁ t)
    [IsIso ((sheafPullback (fibreProduct.mapLeft (g := t) L.α L.hα)).map
      (pullEnd (fibreProduct.fst L.r₀ t) (L.obj_eq₀ hA) t₀))]
    {P : GluedPair (sheafPullback (fibreProduct.mapLeft (g := t) L.i L.hi))
        (sheafPullback (fibreProduct.mapLeft (g := t) L.j L.hj))
        (sheafPullback (fibreProduct.mapLeft (g := t) L.a L.ha))
        (sheafPullback (fibreProduct.mapLeft (g := t) L.b L.hb))}
    (hL : P.IsLineAt (eqToIso (sheafPullback_square
        (mapLeft_square L.hα L.hq₀ L.hq₀₁ L.ha L.w₀)).symm)
        (eqToIso (sheafPullback_square (mapLeft_square L.hβ L.hq₁ L.hq₀₁ L.hb L.w₁)).symm)
        (sheafPullback (fibreProduct.toPathReplacement p t)) A
      (pullEnd (fibreProduct.fst L.r₀ t) (L.obj_eq₀ hA) t₀)
          (pullEnd (fibreProduct.fst L.r₁ t) (L.obj_eq₁ hA) t₁)) :
    (sheafPullback (fibreProduct.toPathReplacement p t)).IsRightAdjoint ∧
      ∃ G G' η, GluedPair.IsLineGenerators P (eqToIso
          (sheafPullback_square (mapLeft_square L.hα L.hq₀ L.hq₀₁ L.ha L.w₀)).symm)
          (eqToIso (sheafPullback_square (mapLeft_square L.hβ L.hq₁ L.hq₀₁ L.hb L.w₁)).symm)
        (sheafPullback (fibreProduct.toPathReplacement p t))
        (pullEnd (fibreProduct.fst L.r₀ t) (L.obj_eq₀ hA) t₀) G G' η := by
  have := hv.small₀
  have := hv.small₁
  have := hv.small₀₁
  obtain ⟨X₀, e₀, h₀⟩ := exists_universalArrow_of_hom_eq L.hq₀ hq₀
    ((sheafPullback (fibreProduct.toPathReplacement p t) ⋙
        sheafPullback (fibreProduct.mapLeft (g := t) L.i L.hi) ⋙
        sheafPullback (fibreProduct.mapLeft (g := t) L.q₀ L.hq₀)).obj A)
  obtain ⟨X₁, e₁, h₁⟩ := exists_universalArrow_of_hom_eq L.hq₁ hq₁
    ((sheafPullback (fibreProduct.toPathReplacement p t) ⋙
        sheafPullback (fibreProduct.mapLeft (g := t) L.j L.hj) ⋙
        sheafPullback (fibreProduct.mapLeft (g := t) L.q₁ L.hq₁)).obj A)
  obtain ⟨G, G', η, hG⟩ := hL.exists_lineGenerators h₀ h₁ (L.isUniversalArrowTo_map_α hq₀ h₀)
    (L.isUniversalArrowTo_map_β hq₁ h₁)
  exact ⟨hG.isRightAdjoint hL (hv.isCompactDetecting L hA), G, G', η, hG⟩

/-- **A prestack with an atlas shaped like a projective line is universally left adjointable.** -/
theorem isUniversallyLeftAdjointable
    (h01 : (pullEnd L.α (sheafPullback_obj_eq L.hα U) t₀ : _ ⟶ _) ≫
      pullEnd L.β (sheafPullback_obj_eq L.hβ U) t₁ = 𝟙 _)
    (hq₀ : ∀ (B : (animatedAlgebras k) _⦋0⦌) (s : Spec B ⟶ Z),
      IsLeftAdjointableAt L.q₀ (fibreProduct.fst L.p₀ s))
    (hq₁ : ∀ (B : (animatedAlgebras k) _⦋0⦌) (s : Spec B ⟶ Z),
      IsLeftAdjointableAt L.q₁ (fibreProduct.fst L.p₁ s))
    (hv : ∀ (B : (animatedAlgebras k) _⦋0⦌) (s : Spec B ⟶ Z), L.Values t₀ t₁ s) :
    IsUniversallyLeftAdjointable p := by
  refine isUniversallyLeftAdjointable_iff.2 fun B s M => ?_
  obtain ⟨P, hL⟩ := L.exists_isLineAt h01 (A := (sheafPullback (pathReplacement.proj s)).obj U) rfl
    (hv B s)
  have := hL.localizes₀.isIso
  obtain ⟨hF, G, G', η, hG⟩ := L.exists_generators rfl (hq₀ B s) (hq₁ B s) (hv B s) hL
  obtain ⟨N, η₁, hη₁⟩ : ∃ (N : qcohHo.obj (op (pathReplacement s)))
      (η₁ : M ⟶ (sheafPullback (fibreProduct.toPathReplacement p s)).obj N),
      (sheafPullback (fibreProduct.toPathReplacement p s)).IsUniversalArrowTo η₁ :=
    ⟨_, _, (Adjunction.ofIsRightAdjoint
      (sheafPullback (fibreProduct.toPathReplacement p s))).isUniversalArrowTo_unit M⟩
  refine ⟨N, η₁, hη₁, fun B' r s' h => ?_⟩
  have hA' : (sheafPullback (pathReplacement.proj s')).obj U =
      (sheafPullback (S := pathReplacement s') (T := pathReplacement s)
        (fibreProduct.mapRight (𝟙 Z) r h)).obj
        ((sheafPullback (pathReplacement.proj s)).obj U) :=
    (sheafPullback_obj_eq (fibreProduct.mapRight_fst r h) U).symm
  obtain ⟨P', hL'⟩ := L.exists_isLineAt h01 hA' (hv B' s')
  have := hL'.localizes₀.isIso
  obtain ⟨hF', -⟩ := L.exists_generators hA' (hq₀ B' s') (hq₁ B' s') (hv B' s') hL'
  have := (hv B s).small₀
  have := (hv B s).small₁
  have := (hv B s).small₀₁
  exact hG.isUniversalArrowTo_map (u := sheafPullback (S := pathReplacement s')
      (T := pathReplacement s) (fibreProduct.mapRight (𝟙 Z) r h)) hL hL'
      ((hv B s).isCompactDetecting L rfl)
    (sheafPullback_square (toPathReplacement_mapRight p r h).symm)
    (sheafPullback_square (mapLeft_mapRight_of_eq L.hi r h))
    (sheafPullback_square (mapLeft_mapRight_of_eq L.hj r h))
    (sheafPullback_square (mapLeft_mapRight_of_eq L.hq₀ r h))
    (sheafPullback_square (mapLeft_mapRight_of_eq L.hq₁ r h))
    (sheafPullback_square (mapLeft_mapRight_of_eq L.hα r h)).symm
    (sheafPullback_square (mapLeft_mapRight_of_eq L.hβ r h)).symm
    ((L.obj_eq₀ hA').symm.trans ((sheafPullback_obj_eq (fibreProduct.mapRight_fst r h) _).symm.trans
      (congrArg _ (L.obj_eq₀ rfl))))
    ((L.obj_eq₁ hA').symm.trans ((sheafPullback_obj_eq (fibreProduct.mapRight_fst r h) _).symm.trans
      (congrArg _ (L.obj_eq₁ rfl))))
    (map_pullEnd _ (L.obj_eq₀ rfl) t₀ (fibreProduct.mapRight_fst r h) (L.obj_eq₀ hA') _)
    (fun X g hg => (hq₀ B s).isKeptUniversal_mapLeft_mapRight hg h)
    (fun X g hg => (hq₁ B s).isKeptUniversal_mapLeft_mapRight hg h)
    (fun X g hg => L.isUniversalArrowTo_map_α (hq₀ B' s') hg) hη₁

end LineAtlas

end DerivedGeometry.Prestack

end
