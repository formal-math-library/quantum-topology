import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.PointsSections
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare

/-!
# Naturality of the sections over affine points

For a morphism `f : Y ⟶ X` of schemes, derived pullback followed by transport to the affine points
of `Y` is transport to the affine points of `X` followed by restriction along composition with `f`,
up to a natural equivalence over pointed finite sets: both are transports along one cone.

## Main results

* `DerivedGeometry.areNaturallyEquivalentOver_toPointsSections`: the naturality.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Composition of the points of `Y` with `f : Y ⟶ X`, on categories of points. -/
abbrev pointsPostcomp {X Y : (qcsSchemes k).FullSubcategory} (f : Y ⟶ X) :
    ((Scheme.schemePoints (CommRingCat.of k)).obj Y.obj).Elements ⥤
      ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements :=
  CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map f.hom)

/-- The affine points of `Y` lie over those of `X`. -/
theorem pointsPostcomp_pointsBase {X Y : (qcsSchemes k).FullSubcategory} (f : Y ⟶ X) :
    nerveMap (pointsPostcomp f) ▷ NFin.{u + 1} ≫ pointsBase X = pointsBase Y := by
  rw [pointsBase, ← comp_whiskerRight_assoc]
  rfl

/-- The cone of `X` on the points of `Y` is `f` followed by the cone of `Y`. -/
theorem whiskerLeft_pointsCone {X Y : (qcsSchemes k).FullSubcategory} (f : Y ⟶ X) :
    nerveHomotopy (Functor.whiskerLeft (pointsPostcomp f) (pointsCone X)) =
      nerveHomotopy ((Functor.const _).map f.op ≫ pointsCone Y) := by
  refine nerveHomotopy_congr rfl rfl fun x => heq_of_eq ?_
  change (pointsCone X).app ((pointsPostcomp f).obj x) = f.op ≫ (pointsCone Y).app x
  exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ rfl)

/-- A chain in the product is the pair of its components. -/
theorem lift_operatorPair (P : ObjectProperty (Over (Spec (CommRingCat.of k)))) :
    lift (Scheme.operatorBase.toSchemes (P := P)) Scheme.operatorBase.toFinPointed ≫
      operatorPair P = 𝟙 _ := by
  ext d x
  exact CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

variable {E : SSet.{u + 1}} {q : E ⟶ Scheme.operatorBase (qcsSchemes k)}

/-- **Transport to the affine points is natural in the scheme.**  For transports `h_X`, `h_Y` to
the affine points and a derived pullback `G` along `f`, the two maps from the simplices over `X`
to coCartesian sections over the affine points of `Y` are naturally equivalent over pointed finite
sets. -/
theorem areNaturallyEquivalentOver_toPointsSections (hq : IsCoCartesianFibration q)
    {X Y : (qcsSchemes k).FullSubcategory} (f : Y ⟶ X)
    {G : (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶ Scheme.schemeFibre q Y}
    (hG : Scheme.IsSymMonPullback q f G)
    {F : (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
      (coCartesianSections q (pointsBase X) : SSet.{u + 1})}
    {h : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
      (Scheme.schemeFibre q X : SSet.{u + 1})) ⊗ Δ[1] ⟶ E}
    (hFp : F ≫ coCartesianSectionsProj q (pointsBase X) = Scheme.schemeFibreProj q X)
    (hF : familyOf F = ι₁ ≫ h) (hh₀ : ι₀ ≫ h = snd _ _ ≫ (Scheme.schemeFibre q X).ι)
    (hhq : h ≫ q = (_ ◁ Scheme.schemeFibreProj q X) ▷ Δ[1] ≫ pointsHomotopy X)
    (hhe : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)))
    {F' : (Scheme.schemeFibre q Y : SSet.{u + 1}) ⟶
      (coCartesianSections q (pointsBase Y) : SSet.{u + 1})}
    {h' : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj Y.obj).Elements ⊗
      (Scheme.schemeFibre q Y : SSet.{u + 1})) ⊗ Δ[1] ⟶ E}
    (hFp' : F' ≫ coCartesianSectionsProj q (pointsBase Y) = Scheme.schemeFibreProj q Y)
    (hF' : familyOf F' = ι₁ ≫ h') (hh₀' : ι₀ ≫ h' = snd _ _ ≫ (Scheme.schemeFibre q Y).ι)
    (hhq' : h' ≫ q = (_ ◁ Scheme.schemeFibreProj q Y) ▷ Δ[1] ≫ pointsHomotopy Y)
    (hhe' : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h'))) :
    AreNaturallyEquivalentOver (coCartesianSectionsProj q (pointsBase Y)) (G ≫ F')
      (F ≫ coCartesianSectionsRestrict q (pointsBase X) (nerveMap (pointsPostcomp f)) ≫
        Subcomplex.homOfLE (le_of_eq (by rw [pointsPostcomp_pointsBase]))) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (Scheme.operatorBase (qcsSchemes k)) :=
    inferInstanceAs (Quasicategory (nerve ((qcsSchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1})))
  obtain ⟨hGp, t, ht₀, ht₁, hts, htf, htc⟩ := hG
  let D : SSet.{u + 1} := nerve ((Scheme.schemePoints (CommRingCat.of k)).obj Y.obj).Elements
  let P : SSet.{u + 1} := Scheme.schemeFibre q X
  let π : (D ⊗ P) ⊗ Δ[2] ⟶ Scheme.operatorBase (qcsSchemes k) :=
    lift (fst D P ▷ Δ[2] ≫ nervePrism ((Functor.const _).map f.op) (pointsCone Y))
      (fst _ _ ≫ snd D P ≫ Scheme.schemeFibreProj q X) ≫ operatorPair (qcsSchemes k)
  have htq : t ≫ q = lift (snd _ _ ≫ SSet.yonedaEquiv.symm
      (nerve.edgeMk (C := (qcsSchemes k).FullSubcategoryᵒᵖ) f.op).edge)
      (fst _ _ ≫ Scheme.schemeFibreProj q X) ≫ operatorPair (qcsSchemes k) := by
    rw [← hts, ← htf, ← comp_lift_assoc, ← comp_lift_assoc, lift_operatorPair, Category.comp_id]
  obtain ⟨c, hcq, hc₀, hc₁, hce⟩ := exists_composite_over (q := q) hq.1
    (snd D P ▷ Δ[1] ≫ t) ((D ◁ G) ▷ Δ[1] ≫ h')
    (by
      rw [ι₁_comp_assoc, ι₀_comp_assoc, hh₀', ht₁, whiskerLeft_snd_assoc])
    π
    (by
      rw [comp_lift_assoc, whisker_exchange_assoc, δ_two_nervePrism, whiskerLeft_fst_assoc,
        Category.assoc, htq, comp_lift_assoc, whiskerRight_snd_assoc, whiskerRight_fst_assoc,
        nerveHomotopy_const_map, whiskerRight_snd_assoc])
    (by
      rw [comp_lift_assoc, whisker_exchange_assoc, δ_zero_nervePrism, whiskerLeft_fst_assoc,
        Category.assoc, hhq', pointsHomotopy, ← hGp]
      ext d x
      rfl)
    (isCoCartesianEdge_component_whiskerRight (snd D P) htc)
    (isCoCartesianEdge_component_whiskerRight (D ◁ G) hhe')
  refine areNaturallyEquivalentOver_toSections hq ?_ c
    ((nerveMap (pointsPostcomp f) ▷ P) ▷ Δ[1] ≫ h) ?_ ?_ ?_ ?_ hce
    (isCoCartesianEdge_component_whiskerRight _ hhe)
  · rw [Category.assoc, hFp', hGp, Category.assoc, Category.assoc, Subcomplex.homOfLE_ι_assoc]
    exact hFp.symm.trans (congrArg (F ≫ ·)
      (coCartesianSectionsRestrict_proj q (pointsBase X) _).symm)
  · rw [hc₁, ι₁_comp_assoc, ← hF', familyOf_comp]
  · refine (familyOf_comp F _).trans ?_
    have e : familyOf (coCartesianSectionsRestrict q (pointsBase X) (nerveMap (pointsPostcomp f)) ≫
        Subcomplex.homOfLE (le_of_eq (by rw [pointsPostcomp_pointsBase]))) =
        familyOf (g := nerveMap (pointsPostcomp f) ▷ NFin.{u + 1} ≫ pointsBase X)
          (coCartesianSectionsRestrict q (pointsBase X) (nerveMap (pointsPostcomp f))) := by
      rw [familyOf, familyOf, Category.assoc, Subcomplex.homOfLE_ι_assoc]
    rw [e, familyOf_coCartesianSectionsRestrict, whisker_exchange_assoc, ← familyOf_comp,
      Category.comp_id, ι₁_comp_assoc, hF]
  · have hπ : (D ⊗ P) ◁ stdSimplex.δ 1 ≫ π =
        lift (fst D P ▷ Δ[1] ≫ (nerveMap (pointsPostcomp f) ▷ Δ[1] ≫ nerveHomotopy (pointsCone X)))
          (fst _ _ ≫ snd D P ≫ Scheme.schemeFibreProj q X) ≫ operatorPair (qcsSchemes k) := by
      rw [comp_lift_assoc, whisker_exchange_assoc, δ_one_nervePrism, whiskerLeft_fst_assoc,
        ← whiskerLeft_pointsCone, ← nerveMap_whiskerRight_nerveHomotopy]
    rw [hcq, hπ, Category.assoc, hhq, pointsHomotopy]
    ext d x
    rfl
  · rw [hc₀, ι₀_comp_assoc, ι₀_comp_assoc, hh₀, ht₀, whiskerRight_snd_assoc]

end DerivedGeometry
