import Canon.Bridge.Proofs.DerivedGeometry.IndProper.Assembly
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ProperMaps
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.DerivedGeometry.UnderlyingScheme
import Canon.Lemmas.DerivedGeometry.IndProper.SchemeStackDeRham

/-!
# Pushforward along ind-proper maps and to the point, from the projective line

Over a field of characteristic zero universally left adjointable maps have left adjoints of
pullback that commute with every base change.  So once the projective line gives a universally
left adjointable map of de Rham prestacks, pushforward of D-modules along ind-proper maps exists
with base change and projection formula, and so does pushforward to the point of a prestack with
proper underlying scheme.

## Main results

* `DerivedGeometry.dmodPullback_clauses_indProper_of_line`: the clauses on ind-proper maps.
* `DerivedGeometry.Prestack.exists_adjunction_toPoint_of_line`: pushforward to the point.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

open Prestack SymmetricMonoidalInfinityCategory

variable {k : Type u} [Field k] [CharZero k]
  (hP : IsUniversallyLeftAdjointable ((schemeDeRham k).map
    (Over.homMk (projectiveLine k).hom (Category.comp_id _) :
      Over.mk (projectiveLine k).hom ⟶
      Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))))
include hP

/-- **Pushforward of D-modules along ind-proper maps**, from the projective line. -/
theorem dmodPullback_clauses_indProper_of_line :
    InfinityCat.IsEquivalence (toAnimated k) ∧
    (∀ W : Prestack k, IsSymmetricMonoidal (dmodProj W)) ∧
    (∀ W : Prestack k, Quasicategory (QCoh (deRham W) : SSet.{u + 1})) ∧
    (∀ (X W : Prestack k) (φ : X ⟶ W),
      IsSymMonFunctor (dmodProj W) (dmodProj X) (dmodPullback φ)) ∧
    ∀ (hW : ∀ W : Prestack k, IsSymmetricMonoidal (dmodProj W))
      (hq : ∀ W : Prestack k, Quasicategory (QCoh (deRham W) : SSet.{u + 1})),
      let C (W : Prestack k) : SymmetricMonoidalInfinityCategory := ⟨_, dmodProj W, hW W⟩
      let D (W : Prestack k) : QCat.{u + 1} := ⟨QCoh (deRham W), hq W⟩
      let res {X W : Prestack k} (φ : X ⟶ W) : D W ⟶ D X :=
        ObjectProperty.homMk (underlyingPullback (deRhamMap φ))
      ∀ (Y Z : Prestack k) (f : Y ⟶ Z), IsLocallyAlmostOfFiniteType Y →
        IsLocallyAlmostOfFiniteType Z → IsIndProperOnReduced f →
        (∃ L, Nonempty (InfinityCat.Adjunction L (res f))) ∧
        ∀ L (adj : InfinityCat.Adjunction L (res f)),
          (∀ hf : IsSymmetricMonoidalFunctor (C Z) (C Y) (dmodPullback f),
            SatisfiesLeftProjectionFormula hf adj) ∧
          ∀ (Z' : Prestack k) (g : Z' ⟶ Z), IsLocallyAlmostOfFiniteType Z' →
            (∃ L', Nonempty (InfinityCat.Adjunction L' (res (fibreProduct.snd f g)))) ∧
            ∀ L' (adj' : InfinityCat.Adjunction L' (res (fibreProduct.snd f g))),
              SatisfiesLeftBaseChange adj adj' (res (fibreProduct.fst f g)) (res g)
                (fibreProduct.dmodTransformation f g) :=
  dmodPullback_clauses_indProper
    (fun hq _ _ φ hφ => ⟨hφ.exists_adjunction_underlyingPullback (hq _) (hq _),
      fun g => hφ.isLeftAdjointableAt_field g⟩)
    fun f hY hZ hf => isUniversallyLeftAdjointable_deRhamMap_indProper hP hf hY hZ

namespace Prestack

/-- The de Rham map to the point of a prestack with proper underlying scheme is universally left
adjointable. -/
theorem isUniversallyLeftAdjointable_deRhamMap_toPoint {Y : Prestack k}
    {Y₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {e : (classicalPoints Y.obj).left ⟶ schemePointsNerve Y₀}
    (he : IsUnderlyingScheme Y.obj Y₀ e) [IsProper Y₀.hom] :
    IsUniversallyLeftAdjointable (deRhamMap (toPoint Y)) := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨φ, hφ⟩ := exists_isPointwiseEquivalence_deRham_functorDeRham he
  let q : Y₀ ⟶ Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))) :=
    Over.homMk Y₀.hom (Category.comp_id _)
  have hproper : IsProper q.left := ‹IsProper Y₀.hom›
  have hq : IsUniversallyLeftAdjointable ((schemeDeRham k).map q) :=
    isUniversallyLeftAdjointable_of_isProper
      (fun φ hY' _ => ClosedSupport.isUniversallyLeftAdjointable_schemeDeRham_of_isClosedImmersion φ
        hY')
      (fun X _ => hP.schemeDeRham_productProjection X)
      (fun φ hφ g => hφ.isLeftAdjointableAt_field g)
      (fun {X} hX {ι} _ W g hg {V} m A t M hM => by
        have := hX.2.1
        exact isZero_of_pullback_mapLeft_schemeDeRham g hg m t (fun T => isStableCategory_qcoh T)
          (fun T => (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
            exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
            exists_adjunction_baseChange T).2.2) M hM) q
      ⟨inferInstanceAs (IsSeparated (𝟙 _)), inferInstanceAs (LocallyOfFiniteType (𝟙 _)),
        inferInstanceAs (QuasiCompact (𝟙 _))⟩
  have := isIso_proj_deRham_point k
  have := isIso_proj_schemeDeRham_final (k := k)
  let b : deRham (point k) ⟶ (schemeDeRham k).obj
      (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k)))) :=
    ObjectProperty.homMk (Over.homMk ((deRham (point k)).proj ≫ inv ((schemeDeRham k).obj
      (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))).proj)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
          (Category.comp_id _))))
  have hb : IsPointwiseEquivalence b :=
    isPointwiseEquivalence_of_rlp
      (have : IsIso (Hom.points b) := inferInstanceAs (IsIso (_ ≫ inv _))
      MorphismProperty.rlp_of_isIso _ _)
  refine hq.of_square hφ hb (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_))
  exact (cancel_mono ((schemeDeRham k).obj
      (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))).proj).1
    ((Hom.points_proj (φ ≫ (schemeDeRham k).map q)).trans
      (Hom.points_proj (deRhamMap (toPoint Y) ≫ b)).symm)

/-- **Pushforward to the point** of a prestack with proper underlying scheme exists. -/
theorem exists_adjunction_toPoint_of_line {Y : Prestack k}
    {Y₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {e : (classicalPoints Y.obj).left ⟶ schemePointsNerve Y₀}
    (he : IsUnderlyingScheme Y.obj Y₀ e) [IsProper Y₀.hom]
    (hY : Quasicategory (QCoh (deRham Y) : SSet.{u + 1}))
    (hpt : Quasicategory (QCoh (deRham (point k)) : SSet.{u + 1})) :
    ∃ L : (⟨_, hY⟩ : QCat.{u + 1}) ⟶ ⟨_, hpt⟩, Nonempty (InfinityCat.Adjunction L
      (ObjectProperty.homMk (underlyingPullback (deRhamMap (toPoint Y))))) :=
  (isUniversallyLeftAdjointable_deRhamMap_toPoint hP he).exists_adjunction_underlyingPullback hY hpt

end Prestack

end DerivedGeometry

end
