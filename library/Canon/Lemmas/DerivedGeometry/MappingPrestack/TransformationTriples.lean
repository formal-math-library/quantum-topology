import Canon.Lemmas.DerivedGeometry.MappingPrestack.TriplesNerve
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UncurryEquivalence
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UniversalBaseChange

/-!
# Triples of a natural map

A natural map `θ : F₀ ⟶ F₁` of functors into the points of a diagram and a family `d` of points of
`Z` over the images of `F₁` give triples, which deform onto the pairs of `F₁` and `d` without
moving the ends.  With the description of currying on families of maps into a mapping object, this
computes such a family on pushed points by its adjunct on pairs.

## Main results

* `InfinityCat.mappingFibration.exists_homotopy_transformationTriple`
* `InfinityCat.mappingFibration.whiskerLeft_curry_curriedMap_ev`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

section Triples

variable {J P C : Type (u + 1)} [Category.{u} J] [Category.{u} P] [Category.{u} C] (p : P ⥤ C)
  {S : SSet.{u + 1}} (w : nerve C ⟶ S) {F₀ F₁ : J ⥤ P} (θ : F₀ ⟶ F₁)
  {Z : SSet.{u + 1}} {z : Z ⟶ S} (d : nerve J ⟶ Z) (hd : d ≫ z = nerveMap (F₁ ⋙ p) ≫ w)

/-- The arrows under the components of `θ`. -/
def transformationLegs : nerve J ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj S :=
  toArrows (nerveHomotopy θ ≫ nerveMap p ≫ w)

/-- They end at the images of `F₁`. -/
theorem transformationLegs_target :
    transformationLegs p w θ ≫ target S = nerveMap (F₁ ⋙ p) ≫ w :=
  (comp_target _).trans ((congrArg (SSet.ι₁ ≫ ·) (toHomotopy_toArrows _)).trans
    ((ι₁_nerveHomotopy_assoc θ _).trans rfl))

/-- The triple of the image of `F₀`, the arrow under `θ` and the point `d`. -/
def transformationTriple : nerve J ⟶ arrowTriples (nerveMap p ≫ w) z :=
  triplesLift _ _ (nerveMap F₀) (transformationLegs p w θ) d
    ((comp_source _).trans ((congrArg (SSet.ι₀ ≫ ·) (toHomotopy_toArrows _)).trans
      ((ι₀_nerveHomotopy_assoc θ _).trans rfl))).symm
    ((transformationLegs_target p w θ).trans hd.symm)

/-- It lies over the images of `F₁`. -/
theorem transformationTriple_hom :
    transformationTriple p w θ d hd ≫ arrowTriples.hom (nerveMap p ≫ w) z =
      nerveMap (F₁ ⋙ p) ≫ w := by
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ z) (triplesLift_end _ _ _ _ _ _ _)).trans hd

/-- **The triples deform onto the pairs.** -/
theorem exists_homotopy_transformationTriple :
    ∃ H : nerve J ⊗ Δ[1] ⟶ arrowTriples (nerveMap p ≫ w) z,
      SSet.ι₀ ≫ H = transformationTriple p w θ d hd ∧
      SSet.ι₁ ≫ H = pullback.lift (nerveMap F₁) d hd.symm ≫ constTriple _ _ ∧
      H ≫ arrowTriples.hom _ _ = fst _ _ ≫ nerveMap (F₁ ⋙ p) ≫ w := by
  let g := transformationLegs p w θ
  have hg : g ≫ target S = nerveMap (F₁ ⋙ p) ≫ w := transformationLegs_target p w θ
  let H := triplesLift (nerveMap p ≫ w) z (nerveHomotopy θ) (shrink g) (fst _ _ ≫ d)
    ((shrink_source g).trans (toHomotopy_toArrows _)).symm
    (by rw [shrink_target, hg, Category.assoc, hd])
  refine ⟨H, triples_ext ?_ ?_ ?_, triples_ext ?_ ?_ ?_, ?_⟩
  · rw [Category.assoc, triplesLift_point]
    exact (ι₀_nerveHomotopy θ).trans (triplesLift_point _ _ _ _ _ _ _).symm
  · rw [Category.assoc, triplesLift_arrow, ι₀_shrink]
    exact (triplesLift_arrow _ _ _ _ _ _ _).symm
  · rw [Category.assoc, triplesLift_end]
    exact (SSet.ι₀_fst_assoc _ _).trans (triplesLift_end _ _ _ _ _ _ _).symm
  · rw [Category.assoc, triplesLift_point, Category.assoc, constTriple_point]
    exact (ι₁_nerveHomotopy θ).trans (pullback.lift_fst _ _ _).symm
  · rw [Category.assoc, triplesLift_arrow, Category.assoc, constTriple_arrow, ι₁_shrink, hg]
    have hF : nerveMap (F₁ ⋙ p) = nerveMap F₁ ≫ nerveMap p := rfl
    simp only [hF, ← Category.assoc]
    exact congrArg (fun x ↦ ((x ≫ nerveMap p) ≫ w) ≫ constArrow S) (pullback.lift_fst _ _ _).symm
  · rw [Category.assoc, triplesLift_end, Category.assoc, constTriple_end]
    exact (SSet.ι₁_fst_assoc _ _).trans (pullback.lift_snd _ _ _).symm
  · rw [arrowTriples.hom]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z) (triplesLift_end _ _ _ _ _ _ _)).trans ?_)
    rw [Category.assoc, hd]

/-- **A map out of triples at a natural map is its restriction to pairs, up to homotopy over the
base.** -/
theorem exists_homotopy_comp_transformationTriple {W : SSet.{u + 1}} {q : W ⟶ S}
    (a : arrowTriples (nerveMap p ≫ w) z ⟶ W) (ha : a ≫ q = arrowTriples.hom _ _) :
    ∃ H : nerve J ⊗ Δ[1] ⟶ W,
      SSet.ι₀ ≫ H = transformationTriple p w θ d hd ≫ a ∧
      SSet.ι₁ ≫ H = pullback.lift (nerveMap F₁) d hd.symm ≫ constTriple _ _ ≫ a ∧
      H ≫ q = fst _ _ ≫ nerveMap (F₁ ⋙ p) ≫ w := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy_transformationTriple p w θ d hd
  exact ⟨H ≫ a, by rw [reassoc_of% h₀], by rw [reassoc_of% h₁],
    by rw [Category.assoc, ha, hH]⟩

end Triples

section Currying

variable {S : SSet.{u}} {T N W : Over S}

/-- Currying carries a family of maps into the mapping object to the family of adjuncts. -/
theorem curry_curriedMap {A : SSet.{u}} (f : cylinderOver T A ⟶ mappingFibration N W) :
    mapOver.curry T.hom (mappingFibration N W).hom f.left (Over.w f) ≫ curriedMap T N W =
      mapOver.curry (arrowTriples.hom T.hom N.hom) W.hom (cylinderAdjunct f)
        (cylinderTriple_comp T.hom N.hom _ _ (adjunctMap_hom f)) := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun a ↦ Subtype.ext ?_
  let f' : cylinderOver T (SSet.stdSimplex.obj n.unop) ⟶ mappingFibration N W :=
    Over.homMk ((T.left ◁ SSet.yonedaEquiv.symm a) ≫ f.left) (by
      rw [Category.assoc, Over.w f]
      exact whiskerLeft_fst_assoc _ _ _)
  change cylinderAdjunct f' = _
  exact cylinderAdjunct_comp (SSet.yonedaEquiv.symm a) f f' rfl

/-- **Currying on families.** The map out of triples times the parameter given by a family of maps
into the mapping object is the adjunct of the map out of its cylinder. -/
theorem whiskerLeft_curry_curriedMap_ev {A : SSet.{u}}
    (f : cylinderOver T A ⟶ mappingFibration N W) :
    (arrowTriples T.hom N.hom ◁
        (mapOver.curry T.hom (mappingFibration N W).hom f.left (Over.w f) ≫ curriedMap T N W)) ≫
      mapOver.ev (arrowTriples.hom T.hom N.hom) W.hom = cylinderAdjunct f := by
  refine (congrArg (fun g ↦ (arrowTriples T.hom N.hom ◁ g) ≫ mapOver.ev _ W.hom)
    (curry_curriedMap f)).trans ?_
  exact mapOver.whiskerLeft_curry_ev (p := arrowTriples.hom T.hom N.hom) (q := W.hom) _ _

end Currying

end InfinityCat.mappingFibration
