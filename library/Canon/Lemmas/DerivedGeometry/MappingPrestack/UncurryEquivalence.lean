import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationLeft
import Canon.Lemmas.DerivedGeometry.MappingPrestack.Currying
import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Currying into the mapping object is a homotopy equivalence

Spaces of maps over the base are read as maps out of cylinders. A map from the cylinder of `T` to
the mapping object is, by the adjunction, a map out of the triples of the cylinder, which are the
cylinder of the triples of `T`; restricted along the constant arrows it is the composite with
evaluation.  For a left fibration `T` that restriction is a homotopy equivalence.

## Main results

* `InfinityCat.mappingFibration.isHomotopyEquivalence_uncurryMap`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

variable {S : SSet.{u}}

namespace mappingFibration

variable {N W T : Over S}

section cylinder

variable {B T' Z : SSet.{u}} (q : T' ⟶ B) (z : Z ⟶ B) (A : SSet.{u})

/-- A triple of a cylinder from a point of the parameter and a triple. -/
def cylinderTriple : arrowTriples q z ⊗ A ⟶ arrowTriples (fst T' A ≫ q) z :=
  triplesLift _ _ (lift (fst _ _ ≫ triplePoint q z) (snd _ _)) (fst _ _ ≫ tripleArrow q z)
    (fst _ _ ≫ tripleEnd q z)
    (by rw [lift_fst_assoc, Category.assoc, triplePoint_comp]; exact (Category.assoc _ _ _).symm)
    (by rw [Category.assoc, tripleArrow_comp]; exact (Category.assoc _ _ _).symm)

theorem cylinderTriple_point : cylinderTriple q z A ≫ triplePoint (fst T' A ≫ q) z =
    lift (fst _ _ ≫ triplePoint q z) (snd _ _) :=
  triplesLift_point _ _ _ _ _ _ _

theorem cylinderTriple_arrow : cylinderTriple q z A ≫ tripleArrow (fst T' A ≫ q) z =
    fst _ _ ≫ tripleArrow q z :=
  triplesLift_arrow _ _ _ _ _ _ _

theorem cylinderTriple_end : cylinderTriple q z A ≫ tripleEnd (fst T' A ≫ q) z =
    fst _ _ ≫ tripleEnd q z :=
  triplesLift_end _ _ _ _ _ _ _

/-- A map out of the triples of a cylinder, restricted to the cylinder of triples, lies over the
base. -/
theorem cylinderTriple_comp {W' : SSet.{u}} {p : W' ⟶ B} (w : arrowTriples (fst T' A ≫ q) z ⟶ W')
    (hw : w ≫ p = arrowTriples.hom (fst T' A ≫ q) z) :
    (cylinderTriple q z A ≫ w) ≫ p = fst _ A ≫ arrowTriples.hom q z := by
  rw [Category.assoc, hw]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ z) (cylinderTriple_end q z A)).trans (Category.assoc _ _ _))

/-- The triples of a cylinder are the cylinder of the triples. -/
instance : IsIso (cylinderTriple q z A) := by
  refine ⟨lift (arrowTriplesMap (fst T' A) rfl z) (triplePoint _ z ≫ snd T' A), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      refine triples_ext ?_ ?_ ?_
      · rw [Category.assoc, arrowTriplesMap, triplesLift_point,
          ← Category.assoc _ (triplePoint _ _), cylinderTriple_point, lift_fst]
      · rw [Category.assoc, arrowTriplesMap, triplesLift_arrow, cylinderTriple_arrow]
      · rw [Category.assoc, arrowTriplesMap, triplesLift_end, cylinderTriple_end]
    · rw [Category.assoc, lift_snd, Category.id_comp,
        ← Category.assoc _ (triplePoint _ _), cylinderTriple_point, lift_snd]
  · refine triples_ext ?_ ?_ ?_
    · rw [Category.assoc, cylinderTriple_point, Category.id_comp, comp_lift, lift_fst_assoc,
        lift_snd, arrowTriplesMap, triplesLift_point]
      apply CartesianMonoidalCategory.hom_ext <;> simp
    · rw [Category.assoc, cylinderTriple_arrow, Category.id_comp, lift_fst_assoc, arrowTriplesMap,
        triplesLift_arrow]
    · rw [Category.assoc, cylinderTriple_end, Category.id_comp, lift_fst_assoc, arrowTriplesMap,
        triplesLift_end]

/-- The triples of a cylinder are natural in the parameter. -/
theorem cylinderTriple_natural {A' : SSet.{u}} (a : A' ⟶ A) :
    cylinderTriple q z A' ≫ arrowTriplesMap (T' ◁ a) (whiskerLeft_fst_assoc _ _ _) z =
      (arrowTriples q z ◁ a) ≫ cylinderTriple q z A := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, arrowTriplesMap, triplesLift_point,
      ← Category.assoc _ (triplePoint _ _), cylinderTriple_point, Category.assoc, cylinderTriple_point]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · rw [Category.assoc, arrowTriplesMap, triplesLift_arrow, cylinderTriple_arrow, Category.assoc,
      cylinderTriple_arrow, whiskerLeft_fst_assoc]
  · rw [Category.assoc, arrowTriplesMap, triplesLift_end, cylinderTriple_end, Category.assoc,
      cylinderTriple_end, whiskerLeft_fst_assoc]

/-- A pair of a cylinder from a point of the parameter and a pair. -/
def cylinderPair : pullback q z ⊗ A ⟶ pullback (fst T' A ≫ q) z :=
  pullback.lift (lift (fst _ _ ≫ pullback.fst q z) (snd _ _)) (fst _ _ ≫ pullback.snd q z)
    (by simp only [lift_fst_assoc, Category.assoc, pullback.condition])

/-- The triples with constant arrows agree on cylinders. -/
theorem constTriple_cylinderTriple :
    (constTriple q z ▷ A) ≫ cylinderTriple q z A =
      cylinderPair q z A ≫ constTriple (fst T' A ≫ q) z := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, cylinderTriple_point, Category.assoc, constTriple_point, cylinderPair,
      pullback.lift_fst]
    apply CartesianMonoidalCategory.hom_ext <;> simp [constTriple_point]
  · rw [Category.assoc, cylinderTriple_arrow, Category.assoc, constTriple_arrow, cylinderPair,
      pullback.lift_fst_assoc, whiskerRight_fst_assoc, constTriple_arrow, Category.assoc,
      lift_fst_assoc, Category.assoc]
  · rw [Category.assoc, cylinderTriple_end, Category.assoc, constTriple_end, cylinderPair,
      pullback.lift_snd, whiskerRight_fst_assoc, constTriple_end]

end cylinder

/-- The cylinder of an object over the base. -/
abbrev cylinderOver (T : Over S) (A : SSet.{u}) : Over S := Over.mk (fst T.left A ≫ T.hom)

/-- A simplex of the space of maps to the mapping object, as a map out of a cylinder. -/
abbrev cylinderHom {n : SimplexCategoryᵒᵖ}
    (h : (mapOver T.hom (mappingFibration N W).hom).obj n) :
    cylinderOver T (SSet.stdSimplex.obj n.unop) ⟶ mappingFibration N W :=
  Over.homMk h.1 h.2

/-- The map out of the cylinder of triples of a map of a cylinder into the mapping object. -/
def cylinderAdjunct {A : SSet.{u}} (f : cylinderOver T A ⟶ mappingFibration N W) :
    arrowTriples T.hom N.hom ⊗ A ⟶ W.left :=
  cylinderTriple T.hom N.hom A ≫ adjunctMap f

/-- The map out of triples, times a simplex, of a map of a cylinder into the mapping object. -/
def curriedSimplex {n : SimplexCategoryᵒᵖ}
    (h : (mapOver T.hom (mappingFibration N W).hom).obj n) :
    (mapOver (arrowTriples.hom T.hom N.hom) W.hom).obj n :=
  ⟨cylinderAdjunct (cylinderHom h),
    cylinderTriple_comp T.hom N.hom _ _ (adjunctMap_hom (cylinderHom h))⟩

/-- Maps out of the cylinder of triples are natural in the parameter. -/
theorem cylinderAdjunct_comp {A A' : SSet.{u}} (a : A' ⟶ A)
    (f : cylinderOver T A ⟶ mappingFibration N W) (f' : cylinderOver T A' ⟶ mappingFibration N W)
    (hf : f'.left = (T.left ◁ a) ≫ f.left) :
    cylinderAdjunct f' = (arrowTriples T.hom N.hom ◁ a) ≫ cylinderAdjunct f := by
  let k : cylinderOver T A' ⟶ cylinderOver T A :=
    Over.homMk (T.left ◁ a) (whiskerLeft_fst_assoc _ _ _)
  obtain rfl : f' = k ≫ f := Over.OverMorphism.ext hf
  have e : adjunctMap (k ≫ f) =
      arrowTriplesMap (T.left ◁ a) (whiskerLeft_fst_assoc _ _ _) N.hom ≫ adjunctMap f :=
    (congrArg CommaMorphism.left (adjunct_comp k f)).trans
      (congrArg (· ≫ adjunctMap f) (arrowsOut_map_left_eq N k))
  rw [cylinderAdjunct, cylinderAdjunct, e, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ adjunctMap f) (cylinderTriple_natural T.hom N.hom A a)

/-- Maps from `T` to the mapping object are maps out of triples, on spaces of maps. -/
def curriedMap (T N W : Over S) :
    mapOver T.hom (mappingFibration N W).hom ⟶ mapOver (arrowTriples.hom T.hom N.hom) W.hom where
  app _ := ↾curriedSimplex
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext
    (cylinderAdjunct_comp (SSet.stdSimplex.map θ.unop) (cylinderHom h)
      (cylinderHom ((mapOver T.hom (mappingFibration N W).hom).map θ h)) rfl)

instance (T N W : Over S) : IsIso (curriedMap T N W) := by
  suffices ∀ n, Function.Bijective ((curriedMap T N W).app n) from by
    have : ∀ n, IsIso ((curriedMap T N W).app n) := fun n ↦ (isIso_iff_bijective _).2 (this n)
    exact NatIso.isIso_of_isIso_app _
  intro n
  constructor
  · intro a b hab
    have h := (cancel_epi (cylinderTriple T.hom N.hom _)).1 (congrArg Subtype.val hab)
    exact Subtype.ext (congrArg CommaMorphism.left
      ((homEquiv (N := N) (W := W)).injective (Over.OverMorphism.ext h)))
  · intro g
    let A := SSet.stdSimplex.obj n.unop
    let w : (arrowsOut N).obj (cylinderOver T A) ⟶ W :=
      Over.homMk (inv (cylinderTriple T.hom N.hom A) ≫ g.1) (by
        rw [Category.assoc, g.2, IsIso.inv_comp_eq]
        exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ N.hom)
          (cylinderTriple_end T.hom N.hom A)).trans (Category.assoc _ _ _))).symm)
    refine ⟨⟨(ofAdjunct w).left, Over.w (ofAdjunct w)⟩, Subtype.ext ?_⟩
    change cylinderTriple T.hom N.hom A ≫ adjunctMap (ofAdjunct w) = g.1
    exact (congrArg (cylinderTriple T.hom N.hom A ≫ ·)
      (congrArg CommaMorphism.left (adjunct_ofAdjunct w))).trans (IsIso.hom_inv_id_assoc _ _)

/-- The first part of a pair of a cylinder pushed to the product with the mapping object. -/
theorem cylinderPair_fst {A : SSet.{u}} (f : cylinderOver T A ⟶ mappingFibration N W) :
    cylinderPair T.hom N.hom A ≫ pullback.lift
        (pullback.fst (cylinderOver T A).hom N.hom ≫ f.left) (pullback.snd _ N.hom)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w f)).trans pullback.condition)) ≫
      pullback.fst (mappingFibration N W).hom N.hom =
      lift (fst _ A ≫ pullback.fst T.hom N.hom) (snd _ A) ≫ f.left := by
  rw [pullback.lift_fst]
  exact pullback.lift_fst_assoc _ _ _ _

/-- The second part of a pair of a cylinder pushed to the product with the mapping object. -/
theorem cylinderPair_snd {A : SSet.{u}} (f : cylinderOver T A ⟶ mappingFibration N W) :
    cylinderPair T.hom N.hom A ≫ pullback.lift
        (pullback.fst (cylinderOver T A).hom N.hom ≫ f.left) (pullback.snd _ N.hom)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w f)).trans pullback.condition)) ≫
      pullback.snd (mappingFibration N W).hom N.hom =
      fst _ A ≫ pullback.snd T.hom N.hom := by
  rw [pullback.lift_snd]
  exact pullback.lift_snd _ _ _

/-- An element of the product with the mapping object is the pair of its two parts. -/
theorem pair_eta {n : SimplexCategoryᵒᵖ}
    (p : (pullback (mappingFibration N W).hom N.hom).obj n) (x : (mappingFibration N W).left.obj n)
    (z : N.left.obj n) (h : (mappingFibration N W).hom.app n x = N.hom.app n z)
    (hx : (pullback.fst (mappingFibration N W).hom N.hom).app n p = x)
    (hz : (pullback.snd (mappingFibration N W).hom N.hom).app n p = z) :
    p = pair x z h := by
  subst hx hz
  refine SSet.yonedaEquiv.symm.injective ((Equiv.symm_apply_apply _ _).symm ▸ ?_)
  refine pullback.hom_ext ?_ ?_
  · rw [pullback.lift_fst]
    exact SSet.yonedaEquiv_symm_comp p _
  · rw [pullback.lift_snd]
    exact SSet.yonedaEquiv_symm_comp p _

/-- Composition with evaluation is currying restricted along the constant arrows. -/
theorem uncurryMap_eq (T N W : Over S) :
    uncurryMap T N W ≫ (SSet.overSHomIsoMapOver _ W).hom =
      (SSet.overSHomIsoMapOver T (mappingFibration N W)).hom ≫ curriedMap T N W ≫
        mapOver.precomp (constTriple T.hom N.hom) (constTriple_hom T.hom N.hom) W.hom := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext ?_
  let A := SSet.stdSimplex.obj n.unop
  let f : cylinderOver T A ⟶ mappingFibration N W :=
    Over.homMk (SSet.overSHomToMap σ) ((SSet.overSHomIsoMapOver T _).hom.app n σ).2
  change SSet.overSHomToMap ((uncurryMap T N W).app n σ) =
    (constTriple T.hom N.hom ▷ A) ≫ cylinderTriple T.hom N.hom A ≫ adjunctMap f
  rw [← Category.assoc, constTriple_cylinderTriple, Category.assoc]
  refine Eq.trans ?_ (congrArg (cylinderPair T.hom N.hom A ≫ ·) (constTriple_adjunctMap f)).symm
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  refine congrArg ((evalMap N W).app m) (Eq.symm (pair_eta _ _ _ _ ?_ ?_))
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (cylinderPair_fst f) m) p
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (cylinderPair_snd f) m) p

/-- **Currying.** For left fibrations, composition with evaluation is a homotopy equivalence from
maps to the mapping object to maps out of the product. -/
theorem isHomotopyEquivalence_uncurryMap (hT : SSet.leftFibrations T.hom)
    (hW : SSet.leftFibrations W.hom) : IsHomotopyEquivalence (uncurryMap T N W) := by
  let e := asIso (curriedMap T N W)
  let p := W.hom
  let P := mapOver.precomp (constTriple T.hom N.hom) (constTriple_hom T.hom N.hom) p
  have := SSet.leftFibrations.kanComplex_mapOver hW (arrowTriples.hom T.hom N.hom)
  obtain ⟨r, H, hr, her, h₀, h₁, hH⟩ := exists_deformation T.hom N.hom hT
  have hP : IsHomotopyEquivalence P := by
    refine ⟨mapOver.precomp r hr p, ?_, ?_⟩
    · obtain ⟨K⟩ := exists_homotopy_precomp p (g := r ≫ constTriple T.hom N.hom)
        (Category.id_comp _) (by rw [Category.assoc, constTriple_hom, hr]) H h₀ h₁ hH
      rw [precomp_id p (𝟙 _) _ rfl] at K
      rw [precomp_comp]
      exact SSet.KanHomotopy.homotopy_symm ⟨K⟩
    · rw [precomp_comp, precomp_id p _ _ her]
      exact ⟨homotopyMk (fst _ _) (SSet.ι₀_fst _) (SSet.ι₁_fst _)⟩
  have h := ((hP.iso_comp (SSet.overSHomIsoMapOver T (mappingFibration N W) ≪≫ e))).comp_iso
    (SSet.overSHomIsoMapOver (Over.mk (pullback.snd T.hom N.hom ≫ N.hom)) W).symm
  convert h using 1
  refine Eq.trans ?_ (congrArg (fun x ↦ x ≫ _) ((uncurryMap_eq T N W).trans
    (Category.assoc _ _ _).symm))
  exact ((Category.assoc _ _ _).trans
    ((congrArg (uncurryMap T N W ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))).symm

end mappingFibration

end InfinityCat
