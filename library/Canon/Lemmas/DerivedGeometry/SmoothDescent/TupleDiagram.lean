import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechClause
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.Restriction

/-!
# Descent along a small diagram of tuples of a smooth atlas

The tuples of a smooth atlas with given labels have initial objects, so they form a diagram of dg
points indexed by a small category, and sheaves descend along it once modules satisfy flat
descent.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, I.3.1.5.

## Main results

* `DerivedGeometry.small_nerve_obj`: nerves of small categories are small.
* `DerivedGeometry.Prestack.exists_tupleDiagram_descends`: the diagram.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends baseAt)
open InfinityCat.MappingFamily (toBase)

noncomputable section

namespace DerivedGeometry

/-- The nerve of a category with small sets of objects and of morphisms has small sets of
simplices. -/
theorem small_nerve_obj {C : Type u} [Category.{v} C] [Small.{w} C]
    [∀ x y : C, Small.{w} (x ⟶ y)] (d : SimplexCategoryᵒᵖ) : Small.{w} ((nerve C).obj d) := by
  obtain ⟨⟨m⟩⟩ := d
  refine small_of_injective (β := Σ x : Fin (m + 1) → C,
    ∀ i : Fin m, x i.castSucc ⟶ x i.succ)
    (f := fun F : ComposableArrows C m =>
      ⟨F.obj, fun i => F.map (homOfLE (Fin.castSucc_le_succ i))⟩) fun F G h => ?_
  obtain ⟨hobj, hmap⟩ := Sigma.mk.inj_iff.1 h
  refine ComposableArrows.ext (congrFun hobj) fun i hi => ?_
  clear h
  obtain ⟨Fobj, Fmap, _, _⟩ := F
  obtain ⟨Gobj, Gmap, _, _⟩ := G
  dsimp at hobj hmap
  subst hobj
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrFun (eq_of_heq hmap) ⟨i, hi⟩

/-- The labelled simplices, with few labels, have few chains. -/
theorem small_nerve_labelledIndex {ι : Type (u + 1)} [Small.{u} ι] (d : SimplexCategoryᵒᵖ) :
    Small.{u} ((nerve (LabelledIndex smallSimplices.{u + 1} ι) : SSet.{u + 1}).obj d) := by
  have : Countable SimplexCategory :=
    Function.Injective.countable (f := SimplexCategory.len) fun a b h => SimplexCategory.ext h
  have : Countable (AsSmall.{u + 1} SimplexCategory) :=
    Function.Injective.countable (f := fun a => AsSmall.down.obj a) fun _ _ h => ULift.down_injective h
  have : Small.{u} (LabelledIndex smallSimplices.{u + 1} ι) :=
    small_of_injective (β := Σ a : AsSmall.{u + 1} SimplexCategory,
        Fin ((smallSimplices.obj a).len + 1) → ι)
      (f := fun j => ⟨j.obj, j.label⟩) fun a b h => by
        obtain ⟨ho, hl⟩ := Sigma.mk.inj_iff.1 h
        exact LabelledIndex.ext ho hl
  have : ∀ a b : AsSmall.{u + 1} SimplexCategory, Small.{u} (a ⟶ b) := fun a b =>
    small_of_injective (f := fun g : a ⟶ b => (AsSmall.down.map g).toOrderHom.toFun)
      fun g g' h => ULift.down_injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ h))
  have : ∀ a b : LabelledIndex smallSimplices.{u + 1} ι, Small.{u} (a ⟶ b) := fun a b =>
    small_of_injective (f := fun g : a ⟶ b => g.1) fun _ _ h => Subtype.ext h
  exact small_nerve_obj d

namespace Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Sheaves descend along the diagram of the initial tuples of a smooth atlas**, given flat
descent of modules over semifree algebras.  Its value at labelled simplices is the image of the
initial tuple, and at a map the image of an edge to the restricted tuple. -/
theorem exists_tupleSection_descends (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k),
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
            (X ▷ NFin.{u + 1}) (nerveMap levelInclusion)))
    (Y : Prestack k) {ι : Type (u + 1)} [Small.{u} ι] (v : ι → Y.points _⦋0⦌)
    (hv : IsSmoothAtlas Y v) :
    ∃ (d : nerve (LabelledIndex smallSimplices.{u + 1} ι) ⟶ (dgPoints Y : SSet.{u + 1}))
      (x : ∀ j, ((labelledTuples smallSimplices (toBase (sliceUnion.proj v) (dgPoints.point Y))
        (familyLabel (atlasLabel v) (sliceUnion.proj v) (dgPoints.point Y))
        (fun _ _ => rfl)).obj (op j)) _⦋0⦌),
      (∀ j, IsStronglyInitial (x j) ∧ d.app (op ⦋0⦌) (nerveEquiv.symm j) = (x j).1.1.1) ∧
      (∀ {j l : LabelledIndex smallSimplices.{u + 1} ι} (g : j ⟶ l),
        ∃ w : SSet.Edge (x j) (((labelledTuples smallSimplices _ _ _).map g.op).app _ (x l)),
          ((labelledTuplesImage smallSimplices (toBase (sliceUnion.proj v) (dgPoints.point Y))
            (familyLabel (atlasLabel v) (sliceUnion.proj v) (dgPoints.point Y))
            (fun _ _ => rfl)).app (op j)).app _ w.edge =
              d.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) ∧
      Descends (moduleFamilyProj k)
        (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) d := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_dgPoints Y
  have := animatedAlgebras.quasicategory k
  have := (Y.2 : SSet.leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let e := smallSimplices.{u + 1}
  let f := toBase (sliceUnion.proj v) (dgPoints.point Y)
  let c := familyLabel (atlasLabel v) (sliceUnion.proj v) (dgPoints.point Y)
  let g := baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)
  have hf : leftFibrations f := leftFibrations_toBase (leftFibrations_atlasPoints v) _
  choose x hx using fun j => let ⟨x, hx, _⟩ := (exists_atlasTuple_dgPoints hT hv.1 e j).2
    (⟨x, hx⟩ : ∃ x, IsStronglyInitial x)
  let P := labelledTuples e f c (fun _ _ => rfl)
  let D := relativeContravariantNerve.desc (labelledTuplesImage e f c (fun _ _ => rfl))
  obtain ⟨φ, hφ, hφv, -, -⟩ :=
    relativeContravariantNerve.exists_section_descends (P := P) hq (D ≫ g) x hx
  let η₀ : (Functor.const (AsSmall.{u + 1} SimplexCategory)).obj (AsSmall.up.obj ⦋0⦌) ⟶
      smallSimplices.{u + 1} ⋙ shiftSimplex ⋙ AsSmall.up :=
    { app := fun i => AsSmall.up.map (shiftSimplexZero.app (smallSimplices.obj i))
      naturality := fun i j α =>
        (Category.id_comp _).trans ((congrArg AsSmall.up.map
          ((shiftSimplexZero.naturality (smallSimplices.map α)).symm.trans
            (Category.id_comp _))).symm.trans (AsSmall.up.map_comp _ _)) }
  have hW : Descends (moduleFamilyProj k) g
      (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) (imageVertices f)).ι :=
    descends_coveredPoints hflat Y _ fun z R hR => ⟨ι, exists_smooth_cover hT Y v hv z hR⟩
  refine ⟨φ ≫ D, x, fun j => ⟨hx j, ?_⟩,
    fun g => relativeContravariantNerve.exists_edge_of_section hφ x hφv _ g,
    (descends_image_iff_of_section (D := smallSimplices ⋙ shiftSimplex ⋙ AsSmall.up)
      (η := Functor.whiskerRight (Functor.whiskerLeft smallSimplices shiftSimplexSucc) AsSmall.up)
      (η₀ := η₀) (τ := 𝟙 _) e f c (fun _ _ => rfl) hq g hf rfl
      (fun i => Category.comp_id _) (fun i a => rfl) hφ fun a => ?_).1 hW⟩
  · exact (congrArg (D.app _) (hφv j)).trans (congrArg
      (((labelledTuplesImage e f c (fun _ _ => rfl)).app (op j)).app (op ⦋0⦌))
      (Functor.map_id_apply (P.obj (op j)) _ (x j)))
  · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective a
    rw [hφv]
    exact relativeContravariantNerve.isInitialOver_inclusion j (hx j)

/-- **Sheaves descend along a small diagram of tuples of a smooth atlas**, given flat descent of
modules over semifree algebras.  The diagram takes its values in smooth dg points. -/
theorem exists_tupleDiagram_descends (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k),
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
            (X ▷ NFin.{u + 1}) (nerveMap levelInclusion)))
    (Y : Prestack k) {ι : Type (u + 1)} [Small.{u} ι] (v : ι → Y.points _⦋0⦌)
    (hv : IsSmoothAtlas Y v) :
    ∃ (K : SSet.{u + 1}) (_ : Quasicategory K) (_ : ∀ d, Small.{u} (K.obj d))
      (j : K ⟶ (dgPoints Y : SSet.{u + 1})),
      (∀ x, IsSmoothPoint Y ((dgPoints.point Y).app (op ⦋0⦌) (j.app _ x))) ∧
      Descends (moduleFamilyProj k)
        (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) j := by
  obtain ⟨d, x, hx, -, hd⟩ := exists_tupleSection_descends hT hflat Y v hv
  refine ⟨nerve (LabelledIndex smallSimplices.{u + 1} ι), inferInstance,
    small_nerve_labelledIndex, d, fun a => ?_, hd⟩
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective a
  have := animatedAlgebras.quasicategory k
  have := (Y.2 : SSet.leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  obtain ⟨-, x₀, hx₀, hs⟩ := exists_atlasTuple_dgPoints hT hv.1 smallSimplices.{u + 1} j
  exact Eq.mpr (congrArg (fun w => IsSmoothPoint Y ((dgPoints.point Y).app _ w)) (hx j).2)
    (isSmoothPoint_of_isStronglyInitial
      (p := (labelledTuplesImage smallSimplices (toBase (sliceUnion.proj v) (dgPoints.point Y))
        (familyLabel (atlasLabel v) (sliceUnion.proj v) (dgPoints.point Y))
        (fun _ _ => rfl)).app (op j) ≫ dgPoints.point Y) hx₀ (hx j).1 hs)

end Prestack

end DerivedGeometry

end
