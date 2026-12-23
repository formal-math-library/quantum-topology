import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Theta
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.CoreFibration
import Canon.Bridge.Proofs.InfinityCat.CoherentNerveHom.NerveChains
import Canon.Bridge.Proofs.InfinityCat.GroupoidBase
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.NerveEquivalent

/-!
# The classifying diagram of the little cubes over the chains of pointed sets

An isomorphism of pointed sets lifts to little cubes from any lift of its source, as a renumbering
of cubes, so in each degree the classifying diagram of the little cubes is Kan fibred over the
nerve of the groupoid of chains of pointed sets.

## Main definitions

* `InfinityCat.LittleCubesOperad.coreProjection`: the projection to the groupoid of chains.
* `SSet.overPointLift`: a map into the part over a vertex.

## Main results

* `InfinityCat.LittleCubesOperad.exists_lift_edge_proj`
* `InfinityCat.LittleCubesOperad.fibration_coreProjection`
* `InfinityCat.LittleCubesOperad.comp_coreProjection_eq_const`
* `FactorizationHomology.ChainLevels.cellsToCore_coreProjection`
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory MonoidalClosed InfinityCat
  HomotopicalAlgebra SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace SSet

variable {P S C : SSet.{0}}

/-- A map which lies over a vertex, as a map to the part over it. -/
def overPointLift {p : P ⟶ S} {v : S _⦋0⦌} (u : C ⟶ P) (h : u ≫ p = SSet.const v) :
    C ⟶ (overSimplex p v : SSet.{0}) :=
  Subcomplex.lift (lift (stdSimplex.isTerminalObj₀.from C) u) (by
    rintro l _ ⟨c, rfl⟩
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app h l) c).symm
    exact congrArg (fun g => S.map (Quiver.Hom.op g) v) (Subsingleton.elim _ _))

/-- A map to the part over a vertex is determined by its composite to the total space. -/
theorem hom_ext_overPoint {p : P ⟶ S} {v : S _⦋0⦌} {u u' : C ⟶ (overSimplex p v : SSet.{0})}
    (h : u ≫ (overSimplex p v).ι ≫ snd _ _ = u' ≫ (overSimplex p v).ι ≫ snd _ _) : u = u' :=
  (cancel_mono (overSimplex p v).ι).1 (CartesianMonoidalCategory.hom_ext _ _
    (stdSimplex.isTerminalObj₀.hom_ext _ _) ((Category.assoc _ _ _).trans
      (h.trans (Category.assoc _ _ _).symm)))

@[reassoc]
theorem overPointLift_snd {p : P ⟶ S} {v : S _⦋0⦌} (u : C ⟶ P) (h : u ≫ p = SSet.const v) :
    overPointLift u h ≫ (overSimplex p v).ι ≫ snd _ _ = u :=
  rfl

end SSet

namespace InfinityCat.LittleCubesOperad

variable {n k : ℕ}

/-- The edge of a morphism lies over its map of pointed sets. -/
theorem proj_app_edge {a b : ℕ} (f : CubeFam.Hom n a b) :
    (proj n).app (op ⦋1⦌) (edge f) = ComposableArrows.mk₁ ((CubeFam.indexFunctor n).map
      (f : @Quiver.Hom (CubeFam n) _ a b)) :=
  (CoherentNerve.toNerveApp_ofOrderFunctor (CubeFam.isConstantOnEdges_indexFunctor n) 1
    (ComposableArrows.mk₁ (X₀ := (a : CubeFam n)) (X₁ := (b : CubeFam n)) f)).trans
    (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- An isomorphism of pointed sets lifts to little cubes from any lift of its source. -/
theorem exists_lift_edge_proj (v : (LittleCubesOperad n) _⦋0⦌) (e : NFin.{0} _⦋1⦌)
    (h : NFin.{0}.δ 1 e = (proj n).app _ v) (he : IsInvertibleEdge (Edge.mk' e)) :
    ∃ s : (LittleCubesOperad n) _⦋1⦌, (LittleCubesOperad n).δ 1 s = v ∧
      (proj n).app _ s = e ∧ IsInvertibleEdge (Edge.mk' s) := by
  obtain ⟨a, rfl⟩ := bijective_vertex.2 v
  obtain ⟨a', b, f, rfl⟩ : ∃ (a' b : ℕ) (f : FinPtd.of.{0} a' ⟶ FinPtd.of b),
      e = ComposableArrows.mk₁ f :=
    ⟨_, _, ComposableArrows.map' e 0 1,
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  obtain rfl : a' = a :=
    congrArg (fun F : ComposableArrows FinPtd.{0} 0 => (F.obj 0).card) h
  have : IsIso f := isIso_of_isInvertibleEdge_edgeMk f (isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (X := nerve FinPtd.{0}) (ComposableArrows.mk₁ f)) (f' := nerve.edgeMk f) rfl he)
  obtain ⟨ε, hε⟩ := FactorizationHomology.ChainLevels.exists_equiv_of_isIso f
  refine ⟨edge (CubeFam.renumbering ε), δ_one_edge _, ?_,
    isInvertibleEdge_of_bijective _ ε fun i => rfl⟩
  refine (proj_app_edge _).trans (congrArg ComposableArrows.mk₁ (funext fun i => ?_))
  exact (hε i).symm

variable (n k) in
/-- The classifying diagram of the little cubes over the groupoid of chains of pointed sets. -/
def coreProjection : (InfinityCat.core ((ihom (Δ[k] : SSet.{0})).obj (LittleCubesOperad n)) :
    SSet.{0}) ⟶ nerve (Core (ComposableArrows FinPtd.{0} k)) :=
  coreMap ((ihom (Δ[k] : SSet.{0})).map (proj n)) ≫
    (@asIso _ _ _ _ (InfinityCat.NerveChains.toCore FinPtd.{0} k)
      InfinityCat.NerveChains.isIso_toCore).inv

/-- The classifying diagram is Kan fibred over the groupoid of chains. -/
theorem fibration_coreProjection : Fibration (coreProjection n k) := by
  have := InfinityCat.NerveChains.isIso_toCore (C := FinPtd.{0}) (k := k)
  have : SSet.Quasicategory NFin.{0} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{0}))
  have : InnerFibration (proj n) := innerFibration_of_quasicategory_nerve (proj n)
  have := InfinityCat.fibration_coreMap_ihom_map (proj n) (fun v e h he => by
    obtain ⟨s, h₁, h₂, hs⟩ := exists_lift_edge_proj v e h
      ((isInvertibleEdge_iff_isEquivalenceEdge _).2 he)
    exact ⟨s, h₁, h₂, (isInvertibleEdge_iff_isEquivalenceEdge _).1 hs⟩) (Δ[k] : SSet.{0})
  rw [fibration_iff] at this ⊢
  exact MorphismProperty.RespectsRight.postcomp (Q := MorphismProperty.isomorphisms SSet.{0}) _
    (Iso.isIso_inv _) _ this

/-- An object of the groupoid, as a vertex of the classifying diagram of pointed sets. -/
theorem const_nerveVertex_toCore {C : SSet.{0}} (g : Core (ComposableArrows FinPtd.{0} k)) :
    (SSet.const (groupoidNerveVertex g) : C ⟶ nerve (Core (ComposableArrows FinPtd.{0} k))) ≫
        InfinityCat.NerveChains.toCore FinPtd.{0} k ≫ (InfinityCat.core _).ι =
      curry (fst (Δ[k] : SSet.{0}) C ≫ FactorizationHomology.ChainLevels.shape g.of) := by
  rw [InfinityCat.NerveChains.toCore, Subcomplex.lift_ι, ← curry_natural_left]
  refine congrArg curry (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Category.comp_id _

/-- A map lies over an object of the groupoid as soon as it lies over its chain. -/
theorem comp_coreProjection_eq_const {C : SSet.{0}}
    (u : C ⟶ (InfinityCat.core ((ihom (Δ[k] : SSet.{0})).obj (LittleCubesOperad n)) : SSet.{0}))
    (g : Core (ComposableArrows FinPtd.{0} k))
    (h : u ≫ (InfinityCat.core _).ι ≫ (ihom (Δ[k] : SSet.{0})).map (proj n) =
      curry (fst (Δ[k] : SSet.{0}) C ≫ FactorizationHomology.ChainLevels.shape g.of)) :
    u ≫ coreProjection n k = SSet.const (groupoidNerveVertex g) :=
  (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 ((cancel_mono (InfinityCat.core _).ι).1
    (h.trans ((const_nerveVertex_toCore g).symm.trans (Category.assoc _ _ _).symm))))

end InfinityCat.LittleCubesOperad

namespace FactorizationHomology.ChainLevels

variable {n k : ℕ}

/-- The cells of a chain lie over its object of the groupoid. -/
theorem cellsToCore_coreProjection (x : ComposableArrows FinPtd.{0} k) :
    cellsToCore n x ≫ LittleCubesOperad.coreProjection n k = SSet.const (groupoidNerveVertex ⟨x⟩) :=
  LittleCubesOperad.comp_coreProjection_eq_const _ _ (cellsToCore_proj x)

end FactorizationHomology.ChainLevels

end
