import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MarkedPullback

/-!
# Marked mixed maps into the identity adjunction

In the identity adjunction an invertible arrow is universal, so in its powers a mixed map coming
from the point is marked whatever the marks.

## Main definitions

* `HigherFusion.AdjunctionMap.powerSame`

## Main results

* `HigherFusion.SegalAdjunction.mem_universalClasses_id`
* `HigherFusion.mem_markedClasses_of_point`
-/

open Canon Canon.SimplicialSpace
open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet.Subcomplex (range homOfLE)

attribute [local instance] Functor.functorCategoryMonoidalClosed

namespace HigherFusion

/-- The value at an edge of a map from the point is degenerate. -/
theorem precomp_point_faceValue (X : SimplicialSpace.{0}) {K : SSet.{0}} {Q : K.Subcomplex}
    {a : SimplexCategory} (f : SSet.stdSimplex.obj a ⟶ K) (hf : range f ≤ Q) :
    mapSpace.precomp (discreteSpaceMap (SSet.stdSimplex.isTerminalObj₀.from (Q : SSet.{0}))) X ≫
        faceValue X f hf =
      (evalStd ⦋0⦌ X).hom ≫ X.map (SimplexCategory.const a ⦋0⦌ 0).op := by
  rw [faceValue, ← Category.assoc, ← mapSpace.precomp_comp, ← Functor.whiskerRight_comp,
    ← evalStd_naturality]
  exact congrArg (fun t ↦ mapSpace.precomp (discreteSpaceMap t) X ≫ _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

namespace SegalAdjunction

variable (X : SimplicialSpace.{0})

/-- The degenerate triangle over an arrow of the identity adjunction. -/
noncomputable def idTransposes : (SegalAdjunction.id X).arrows ⟶
    (SegalAdjunction.id X).transposes :=
  pullback.lift (𝟙 _) (pullback.snd _ _ ≫ X.map (SimplexCategory.σ (0 : Fin 2)).op) (by
    have hσ : cylinderSimplex (SegalAdjunction.id X).unit =
        X.map (SimplexCategory.σ (0 : Fin 1)).op :=
      SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        congrArg (fun η : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ (X.map η.op).app _ x)
          (Subsingleton.elim _ _)
    have h := pullback.condition (f := (SegalAdjunction.id X).left.app (op ⦋0⦌)) (g := X.face₁ 1)
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.id_comp, transposePair_fst, pullback.lift_fst,
        hσ]
      change pullback.fst _ _ ≫ 𝟙 _ = _ at h
      rw [Category.comp_id] at h
      rw [h, Category.assoc, Category.assoc]
      refine congrArg (pullback.snd _ _ ≫ ·)
        ((X.map_comp _ _).symm.trans (Eq.trans ?_ (X.map_comp _ _)))
      rw [← op_comp, ← op_comp]
      exact congrArg (fun θ ↦ X.map (Quiver.Hom.op θ)) (by decide)
    · rw [Category.assoc, Category.assoc, Category.id_comp, transposePair_snd, pullback.lift_snd]
      change pullback.snd _ _ ≫ 𝟙 _ = _
      rw [Category.assoc]
      refine congrArg (pullback.snd _ _ ≫ ·) (Eq.trans ?_ (X.map_comp _ _))
      rw [← op_comp, show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by
        decide, op_id, CategoryTheory.Functor.map_id])

theorem idTransposes_fst : idTransposes X ≫ pullback.fst _ _ = 𝟙 _ :=
  pullback.lift_fst _ _ _

theorem idTransposes_long :
    idTransposes X ≫ (SegalAdjunction.id X).transposeLong = pullback.snd _ _ := by
  rw [transposeLong, idTransposes, pullback.lift_snd_assoc, Category.assoc]
  refine Eq.trans (congrArg (pullback.snd _ _ ≫ ·) ?_) (Category.comp_id _)
  refine (X.map_comp _ _).symm.trans ?_
  rw [← op_comp, show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by
    decide, op_id, CategoryTheory.Functor.map_id]

/-- In the identity adjunction invertible arrows are universal. -/
theorem mem_universalClasses_id {c : SSet.π₀ (SegalAdjunction.id X).arrows}
    (h : SSet.mapπ₀ (pullback.snd _ _) c ∈ X.invertibleClasses) :
    c ∈ (SegalAdjunction.id X).universalClasses := by
  refine ⟨SSet.mapπ₀ (idTransposes X) c, ?_, ?_⟩
  · rw [Set.mem_preimage, ← SSet.mapπ₀_comp_apply, idTransposes_long]
    exact h
  · rw [← SSet.mapπ₀_comp_apply, idTransposes_fst, SSet.mapπ₀_id_apply]

end SegalAdjunction

namespace AdjunctionMap

variable {C₀ C₁ D₀ D₁ : SimplicialSpace.{0}} {A : SegalAdjunction C₀ C₁}
  {A' : SegalAdjunction D₀ D₁} (g : AdjunctionMap A A')
  (h₀ : C₀.IsCompleteSegalSpace) (h₁ : C₁.IsCompleteSegalSpace)
  (hF₀ : C₀.IsDiscretelyFibrant) (hF₁ : C₁.IsDiscretelyFibrant)
  (k₀ : D₀.IsCompleteSegalSpace) (k₁ : D₁.IsCompleteSegalSpace)
  (kF₀ : D₀.IsDiscretelyFibrant) (kF₁ : D₁.IsDiscretelyFibrant)

/-- The map of powers by one simplex given by a map of adjunctions. -/
noncomputable def powerSame (m : ℕ) :
    AdjunctionMap (A.power h₀ h₁ hF₀ hF₁ m) (A'.power k₀ k₁ kF₀ kF₁ m) where
  app₀ := (ihom _).map g.app₀
  app₁ := (ihom _).map g.app₁
  left_comm := by
    change (ihom _).map A.left ≫ _ = _ ≫ (ihom _).map A'.left
    rw [← Functor.map_comp, ← Functor.map_comp, g.left_comm]
  right_comm := by
    change (ihom _).map A.right ≫ _ = _ ≫ (ihom _).map A'.right
    rw [← Functor.map_comp, ← Functor.map_comp, g.right_comm]
  unit_comm := by
    change powerCylinder _ A.unit ≫ _ = _ ≫ powerCylinder _ A'.unit
    rw [← powerCylinder_comp, g.unit_comm, powerCylinder_whiskerRight]

end AdjunctionMap

variable {X : SimplicialSpace.{0}} (hX : X.IsCompleteSegalSpace) (hF : X.IsDiscretelyFibrant)
  {K : SSet.{0}} {L₀ : K.Subcomplex} {M N : Set (K _⦋1⦌)} {P : K.Subcomplex}

/-- **A mixed map from the point is marked.** -/
theorem mem_markedClasses_of_point (m : ℕ)
    (c : SSet.π₀
      (mixedMaps ((SegalAdjunction.id X).power hX hX hF hF m).left (L₀.preimage (𝟙 K)) P))
    (c₀ : SSet.π₀ (mapSpace (discreteSpace Δ[0]) (X.power (Δ[m] : SSet.{0}))))
    (h : SSet.mapπ₀ (pullback.snd _ _) c = SSet.mapπ₀ (mapSpace.precomp
      (discreteSpaceMap (SSet.stdSimplex.isTerminalObj₀.from (P : SSet.{0}))) _) c₀) :
    c ∈ markedClasses ((SegalAdjunction.id X).power hX hX hF hF m) L₀ M N (𝟙 K) P := by
  let Y := X.power (Δ[m] : SSet.{0})
  have key : ∀ (f : Δ[1] ⟶ K) (hf : range f ≤ P),
      SSet.mapπ₀ (pullback.snd _ _ ≫ faceValue Y f hf) c ∈ Y.invertibleClasses := by
    intro f hf
    rw [SSet.mapπ₀_comp_apply, h, ← SSet.mapπ₀_comp_apply, precomp_point_faceValue]
    obtain ⟨v, rfl⟩ := c₀.mk_surjective
    refine ⟨_, (SSet.mapπ₀_mk _ _).symm, ?_⟩
    rw [NatTrans.comp_app_apply,
      show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) from
        Subsingleton.elim _ _]
    exact SimplicialSpace.isInvertibleEdge_σ _ _
  refine ⟨fun f hf _ ↦ key f hf, fun f hf hu _ ↦ ?_⟩
  rw [Set.mem_preimage]
  refine SegalAdjunction.mem_universalClasses_power _ hX hX hF hF fun p ↦
    SegalAdjunction.mem_universalClasses_id X ?_
  obtain ⟨e, he, hinv⟩ := key f hf
  refine ⟨((powerPoint p X).app (op ⦋1⦌)).app (op ⦋0⦌) e, ?_, hinv.map (powerPoint p X)⟩
  rw [← SSet.mapπ₀_mk, he, ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply,
    ← SSet.mapπ₀_comp_apply]
  refine congrArg (fun t ↦ SSet.mapπ₀ t c) ?_
  refine Eq.trans ?_ (congrArg (arrowValue _ (L₀.preimage (𝟙 K)) f hf hu ≫ ·)
    (pullback.lift_snd _ _ _)).symm
  refine (congrArg (· ≫ (powerPoint p X).app (op ⦋1⦌))
    (mixedValue_snd _ (L₀.preimage (𝟙 K)) f _ hf hu).symm).trans ?_
  exact Category.assoc _ _ _

end HigherFusion
