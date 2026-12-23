import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.StepMorphisms
import Canon.Bridge.Proofs.FactorizationHomology.CubeTarget.FixedVertices
import Canon.Bridge.Proofs.InfinityCat.CoherentNerveHom.DiscreteLabel
import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv

/-!
# Carriers of the cubes over a chain of pointed sets

The carriers of the cubes of a chain `x` of pointed sets are homotopy equivalent to the families
of morphisms over `x`, and as maps with fixed vertices they are homotopic to these, since both
have the same arrows between consecutive vertices.  The families over `x` are the part labelled
`x`, so the carriers model the maps with fixed vertices over `x`.

## Main definitions

* `FactorizationHomology.ChainLevels.carriersToFixed`: the carriers of the cubes in it.

## Main results

* `FactorizationHomology.ChainLevels.isWeakEquivalence_carriersToFixed`
* `FactorizationHomology.ChainLevels.isWeakEquivalence_overPointLift_ofCarriers`
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory MonoidalClosed InfinityCat Limits
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat.LittleCubesOperad (shapePart fixedPart)

noncomputable section

/-- A map with constant values at the vertices lands in the maps with fixed vertices. -/
theorem SSet.range_le_chainsAt {X B : SSet.{0}} {k : ℕ} {v : Fin (k + 1) → X _⦋0⦌}
    (G : B ⟶ (ihom (Δ[k] : SSet.{0})).obj X)
    (h : ∀ r, G ≫ Canon.evalVertex (SSet.stdSimplex.obj₀Equiv.symm r) X = SSet.const (v r)) :
    Subcomplex.range G ≤ chainsAt X v := by
  rintro d _ ⟨z, rfl⟩ r
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h r) d) z

namespace FactorizationHomology.ChainLevels

variable (n : ℕ) {k : ℕ} (x : ComposableArrows FinPtd.{0} k)

theorem range_curry_carrierEval_le :
    Subcomplex.range (curry (carrierEval n x)) ≤ chainsAt (LittleCubesOperad n) (verts n x) := by
  refine SSet.range_le_chainsAt _ fun r => ?_
  rw [← atVertex_uncurry, uncurry_curry]
  exact atVertex_carrierEval r

/-- The carriers of the cubes as maps with fixed vertices. -/
def carriersFixed : TopCat.toSSet.obj ((chainForest x).carrierSpace n) ⟶
    (chainsAt (LittleCubesOperad n) (verts n x) : SSet.{0}) :=
  Subcomplex.lift (curry (carrierEval n x)) (range_curry_carrierEval_le n x)

theorem ofCarriers_cellsToCore :
    (chainForest x).ofCarriers n ≫ cellsToCore n x =
      carriersFixed n x ≫ fixedToCore (verts n x) :=
  (cancel_mono (InfinityCat.core _).ι).1 (by
    rw [Category.assoc, cellsToCore, Subcomplex.lift_ι, ← curry_natural_left]
    rfl)

theorem carriersFixed_coreProjection :
    ((chainForest x).ofCarriers n ≫ cellsToCore n x) ≫ LittleCubesOperad.coreProjection n k =
      SSet.const (SSet.groupoidNerveVertex ⟨x⟩) := by
  rw [Category.assoc, cellsToCore_coreProjection, SSet.comp_const]

/-- The carriers of the cubes in the part over their chain with fixed vertices. -/
def carriersToFixed : TopCat.toSSet.obj ((chainForest x).carrierSpace n) ⟶
    (fixedPart n x : SSet.{0}) :=
  Subcomplex.lift (SSet.overPointLift ((chainForest x).ofCarriers n ≫ cellsToCore n x)
    (carriersFixed_coreProjection n x)) (by
      rintro d _ ⟨z, rfl⟩
      show (((chainForest x).ofCarriers n ≫ cellsToCore n x).app d z).1 ∈
        (chainsAt (LittleCubesOperad n) (verts n x)).obj d
      rw [ofCarriers_cellsToCore]
      exact ((carriersFixed n x).app d z).2)

/-- The part with fixed vertices over a chain, among all maps with fixed vertices. -/
def fixedPartIncl : (fixedPart n x : SSet.{0}) ⟶
    (chainsAt (LittleCubesOperad n) (verts n x) : SSet.{0}) :=
  Subcomplex.lift ((fixedPart n x).ι ≫ (overSimplex (LittleCubesOperad.coreProjection n k)
    (SSet.groupoidNerveVertex ⟨x⟩)).ι ≫ snd _ _ ≫ (InfinityCat.core _).ι) (by
      rintro d _ ⟨z, rfl⟩
      exact z.2)

variable {n x} in
theorem injective_and_range_fixedPartIncl (l : SimplexCategoryᵒᵖ) :
    Function.Injective ((fixedPartIncl n x).app l) ∧ Set.range ((fixedPartIncl n x).app l) =
      {σ | ((fixedLabel (verts n x)).app l σ : ComposableArrows FinPtd.{0} k) = x} := by
  have hθ : ∀ θ : (Δ[0] : SSet.{0}).obj l,
      (SSet.stdSimplex.objEquiv θ).op = (SimplexCategory.const l.unop ⦋0⦌ 0).op := fun θ =>
    congrArg Quiver.Hom.op (SimplexCategory.isTerminalZero.hom_ext _ _)
  refine ⟨fun z z' h => Subtype.ext (Subtype.ext (Prod.ext (SSet.eq_of_stdSimplex_zero _ _)
    (Subtype.ext (congrArg (fun σ => σ.1) h :)))), ?_⟩
  ext σ
  refine ⟨?_, fun hσ => ?_⟩
  · rintro ⟨⟨⟨⟨θ, τ⟩, hz⟩, hfix⟩, rfl⟩
    refine (fixedLabel_eq_iff _ x).2 ?_
    refine Eq.trans ?_ (congrArg (fun g => (nerve (Core (ComposableArrows FinPtd.{0} k))).map g
      (SSet.groupoidNerveVertex ⟨x⟩)) (hθ θ))
    exact hz.symm
  · let θ : (Δ[0] : SSet.{0}).obj l :=
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const l.unop ⦋0⦌ 0)
    refine ⟨⟨⟨(θ, (fixedToCore (verts n x)).app l σ), ?_⟩, σ.2⟩, Subtype.ext rfl⟩
    show (nerve (Core (ComposableArrows FinPtd.{0} k))).map (SSet.stdSimplex.objEquiv θ).op _ = _
    rw [hθ]
    exact ((fixedLabel_eq_iff σ x).1 hσ).symm

/-- The inclusion of the families of morphisms over the chain. -/
def stepsIncl : C(stepsOver n x, stepHoms n x) :=
  ⟨Subtype.val, continuous_subtype_val⟩

variable {n x} in
theorem injective_and_range_stepsIncl
    {ψ : TopCat.toSSet.obj (TopCat.of (stepHoms n x)) ⟶
      (chainsAt (LittleCubesOperad n) (verts n x) : SSet.{0})}
    (hψ : ∀ r : Fin k, homSpaceCylinder (ψ ≫ chainArrow (verts n x) r) =
      (Δ[1] : SSet.{0}) ◁ stepProj n x r ≫
        coneSlice.homCylinder (C := CubeFam n) (verts n x r.castSucc) (verts n x r.succ))
    (l : SimplexCategoryᵒᵖ) :
    Function.Injective ((TopCat.toSSet.map (TopCat.ofHom (stepsIncl n x))).app l) ∧
      Set.range ((TopCat.toSSet.map (TopCat.ofHom (stepsIncl n x))).app l) =
        {s | ((fixedLabel (verts n x)).app l (ψ.app l s) :
          ComposableArrows FinPtd.{0} k) = x} := by
  refine ⟨fun a b h => ((TopCat.of (stepsOver n x)).toSSetObjEquiv l).injective
    (ContinuousMap.ext fun u => Subtype.ext (congrArg
      (fun f => (TopCat.of (stepHoms n x)).toSSetObjEquiv l f u) h)), ?_⟩
  ext s
  let f := (TopCat.of (stepHoms n x)).toSSetObjEquiv l s
  let q : (TopCat.toSSet.obj (TopCat.of (stepHoms n x))) _⦋0⦌ :=
    (TopCat.toSSet.obj (TopCat.of (stepHoms n x))).map
      (SimplexCategory.const ⦋0⦌ l.unop 0).op s
  have hlab : ((fixedLabel (verts n x)).app l (ψ.app l s) : ComposableArrows FinPtd.{0} k) =
      (fixedLabel (verts n x)).app (op ⦋0⦌) (ψ.app (op ⦋0⦌) q) := by
    rw [NatTrans.naturality_apply ψ, NatTrans.naturality_apply (fixedLabel (verts n x))]
    rfl
  have hconst : ∀ u u' r, CubeFam.Hom.index (f u r) = CubeFam.Hom.index (f u' r) := fun u u' r => by
    have : PreconnectedSpace (_root_.stdSimplex ℝ (Fin (l.unop.len + 1))) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
    exact ((CubeFam.isLocallyConstant_hom_index _ _).comp_continuous
      ((continuous_apply r).comp f.continuous)).apply_eq_of_preconnectedSpace u u'
  show s ∈ Set.range _ ↔ ((fixedLabel (verts n x)).app l (ψ.app l s) :
    ComposableArrows FinPtd.{0} k) = x
  rw [hlab, label_eq_iff_of_steps hψ q]
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, TopCat.toSSetObj₀Equiv q = f u₀ := ⟨_, rfl⟩
  rw [hu₀]
  constructor
  · rintro ⟨t, rfl⟩ r
    exact ((TopCat.of (stepsOver n x)).toSSetObjEquiv l t u₀).2 r
  · intro h
    refine ⟨((TopCat.of (stepsOver n x)).toSSetObjEquiv l).symm
      ⟨fun u => ⟨f u, fun r => (hconst u u₀ r).trans (h r)⟩, f.continuous.subtype_mk _⟩, ?_⟩
    exact ((TopCat.of (stepHoms n x)).toSSetObjEquiv l).injective (ContinuousMap.ext fun _ => rfl)

variable {n x} in
/-- As maps with fixed vertices, the carriers are homotopic to their families of morphisms. -/
theorem isHomotopic_carriersFixed
    {ψ : TopCat.toSSet.obj (TopCat.of (stepHoms n x)) ⟶
      (chainsAt (LittleCubesOperad n) (verts n x) : SSet.{0})}
    (hψ : ∀ r : Fin k, homSpaceCylinder (ψ ≫ chainArrow (verts n x) r) =
      (Δ[1] : SSet.{0}) ◁ stepProj n x r ≫
        coneSlice.homCylinder (C := CubeFam n) (verts n x r.castSucc) (verts n x r.succ)) :
    Canon.IsHomotopic (carriersFixed n x)
      (TopCat.toSSet.map (TopCat.ofHom (steps (n := n) (x := x))) ≫
        TopCat.toSSet.map (TopCat.ofHom (stepsIncl n x)) ≫ ψ) := by
  refine Canon.isHomotopic_of_rlp (rlp_chainsToArrows (X := LittleCubesOperad n) (verts n x))
    (Pi.hom_ext _ _ fun r => homSpaceCylinder_injective ?_)
  have hpi : chainsToArrows (verts n x) ≫ Pi.π _ r = chainArrow (verts n x) r := Pi.lift_π _ _
  rw [Category.assoc, Category.assoc, hpi, homSpaceCylinder_comp, chainArrow_spec,
    whisker_exchange_assoc, carriersFixed, ← uncurry_natural_left, Subcomplex.lift_ι,
    uncurry_curry]
  refine (spineEdge_carrierEval r).trans ?_
  rw [Category.assoc, Category.assoc, homSpaceCylinder_comp, homSpaceCylinder_comp, hψ r,
    show stepToHom n x r = TopCat.toSSet.map (TopCat.ofHom (steps (n := n) (x := x))) ≫
      TopCat.toSSet.map (TopCat.ofHom (stepsIncl n x)) ≫ stepProj n x r from rfl,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc]
  rfl

theorem carriersToFixed_fixedPartIncl :
    carriersToFixed n x ≫ fixedPartIncl n x = carriersFixed n x :=
  (cancel_mono (chainsAt (LittleCubesOperad n) (verts n x)).ι).1
    (congrArg (· ≫ (InfinityCat.core _).ι) (ofCarriers_cellsToCore n x) :)

/-- **Carriers of the cubes model the maps over their chain with fixed vertices.** -/
theorem isWeakEquivalence_carriersToFixed :
    Canon.IsWeakEquivalence (carriersToFixed n x) := by
  obtain ⟨ψ, hψ, hcyl⟩ := exists_isWeakEquivalence_stepsToFixed n x
  obtain ⟨e, he⟩ := exists_homotopyEquiv_steps n x
  have hg := Canon.IsWeakEquivalence.toSSet_map (X := (chainForest x).carrierSpace n)
    (Y := TopCat.of (stepsOver n x)) e
  rw [he] at hg
  refine Canon.IsWeakEquivalence.of_label (A := TopCat.toSSet.obj (TopCat.of (stepHoms n x)))
    (B := (chainsAt (LittleCubesOperad n) (verts n x) : SSet.{0}))
    (A' := TopCat.toSSet.obj (TopCat.of (stepsOver n x))) (B' := (fixedPart n x : SSet.{0}))
    (fixedLabel (verts n x)) x hψ
    (TopCat.toSSet.map (TopCat.ofHom (stepsIncl n x))) (fixedPartIncl n x)
    (injective_and_range_stepsIncl hcyl) injective_and_range_fixedPartIncl hg
    (carriersToFixed n x) ?_
  rw [carriersToFixed_fixedPartIncl]
  exact isHomotopic_carriersFixed hcyl

/-- **Carriers of the cubes model the part of the classifying diagram over their chain.** -/
theorem isWeakEquivalence_overPointLift_ofCarriers
    (h : ((chainForest x).ofCarriers n ≫ cellsToCore n x) ≫
      LittleCubesOperad.coreProjection n k = SSet.const (SSet.groupoidNerveVertex ⟨x⟩)) :
    Canon.IsWeakEquivalence
      (SSet.overPointLift ((chainForest x).ofCarriers n ≫ cellsToCore n x) h) := by
  have e : carriersToFixed n x ≫ (fixedPart n x).ι = SSet.overPointLift _ h :=
    Subcomplex.lift_ι _ _
  rw [← e]
  exact (isWeakEquivalence_carriersToFixed n x).comp
    InfinityCat.LittleCubesOperad.isWeakEquivalence_fixedPart_ι

end FactorizationHomology.ChainLevels

end
