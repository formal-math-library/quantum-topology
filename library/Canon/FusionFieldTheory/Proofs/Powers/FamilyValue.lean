/-
The values of families of theories at one point, and homotopic families of points.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathNaturality
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Evaluation
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths
import Canon.FusionFieldTheory.Proofs.Powers.CircleAction
import Canon.FusionFieldTheory.Proofs.Powers.FamilyTheory

/-!
# Values of families and their monodromies

The strict value of a family of coherent transformations at a point is, up to a homotopy over the
parameters, the evaluation of the family there. Homotopic families of points have monodromies
along every loop which are conjugate by one arrow.

## Main results

* `FusionFieldTheory.isHomotopic_strictHom_familyTheory`: the value of a family.
* `FusionFieldTheory.exists_conj_of_isHomotopic`: conjugate monodromies.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] {F G : J ⥤ SSet.{0}} {K : SSet.{0}}

/-- The value at the index of the strict value of a family is its evaluation. -/
theorem counit_strictHom_familyTheory (φ : K ⟶ coherentNat F G) (d : J) (q : (F.obj d) _⦋0⦌) :
    lift (SSet.const q) (𝟙 K) ≫ (strictHom (familyTheory φ)).app d ≫
        Canon.InjectiveReplacement.counit G d =
      φ ≫ coherentNat.evalAt d q := by
  rw [strictHom_familyTheory]
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_
  change ((φ.app l k).1 0 (ComposableArrows.mk₀ d)).app l _ =
    ((φ.app l k).1 0 (ComposableArrows.mk₀ d)).app l _
  refine congrArg (((φ.app l k).1 0 (ComposableArrows.mk₀ d)).app l) ?_
  refine Prod.ext ((ConcreteCategory.congr_hom (congrArg (fun t ↦ t.app l) (F.map_id d)) _).trans
      ?_) (Prod.ext (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
    (SSet.stdSimplex.objEquiv.injective ?_))
  · exact (F.obj d).map_id_apply _ _
  · exact Category.comp_id (𝟙 (unop l))

/-- **The strict value of a family at a point** is homotopic to its evaluation there. -/
theorem isHomotopic_strictHom_familyTheory (hG : ∀ d, SSet.KanComplex (G.obj d))
    (φ : K ⟶ coherentNat F G) (d : J) (q : (F.obj d) _⦋0⦌) :
    Canon.IsHomotopic (lift (SSet.const q) (𝟙 K) ≫ (strictHom (familyTheory φ)).app d)
      (φ ≫ coherentNat.evalAt d q ≫ (Canon.InjectiveReplacement.unit G).app d) := by
  have := hG d
  have : SSet.KanComplex ((Canon.InjectiveReplacement.obj G).obj d) :=
    (Canon.InjectiveReplacement.isInjectivelyFibrant hG).kanComplex_obj d
  refine (CobordismLow.DimensionOne.isWeakEquivalence_counit G d).isHomotopic_of_postcomp
    (Canon.IsHomotopic.of_eq ?_)
  rw [Category.assoc, counit_strictHom_familyTheory, Category.assoc, Category.assoc,
    Canon.InjectiveReplacement.unit_counit, Category.comp_id]

/-- **Homotopic families have conjugate monodromies.** One arrow at a parameter carries the
monodromy of the one family along every loop there to that of the other. -/
theorem exists_conj_of_isHomotopic {W : SimplicialObject SSet.{0}} (hW : IsSegalSpace W)
    {S : SSet.{0}} {u v : S ⟶ W _⦋0⦌} (huv : Canon.IsHomotopic u v) (s : S _⦋0⦌) :
    ∃ ν : (⟨u.app (op ⦋0⦌) s⟩ : HoPoint hW) ⟶ ⟨v.app (op ⦋0⦌) s⟩, IsIso ν ∧
      ∀ (l : Δ[1] ⟶ S), (∀ i, intervalVertex i ≫ l = SSet.const s) →
        ∀ (a : (⟨u.app (op ⦋0⦌) s⟩ : HoPoint hW) ⟶ ⟨u.app (op ⦋0⦌) s⟩)
          (b : (⟨v.app (op ⦋0⦌) s⟩ : HoPoint hW) ⟶ ⟨v.app (op ⦋0⦌) s⟩),
          HoPoint.arrow a = (pathArrow (l ≫ u)).map (constMap W) →
          HoPoint.arrow b = (pathArrow (l ≫ v)).map (constMap W) → a ≫ ν = ν ≫ b := by
  have := hW.1 0
  obtain ⟨H, rfl, rfl⟩ := huv.exists_homotopy
  let M : SSet.{0} := W _⦋0⦌
  have : SSet.KanComplex M := ‹SSet.KanComplex (W _⦋0⦌)›
  have := kanComplex_pathSpace M
  let hM : IsSegalSpace (constSimplicialSpace M) := isSegalSpace_const _
  let hP : IsSegalSpace (constSimplicialSpace (pathSpace M)) := isSegalSpace_const _
  let h : S ⟶ pathSpace M := MonoidalClosed.curry ((β_ _ _).hom ≫ H)
  have h₀ : h ≫ pathSpace.ev M 0 = SSet.ι₀ ≫ H := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← Category.assoc]
    refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp [pathSpace.incl]
    · simp [pathSpace.incl]
  have h₁ : h ≫ pathSpace.ev M 1 = SSet.ι₁ ≫ H := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← Category.assoc]
    refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp [pathSpace.incl]
    · simp [pathSpace.incl]
  let x : HoPoint hP := ⟨h.app (op ⦋0⦌) s⟩
  have hu : (pathSpace.ev M 0).app (op ⦋0⦌) x.point = (SSet.ι₀ ≫ H).app (op ⦋0⦌) s :=
    congrArg (fun t ↦ t.app (op ⦋0⦌) s) h₀
  have hv : (pathSpace.ev M 1).app (op ⦋0⦌) x.point = (SSet.ι₁ ≫ H).app (op ⦋0⦌) s :=
    congrArg (fun t ↦ t.app (op ⦋0⦌) s) h₁
  obtain ⟨ν, hν⟩ := HoPoint.exists_arrow_eq (hZ := hW) ((pathSpaceArrow x.point).map (constMap W))
    (p := ⟨(SSet.ι₀ ≫ H).app (op ⦋0⦌) s⟩) (q := ⟨(SSet.ι₁ ≫ H).app (op ⦋0⦌) s⟩)
    ((constMap_app_zero_apply _ _).trans ((src_pathSpaceArrow _).trans hu))
    ((constMap_app_zero_apply _ _).trans ((tgt_pathSpaceArrow _).trans hv))
  refine ⟨ν, HoPoint.IsPath.isIso ⟨pathSpaceArrow x.point, (src_pathSpaceArrow _).trans hu,
    (tgt_pathSpaceArrow _).trans hv, hν.symm⟩, fun l hl a b ha hb ↦ ?_⟩
  have hend : ∀ i, pathEnd (l ≫ h) i = x.point := fun i ↦
    (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ h) (hl i)).trans (SSet.const_comp _ _)))).trans (SSet.yonedaEquiv_const _)
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq (hZ := hP) (pathArrow (l ≫ h))
    (p := x) (q := x) (hend 0) (hend 1)
  obtain ⟨c, hc⟩ := HoPoint.exists_arrow_eq (hZ := hM) (pathSpaceArrow x.point)
    (p := (HoPoint.map (constSpaceMap (pathSpace.ev M 0))).obj x)
    (q := (HoPoint.map (constSpaceMap (pathSpace.ev M 1))).obj x)
    (src_pathSpaceArrow _) (tgt_pathSpaceArrow _)
  have k₁ := HoPoint.isComposite_arrow c
    ((HoPoint.map (hZ' := hM) (constSpaceMap (pathSpace.ev M 1))).map w)
  have k₀ := HoPoint.isComposite_arrow
    ((HoPoint.map (hZ' := hM) (constSpaceMap (pathSpace.ev M 0))).map w) c
  rw [← HoPoint.pathSpaceArrow_natural w c hc c hc, hc, HoPoint.arrow_map, hw, pathArrow_map,
    Category.assoc, h₀] at k₀
  rw [hc, HoPoint.arrow_map, hw, pathArrow_map, Category.assoc, h₁] at k₁
  have m₀ := k₀.map (constMap W)
  have m₁ := k₁.map (constMap W)
  rw [← ha, ← hν] at m₀
  rw [← hν, ← hb] at m₁
  exact HoPoint.arrow_injective ((((HoPoint.isComposite_arrow_iff a ν _).2 rfl).unique hW m₀).trans
    (m₁.unique hW ((HoPoint.isComposite_arrow_iff ν b _).2 rfl)))

end FusionFieldTheory
