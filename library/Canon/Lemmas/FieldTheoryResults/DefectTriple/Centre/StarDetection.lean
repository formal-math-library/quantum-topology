/-
Pointed actions on lines and stars.
-/
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PointedDetection
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.StandardExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.StarPart

/-!
# Pointed actions and actions on lines and stars

A pointed action pushed along all edges restricts to an action on the lines and stars.
Conversely a map on small families and `L` over the smash product is a pointed action once its
restriction there is such an action, the module colour keeps the inert edges and the inert edges
of small families at one vertex with an edge to every vertex go to coCartesian ones: forgetting
the module point is invertible at the algebra colours, goes to no point at the module colour and
is a ray at a mixed family, and the projection to the module point is a ray or degenerate
(compare Lurie, *Higher algebra*, 4.2.2.9).

## Main results

* `FieldTheoryResults.DefectTriple.IsPointedAction.isStarAction`.
* `FieldTheoryResults.DefectTriple.isPointedAction_of_starAction`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

open SplitFamily

variable {E L V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The values at the module colour, through the part of the stars. -/
theorem app_smallModule_line (g : nerve SmallFamily.{u} ⊗ L ⟶ V) (l : L _⦋1⦌) :
    g.app _ ((nerve SmallFamily.{u}).σ 0 (nerveEquiv.symm smallModule), l) =
      (lift (SSet.const (nerveEquiv.symm smallModule.{u})) (𝟙 L) ≫ g).app _ l :=
  congrArg (fun a => g.app (op ⦋1⦌) (a, l))
    (const_app_one (A := L) (show (nerve SmallFamily.{u}) _⦋0⦌ from nerveEquiv.symm smallModule)
      l).symm

/-- The value of a restriction to the part of the stars at a ray. -/
theorem app_toStarPart_rayEdge (g : nerve SmallFamily.{u} ⊗ L ⟶ V)
    (x : {x : SmallFamily.{u} // IsMixed x}) (j : Fin 2) (h : L _⦋0⦌) :
    (starPart.ι ▷ L ≫ g).app _ ((toStarPart x).app _ (Star.rayEdge j).edge, L.σ 0 h) =
      g.app (op ⦋1⦌) ((ComposableArrows.mk₁ (starProjection x.1 x.2.exists_point.choose_spec j) :
        (nerve SmallFamily.{u}) _⦋1⦌), L.σ 0 h) :=
  congrArg (fun a => g.app (op ⦋1⦌) (a, L.σ 0 h))
    (pointStar_rayEdge x.1 x.2.exists_point.choose_spec j)

/-- **A pointed action restricts to an action on lines and stars.** -/
theorem IsPointedAction.isStarAction {g : nerve SmallFamily.{u} ⊗ L ⟶ V} {N : Set (L _⦋1⦌)}
    (hg : IsPointedAction q N Set.univ g) (hN : ∀ h, L.σ 0 h ∈ N) :
    IsStarAction q (lift (SSet.const (nerveEquiv.symm smallModule.{u})) (𝟙 L) ≫ g)
      (starPart.ι ▷ L ≫ g) where
  module := by
    rw [lift_whiskerRight_assoc, const_comp]
    rfl
  line x hx l := hg.2 x hx l trivial
  ray x j h := by
    rw [app_toStarPart_rayEdge]
    refine hg.1 _ _ (hN h) ?_
    change IsCoCartesianEdge moduleEnvelope ((nerveMap splitInclusion).app _
      (smallInclusion.app _ (ComposableArrows.mk₁ _)))
    rw [CategoryTheory.nerveMap_app_mk₁, CategoryTheory.nerveMap_app_mk₁]
    revert j
    exact Fin.forall_fin_two.2 ⟨isCoCartesianEdge_toDropModules x.1.obj,
      isCoCartesianEdge_toModule x.1.obj x.2.exists_point.choose_spec⟩

/-- **A map with an action on lines and stars is a pointed action.** -/
theorem isPointedAction_of_starAction [IsSymmetricMonoidal q] [Quasicategory L] {t : L ⟶ E}
    {p : E ⟶ NFin.{u}} (g : nerve SmallFamily.{u} ⊗ L ⟶ V) (hg : g ≫ q = smallProj t p)
    {b : L ⟶ V} {N : Set (L _⦋1⦌)} (hB : ∀ l ∈ N, IsCoCartesianEdge q (b.app _ l))
    (hstar : IsStarAction q b (starPart.ι ▷ L ≫ g)) (z : L _⦋0⦌)
    (hz : ∀ h : L _⦋0⦌, Nonempty (Edge z h))
    (hstart : ∀ e : (nerve SmallFamily.{u}) _⦋1⦌,
      IsCoCartesianEdge moduleEnvelope ((smallInclusion ≫ nerveMap splitInclusion).app _ e) →
        IsCoCartesianEdge q (g.app _ (e, L.σ 0 z))) :
    IsPointedAction q N Set.univ g := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine isPointedAction_of_lines g hg N (fun l hl => ?_) (fun x hx l => hstar.line x hx l)
    (fun x h => ?_) (fun k c => ?_) z hz hstart
  · refine (congrArg (IsCoCartesianEdge q) ((app_smallModule_line g l).trans ?_)).mpr (hB l hl)
    rw [← hstar.module, lift_whiskerRight_assoc, const_comp]
    rfl
  · by_cases hx : IsAlgebraFamily x.obj
    · have := isIso_toDropModules hx
      let f : x ⟶ (⟨dropModules.obj x.obj, isSmall_dropModules x.property⟩ : SmallFamily.{u}) :=
        ObjectProperty.homMk (toDropModules x.obj)
      have : IsIso (isSmall.ι.map f) := this
      have : IsIso f := isIso_of_reflects_iso f isSmall.ι
      refine isCoCartesianEdge_of_isInvertibleEdge hq (Edge.mk' _) ?_
      refine (congrArg V.IsInvertibleEdge (congrArg (fun a => g.app (op ⦋1⦌) (toSmallDrop x, a))
        (const_app_one (A := nerve SmallFamily.{u}) h (toSmallDrop x)))).mp ?_
      exact InfinityCat.LocalizationExistence.isInvertibleEdge_app (lift (𝟙 _) (SSet.const h) ≫ g)
        (isInvertibleEdge_nerve_mk₁ f)
    by_cases hm : x = smallModule
    · subst hm
      refine IsSymmetricMonoidal.isCoCartesianEdge_of_target_zero inferInstance ?_
      refine (congrArg (q.app _) (δ_naturality_apply g 0 _).symm).trans ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hg _) _).trans ?_
      refine (splitProj_app p ((smallPairs t).app _ ((nerve SmallFamily.{u} ⊗ L).δ 0
        (toSmallDrop smallModule, L.σ 0 h)))).trans (congrArg NFin.pt ?_)
      exact mul_eq_zero_of_left (Fintype.card_eq_zero_iff.2 ⟨fun a => a.2 (Set.mem_univ _)⟩) _
    · exact (congrArg (IsCoCartesianEdge q) (app_toStarPart_rayEdge g ⟨x, hx, hm⟩ 0 h)).mp
        (hstar.ray ⟨x, hx, hm⟩ 0 h)
  · suffices key : ∀ (x : SmallFamily.{u}) (i : Fin x.obj.obj.points.1)
        (hi : i ∈ x.obj.obj.points.2) (h : L _⦋0⦌), IsCoCartesianEdge q (g.app (op ⦋1⦌)
          ((ComposableArrows.mk₁ (ObjectProperty.homMk (toModule x.obj hi) : x ⟶ smallModule) :
            (nerve SmallFamily.{u}) _⦋1⦌), L.σ 0 h)) from key _ _ c.down.2 k.2
    intro x i hi h
    by_cases hm : x = smallModule
    · subst hm
      rw [show (ObjectProperty.homMk (toModule (smallModule.{u}).obj hi) :
          smallModule.{u} ⟶ smallModule) = 𝟙 _ from
        ObjectProperty.hom_ext _ (toModule_moduleColour hi)]
      refine (congrArg (IsCoCartesianEdge q) ?_).mp (isCoCartesianEdge_σ hq
        (g.app (op ⦋0⦌) ((nerveEquiv.symm smallModule : (nerve SmallFamily.{u}) _⦋0⦌), h)))
      refine (σ_naturality_apply g 0 _).symm.trans ?_
      exact congrArg (fun a => g.app (op ⦋1⦌) (a, L.σ 0 h))
        (congrArg Edge.edge (nerve.edgeMk_id (C := SmallFamily.{u}) smallModule)).symm
    · let y : {x : SmallFamily.{u} // IsMixed x} := ⟨x, fun hx => hx i hi, hm⟩
      have key : ∀ (i' : Fin x.obj.obj.points.1) (hi' : i' ∈ x.obj.obj.points.2),
          IsCoCartesianEdge q (g.app (op ⦋1⦌) ((ComposableArrows.mk₁
            (ObjectProperty.homMk (toModule x.obj hi') : x ⟶ smallModule) :
              (nerve SmallFamily.{u}) _⦋1⦌), L.σ 0 h)) →
          IsCoCartesianEdge q (g.app (op ⦋1⦌) ((ComposableArrows.mk₁
            (ObjectProperty.homMk (toModule x.obj hi) : x ⟶ smallModule) :
              (nerve SmallFamily.{u}) _⦋1⦌), L.σ 0 h)) := fun i' hi' hc => by
        obtain rfl : i' = i := x.property i' i (iff_of_true hi' hi)
        exact hc
      exact key _ y.2.exists_point.choose_spec
        ((congrArg (IsCoCartesianEdge q) (app_toStarPart_rayEdge g y 1 h)).mp (hstar.ray y 1 h))

end FieldTheoryResults.DefectTriple

end
