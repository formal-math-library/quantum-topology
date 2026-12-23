/-
The closed cells of a coloured theory below those of the stabilised theory.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.ColouredPair
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceValue
import Canon.Lemmas.FusionFieldTheory.ClosedCells.StrictModels

/-!
# Closed cells of a theory of coloured surfaces

Let a part `D` of a target `A` map by a weak equivalence to a target `F`, and let a theory `T` of
coloured surfaces in a target `L` over the truncation of `F` lie over the stabilisation of a theory
`Z` of space in `A`. The closed cells of `T` give closed cells of `L`; wherever these lie below
closed cells of the truncation of `F`, the latter come from closed cells of `D` whose images in
the resolution of `A` are the values of `Z` at the stabilised surfaces without their colours.

## Main results

* `FusionFieldTheory.Stabilise.planarForget_comp_stabiliseTruncated`: stabilisation and colours.
* `FusionFieldTheory.Stabilise.exists_colouredCells`: **the closed cells of the coloured theory.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory Bundle HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory.Stabilise

section Colours

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {B : Type} [TopologicalSpace B]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']

omit [TopologicalSpace X'] [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [∀ x, NormedAddCommGroup (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [∀ x, InnerProductSpace ℝ (E' x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E'] in
/-- Stabilisation without colours is stabilisation after the colours are forgotten. -/
theorem stabiliseGraph_colourStabilisation {d l : ℕ}
    (Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ →
      TotalSpace (EuclideanSpace ℝ (Fin 3)) E')
    (S : Set (GraphInf (EuclideanSpace ℝ (Fin 2)) (colourBundle B E) d l)) :
    stabiliseGraph Φ (GraphInf.forgetColour '' S) =
      stabiliseGraph (colourStabilisation B Φ) S := by
  ext z
  constructor
  · rintro ⟨_, ⟨z₀, hz, rfl⟩, t, ht, τ, rfl⟩
    exact ⟨z₀, hz, t, ht, τ, rfl⟩
  · rintro ⟨z₀, hz, t, ht, τ, rfl⟩
    exact ⟨_, ⟨z₀, hz, rfl⟩, t, ht, τ, rfl⟩

/-- **Stabilisation of coloured bordisms forgets the colours.** -/
theorem planarForget_comp_stabiliseTruncated
    {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ →
      TotalSpace (EuclideanSpace ℝ (Fin 3)) E'} (hΦ : IsStabilisingIso Φ) :
    planarForget E B ≫ stabiliseTruncated 2 2 Φ hΦ =
      stabiliseTruncated 2 2 (colourStabilisation B Φ)
        (isStabilisingIso_colourStabilisation B hΦ) := by
  have key : Functor.whiskerRight (planarForget E B)
      (NUpleSimplicialSpace.extensionFunctor 2) ≫ stabilise 2 2 Φ hΦ =
      stabilise 2 2 (colourStabilisation B Φ) (isStabilisingIso_colourStabilisation B hΦ) := by
    refine NatTrans.ext (funext fun m => NatTrans.ext (funext fun K => NatTrans.ext (funext fun L =>
      TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun q => ?_)))))
    exact Subtype.ext (Prod.ext rfl (funext fun β => stabiliseGraph_colourStabilisation Φ _))
  refine NatTrans.ext (funext fun m => ?_)
  change (planarForget E B).app m ≫ (truncationUnit 2).app _ ≫
      (truncation 2 1).map ((stabilise 2 2 Φ hΦ).app m) =
    (truncationUnit 2).app _ ≫ (truncation 2 1).map ((stabilise 2 2 (colourStabilisation B Φ)
      (isStabilisingIso_colourStabilisation B hΦ)).app m)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((truncationUnit 2).naturality ((planarForget E B).app m))).trans
      ((Category.assoc _ _ _).trans ?_))
  exact congrArg (_ ≫ ·) (((truncation 2 1).map_comp _ _).symm.trans
    (congrArg (truncation 2 1).map (NatTrans.congr_app key m)))

end Colours

section Arrows

variable {P L M : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
  {P₃ D F A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 2)}
  {Bse : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
  {Φ : D ⟶ F} {ι : D ⟶ A} {d : F ⋙ truncation 2 1 ⟶ Bse} {p : L ⟶ Bse} {r : Bse ⟶ M}
  {μ : A ⋙ truncation 2 1 ⟶ M}
  (hμ : ∀ m K, HigherCat.IsWeakEquivalence ((μ.app m).app K))
  (hd : Functor.whiskerRight Φ (truncation 2 1) ≫ d ≫ r =
    Functor.whiskerRight ι (truncation 2 1) ≫ μ)
  (T₃ : P ⟶ P₃ ⋙ truncation 2 1) (T : (symmMonoidalFun P L).Obj)
  (Z : (symmMonoidalFun P₃ A).Obj)
  (hT : SSet.π₀.mk (X := (symmMonoidalFun P M).core) (symmMonoidalFun.postcompObj (p ≫ r) T) =
    SSet.π₀.mk (symmMonoidalFun.postcompObj μ ((truncationPrecomp T₃ A).app (op ⦋0⦌) Z)))

include hμ in
/-- A weak equivalence of targets gives weak equivalences of their resolutions. -/
theorem isWeakEquivalence_resolutionMap (m : SegalGamma)
    (K : (Fin (0 + 2) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((resolutionMap μ).app m).app K) := by
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app (A ⋙ truncation 2 1) m K) ?_
  have h := congrArg (fun t => (t.app m).app K) (resolutionUnit_comp_resolutionMap μ)
  exact (congrArg HigherCat.IsWeakEquivalence h).mpr
    ((hμ m K).comp (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app M m K))

include hμ hd hT in
/-- After the resolution of the last target, the strict model of the stabilised theory is that of
the theory with colours read below. -/
theorem exists_comparison :
    ∃ w : symmMonoidalFun.resolution A ⋙ truncation 2 1 ⟶
        symmMonoidalFun.resolution (n := 0 + 2) M,
      (∀ m K, HigherCat.IsWeakEquivalence ((w.app m).app K)) ∧
      Functor.whiskerRight (ι ≫ symmMonoidalFun.resolutionUnit A) (truncation 2 1) ≫ w =
        Functor.whiskerRight Φ (truncation 2 1) ≫ d ≫ r ≫ symmMonoidalFun.resolutionUnit M ∧
      HomotopyClass.mk ((closedCellsMap 2 (n := 0) ((T₃ ≫ Functor.whiskerRight
          (symmMonoidalFun.strictify Z) (truncation 2 1)) ≫ w)).app (op (zeroIndex 0))) =
        HomotopyClass.mk ((closedCellsMap 2 (n := 0) (symmMonoidalFun.strictify T ≫
          resolutionMap (p ≫ r))).app (op (zeroIndex 0))) := by
  refine ⟨resolutionTruncation (n := 2) A ≫ resolutionMap μ, fun m K =>
    (isWeakEquivalence_resolutionTruncation (n := 2) (A := A) m K).comp
      (isWeakEquivalence_resolutionMap hμ m K), ?_, ?_⟩
  · rw [Functor.whiskerRight_comp, Category.assoc, reassoc_of%
      resolutionUnit_comp_resolutionTruncation (n := 2) A, resolutionUnit_comp_resolutionMap,
      ← reassoc_of% hd]
  · refine Eq.trans ?_ ((homotopyClass_closedCellsMap_strictify_eq (k := 2) (n := 0) hT
      (op (zeroIndex 0))).symm.trans (congrArg (fun f => HomotopyClass.mk
        ((closedCellsMap 2 (n := 0) f).app (op (zeroIndex 0)))) (strictify_postcompObj (p ≫ r) T)))
    refine congrArg (fun f => HomotopyClass.mk ((closedCellsMap 2 (n := 0) f).app
      (op (zeroIndex 0)))) ?_
    exact ((strictify_postcompObj μ _).trans ((congrArg (· ≫ resolutionMap μ)
      (strictify_truncationPrecomp (n := 2) T₃ Z)).trans (by simp only [Category.assoc]))).symm

end Arrows

section Chase

variable {P L Bse M Dt Ft RA : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}

/-- Maps of closed cells which agree below agree after a weak equivalence to a resolution. -/
theorem mk_cells_eq (Φt : Dt ⟶ Ft) (d : Ft ⟶ Bse) (p : L ⟶ Bse) (r : Bse ⟶ M) (η : Dt ⟶ RA)
    (w : RA ⟶ symmMonoidalFun.resolution M)
    (kR : ∀ (m : SegalGamma) K, SSet.KanComplex ((RA.obj m).obj K))
    (hw : ∀ m K, HigherCat.IsWeakEquivalence ((w.app m).app K))
    (hη : η ≫ w = Φt ≫ d ≫ r ≫ symmMonoidalFun.resolutionUnit M)
    (T : P ⟶ symmMonoidalFun.resolution L) (S : P ⟶ RA)
    (h : HomotopyClass.mk ((closedCellsMap 2 (n := 0) (S ≫ w)).app (op (zeroIndex 0))) =
      HomotopyClass.mk ((closedCellsMap 2 (n := 0) (T ≫ resolutionMap (p ≫ r))).app
        (op (zeroIndex 0))))
    (m : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶
      (closedCells 2 (n := 0) L).obj (op (zeroIndex 0)))
    (hm : HomotopyClass.mk (m ≫ (closedCellsMap 2 (n := 0)
      (symmMonoidalFun.resolutionUnit L)).app (op (zeroIndex 0))) =
      HomotopyClass.mk ((closedCellsMap 2 (n := 0) T).app (op (zeroIndex 0))))
    (ψ : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶
      (closedCells 2 (n := 0) Ft).obj (op (zeroIndex 0)))
    (hψ : HomotopyClass.mk (ψ ≫ (closedCellsMap 2 (n := 0) d).app (op (zeroIndex 0))) =
      HomotopyClass.mk (m ≫ (closedCellsMap 2 (n := 0) p).app (op (zeroIndex 0))))
    (a : (closedCells 2 (n := 0) Ft).obj (op (zeroIndex 0)) ⟶
      (closedCells 2 (n := 0) Dt).obj (op (zeroIndex 0)))
    (ha : HomotopyClass.mk (a ≫ (closedCellsMap 2 (n := 0) Φt).app (op (zeroIndex 0))) =
      HomotopyClass.mk (𝟙 _)) :
    HomotopyClass.mk (ψ ≫ a ≫ (closedCellsMap 2 (n := 0) η).app (op (zeroIndex 0))) =
      HomotopyClass.mk ((closedCellsMap 2 (n := 0) S).app (op (zeroIndex 0))) := by
  have kM := fun m K => symmMonoidalFun.kanComplex_resolution_obj_obj M m K
  refine @eq_of_comp_isWeakEquivalence _ _ _
    (kanComplex_closedCells_obj 2 (n := 0) _ kR (op (zeroIndex 0)))
    (kanComplex_closedCells_obj 2 (n := 0) _ kM (op (zeroIndex 0))) _
    (isWeakEquivalence_closedCellsMap_app 2 (n := 0) w kR kM hw (op (zeroIndex 0))) _ _ ?_
  have hL : symmMonoidalFun.resolutionUnit L ≫ resolutionMap (p ≫ r) =
      p ≫ r ≫ symmMonoidalFun.resolutionUnit M := by
    rw [resolutionUnit_comp_resolutionMap, Category.assoc]
  have e₁ := HomotopyClass.mk_comp_congr_right ψ
    (HomotopyClass.mk_comp_congr_left ha ((closedCellsMap 2 (n := 0)
      (d ≫ r ≫ symmMonoidalFun.resolutionUnit M)).app (op (zeroIndex 0))))
  have e₂ := HomotopyClass.mk_comp_congr_left hψ ((closedCellsMap 2 (n := 0)
    (r ≫ symmMonoidalFun.resolutionUnit M)).app (op (zeroIndex 0)))
  have e₃ := HomotopyClass.mk_comp_congr_left hm ((closedCellsMap 2 (n := 0)
    (resolutionMap (p ≫ r))).app (op (zeroIndex 0)))
  simp only [Category.assoc, Category.id_comp, ← NatTrans.comp_app, ← closedCellsMap_comp, hL,
    hη] at e₁ e₂ e₃ h ⊢
  exact (e₁.trans (e₂.trans e₃)).trans h.symm

end Chase

section Surfaces

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {B : Type} [TopologicalSpace B]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {L M Bse : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
  {D F A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 2)}

/-- **The closed cells of the coloured theory**, below those of the stabilised one. -/
theorem exists_colouredCells {Φ : D ⟶ F} {ι : D ⟶ A} {d : F ⋙ truncation 2 1 ⟶ Bse} {p : L ⟶ Bse}
    {r : Bse ⟶ M} {μ : A ⋙ truncation 2 1 ⟶ M}
    (kD : ∀ (m : SegalGamma) K, SSet.KanComplex ((D.obj m).obj K))
    (kF : ∀ (m : SegalGamma) K, SSet.KanComplex ((F.obj m).obj K))
    (kL : ∀ (m : SegalGamma) K, SSet.KanComplex ((L.obj m).obj K))
    (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K))
    (hμ : ∀ m K, HigherCat.IsWeakEquivalence ((μ.app m).app K))
    (hd : Functor.whiskerRight Φ (truncation 2 1) ≫ d ≫ r =
      Functor.whiskerRight ι (truncation 2 1) ≫ μ)
    {Ξ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ →
      TotalSpace (EuclideanSpace ℝ (Fin 3)) E'} (hΞ : IsStabilisingIso Ξ)
    (T : (symmMonoidalFun (colouredPlanar E B) L).Obj)
    (Z : (symmMonoidalFun (oriented E') A).Obj)
    (hT : SSet.π₀.mk (X := (symmMonoidalFun (colouredPlanar E B) M).core)
        (symmMonoidalFun.postcompObj (p ≫ r) T) =
      SSet.π₀.mk (symmMonoidalFun.postcompObj μ ((truncationPrecomp (stabiliseTruncated 2 2
        (colourStabilisation B Ξ) (isStabilisingIso_colourStabilisation B hΞ)) A).app
          (op ⦋0⦌) Z))) :
    ∃ m : (closedCells 2 (n := 0) (colouredPlanar E B)).obj (op (zeroIndex 0)) ⟶
        (closedCells 2 (n := 0) L).obj (op (zeroIndex 0)),
      HomotopyClass.mk (m ≫ (closedCellsMap 2 (n := 0)
          (symmMonoidalFun.resolutionUnit L)).app (op (zeroIndex 0))) =
        HomotopyClass.mk ((closedCellsMap 2 (n := 0) (symmMonoidalFun.strictify T)).app
          (op (zeroIndex 0))) ∧
      ∀ ψ : (closedCells 2 (n := 0) (colouredPlanar E B)).obj (op (zeroIndex 0)) ⟶
          (closedCells 2 (n := 0) (Functor.comp (E := NUpleSimplicialSpace.{0} 2) F
            (truncation 2 1))).obj (op (zeroIndex 0)),
        HomotopyClass.mk (ψ ≫ (closedCellsMap 2 (n := 0) d).app (op (zeroIndex 0))) =
            HomotopyClass.mk (m ≫ (closedCellsMap 2 (n := 0) p).app (op (zeroIndex 0))) →
        ∃ φ : (closedCells 2 (n := 0) (colouredPlanar E B)).obj (op (zeroIndex 0)) ⟶
            (closedCells 2 (n := 1) D).obj (op (zeroIndex 1)),
          HomotopyClass.mk (φ ≫ (closedCellsMap 2 (n := 1) Φ).app (op (zeroIndex 1))) =
            HomotopyClass.mk (ψ ≫ truncationCells F rfl) ∧
          HomotopyClass.mk (φ ≫ (closedCellsMap 2 (n := 1)
              (ι ≫ symmMonoidalFun.resolutionUnit A)).app (op (zeroIndex 1))) =
            HomotopyClass.mk (colourlessObj B (stabilisedCells hΞ ≫
              (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)).app
                (op (zeroIndex 1)))) := by
  have kFt : ∀ (m : SegalGamma) K, SSet.KanComplex (((F ⋙ truncation 2 1).obj m).obj K) :=
    fun m _ => kF m _
  have kDt : ∀ (m : SegalGamma) K, SSet.KanComplex (((D ⋙ truncation 2 1).obj m).obj K) :=
    fun m _ => kD m _
  have := kanComplex_closedCells_obj 2 (n := 0) _ kFt (op (zeroIndex 0))
  have := kanComplex_closedCells_obj 2 (n := 0) _ kDt (op (zeroIndex 0))
  obtain ⟨a, -, ha⟩ := (isWeakEquivalence_closedCellsMap_app 2 (n := 0)
    (Functor.whiskerRight Φ (truncation 2 1)) kDt kFt (fun m _ => hΦ m _)
    (op (zeroIndex 0))).exists_homotopyInverse
  have kLr := fun m K => symmMonoidalFun.kanComplex_resolution_obj_obj L m K
  have := kanComplex_closedCells_obj 2 (n := 0) _ kL (op (zeroIndex 0))
  have := kanComplex_closedCells_obj 2 (n := 0) _ kLr (op (zeroIndex 0))
  obtain ⟨q, -, hq⟩ := (isWeakEquivalence_closedCellsMap_app 2 (n := 0)
    (symmMonoidalFun.resolutionUnit L) kL kLr
    (fun m K => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app L m K)
    (op (zeroIndex 0))).exists_homotopyInverse
  let t := (closedCellsMap 2 (n := 0) (symmMonoidalFun.strictify T)).app (op (zeroIndex 0))
  have hm : HomotopyClass.mk ((t ≫ q) ≫ (closedCellsMap 2 (n := 0)
      (symmMonoidalFun.resolutionUnit L)).app (op (zeroIndex 0))) = HomotopyClass.mk t := by
    rw [Category.assoc, HomotopyClass.mk_comp_congr_right t hq, Category.comp_id]
  refine ⟨t ≫ q, hm, fun ψ hψ => ⟨ψ ≫ a ≫ truncationCells D rfl, ?_, ?_⟩⟩
  all_goals
    have hτ : ∀ {A' A'' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 2)} (α : A' ⟶ A''),
        (closedCellsMap 2 (n := 0) (Functor.whiskerRight α (truncation 2 1))).app
            (op (zeroIndex 0)) ≫ truncationCells A'' rfl =
          truncationCells A' rfl ≫ (closedCellsMap 2 (n := 1) α).app (op (zeroIndex 1)) :=
      fun α => closedCellsMap_comp_truncationCells α rfl rfl (by simp)
  · have e := HomotopyClass.mk_comp_congr_right ψ
      (HomotopyClass.mk_comp_congr_left ha (truncationCells F rfl))
    simp only [Category.assoc, Category.id_comp, hτ] at e ⊢
    exact e
  · obtain ⟨w, hw, hη, h⟩ := exists_comparison hμ hd _ T Z hT
    have e := HomotopyClass.mk_comp_congr_left (mk_cells_eq _ d p r _ w
      (fun m K => symmMonoidalFun.kanComplex_resolution_obj_obj A m _) hw hη _ _ h _ hm ψ hψ a ha)
      (truncationCells (symmMonoidalFun.resolution A) rfl)
    simp only [closedCellsMap_comp, NatTrans.comp_app, Category.assoc, hτ] at e ⊢
    refine e.trans (congrArg HomotopyClass.mk ?_)
    simp only [colourlessObj, stabilisedCells, ← Category.assoc, ← NatTrans.comp_app,
      ← closedCellsMap_comp, planarForget_comp_stabiliseTruncated]

end Surfaces

end FusionFieldTheory.Stabilise
