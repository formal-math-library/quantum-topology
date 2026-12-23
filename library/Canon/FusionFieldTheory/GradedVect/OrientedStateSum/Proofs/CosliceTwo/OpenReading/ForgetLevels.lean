/-
The corner of an arrow of the levels out of a degenerate point, read in the strict base.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ForgetSides

/-!
# The corners of the levels forget

The horizontal edge of an arrow of the levels starts at the first end of the arrow and, by the
pin of the base, lies over its edge of the strict base.  So, on the arrows whose first end is
joined to a point with degenerate value, the value at the corner is the edge of the strict base
read as a cell of the target.

## Main results

* `FusionFieldTheory.CosliceTwo.sameClass_corner_forget`: **the corner is the strict base.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (pairIndex pairHom)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- Maps on replacements agree up to homotopy over a pinned point when the maps they restrict to
agree over the points of the strict diagram in its component. -/
theorem sameClass_pinned_transfer {A A₀ B B₀ Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (hY : Canon.IsInjectivelyFibrant Y) (hA : ∀ q, SSet.KanComplex (A.obj q))
    (hA₀ : ∀ q, SSet.KanComplex (A₀.obj q)) (hB : ∀ q, SSet.KanComplex (B.obj q))
    (hB₀ : ∀ q, SSet.KanComplex (B₀.obj q)) {i : A ⟶ B} {i₀ : A₀ ⟶ B₀}
    (hi : ∀ q, IsWeakEquivalence (i.app q)) (hi₀ : ∀ q, IsWeakEquivalence (i₀.app q))
    {v₀ : A ⟶ A₀} {b : B ⟶ B₀} (hv : i ≫ b = v₀ ≫ i₀) {C R : B ⟶ Y} {c r : A ⟶ Y}
    (hC : SameClass (i ≫ C) c) (hR : SameClass (i ≫ R) r)
    {x : (B₀.obj (op (zeroIndex 2))) _⦋0⦌}
    (h : ∀ x₀, SSet.π₀.mk ((i₀.app _).app (op ⦋0⦌) x₀) = SSet.π₀.mk x →
      SameClass (hoPullbackFunctor.fst v₀ (pointMapOf A₀ x₀) ≫ c)
        (hoPullbackFunctor.fst v₀ (pointMapOf A₀ x₀) ≫ r)) :
    SameClass (hoPullbackFunctor.fst b (pointMapOf B₀ x) ≫ C)
      (hoPullbackFunctor.fst b (pointMapOf B₀ x) ≫ R) := by
  obtain ⟨a, ha⟩ := (hi₀ (op (zeroIndex 2))).bijective_mapπ₀.2 (SSet.π₀.mk x)
  obtain ⟨x₀, rfl⟩ := SSet.π₀.mk_surjective a
  rw [SSet.mapπ₀_mk] at ha
  refine sameClass_pinned_of_π₀_eq hY hB₀ hB ha.symm ?_
  let j : hoPullbackFunctor v₀ (pointMapOf A₀ x₀) ⟶
      hoPullbackFunctor b (pointMapOf B₀ ((i₀.app _).app (op ⦋0⦌) x₀)) :=
    hoPullbackFunctor.map i (𝟙 _) i₀ hv.symm
      ((pointMapOf_comp x₀ _).trans (Category.id_comp _).symm)
  refine sameClass_of_precomp hY (i := j) (fun q ↦ (Bridge.isWeakEquivalence_iff _).2 ?_) ?_
  · have := hA q; have := hB q; have := hA₀ q; have := hB₀ q
    have : SSet.KanComplex ((𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})).obj q) :=
      inferInstanceAs (SSet.KanComplex (𝟙_ SSet.{0}))
    exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hi q)
      (isWeakEquivalence_id _) (hi₀ q) (NatTrans.congr_app hv.symm q)
      ((NatTrans.congr_app (pointMapOf_comp x₀ _) q).trans (Category.id_comp _).symm)
  have e : ∀ k : B ⟶ Y, j ≫ hoPullbackFunctor.fst _ _ ≫ k =
      hoPullbackFunctor.fst v₀ (pointMapOf _ x₀) ≫ i ≫ k := fun k ↦ by
    rw [← Category.assoc, hoPullbackFunctor.map_fst, Category.assoc]
  rw [e, e]
  exact (Canon.mapSpace.π₀_mk_ofHom_comp_left _ hC).trans
    ((h x₀ ha).trans (Canon.mapSpace.π₀_mk_ofHom_comp_left _ hR).symm)

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The horizontal edge of an arrow of the levels. -/
def levelsHor : levelsAt Z m ⦋1⦌ ⟶ gridModel Z m edgeShape :=
  toPinnedHor Z m ≫ hoPullbackFunctor.fst _ _ ≫ hoPullbackFunctor.fst _ _

/-- The horizontal edge is that of the undercategory part. -/
theorem levelsHor_app (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (levelsHor Z m).app q = (((toUnder Z).app (op ⦋1⦌)).app (m : SegalGamma)).app q ≫
      Codiagonal.horEdge (Codiagonal.decalage ((gridPower Z).obj q)) m := by
  have h₁ : (toPinnedHor Z m).app q ≫ hoPullback.fst _ _ =
      (((restrictObjectsι 2).app ((basePinned Z).obj (m : SegalGamma))).app (op ⦋1⦌)).app q ≫
        (basePinnedIso Z m ⦋1⦌).hom.app q ≫ (pinnedHor Z m).app q :=
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (edgeHor_fst q)).trans
      (Category.assoc _ _ _).symm)).trans (congrArg (· ≫ _) (levelsEdgePinned_fst q))
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (pinnedMap_fst Z _ q)))).trans ?_)
  refine Eq.trans ?_ (congrArg (· ≫ _) (toUnder_app_app_app Z m (op ⦋1⦌) q)).symm
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.assoc _ _ _).symm

/-- The end of the horizontal edge is the corner. -/
theorem levelsHor_end :
    levelsHor Z m ≫ gridModelMove Z m (p := edgeShape)
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)) = arrowCorner Z m :=
  NatTrans.ext (funext fun q ↦ (side_corner Z m q).symm)

/-- The start of the horizontal edge is the first end of the arrow. -/
theorem levelsHor_start :
    levelsHor Z m ≫ gridModelMove Z m (p := edgeShape)
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)) =
      ((levels Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (m : SegalGamma) ≫
        ((toUnder Z).app (op ⦋0⦌)).app (m : SegalGamma) ≫ sidePoint Z m := by
  refine NatTrans.ext (funext fun q ↦ ((congrArg (· ≫ _) (levelsHor_app Z m q)).trans
    (Category.assoc _ _ _)).trans ?_)
  let C := Codiagonal.decalage ((gridPower Z).obj q)
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (NatTrans.congr_app
    (NatTrans.congr_app ((toUnder Z).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (m : SegalGamma)) q)).trans (Category.assoc _ _ _))).symm
  refine congrArg (_ ≫ ·) ((Codiagonal.restrict_levMap (C := C) (r := m) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Codiagonal.isBelow_const_zero _ _)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)).trans (Eq.trans ?_
      (Codiagonal.map_restrict (C := C) (r := m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)
        (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)).symm))
  exact Codiagonal.restrict_congr (Category.comp_id _ |>.trans (Category.id_comp _).symm)
    rfl _

/-- The edges of the bases over all grids, read as cells of the target. -/
abbrev edgeBases : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  gridValue Z rowsConstant (levelEval m ⦋1⦌ ⦋0⦌)

/-- The rows of the grid powers in their replacements. -/
def toEdgeBases : edgeRows Z m ⟶ edgeBases Z m where
  app q := (Codiagonal.toLevels (rowsConstant.obj ((gridPower Z).obj q)) m).app (op edgeShape)
  naturality _ _ u := (NatTrans.congr_app (Canon.InjectiveReplacement.unit_map
    (Functor.uncurry.map (rowsConstant.map ((gridPower Z).map u))))
      (CobordismLow.Local.Index.mk m edgeShape)).symm

/-- The projection of the edges commutes with the maps to the replacements. -/
theorem toGridModel_projValue :
    toGridModel Z m edgeShape ≫ projValue Z (levelEval m ⦋1⦌ ⦋0⦌) =
      edgeProj Z m ≫ toEdgeBases Z m :=
  NatTrans.ext (funext fun q ↦ NatTrans.congr_app (Canon.InjectiveReplacement.unit_map
    (Functor.uncurry.map (decalageProjNat.app ((gridPower Z).obj q))))
      (CobordismLow.Local.Index.mk m edgeShape))

/-- **The edge of the strict base of an arrow**, degenerate in the top direction of the grid. -/
def strictEdge : levelsAt Z m ⦋1⦌ ⟶ edgeBases Z m :=
  ((toBase Z).app (op ⦋1⦌)).app (m : SegalGamma) ≫ baseEdgeMap Z m ≫
    strictValue Z (levelEval m ⦋1⦌ ⦋0⦌)

/-- Equal composites have equal values at points. -/
theorem value_eq_of_comp_eq {J : Type} [Category J] {A B B' Y : J ⥤ SSet.{0}} {t : A ⟶ B}
    {Φ : B ⟶ Y} {s : A ⟶ B'} {φ : B' ⟶ Y} (h : t ≫ Φ = s ≫ φ) {j : J} (x : (A.obj j) _⦋0⦌) :
    (Φ.app j).app (op ⦋0⦌) ((t.app j).app (op ⦋0⦌) x) = ((s ≫ φ).app j).app (op ⦋0⦌) x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h j) (op ⦋0⦌)) x

variable {Z} {m}

/-- By the pin of the base the horizontal edge lies over the strict base. -/
theorem sameClass_levelsHor_proj {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (hY : Canon.IsInjectivelyFibrant Y) (ρ : edgeBases Z m ⟶ Y) :
    SameClass (levelsHor Z m ≫ projValue Z (levelEval m ⦋1⦌ ⦋0⦌) ≫ ρ)
      (strictEdge Z m ≫ ρ) := by
  let f := projValue Z (levelEval m ⦋1⦌ ⦋0⦌)
  let g := strictValue Z (levelEval m ⦋1⦌ ⦋0⦌)
  let H := toPinnedHor Z m ≫ hoPullbackFunctor.fst _ _ ≫ hoPullbackPaths f g ≫
    Functor.whiskerRight ρ (ihom Δ[1])
  have hev : ∀ e, H ≫ Canon.pathDiagram.eval _ e = toPinnedHor Z m ≫ hoPullbackFunctor.fst _ _ ≫
      (hoPullbackPaths f g ≫ Canon.pathDiagram.eval _ e) ≫ ρ := fun e ↦ by
    have hn : Functor.whiskerRight ρ (ihom Δ[1]) ≫ Canon.pathDiagram.eval Y e =
        Canon.pathDiagram.eval _ e ≫ ρ := NatTrans.ext (funext fun q ↦
      Canon.ihom_map_evalVertex (ρ.app q) (SSet.stdSimplex.obj₀Equiv.symm e))
    simp only [H, Category.assoc, hn]
  have h := sameClass_of_paths hY H
  have e₀ : hoPullbackPaths f g ≫ Canon.pathDiagram.eval _ 0 =
      hoPullbackFunctor.fst f g ≫ f :=
    NatTrans.ext (funext fun q ↦ (hoPullback.condition₀ _ _).symm)
  have e₁ : toPinnedHor Z m ≫ hoPullbackFunctor.fst _ _ ≫
      (hoPullbackPaths f g ≫ Canon.pathDiagram.eval _ 1) = strictEdge Z m :=
    NatTrans.ext (funext fun q ↦ ((congrArg (_ ≫ _ ≫ ·) (hoPullback.condition₁ _ _).symm).trans
      (((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ _) (toPinnedHor_baseEdge q).symm))).trans (Category.assoc _ _ _))
  rw [hev, hev, e₀] at h
  simp only [← Category.assoc] at e₁ h
  rw [e₁] at h
  simpa only [levelsHor, f, Category.assoc] using h

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ' in
/-- The corner is the strict base on the arrows with a pinned start, before the replacements. -/
theorem sameClass_levelsHor_forget {φ : gridModel Z m (sidePlace ⦋0⦌) ⟶ stepCells Z m ⦋1⦌}
    (hφ : toGridModel Z m (sidePlace ⦋0⦌) ≫ φ = pointValue Z m)
    {ρ : edgeBases Z m ⟶ stepCells Z m ⦋1⦌} (hρ : toEdgeBases Z m ≫ ρ = edgeRowValue Z m)
    (x₀ : ((levelsAt Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    {u : ((stepCells Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    (hx : SSet.π₀.mk ((((((toUnder Z).app (op ⦋0⦌)).app (m : SegalGamma) ≫ sidePoint Z m) ≫
        φ).app _).app (op ⦋0⦌) x₀) = SSet.π₀.mk
      (((stepMove Z m (SimplexCategory.σ (0 : Fin 1))).app _).app (op ⦋0⦌) u)) :
    let F := hoPullbackFunctor.fst
      (((levels Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (m : SegalGamma))
      (pointMapOf (levelsAt Z m ⦋0⦌) x₀)
    SameClass (F ≫ arrowCorner Z m ≫ φ) (F ≫ strictEdge Z m ≫ ρ) := by
  intro F
  let σ := ((toUnder Z).app (op ⦋0⦌)).app (m : SegalGamma) ≫ sidePoint Z m
  let M : hoPullbackFunctor _ (pointMapOf (levelsAt Z m ⦋0⦌) x₀) ⟶ hoPullbackFunctor
      (gridModelMove Z m (p := edgeShape) (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)))
      (pointMapOf _ ((σ.app _).app (op ⦋0⦌) x₀)) :=
    hoPullbackFunctor.map (levelsHor Z m) (𝟙 _) σ (levelsHor_start Z m).symm
      ((pointMapOf_comp x₀ _).trans (Category.id_comp _).symm)
  have key := Canon.mapSpace.π₀_mk_ofHom_comp_left M (sameClass_edgeModel_forget hZ hZ' hφ
    (ρ := projValue Z (levelEval m ⦋1⦌ ⦋0⦌) ≫ ρ)
    (by rw [← Category.assoc, toGridModel_projValue, Category.assoc, hρ]) hx)
  have hM : M ≫ hoPullbackFunctor.fst _ _ = F ≫ levelsHor Z m := hoPullbackFunctor.map_fst ..
  rw [← Category.assoc, hM, Category.assoc, ← Category.assoc M, hM, Category.assoc,
    ← Category.assoc (levelsHor Z m), levelsHor_end] at key
  exact key.trans (Canon.mapSpace.π₀_mk_ofHom_comp_left F
    (sameClass_levelsHor_proj (isInjectivelyFibrant_stepCells m hZ' ⦋1⦌) ρ))

include hZ hZ' in
/-- **The corner is the strict base**: on the arrows whose first end is joined to a point with
degenerate value, a value read at the corners is the edge of the strict base read in the target. -/
theorem sameClass_corner_forget {φ : gridModel Z m (sidePlace ⦋0⦌) ⟶ stepCells Z m ⦋1⦌}
    (hφ : toGridModel Z m (sidePlace ⦋0⦌) ≫ φ = pointValue Z m)
    {ρ : edgeBases Z m ⟶ stepCells Z m ⦋1⦌} (hρ : toEdgeBases Z m ≫ ρ = edgeRowValue Z m)
    {Φ : levelsModel Z m ⦋0⦌ ⟶ stepCells Z m ⦋1⦌}
    (hΦ : Codiagonal.toLevels ((levels Z).obj (op ⦋0⦌)) m ≫ Φ =
      (((toUnder Z).app (op ⦋0⦌)).app (m : SegalGamma) ≫ sidePoint Z m) ≫ φ)
    {C R : levelsModel Z m ⦋1⦌ ⟶ stepCells Z m ⦋1⦌}
    (hC : SameClass (Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) m ≫ C) (arrowCorner Z m ≫ φ))
    (hR : SameClass (Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) m ≫ R) (strictEdge Z m ≫ ρ))
    {x : ((levelsModel Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    {u : ((stepCells Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    (hx : SSet.π₀.mk ((Φ.app _).app (op ⦋0⦌) x) = SSet.π₀.mk
      (((stepMove Z m (SimplexCategory.σ (0 : Fin 1))).app _).app (op ⦋0⦌) u)) :
    SameClass (endsArrow Z m x ≫ C) (endsArrow Z m x ≫ R) := by
  have hY := isInjectivelyFibrant_stepCells m hZ' ⦋1⦌
  let P : endsDomain Z m x ⟶ hoPullbackFunctor (vertexModel Z m 0) (pointMapOf _ x) :=
    hoPullbackFunctor.map (𝟙 _) (𝟙 _) (CartesianMonoidalCategory.fst _ _)
      ((CartesianMonoidalCategory.lift_fst _ _).trans (Category.id_comp _).symm)
      ((CartesianMonoidalCategory.lift_fst _ _).trans (Category.id_comp _).symm)
  have hP : P ≫ hoPullbackFunctor.fst _ _ = endsArrow Z m x :=
    (hoPullbackFunctor.map_fst _ _ _ _ _).trans (Category.comp_id _)
  have kL : ∀ n q, SSet.KanComplex ((levelsAt Z m n).obj q) := fun n q ↦
    kanComplex_restrictObjects_obj_obj ((basePinned Z).obj (m : SegalGamma))
      (kanComplex_basePinned hZ hZ' (m : SegalGamma)) (op n) q
  have kM : ∀ n q, SSet.KanComplex ((levelsModel Z m n).obj q) := fun n q ↦
    Codiagonal.kanComplex_level (isTarget_levels hZ hZ' (op n)) q
  have hw : ∀ n q, IsWeakEquivalence ((Codiagonal.toLevels ((levels Z).obj (op n)) m).app q) :=
    fun n q ↦ Codiagonal.isWeakEquivalence_toLevels _ m q
  have hv : Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) m ≫ vertexModel Z m 0 =
      ((levels Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (m : SegalGamma) ≫
        Codiagonal.toLevels ((levels Z).obj (op ⦋0⦌)) m :=
    toLevels_modelFunctor_map _ m
  have key := sameClass_pinned_transfer (A := levelsAt Z m ⦋1⦌) (A₀ := levelsAt Z m ⦋0⦌)
    (B := levelsModel Z m ⦋1⦌) (B₀ := levelsModel Z m ⦋0⦌) hY (kL _) (kL _) (kM _) (kM _)
    (hw _) (hw _) hv hC hR (x := x) fun x₀ hx₀ ↦ ?_
  · have h := Canon.mapSpace.π₀_mk_ofHom_comp_left P key
    rw [← Category.assoc, ← Category.assoc P, hP] at h
    exact h
  have hm := congrArg (SSet.mapπ₀ (Φ.app (op (zeroIndex 2)))) hx₀
  simp only [SSet.mapπ₀_mk] at hm
  exact sameClass_levelsHor_forget hZ hZ' hφ hρ x₀
    ((congrArg SSet.π₀.mk (value_eq_of_comp_eq hΦ x₀)).symm.trans (hm.trans hx))

end FusionFieldTheory.CosliceTwo
