/-
The corners of the levels read in the base family, naturally in the label.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LevelsFamilies
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ForgetBase
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ForgetSideFamilies

/-!
# The corners forget, naturally in the label

The horizontal edge of an arrow of the levels, read in the resolved totals, lies over its edge of
the strict base by a path natural in the label, and that edge is read by a reading of the base
family over all labels as the projection of the levels.  So the values at the corners of the
arrows whose first end is pinned at the images of a point from the label zero with degenerate
value are, by one homotopy natural in the label, a reading of that projection.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_baseReadingFamily`: readings over all labels exist.
* `FusionFieldTheory.CosliceTwo.sameFamily_corner_levelsBase`: **the corners forget, naturally in
  the label.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (colLevels pairIndex pairHom lineFunctor decalageFunctor
  lastEntry)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3)

/-- The corners of the arrows of the levels, over all labels. -/
abbrev arrowCornerFamily :
    (levels Z).obj (op ⦋1⦌) ⟶ gridModelFamily Z (sidePlace ⦋0⦌) :=
  ((toUnder Z).app (op ⦋1⦌) ≫ sideEdgeFamily Z) ≫
    gridMoveFamily Z (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))

/-- The horizontal edge of an arrow in the resolved levels, over all labels. -/
abbrev horResolvedFamily : (levels Z).obj (op ⦋1⦌) ⟶ resolvedLevelFamily Z ⦋1⦌ ⦋0⦌ :=
  levelsTotalFamily Z ⦋1⦌ ≫ resolvedRestrictFamily Z (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (Codiagonal.isBelow_const_zero _ _)

/-- The edges of the strict base in the levels of the rows, over all labels. -/
def baseEdgeStrictFamily :
    (baseLevels Z).obj (op ⦋1⦌) ⟶ levelFamily Z rowsConstant ⦋1⦌ ⦋0⦌ where
  app r := baseEdgeMap Z r ≫ strictValue Z (levelEval r ⦋1⦌ ⦋0⦌)
  naturality r r' f := by
    refine NatTrans.ext (funext fun q ↦ ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (restrict_label
      (rowsConstant.obj ((gridPower Z).obj (colLevels.op.obj q))) f (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Codiagonal.isBelow_const_zero _ _))).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·)
      (NatTrans.congr_app (strictValue_naturality Z (levelEvalLabel f ⦋1⦌ ⦋0⦌)) q).symm

/-- The rows of the first two directions with one step, over the grids and all labels. -/
abbrev baseRowsFamily : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  evaluation SegalGamma (NUpleSimplicialSpace.{0} 1) ⋙
    (Functor.whiskeringRight _ _ _).obj ((evaluation _ _).obj (op (lineFunctor.obj ⦋1⦌))) ⋙
      (Functor.whiskeringLeft _ _ _).obj (lastEntry.op ⋙ rowsAt (firstTwo.obj Z))

/-- Their units in the base family, over all labels. -/
def baseRowsUnitFamily :
    baseRowsFamily Z ⟶ (baseFamily (firstTwo.obj Z)).obj (op ⦋1⦌) where
  app r := baseRowsUnit Z r ⦋1⦌
  naturality r r' f := NatTrans.ext (funext fun q ↦ by
    have h₁ := NatTrans.congr_app
      ((Codiagonal.baseUnit ((rowsAt (firstTwo.obj Z)).obj (lastEntry.op.obj q))).naturality f)
        (op (lineFunctor.obj ⦋1⦌))
    have h₂ := NatTrans.congr_app
      (((baseRelabel (firstTwo.obj Z)).app (op ⦋1⦌)).naturality f) q
    exact h₁.trans (congrArg (_ ≫ ·) ((Category.comp_id _).symm.trans
      (h₂.trans (Category.id_comp _)))))

/-- The rows degenerated in the top direction, over all labels. -/
def baseRowsValueFamily : baseRowsFamily Z ⟶ stepFamily Z ⦋1⦌ where
  app r := baseRowsValue Z r ⦋1⦌
  naturality r r' f := NatTrans.ext (funext fun q ↦ by
    refine Eq.trans (congrArg (· ≫ _) (uncurry_firstTwo_map Z (rowEntries.map
      (X := (lastEntry.op.obj q, ((r : SegalGamma), op (lineFunctor.obj ⦋1⦌))))
      (Y := (lastEntry.op.obj q, ((r' : SegalGamma), op (lineFunctor.obj ⦋1⦌))))
      (𝟙 _, (f, 𝟙 _))))) ?_
    refine (Z.map_comp _ _).symm.trans (Eq.trans (congrArg Z.map ?_) (Z.map_comp _ _))
    refine Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))

/-- The strict grids of one step in the bases over the strict grids, over all labels. -/
def strictRowsUnitFamily :
    placeRowsFamily Z edgeShape ⋙ (Functor.whiskeringLeft _ _ _).obj colLevels.op ⟶
      (baseLevels Z).obj (op ⦋1⦌) where
  app r := strictRowsUnit Z r ⦋1⦌
  naturality _ _ f := NatTrans.ext (funext fun q ↦ NatTrans.congr_app
    ((Codiagonal.baseUnit (Codiagonal.rowCells ((gridPower Z).obj (colLevels.op.obj q)))).naturality
      f) (op (lineFunctor.obj ⦋1⦌)))

variable {Z}
variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ' in
/-- Readings of the base family over all labels exist. -/
theorem exists_baseReadingFamily :
    ∃ β : (baseFamily (firstTwo.obj Z)).obj (op ⦋1⦌) ⟶ stepFamily Z ⦋1⦌,
      baseRowsUnitFamily Z ≫ β = baseRowsValueFamily Z := by
  have hC : CobordismLow.Local.IsTarget (firstTwo.obj Z) :=
    CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
        (HigherCat.Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ))
  exact (isFibrantFamily_stepFamily hZ' ⦋1⦌).exists_extension (baseRowsUnitFamily Z)
    (fun r q ↦ mono_baseUnit_app ((rowsAt (firstTwo.obj Z)).obj (lastEntry.op.obj q)) r ⦋1⦌)
    (fun r q ↦ (Bridge.isWeakEquivalence_iff _).2 (Codiagonal.isWeakEquivalence_baseUnit
      (isSymmetricMonoidal_rowsAt hC _) _ _)) _

include hZ' in
/-- Readings of the edges of the bases over all labels exist. -/
theorem exists_edgeReadingFamily :
    ∃ ρ : levelFamily Z rowsConstant ⦋1⦌ ⦋0⦌ ⟶ stepFamily Z ⦋1⦌,
      toRowsFamily Z ⦋1⦌ ⦋0⦌ ≫ ρ = edgeRowValueFamily Z :=
  (isFibrantFamily_stepFamily hZ' ⦋1⦌).exists_extension (toRowsFamily Z ⦋1⦌ ⦋0⦌)
    (fun r q ↦ Codiagonal.mono_toLevels_app (rowsConstant.obj ((gridPower Z).obj q)) r
      (op edgeShape))
    (fun r q ↦ (Bridge.isWeakEquivalence_iff _).2
      (Codiagonal.isWeakEquivalence_toLevels (rowsConstant.obj ((gridPower Z).obj q)) r
        (op edgeShape))) _

omit hZ hZ' in
/-- The horizontal edge in the resolved levels is that of the arrow. -/
theorem horResolvedFamily_fst (r : ℕ) :
    (horResolvedFamily Z ≫ hoFamilyFst _ _).app (r : SegalGamma) = levelsHor Z r := by
  rw [horResolvedFamily, resolvedRestrictFamily, Category.assoc, hoFamilyMap_fst]
  refine NatTrans.ext (funext fun q ↦ ?_)
  refine Eq.trans ?_ (levelsHor_app Z r q).symm
  refine Eq.trans ?_ (congrArg (· ≫ _) (toUnder_app_app_app Z r (op ⦋1⦌) q)).symm
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((Category.id_comp _).trans ?_)
  exact (hoPullback.map_fst (𝟙 _) ((strictValue Z (totalEval r ⦋1⦌)).app q) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) rfl).trans (Category.comp_id _)

omit hZ hZ' in
/-- The image of the horizontal edge is the edge of the strict base. -/
theorem horResolvedFamily_snd :
    horResolvedFamily Z ≫ hoFamilySnd _ _ =
      (toBase Z).app (op ⦋1⦌) ≫ baseEdgeStrictFamily Z := by
  rw [horResolvedFamily, resolvedRestrictFamily, Category.assoc]
  refine NatTrans.ext (funext fun (r : ℕ) ↦ NatTrans.ext (funext fun q ↦ ?_))
  refine Eq.trans ?_ (congrArg (· ≫ _) (toBase_app_app_app Z r (op ⦋1⦌) q)).symm
  refine (congrArg (_ ≫ ·) (hoPullback.map_snd _ _ _
    (NatTrans.congr_app (NatTrans.congr_app (restrictFamily_proj Z (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Codiagonal.isBelow_const_zero _ _)) r) q)
    ((Category.id_comp _).trans (Category.comp_id _).symm))).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).trans ((Category.id_comp _).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.map_snd (𝟙 _)
    ((strictValue Z (totalEval r ⦋1⦌)).app q) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) rfl)).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact NatTrans.congr_app (strictValue_naturality Z (restrictNat r (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Codiagonal.isBelow_const_zero _ _))) q

include hZ' in
/-- By the pins of the base the horizontal edges lie over the strict base, naturally in the
label. -/
theorem sameFamily_horEdge_proj (ρ : levelFamily Z rowsConstant ⦋1⦌ ⦋0⦌ ⟶ stepFamily Z ⦋1⦌) :
    SameFamily ((horResolvedFamily Z ≫ hoFamilyFst _ _) ≫
        valueProjFamily Z modelFunctor (op (pairIndex ⦋1⦌ ⦋0⦌)) ≫ ρ)
      (((toBase Z).app (op ⦋1⦌) ≫ baseEdgeStrictFamily Z) ≫ ρ) := by
  have h := sameFamily_of_paths (isFibrantFamily_stepFamily hZ' ⦋1⦌)
    (horResolvedFamily Z ≫ hoFamilyPaths _ _ ≫ Functor.whiskerRight ρ
      ((Functor.whiskeringRight _ SSet.{0} SSet.{0}).obj (ihom (Δ[1] : SSet.{0}))))
  simp only [Category.assoc, pathFamilyEval_naturality] at h
  rw [reassoc_of% (hoFamilyPaths_eval_zero (valueProjFamily Z modelFunctor
      (op (pairIndex ⦋1⦌ ⦋0⦌))) (𝟙 _)),
    reassoc_of% (hoFamilyPaths_eval_one (valueProjFamily Z modelFunctor
      (op (pairIndex ⦋1⦌ ⦋0⦌))) (𝟙 _))] at h
  simp only [← Category.assoc] at h ⊢
  rwa [horResolvedFamily_snd] at h

omit hZ hZ' in
/-- Comparisons on replacements over pinned points from the label zero descend to the strict
families. -/
theorem sameFamily_pinned_transfer
    {A A₀ B B₀ Y : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (hY : IsFibrantFamily Y) (hA : ∀ r q, SSet.KanComplex ((A.obj r).obj q))
    (hA₀ : ∀ r q, SSet.KanComplex ((A₀.obj r).obj q))
    (hB : ∀ r q, SSet.KanComplex ((B.obj r).obj q))
    (hB₀ : ∀ r q, SSet.KanComplex ((B₀.obj r).obj q)) {i : A ⟶ B} {i₀ : A₀ ⟶ B₀}
    (hi : ∀ r q, IsWeakEquivalence ((i.app r).app q))
    (hi₀ : ∀ r q, IsWeakEquivalence ((i₀.app r).app q))
    {v₀ : A ⟶ A₀} {b : B ⟶ B₀} (hv : i ≫ b = v₀ ≫ i₀) {C R : B ⟶ Y} {c r : A ⟶ Y}
    (hC : SameFamily (i ≫ C) c) (hR : SameFamily (i ≫ R) r)
    {x : ((B₀.obj ((0 : ℕ) : SegalGamma)).obj (op (zeroIndex 2))) _⦋0⦌}
    (h : ∀ x₀, SSet.π₀.mk (((i₀.app _).app _).app (op ⦋0⦌) x₀) = SSet.π₀.mk x →
      SameFamily (hoFamilyFst v₀ (pointFamily A₀ x₀) ≫ c)
        (hoFamilyFst v₀ (pointFamily A₀ x₀) ≫ r)) :
    SameFamily (hoFamilyFst b (pointFamily B₀ x) ≫ C)
      (hoFamilyFst b (pointFamily B₀ x) ≫ R) := by
  obtain ⟨a, ha⟩ := (hi₀ ((0 : ℕ) : SegalGamma) (op (zeroIndex 2))).bijective_mapπ₀.2
    (SSet.π₀.mk x)
  obtain ⟨x₀, rfl⟩ := SSet.π₀.mk_surjective a
  rw [SSet.mapπ₀_mk] at ha
  refine sameFamily_pinned_of_π₀_eq hY hB₀ hB ha.symm ?_
  have h₂ : pointFamily A₀ x₀ ≫ i₀ =
      𝟙 _ ≫ pointFamily B₀ (((i₀.app _).app _).app (op ⦋0⦌) x₀) :=
    (pointFamily_comp x₀ i₀).trans (Category.id_comp _).symm
  let j := hoFamilyMap i (𝟙 _) i₀ hv.symm h₂
  refine sameFamily_of_precomp hY (i := j) (fun s ↦ isWeakEquivalence_hoFamilyMap _ _ _ _ _ s
    (hA s) (kanComplex_familyUnit_obj s) (hA₀ s) (hB s) (kanComplex_familyUnit_obj s) (hB₀ s)
    (hi s) (fun q ↦ isWeakEquivalence_id _) (hi₀ s)) ?_
  have e : ∀ k : B ⟶ Y, j ≫ hoFamilyFst _ _ ≫ k =
      hoFamilyFst v₀ (pointFamily _ x₀) ≫ i ≫ k := fun k ↦ by
    rw [← Category.assoc, hoFamilyMap_fst, Category.assoc]
  rw [e, e]
  exact (hC.comp_left _).trans ((h x₀ ha).trans (hR.comp_left _).symm)

include hZ hZ' in
/-- The corners are the strict base on the arrows with a pinned start, before the replacements,
naturally in the label. -/
theorem sameFamily_horEdge_forget
    {φ : gridModelFamily Z (sidePlace ⦋0⦌) ⟶ stepFamily Z ⦋1⦌}
    (hφ : toGridModelFamily Z (sidePlace ⦋0⦌) ≫ φ = pointValueFamily Z)
    {ρ : levelFamily Z rowsConstant ⦋1⦌ ⦋0⦌ ⟶ stepFamily Z ⦋1⦌}
    (hρ : toRowsFamily Z ⦋1⦌ ⦋0⦌ ≫ ρ = edgeRowValueFamily Z)
    (x₀ : ((((levels Z).obj (op ⦋0⦌)).obj ((0 : ℕ) : SegalGamma)).obj (op (zeroIndex 2))) _⦋0⦌)
    {u : ((stepCells Z 0 ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    (hx : SSet.π₀.mk ((((((toUnder Z).app (op ⦋0⦌) ≫ sidePointFamily Z) ≫ φ).app
        ((0 : ℕ) : SegalGamma)).app _).app (op ⦋0⦌) x₀) = SSet.π₀.mk
      (((stepMove Z 0 (SimplexCategory.σ (0 : Fin 1))).app _).app (op ⦋0⦌) u)) :
    let F := hoFamilyFst ((levels Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (pointFamily ((levels Z).obj (op ⦋0⦌)) x₀)
    SameFamily (F ≫ arrowCornerFamily Z ≫ φ)
      (F ≫ ((toBase Z).app (op ⦋1⦌) ≫ baseEdgeStrictFamily Z) ≫ ρ) := by
  intro F
  let σ := (toUnder Z).app (op ⦋0⦌) ≫ sidePointFamily Z
  let hor : (levels Z).obj (op ⦋1⦌) ⟶ gridModelFamily Z edgeShape :=
    horResolvedFamily Z ≫ hoFamilyFst _ _
  have hs : hor ≫ gridMoveFamily Z (p := edgeShape)
      (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)) =
        (levels Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ≫ σ :=
    NatTrans.ext (funext fun (r : ℕ) ↦
      (congrArg (· ≫ _) (horResolvedFamily_fst r)).trans (levelsHor_start Z r))
  have he : hor ≫ gridMoveFamily Z (p := edgeShape)
      (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)) = arrowCornerFamily Z :=
    NatTrans.ext (funext fun (r : ℕ) ↦
      (congrArg (· ≫ _) (horResolvedFamily_fst r)).trans (levelsHor_end Z r))
  have h₂ : pointFamily ((levels Z).obj (op ⦋0⦌)) x₀ ≫ σ = 𝟙 _ ≫ pointFamily _
      (((σ.app ((0 : ℕ) : SegalGamma)).app _).app (op ⦋0⦌) x₀) :=
    (pointFamily_comp x₀ σ).trans (Category.id_comp _).symm
  let M := hoFamilyMap hor (𝟙 _) σ hs.symm h₂
  have hρ' : toGridModelFamily Z edgeShape ≫
      valueProjFamily Z modelFunctor (op (pairIndex ⦋1⦌ ⦋0⦌)) ≫ ρ =
        placeProjFamily Z edgeShape ≫ edgeRowValueFamily Z := by
    rw [← hρ, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ ρ) (NatTrans.ext (funext fun (r : ℕ) ↦ toGridModel_projValue Z r))
  have hM : M ≫ hoFamilyFst _ _ = F ≫ hor := hoFamilyMap_fst ..
  have e : ∀ k : gridModelFamily Z edgeShape ⟶ stepFamily Z ⦋1⦌,
      M ≫ hoFamilyFst _ _ ≫ k = F ≫ hor ≫ k := fun k ↦
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k) hM).trans (Category.assoc _ _ _))
  have key := sameFamily_edgeModel_forget hZ hZ' hφ hρ'
    (x := ((σ.app ((0 : ℕ) : SegalGamma)).app _).app (op ⦋0⦌) x₀) (u := u) hx
  have key' := (SameFamily.of_eq (e _).symm).trans
    ((key.comp_left M).trans (SameFamily.of_eq (e _)))
  rw [← Category.assoc hor, he] at key'
  refine key'.trans ((SameFamily.of_eq ?_).trans ((sameFamily_horEdge_proj hZ' ρ).comp_left F))
  rfl

include hZ hZ' in
/-- **The edges of the strict base are the projection of the levels to the base family**,
naturally in the label, for every reading which extends the degeneracy of the rows. -/
theorem sameFamily_strictEdge_levelsBase
    {β : (baseFamily (firstTwo.obj Z)).obj (op ⦋1⦌) ⟶ stepFamily Z ⦋1⦌}
    (hβ : baseRowsUnitFamily Z ≫ β = baseRowsValueFamily Z)
    {ρ : levelFamily Z rowsConstant ⦋1⦌ ⦋0⦌ ⟶ stepFamily Z ⦋1⦌}
    (hρ : toRowsFamily Z ⦋1⦌ ⦋0⦌ ≫ ρ = edgeRowValueFamily Z) :
    SameFamily (((toBase Z).app (op ⦋1⦌) ≫ baseEdgeStrictFamily Z) ≫ ρ)
      ((levelsBase Z).app (op ⦋1⦌) ≫ β) := by
  let ε : (baseLevels Z).obj (op ⦋1⦌) ⟶ (baseFamily (firstTwo.obj Z)).obj (op ⦋1⦌) :=
    ((flipFunctor _ _ _).map (byLength.map (baseEval Z)) ≫ baseRelabel (firstTwo.obj Z)).app
      (op ⦋1⦌)
  have h : SameFamily (baseEdgeStrictFamily Z ≫ ρ) (ε ≫ β) :=
    sameFamily_of_precomp (isFibrantFamily_stepFamily hZ' ⦋1⦌) (i := strictRowsUnitFamily Z)
      (fun r q ↦ (Bridge.isWeakEquivalence_iff _).2 (Codiagonal.isWeakEquivalence_baseUnit
        (isSymmetricMonoidal_rowCells (isTarget_gridPower hZ hZ' (colLevels.op.obj q))) _ _))
      (SameFamily.of_eq (NatTrans.ext (funext fun (r : ℕ) ↦
        ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
          (strictRowsUnit_baseLevelsEval (NatTrans.congr_app hβ (r : SegalGamma))
            (NatTrans.congr_app hρ (r : SegalGamma))).symm))))
  have e : (levelsBase Z).app (op ⦋1⦌) = (toBase Z).app (op ⦋1⦌) ≫ ε :=
    NatTrans.congr_app (levelsBase_eq Z) (op ⦋1⦌)
  rw [e]
  simpa only [Category.assoc] using h.comp_left ((toBase Z).app (op ⦋1⦌))

include hZ hZ' in
/-- **The corners forget, naturally in the label**: on the arrows with both ends at the images of
a point from the label zero with degenerate value, values read at the corners are a reading of
the projection of the levels to the base. -/
theorem sameFamily_corner_levelsBase
    {φ : gridModelFamily Z (sidePlace ⦋0⦌) ⟶ stepFamily Z ⦋1⦌}
    (hφ : toGridModelFamily Z (sidePlace ⦋0⦌) ≫ φ = pointValueFamily Z)
    {β : (baseFamily (firstTwo.obj Z)).obj (op ⦋1⦌) ⟶ stepFamily Z ⦋1⦌}
    (hβ : baseRowsUnitFamily Z ≫ β = baseRowsValueFamily Z)
    {Φ : levelsFamily Z ⦋0⦌ ⟶ stepFamily Z ⦋1⦌}
    (hΦ : toModelFamily ((levels Z).obj (op ⦋0⦌)) ≫ Φ =
      ((toUnder Z).app (op ⦋0⦌) ≫ sidePointFamily Z) ≫ φ)
    {C R : levelsFamily Z ⦋1⦌ ⟶ stepFamily Z ⦋1⦌}
    (hC : SameFamily (toModelFamily ((levels Z).obj (op ⦋1⦌)) ≫ C) (arrowCornerFamily Z ≫ φ))
    (hR : SameFamily (toModelFamily ((levels Z).obj (op ⦋1⦌)) ≫ R)
      ((levelsBase Z).app (op ⦋1⦌) ≫ β))
    {x : ((levelsModel Z 0 ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    {u : ((stepCells Z 0 ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    (hx : SSet.π₀.mk (((Φ.app ((0 : ℕ) : SegalGamma)).app _).app (op ⦋0⦌) x) = SSet.π₀.mk
      (((stepMove Z 0 (SimplexCategory.σ (0 : Fin 1))).app _).app (op ⦋0⦌) u)) :
    SameFamily (endsArrowFamily x ≫ C) (endsArrowFamily x ≫ R) := by
  have hY := isFibrantFamily_stepFamily hZ' ⦋1⦌
  obtain ⟨ρ, hρ⟩ := exists_edgeReadingFamily hZ'
  let P : endsFamily x ⟶ hoFamily (vertexFamily Z 0) (pointFamily (levelsFamily Z ⦋0⦌) x) :=
    hoFamilyMap (𝟙 _) (𝟙 _) (fst _ _)
      ((CartesianMonoidalCategory.lift_fst _ _).trans (Category.id_comp _).symm)
      ((CartesianMonoidalCategory.lift_fst _ _).trans (Category.id_comp _).symm)
  have hP : P ≫ hoFamilyFst _ _ = endsArrowFamily x :=
    (hoFamilyMap_fst _ _ _ _ _).trans (Category.comp_id _)
  have kL : ∀ n (r : SegalGamma) q, SSet.KanComplex ((((levels Z).obj (op n)).obj r).obj q) :=
    fun n r q ↦ kanComplex_restrictObjects_obj_obj ((basePinned Z).obj r)
      (kanComplex_basePinned hZ hZ' r) (op n) q
  have kM : ∀ n (r : SegalGamma) q, SSet.KanComplex (((levelsFamily Z n).obj r).obj q) :=
    fun n r q ↦ Codiagonal.kanComplex_level (isTarget_levels hZ hZ' (op n)) q
  have hw : ∀ n (r : SegalGamma) q,
      IsWeakEquivalence (((toModelFamily ((levels Z).obj (op n))).app r).app q) :=
    fun n r q ↦ Codiagonal.isWeakEquivalence_toLevels _ r q
  have key := sameFamily_pinned_transfer hY (kL ⦋1⦌) (kL ⦋0⦌) (kM ⦋1⦌) (kM ⦋0⦌) (hw ⦋1⦌) (hw ⦋0⦌)
    (v₀ := (levels Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (b := vertexFamily Z 0)
    (NatTrans.ext (funext fun (r : ℕ) ↦ toLevels_modelFunctor_map _ r)) hC
    (hR.trans (sameFamily_strictEdge_levelsBase hZ hZ' hβ hρ).symm) (x := x) fun x₀ hx₀ ↦ ?_
  · have h := key.comp_left P
    rw [← Category.assoc, ← Category.assoc P, hP] at h
    exact h
  have hm := congrArg (SSet.mapπ₀ ((Φ.app ((0 : ℕ) : SegalGamma)).app (op (zeroIndex 2)))) hx₀
  simp only [SSet.mapπ₀_mk] at hm
  exact sameFamily_horEdge_forget hZ hZ' hφ hρ x₀
    ((congrArg SSet.π₀.mk (value_eq_of_comp_eq
      (NatTrans.congr_app hΦ ((0 : ℕ) : SegalGamma)) x₀)).symm.trans (hm.trans hx))

end FusionFieldTheory.CosliceTwo
