/-
The resolved levels of the décalages and the extensions of the cells at the units, over all labels.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.ClosedEdges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.EdgeTotals
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LevelsReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.UnitFamilies

/-!
# Extensions of the cells at the units, naturally in the label

The resolved levels of the décalages over their rows, their restrictions and their moves are
natural in the label, and so are the values of the rows and the extensions to them of the points
and the squares at the units, with prescribed strict ends.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.valueFamily`, `resolvedLevelFamily`, `resolvedTotalFamily`.
* `FusionFieldTheory.CosliceTwo.levelsTotalFamily`: the levels in the resolved totals.
* `FusionFieldTheory.CosliceTwo.nonempty_unitExtensions`: **the extensions, natural in the
  label.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom lineFunctor colLevels decalageFunctor)
open CobordismLow.Local (Index IsTarget)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3)

section Values

variable {D : Type} [SmallCategory D]
  (F : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
  (M : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ (SegalGamma × D ⥤ SSet.{0}))

/-- An invariant of the targets made from the powers by grids at one index, over all labels. -/
abbrev valueFamily (d : D) : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  CategoryTheory.Prod.sectL SegalGamma d ⋙ evaluation (SegalGamma × D) SSet.{0} ⋙
    (Functor.whiskeringLeft _ _ _).obj (gridPower Z ⋙ F ⋙ M)

/-- A change of the index, over all labels. -/
def valueMove {d d' : D} (u : d ⟶ d') : valueFamily Z F M d ⟶ valueFamily Z F M d' :=
  Functor.whiskerRight
    ({ app := fun r ↦ (𝟙 r, u)
       naturality := fun _ _ _ ↦ Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
         ((Category.id_comp _).trans (Category.comp_id _).symm) } :
      CategoryTheory.Prod.sectL SegalGamma d ⟶ CategoryTheory.Prod.sectL SegalGamma d')
    (evaluation (SegalGamma × D) SSet.{0} ⋙
      (Functor.whiskeringLeft _ _ _).obj (gridPower Z ⋙ F ⋙ M))

/-- The projection to the invariant of the rows, over all labels. -/
def valueProjFamily (d : D) :
    valueFamily Z decalageFunctor M d ⟶ valueFamily Z rowsConstant M d :=
  Functor.whiskerLeft (CategoryTheory.Prod.sectL SegalGamma d ⋙ evaluation (SegalGamma × D)
    SSet.{0})
    ((Functor.whiskeringLeft _ _ _).map
      (Functor.whiskerLeft (gridPower Z) (Functor.whiskerRight decalageProjNat M)))

/-- The projections commute with changes of the index. -/
theorem valueProjFamily_naturality {d d' : D} (u : d ⟶ d') :
    valueProjFamily Z M d ≫ valueMove Z rowsConstant M u =
      valueMove Z decalageFunctor M u ≫ valueProjFamily Z M d' :=
  NatTrans.ext (funext fun r ↦ NatTrans.ext (funext fun q ↦
    ((M.map (decalageProjNat.app ((gridPower Z).obj q))).naturality
      (X := (r, d)) (Y := (r, d')) (𝟙 r, u)).symm))

end Values

/-- The levels at a pair of lengths, over all labels. -/
abbrev levelFamily
    (F : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (a b : SimplexCategory) : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  valueFamily Z F modelFunctor (op (pairIndex a b))

/-- The totals of one length, over all labels. -/
abbrev totalFamily
    (F : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (n : SimplexCategory) : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  valueFamily Z F diagramFunctor (op (lineFunctor.obj n))

/-- A move of the levels, over all labels. -/
abbrev levelMoveFamily
    (F : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    {a b a' b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') :
    levelFamily Z F a' b' ⟶ levelFamily Z F a b :=
  valueMove Z F modelFunctor (pairHom f g).op

/-- Restriction of the totals to a rectangle, over all labels. -/
def restrictFamily
    (F : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : Codiagonal.IsBelow f g) :
    totalFamily Z F n ⟶ levelFamily Z F a b where
  app r := gridValueMap Z F (restrictNat r f g h)
  naturality _ _ v := NatTrans.ext (funext fun q ↦
    restrict_label (F.obj ((gridPower Z).obj q)) v f g h)

/-- The projection commutes with restriction. -/
theorem restrictFamily_proj {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : Codiagonal.IsBelow f g) :
    valueProjFamily Z diagramFunctor _ ≫ restrictFamily Z rowsConstant f g h =
      restrictFamily Z decalageFunctor f g h ≫ valueProjFamily Z modelFunctor _ :=
  NatTrans.ext (funext fun r ↦ projValue_naturality Z (restrictNat r f g h))

/-- The resolved levels, over all labels. -/
abbrev resolvedLevelFamily (a b : SimplexCategory) :
    SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  resolvedFamily (valueProjFamily Z modelFunctor (op (pairIndex a b)))

/-- The resolved totals, over all labels. -/
abbrev resolvedTotalFamily (n : SimplexCategory) :
    SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  resolvedFamily (valueProjFamily Z diagramFunctor (op (lineFunctor.obj n)))

/-- A move of the resolved levels, over all labels. -/
def resolvedMoveFamily {a b a' b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') :
    resolvedLevelFamily Z a' b' ⟶ resolvedLevelFamily Z a b :=
  hoFamilyMap (levelMoveFamily Z decalageFunctor f g) (levelMoveFamily Z rowsConstant f g)
    (levelMoveFamily Z rowsConstant f g) (valueProjFamily_naturality Z modelFunctor _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- Restriction of the resolved totals, over all labels. -/
def resolvedRestrictFamily {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : Codiagonal.IsBelow f g) : resolvedTotalFamily Z n ⟶ resolvedLevelFamily Z a b :=
  hoFamilyMap (restrictFamily Z decalageFunctor f g h) (restrictFamily Z rowsConstant f g h)
    (restrictFamily Z rowsConstant f g h) (restrictFamily_proj Z f g h)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The cells of the rows in their levels, over all labels. -/
def toRowsFamily (a b : SimplexCategory) :
    placeRowsFamily Z (pairIndex a b) ⟶ levelFamily Z rowsConstant a b where
  app r := toRowsValue Z r a b
  naturality _ _ f := NatTrans.ext (funext fun q ↦ NatTrans.congr_app
    ((toModelFamily (rowsConstant.obj ((gridPower Z).obj q))).naturality f) (op (pairIndex a b)))

/-- The cells in the resolved levels, over all labels. -/
def toResolvedLevelFamily (a b : SimplexCategory) :
    gridDecalageFamily Z (pairIndex a b) ⟶ resolvedLevelFamily Z a b :=
  toGridModelFamily Z (pairIndex a b) ≫ resolveFamily _

/-- A change of label on the levels by length, all arguments at once. -/
theorem asCells_byLength_map_label
    (G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1))
    {r r' : SegalGamma} (f : r ⟶ r') (n : SimplexCategory) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    ((byLength ⋙ asCells).obj G).map (X := ((r, op n), q)) (Y := ((r', op n), q))
        ((f, 𝟙 _), 𝟙 _) =
      ((G.obj q).map f).app (Codiagonal.lineFunctor.op.obj (op n)) := by
  simp [byLength, asCells]

/-- The pinned totals move along the labels with the resolved ones. -/
theorem basePinned_map_resolved {r r' : SegalGamma} (f : r ⟶ r') (n : SimplexCategory)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (((basePinned Z).map f).app (op n)).app q ≫ (pinnedToResolved Z (totalEval r' n)).app q =
      (pinnedToResolved Z (totalEval r n)).app q ≫
        ((resolvedTotalFamily Z n).map f).app q := by
  let v : ((r, op n), q) ⟶ ((r', op n), q) := ((f, 𝟙 _), 𝟙 _)
  let F := totalFamily Z decalageFunctor n
  let G := totalFamily Z rowsConstant n
  let P := valueProjFamily Z diagramFunctor (op (lineFunctor.obj n))
  have e : ((resolvedTotalFamily Z n).map f).app q =
      hoPullback.map ((F.map f).app q) ((G.map f).app q) ((G.map f).app q)
        (NatTrans.congr_app (P.naturality f).symm q)
        ((Category.id_comp _).trans (Category.comp_id _).symm) := rfl
  rw [e]
  refine (hoPullback.map_comp _ _ _
    (((byLength ⋙ asCells).map (gridProj Z)).naturality v).symm
    (((byLength ⋙ asCells).map (strictBase Z)).naturality v).symm _ _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm) rfl).trans ?_
  refine Eq.trans ?_ (hoPullback.map_comp _ _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm) rfl _ _ _ _ _).symm
  have eF : ((byLength ⋙ asCells).obj (gridUnder Z)).map v = (F.map f).app q :=
    (asCells_byLength_map_label (gridUnder Z) f n q).trans (by
      dsimp only [gridUnder, Functor.comp_obj]
      rfl)
  have eG : ∀ q', ((byLength ⋙ asCells).obj (gridBase Z)).map
      (X := ((r, op n), q')) (Y := ((r', op n), q')) ((f, 𝟙 _), 𝟙 _) = (G.map f).app q' := fun q' ↦
    (asCells_byLength_map_label (gridBase Z) f n q').trans (by
      dsimp only [gridBase, Functor.comp_obj]
      rfl)
  have eS : ((byLength ⋙ asCells).obj (colLevels.op ⋙ gridBase Z)).map v =
      (G.map f).app (colLevels.op.obj q) :=
    (asCells_byLength_map_label (colLevels.op ⋙ gridBase Z) f n q).trans
      ((asCells_byLength_map_label (gridBase Z) f n (colLevels.op.obj q)).symm.trans
        (eG (colLevels.op.obj q)))
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Eq.trans eF (Category.id_comp _).symm)
  · exact (congrArg (· ≫ _) eS).trans ((G.map f).naturality ((NatTrans.op
      Codiagonal.colCollapse).app q)).symm
  · exact (Category.comp_id _).trans (Eq.trans (eG q) (Category.id_comp _).symm)

/-- **The levels in the resolved totals, over all labels.** -/
def levelsTotalFamily (n : SimplexCategory) :
    (levels Z).obj (op n) ⟶ resolvedTotalFamily Z n where
  app r := levelsReading Z r n
  naturality r r' f := NatTrans.ext (funext fun q ↦ by
    have h₁ : (((levels Z).obj (op n)).map f).app q ≫
        (((restrictObjectsι 2).app ((basePinned Z).obj r')).app (op n)).app q =
      (((restrictObjectsι 2).app ((basePinned Z).obj r)).app (op n)).app q ≫
        (((basePinned Z).map f).app (op n)).app q :=
      NatTrans.congr_app (NatTrans.congr_app
        ((restrictObjectsι 2).naturality ((basePinned Z).map f)) (op n)) q
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) ?_
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((basePinned_map_resolved Z f n q).trans
      (congrArg (· ≫ _) (Category.id_comp _).symm)))

/-- The rows at an end of a vertical edge, over all labels. -/
abbrev verEndRowsFamily (e : Fin 2) :
    levelFamily Z rowsConstant ⦋0⦌ ⦋1⦌ ⟶ levelFamily Z rowsConstant ⦋0⦌ ⦋0⦌ :=
  levelMoveFamily Z rowsConstant (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)

/-- **Extensions of the cells at the units**, natural in the label: a value of the rows, paths of
the rows of the vertical edges, the points, the squares and a transport of strict ends. -/
structure UnitExtensions where
  /-- The value of the rows. -/
  tail : levelFamily Z rowsConstant ⦋0⦌ ⦋0⦌ ⟶ stepFamily Z ⦋0⦌
  tail_cells : toRowsFamily Z ⦋0⦌ ⦋0⦌ ≫ tail = pointTailFamily Z
  /-- The paths of the rows of the vertical edges. -/
  path : levelFamily Z rowsConstant ⦋0⦌ ⦋1⦌ ⟶ pathFamily (stepFamily Z ⦋0⦌)
  path_eval : ∀ e, path ≫ pathFamilyEval _ e = verEndRowsFamily Z e ≫ tail
  path_cells : toRowsFamily Z ⦋0⦌ ⦋1⦌ ≫ path =
    rowsVertexFamily Z (p := sidePlace ⦋1⦌) (Codiagonal.rowCollapse.app (sidePlace ⦋0⦌)) ≫
      constPathFamily _
  /-- The points. -/
  point : resolvedLevelFamily Z ⦋0⦌ ⦋0⦌ ⟶ unitResolvedFamily Z
  point_cells : toResolvedLevelFamily Z ⦋0⦌ ⦋0⦌ ≫ point = unitPointFamily Z
  point_tail : point ≫ unitTailFamily Z = hoFamilySnd _ _ ≫ tail
  /-- The squares. -/
  square : chainsFamily (resolvedLevelFamily Z ⦋0⦌ ⦋1⦌) ⟶ unitResolvedFamily Z
  square_cells : chainsMap (toResolvedLevelFamily Z ⦋0⦌ ⦋1⦌) ≫ square = unitSquareFamily Z
  square_tail : square ≫ unitTailFamily Z =
    sndFamily _ ≫ hoFamilySnd _ _ ≫ verEndRowsFamily Z 0 ≫ tail
  /-- The transport of strict ends. -/
  transport : resolvedFamily (unitTailFamily Z) ⟶ unitResolvedFamily Z
  transport_cells : resolveFamily (unitTailFamily Z) ≫ transport = 𝟙 _
  transport_tail : transport ≫ unitTailFamily Z = hoFamilySnd _ _

variable {Z} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ' in
/-- The cells at the units form a fibrant family. -/
theorem isFibrantFamily_unitResolvedFamily : IsFibrantFamily (unitResolvedFamily Z) :=
  have h := isFibrantFamily_stepFamily hZ' ⦋0⦌
  isFibrantFamily_hoFamily _ _ (isFibrantFamily_stepFamily hZ' ⦋1⦌)
    (isFibrantFamily_tensor (isFibrantFamily_labelZero h) h) (isFibrantFamily_tensor h h)

include hZ' in
/-- Maps to the cells at the units extend with any strict end. -/
theorem exists_tailExtension {A B : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (i : A ⟶ B) (hi : ∀ j k, Mono ((i.app j).app k))
    (hw : ∀ j, Canon.IsLevelwiseWeakEquivalence (i.app j)) (u : A ⟶ unitResolvedFamily Z)
    (v : B ⟶ stepFamily Z ⦋0⦌) (hv : i ≫ v = u ≫ unitTailFamily Z) :
    ∃ r : B ⟶ unitResolvedFamily Z, i ≫ r = u ∧ r ≫ unitTailFamily Z = v := by
  have h := isFibrantFamily_stepFamily hZ' ⦋0⦌
  obtain ⟨w, hw'⟩ := (isFibrantFamily_labelZero h).exists_extension i hi hw
    (u ≫ hoFamilySnd _ _ ≫ fst _ _)
  obtain ⟨r, hr, hr'⟩ := (isFibrantFamily_stepFamily hZ' ⦋1⦌).exists_imageExtension
    (isFibrantFamily_tensor h h) (f := stepEndsFamily Z) (g := unitPairFamily Z) i hi hw u
    (lift w v) (CartesianMonoidalCategory.hom_ext _ _ (by simp [hw']) (by simp [hv]))
  exact ⟨r, hr, by rw [← Category.assoc, hr', CartesianMonoidalCategory.lift_snd]⟩

omit hZ hZ' in
/-- The cells inject into the resolved levels, over all labels. -/
theorem mono_toResolvedLevelFamily_app (a b : SimplexCategory) (r : SegalGamma)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    Mono (((toResolvedLevelFamily Z a b).app r).app q) :=
  have := mono_toResolvedValue (Z := Z) r a b
  inferInstanceAs (Mono ((toResolvedValue Z r a b).app q))

include hZ hZ' in
/-- The cells are equivalent to the resolved levels, over all labels. -/
theorem isWeakEquivalence_toResolvedLevelFamily (a b : SimplexCategory) (r : SegalGamma) :
    Canon.IsLevelwiseWeakEquivalence ((toResolvedLevelFamily Z a b).app r) := fun q ↦
  (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toResolvedValue r hZ hZ' a b q)

omit hZ hZ' in
/-- The prescribed strict end of the squares, at the cells. -/
theorem squareTail_cells (r : ℕ) {ρ : rowsValue Z r ⦋0⦌ ⦋0⦌ ⟶ stepCells Z r ⦋0⦌}
    (hρ : toRowsValue Z r ⦋0⦌ ⦋0⦌ ≫ ρ = pointTail Z r) :
    chainsInto ◁ toResolvedValue Z r ⦋0⦌ ⦋1⦌ ≫ snd _ _ ≫ resolvedImage _ ≫ verEndRows Z r 0 ≫ ρ =
      unitSquareCell Z r ≫ unitTail Z r := by
  rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
    ← Category.assoc (toResolvedValue Z r ⦋0⦌ ⦋1⦌), toResolvedValue_image, Category.assoc,
    toRowsValue_verEnd hρ, unitSquareCell_tail, sideTail,
    ← Category.assoc (sideEnd Z r 0), gridDecalageMove_placeProj, Category.assoc, sideRows_tail]

include hZ hZ' in
/-- **The extensions exist.** -/
theorem nonempty_unitExtensions : Nonempty (UnitExtensions Z) := by
  have hS := isFibrantFamily_stepFamily hZ' ⦋0⦌
  have mR : ∀ a b (r : SegalGamma) q, Mono (((toRowsFamily Z a b).app r).app q) := fun a b r q ↦
    have := mono_toRowsValue (Z := Z) r a b
    inferInstanceAs (Mono ((toRowsValue Z r a b).app q))
  have wR : ∀ a b (r : SegalGamma),
      Canon.IsLevelwiseWeakEquivalence ((toRowsFamily Z a b).app r) := fun a b r q ↦
    (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toRowsValue r a b q)
  obtain ⟨ρ, hρ⟩ := hS.exists_extension (toRowsFamily Z ⦋0⦌ ⦋0⦌) (mR _ _) (wR _ _)
    (pointTailFamily Z)
  have hρ' : ∀ r : ℕ, toRowsValue Z r ⦋0⦌ ⦋0⦌ ≫ ρ.app r = pointTail Z r := fun r ↦
    NatTrans.congr_app hρ r
  obtain ⟨Q, hQ, he⟩ := exists_familyPaths_extension hS (toRowsFamily Z ⦋0⦌ ⦋1⦌) (mR _ _) (wR _ _)
    (rowsVertexFamily Z (p := sidePlace ⦋1⦌) (Codiagonal.rowCollapse.app (sidePlace ⦋0⦌)) ≫
      constPathFamily _) (fun e ↦ verEndRowsFamily Z e ≫ ρ) fun e ↦ by
        rw [Category.assoc, constPathFamily_eval, Category.comp_id]
        exact NatTrans.ext (funext fun r ↦ (toRowsValue_verEnd (hρ' r) e).symm)
  obtain ⟨φ, hφ, hφ'⟩ := exists_tailExtension hZ' (toResolvedLevelFamily Z ⦋0⦌ ⦋0⦌)
    (mono_toResolvedLevelFamily_app _ _) (isWeakEquivalence_toResolvedLevelFamily hZ hZ' _ _)
    (unitPointFamily Z) (hoFamilySnd _ _ ≫ ρ) (NatTrans.ext (funext fun r ↦
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ρ.app r)
        (toResolvedValue_image Z r ⦋0⦌ ⦋0⦌)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (hρ' r)).trans (unitPointCell_tail Z r).symm)))))
  obtain ⟨v, hv, hv'⟩ := exists_tailExtension hZ'
    (chainsMap (toResolvedLevelFamily Z ⦋0⦌ ⦋1⦌))
    (fun j q ↦ by
      have := mono_toResolvedLevelFamily_app (Z := Z) ⦋0⦌ ⦋1⦌ j q
      change Mono (chainsInto.obj q ◁ ((toResolvedLevelFamily Z ⦋0⦌ ⦋1⦌).app j).app q)
      exact ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _ (by simpa using w =≫ fst _ _)
        ((cancel_mono (((toResolvedLevelFamily Z ⦋0⦌ ⦋1⦌).app j).app q)).1
          (by simpa using w =≫ snd _ _))⟩)
    (fun j q ↦ (isWeakEquivalence_toResolvedLevelFamily hZ hZ' ⦋0⦌ ⦋1⦌ j q).whiskerLeft _)
    (unitSquareFamily Z) (sndFamily _ ≫ hoFamilySnd _ _ ≫ verEndRowsFamily Z 0 ≫ ρ)
    (NatTrans.ext (funext fun r ↦ squareTail_cells r (hρ' r)))
  obtain ⟨τ, hτ, hτ'⟩ := exists_tailExtension hZ' (resolveFamily (unitTailFamily Z))
    (mono_resolveFamily_app _)
    (isWeakEquivalence_resolveFamily (isFibrantFamily_unitResolvedFamily hZ') hS) (𝟙 _)
    (hoFamilySnd _ _) ((hoFamilyMk_snd _ _).trans (Category.id_comp _).symm)
  exact ⟨⟨ρ, hρ, Q, he, hQ, φ, hφ, hφ', v, hv, hv', τ, hτ, hτ'⟩⟩

end FusionFieldTheory.CosliceTwo
