import Canon.Lemmas.CobordismSingularities.LoopingLink
import Canon.Lemmas.HigherCat.GammaSmashLeftUnit
import Canon.Lemmas.HigherCat.LoopToRelNatural
import Canon.Lemmas.HigherCat.LoopGammaMonoidal
import Canon.Lemmas.HigherCat.LoopingCompletion
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.HigherCat.GammaComplete

/-!
# The maps out of looped cells as a looping of Γ-objects

For a functor `C` out of Segal's category `Γ`, the coherent maps out of the looped cells into
`⟨j⟩ ↦ C(⟨j⟩ ∧ ⟨m⟩)` form a functor of `⟨m⟩` out of `Γ`, `loopingCells C`.  The comparisons with
the closed cells are natural, so this functor and the looping of `C` at its unit map to one
functor out of `Γ` by levelwise weak equivalences, and for a symmetric monoidal complete `C` it is
symmetric monoidal complete.

## Main results

* `CobordismSingularities.LoopingLink.isWeakEquivalence_toRelCells_app`,
  `CobordismSingularities.LoopingLink.isWeakEquivalence_ofLoopGamma_app`: the two equivalences.
* `CobordismSingularities.LoopingLink.isSymmetricMonoidalComplete_loopingCells`: the looping is
  symmetric monoidal complete.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace CobordismSingularities.LoopingLink

variable {N : ℕ} {C C' C'' : SegalGamma ⥤ NUpleSimplicialSpace.{u} N}

/-- A map of targets as a map of diagrams on labels and multi-indices. -/
abbrev diagramMap (β : C ⟶ C') : diagram C ⟶ diagram C' := Functor.uncurry.map β

/-- The map of maps out of the looped cells given by a map of targets. -/
def cellMapsMap (β : C ⟶ C') (j : ℕ) {M : ℕ} (h : M + j = N) :
    cellMaps C j h ⟶ cellMaps C' j h where
  app _ := coherentNat.postcomp _ (diagramMap β)
  naturality _ _ _ := (coherentNat.precomp_postcomp _ _).symm

/-- The map of maps out of the cells at `⟨0⟩` given by a map of targets. -/
def zeroMapsMap (β : C ⟶ C') (j : ℕ) {M : ℕ} (h : M + j = N) :
    zeroMaps C j h ⟶ zeroMaps C' j h :=
  Functor.whiskerLeft (slot j h).op (Functor.whiskerLeft
    (CategoryTheory.Prod.sectR (C := SegalGamma) (0 : ℕ) (Fin N → SimplexCategory)ᵒᵖ)
    (cobar.map (diagramMap β)))

/-- The maps at `⟨0⟩` are natural in the target. -/
theorem unitMaps_cellMapsMap (β : C ⟶ C') (j : ℕ) {M : ℕ} (h : M + j = N) :
    unitMaps C j h ≫ cellMapsMap β j h = zeroMapsMap β j h ≫ unitMaps C' j h :=
  NatTrans.ext (funext fun _ => (coherentNat.precomp_postcomp _ _).symm)

/-- One step is natural in the target. -/
theorem stepMap_relHomMap (β : C ⟶ C') {M j : ℕ} (h : M + (j + 1) = N) :
    stepMap C h ≫ relHomMap (zeroMapsMap β j (stepEq h)) (cellMapsMap β j (stepEq h))
        (unitMaps_cellMapsMap β j _) =
      cellMapsMap β (j + 1) h ≫ stepMap C' h := by
  have he : ∀ v : Fin 2, unitEndNat C h v ≫
      (curryMap (zeroMapsMap β j (stepEq h))).app (op ⦋0⦌) =
        cellMapsMap β (j + 1) h ≫ unitEndNat C' h v := fun v =>
    NatTrans.ext (funext fun K => (coherentNat.precomp_postcomp
      (Functor.whiskerRight (unitEnd h v K.unop) discrete) (diagramMap β)).symm)
  have hp : lift (unitEndNat C h 0) (unitEndNat C h 1) ≫
      ((curryMap (zeroMapsMap β j (stepEq h))).app (op ⦋0⦌) ⊗ₘ
        (curryMap (zeroMapsMap β j (stepEq h))).app (op ⦋0⦌)) =
        cellMapsMap β (j + 1) h ≫ lift (unitEndNat C' h 0) (unitEndNat C' h 1) := by
    rw [lift_map, comp_lift, he, he]
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app]
  dsimp only [stepMap, relHomMap, hoPullbackFunctor.map, hoPullbackFunctor.lift]
  erw [hoPullback.lift_map, hoPullback.comp_lift]
  apply hoPullback.lift_congr
  · exact (coherentNat.precomp_postcomp (Functor.whiskerRight (glueMap h K.unop) discrete)
      (diagramMap β)).symm
  · exact NatTrans.congr_app hp K

/-- The comparison is natural in the target. -/
theorem toRel_relLoopingMap (β : C ⟶ C') :
    ∀ (k j : ℕ) {n : ℕ} (h : n + k + j = N) (j' : ℕ) (h' : n + j' = N) (hj : j + k = j'),
      toRel C k j h j' h' hj ≫ relLoopingMap k (zeroMapsMap β j h) (cellMapsMap β j h)
          (unitMaps_cellMapsMap β j h) =
        cellMapsMap β j' h' ≫ toRel C' k j h j' h' hj
  | 0, j, n, h, j', h', hj => by
    subst hj
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | k + 1, j, n, h, j', h', hj => by
    have ih := toRel_relLoopingMap β k (j + 1) (n := n) (by omega) j' h' (by omega)
    have h₁ : n + k + (j + 1) = N := by omega
    have sq : stepMap C h₁ ≫ relHomMap (zeroMapsMap β j (stepEq h₁))
        (cellMapsMap β j (stepEq h₁)) (unitMaps_cellMapsMap β j _) =
          cellMapsMap β (j + 1) h₁ ≫ stepMap C' h₁ := stepMap_relHomMap β h₁
    have hs : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{u} N,
        unitMaps D (j + 1) h₁ ≫ stepMap D h₁ = 𝟙 _ ≫ relUnit (unitMaps D j (stepEq h₁)) :=
      fun D => (unitMaps_stepMap D h₁).trans (Category.id_comp _).symm
    have hr := relUnit_comp_relHomMap (zeroMapsMap β j (stepEq h₁))
      (cellMapsMap β j (stepEq h₁)) (unitMaps_cellMapsMap β j _)
    have w : unitMaps C (j + 1) h₁ ≫ stepMap C h₁ ≫ relHomMap _ _ (unitMaps_cellMapsMap β j _) =
        (𝟙 _ ≫ (curryMap (zeroMapsMap β j (stepEq h₁))).app (op ⦋1⦌)) ≫
          relUnit (unitMaps C' j (stepEq h₁)) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hs C)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hr).trans (Category.assoc _ _ _).symm)))
    have w' : unitMaps C (j + 1) h₁ ≫ cellMapsMap β (j + 1) h₁ ≫ stepMap C' h₁ =
        (zeroMapsMap β (j + 1) h₁ ≫ 𝟙 _) ≫ relUnit (unitMaps C' j (stepEq h₁)) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (unitMaps_cellMapsMap β _ _)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hs C')).trans
          (Category.assoc _ _ _).symm)))
    have e : relLoopingMap k (𝟙 _) (stepMap C h₁) (hs C) ≫
        relLoopingMap k _ _ hr =
      relLoopingMap k (zeroMapsMap β (j + 1) h₁) (cellMapsMap β (j + 1) h₁)
          (unitMaps_cellMapsMap β (j + 1) h₁) ≫ relLoopingMap k (𝟙 _) (stepMap C' h₁) (hs C') :=
      ((relLoopingMap_comp k _ _ _ _ _ _ w).symm.trans
        (relLoopingMap_congr k w ((Category.id_comp _).trans (Category.comp_id _).symm) sq)).trans
        (relLoopingMap_comp k _ _ _ _ _ _ w')
    refine (Category.assoc _ _ _).trans ((congrArg (toRel C k (j + 1) h₁ j' h' (by omega) ≫ ·)
      e).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ih).trans (Category.assoc _ _ _))

/-! ### Functoriality in the target -/

/-- The identity of the target induces the identity. -/
theorem cellMapsMap_id (j : ℕ) {M : ℕ} (h : M + j = N) :
    cellMapsMap (𝟙 C) j h = 𝟙 (cellMaps C j h) := by
  ext K : 2
  show coherentNat.postcomp _ (Functor.uncurry.map (𝟙 C)) = _
  rw [CategoryTheory.Functor.map_id]
  exact coherentNat.postcomp_id _ _

/-- Maps of targets induce composable maps. -/
theorem cellMapsMap_comp (β : C ⟶ C') (γ : C' ⟶ C'') (j : ℕ) {M : ℕ} (h : M + j = N) :
    cellMapsMap (β ≫ γ) j h = cellMapsMap β j h ≫ cellMapsMap γ j h := by
  ext K : 2
  show coherentNat.postcomp _ (Functor.uncurry.map (β ≫ γ)) = _
  rw [Functor.map_comp]
  exact coherentNat.postcomp_comp _ _ _

/-- The identity of the target induces the identity at `⟨0⟩`. -/
theorem zeroMapsMap_id (j : ℕ) {M : ℕ} (h : M + j = N) :
    zeroMapsMap (𝟙 C) j h = 𝟙 (zeroMaps C j h) := by
  ext K : 2
  show (cobar.map (Functor.uncurry.map (𝟙 C))).app _ = _
  rw [CategoryTheory.Functor.map_id, cobar.map_id]
  rfl

/-- Maps of targets induce composable maps at `⟨0⟩`. -/
theorem zeroMapsMap_comp (β : C ⟶ C') (γ : C' ⟶ C'') (j : ℕ) {M : ℕ} (h : M + j = N) :
    zeroMapsMap (β ≫ γ) j h = zeroMapsMap β j h ≫ zeroMapsMap γ j h := by
  ext K : 2
  show (cobar.map (Functor.uncurry.map (β ≫ γ))).app _ = _
  rw [Functor.map_comp, cobar.map_comp]
  rfl

/-! ### The looping of the whole object -/

section Gamma

variable {n k : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))

/-- The functor `⟨j⟩ ↦ A(⟨j⟩ ∧ ⟨m⟩)`. -/
abbrev smashed (m : SegalGamma) : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k) :=
  SegalGamma.smashRight.obj m ⋙ A

/-- The map `⟨j⟩ ∧ g` of these functors. -/
abbrev smashedMap {m m' : SegalGamma} (g : m ⟶ m') : smashed A m ⟶ smashed A m' :=
  Functor.whiskerRight (SegalGamma.smashRight.map g) A

variable (k) in
/-- The coherent maps out of the looped cells, as a functor out of Segal's category. -/
def loopingCells : SegalGamma ⥤ NUpleSimplicialSpace.{u} n where
  obj m := cellMaps (smashed A m) k rfl
  map g := cellMapsMap (smashedMap A g) k rfl
  map_id m := by
    rw [← cellMapsMap_id (C := smashed A m)]
    exact congrArg (cellMapsMap · k rfl) (by simp [smashedMap])
  map_comp g g' := by
    rw [← cellMapsMap_comp]
    exact congrArg (cellMapsMap · k rfl) (by simp [smashedMap])

variable (k) in
/-- The closed cells of the maps out of the cells, as a functor out of Segal's category. -/
def relCells : SegalGamma ⥤ NUpleSimplicialSpace.{u} n where
  obj m := relLooping k (unitMaps (smashed A m) 0 (rfl : n + k + 0 = n + k))
  map g := relLoopingMap k (zeroMapsMap (smashedMap A g) 0 rfl) (cellMapsMap (smashedMap A g) 0 rfl)
    (unitMaps_cellMapsMap _ 0 rfl)
  map_id m := by
    refine Eq.trans ?_ (relLoopingMap_id k _ (by rw [Category.id_comp, Category.comp_id]))
    have e : smashedMap A (𝟙 m) = 𝟙 _ := by simp [smashedMap]
    exact relLoopingMap_congr k _ (by rw [e, zeroMapsMap_id]) (by rw [e, cellMapsMap_id])
  map_comp {a b c} g g' := by
    have e : smashedMap A (g ≫ g') = smashedMap A g ≫ smashedMap A g' := by simp [smashedMap]
    have w : unitMaps (smashed A a) 0 (rfl : n + k + 0 = n + k) ≫
        cellMapsMap (smashedMap A g) 0 rfl ≫ cellMapsMap (smashedMap A g') 0 rfl =
          (zeroMapsMap (smashedMap A g) 0 rfl ≫ zeroMapsMap (smashedMap A g') 0 rfl) ≫
            unitMaps (smashed A c) 0 rfl := by
      rw [← zeroMapsMap_comp, ← cellMapsMap_comp]
      exact unitMaps_cellMapsMap _ 0 rfl
    refine Eq.trans ?_ (relLoopingMap_comp k _ _ _ _ _ _ w)
    exact relLoopingMap_congr k _ (by rw [e, zeroMapsMap_comp]) (by rw [e, cellMapsMap_comp])

/-- From the maps out of the looped cells to the closed cells. -/
def toRelCells : loopingCells k A ⟶ relCells k A where
  app m := toRel (smashed A m) k 0 rfl k rfl (Nat.zero_add k)
  naturality _ _ g := (toRel_relLoopingMap (smashedMap A g) k 0 rfl k rfl (Nat.zero_add k)).symm

/-- The sections at `⟨0⟩` are natural. -/
theorem zeroSection_zeroMapsMap {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
    (β : B ⟶ B') : zeroSection B ≫ zeroMapsMap β 0 rfl = β.app (0 : ℕ) ≫ zeroSection B' := by
  ext K : 2
  exact NatTrans.congr_app (cobar.unit_map (diagramMap β)) (((0 : ℕ), K) : Ix (n + k))

/-- The sections at `⟨1⟩` are natural. -/
theorem cellSection_cellMapsMap {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
    (β : B ⟶ B') : cellSection B ≫ cellMapsMap β 0 rfl = β.app (1 : ℕ) ≫ cellSection B' := by
  ext K : 2
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (coherentNat.precomp_postcomp _ _).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ _)
    (NatTrans.congr_app (cobar.unit_map (diagramMap β)) (((1 : ℕ), K) : Ix (n + k)))

/-- The closed cells of a functor, as those of the maps out of the cells. -/
def sectionCells (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) :
    closedCells k B ⟶ relLooping k (unitMaps B 0 (rfl : n + k + 0 = n + k)) :=
  relLoopingMap k (zeroSection B) (cellSection B) (unitHom_cellSection B)

/-- This comparison is natural. -/
theorem closedCellsMap_sectionCells {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
    (β : B ⟶ B') : closedCellsMap k β ≫ sectionCells B' =
      sectionCells B ≫ relLoopingMap k (zeroMapsMap β 0 rfl) (cellMapsMap β 0 rfl)
        (unitMaps_cellMapsMap β 0 rfl) := by
  have w : B.map (SegalGamma.unitHom (1 : ℕ)) ≫ β.app (1 : ℕ) ≫ cellSection B' =
      (β.app (0 : ℕ) ≫ zeroSection B') ≫ unitMaps B' 0 rfl := by
    rw [← Category.assoc, β.naturality, Category.assoc, unitHom_cellSection, Category.assoc]
  have w' : B.map (SegalGamma.unitHom (1 : ℕ)) ≫ cellSection B ≫ cellMapsMap β 0 rfl =
      (zeroSection B ≫ zeroMapsMap β 0 rfl) ≫ unitMaps B' 0 rfl := by
    rw [← Category.assoc, unitHom_cellSection, Category.assoc, unitMaps_cellMapsMap, Category.assoc]
  exact ((relLoopingMap_comp k _ _ _ _ _ _ w).symm.trans (relLoopingMap_congr k w
    (zeroSection_zeroMapsMap β).symm (cellSection_cellMapsMap β).symm)).trans
      (relLoopingMap_comp k _ _ _ _ _ _ w')

/-- The base of the smashed functor at `⟨1⟩` is the image of that of `⟨m⟩`. -/
theorem objMap_inv_gammaBase (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma) :
    objMap (A.map (SegalGamma.oneSmashRightIso.inv.app m)) (gammaBase A e m) =
      gammaBase (smashed A m) (gammaBase A e _) (1 : ℕ) :=
  (objMap_map_gammaBase A e _).trans (objMap_map_gammaBase A e _).symm

/-- From the looping at the unit to the closed cells. -/
def ofLoopGamma (e : (A.obj (0 : ℕ)).Obj) : loopGamma k A e ⟶ relCells k A where
  app m := iteratedLoopingMap k (A.map (SegalGamma.oneSmashRightIso.inv.app m))
      (objMap_inv_gammaBase A e m) ≫
    closedCells.ofLoop k (smashed A m) (gammaBase A e _) ≫ sectionCells (smashed A m)
  naturality m m' g := by
    have he : objMap ((smashedMap A g).app (0 : ℕ)) (gammaBase A e _) = gammaBase A e _ :=
      objMap_map_gammaBase A e _
    have h₁ := objMap_app_gammaBase_of_eq (smashedMap A g) he (1 : ℕ)
    have h₂ := objMap_map_gammaBase A e g
    have hi := objMap_inv_gammaBase A e
    have e₁ : A.map g ≫ A.map (SegalGamma.oneSmashRightIso.inv.app m') =
        A.map (SegalGamma.oneSmashRightIso.inv.app m) ≫ (smashedMap A g).app (1 : ℕ) :=
      (A.map_comp _ _).symm.trans ((congrArg A.map
        (SegalGamma.oneSmashRightIso.inv.naturality g)).trans (A.map_comp _ _))
    have w : objMap (A.map g ≫ A.map (SegalGamma.oneSmashRightIso.inv.app m'))
        (gammaBase A e m) = gammaBase (smashed A m') (gammaBase A e _) (1 : ℕ) :=
      (congrArg (objMap (A.map (SegalGamma.oneSmashRightIso.inv.app m'))) h₂).trans (hi m')
    have w' : objMap (A.map (SegalGamma.oneSmashRightIso.inv.app m) ≫
        (smashedMap A g).app (1 : ℕ)) (gammaBase A e m) =
          gammaBase (smashed A m') (gammaBase A e _) (1 : ℕ) :=
      (congrArg (objMap ((smashedMap A g).app (1 : ℕ))) (hi m)).trans h₁
    have hs : iteratedLoopingMap k (A.map g) h₂ ≫ iteratedLoopingMap k _ (hi m') =
        iteratedLoopingMap k _ (hi m) ≫ iteratedLoopingMap k _ h₁ :=
      (iteratedLoopingMap_comp k _ _ h₂ (hi m') w).symm.trans
        ((iteratedLoopingMap_congr k e₁ w w').trans (iteratedLoopingMap_comp k _ _ (hi m) h₁ w'))
    calc iteratedLoopingMap k (A.map g) h₂ ≫ iteratedLoopingMap k _ (hi m') ≫
          closedCells.ofLoop k (smashed A m') _ ≫ sectionCells (smashed A m')
        = iteratedLoopingMap k _ (hi m) ≫ (iteratedLoopingMap k _ h₁ ≫
            closedCells.ofLoop k (smashed A m') _) ≫ sectionCells (smashed A m') := by
          rw [← Category.assoc, hs]; simp only [Category.assoc]
      _ = iteratedLoopingMap k _ (hi m) ≫ (closedCells.ofLoop k (smashed A m) _ ≫
            closedCellsMap k (smashedMap A g)) ≫ sectionCells (smashed A m') := by
          rw [closedCells.ofLoop_comp_closedCellsMap k (smashedMap A g) he]
      _ = _ := by
          rw [Category.assoc, closedCellsMap_sectionCells, ← Category.assoc, ← Category.assoc]
          rfl

variable (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))

include kA in
/-- The levels of the maps out of the looped cells are Kan complexes. -/
theorem kanComplex_loopingCells (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((loopingCells k A).obj m).obj K) :=
  kanComplex_cellMaps (smashed A m) (fun _ _ => kA _ _) k rfl K

include kA in
/-- The levels of the closed cells are Kan complexes. -/
theorem kanComplex_relCells (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((relCells k A).obj m).obj K) :=
  kanComplex_relLooping_obj k _ (kanComplex_zeroMaps (smashed A m) (fun _ _ => kA _ _) 0 rfl)
    (kanComplex_cellMaps (smashed A m) (fun _ _ => kA _ _) 0 rfl) K

include kA in
/-- **The maps out of the looped cells are the closed cells**, naturally in `⟨m⟩`. -/
theorem isWeakEquivalence_toRelCells_app (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((toRelCells A).app m).app K) :=
  isWeakEquivalence_toRel_app (smashed A m) (fun _ _ => kA _ _) k 0 rfl k rfl (Nat.zero_add k) K

include kA in
/-- **The looping at the unit is the closed cells**, naturally in `⟨m⟩`. -/
theorem isWeakEquivalence_ofLoopGamma_app
    (cA : ∀ K, HigherCat.IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj K)))
    (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((ofLoopGamma A e).app m).app K) := by
  have h0 : (SegalGamma.smashRight.obj m).obj (0 : ℕ) = (0 : ℕ) := Nat.zero_mul m
  have c₀ : ∀ M, HigherCat.IsWeakEquivalence (toUnit (((smashed A m).obj (0 : ℕ)).obj M)) := by
    intro M
    show HigherCat.IsWeakEquivalence (toUnit ((A.obj _).obj M))
    rw [h0]
    exact cA M
  have hi : ∀ M, HigherCat.IsWeakEquivalence
      ((A.map (SegalGamma.oneSmashRightIso.inv.app m)).app M) := fun M =>
    isWeakEquivalence_of_isIso _
  refine (isWeakEquivalence_iteratedLoopingMap_app k _ _ (kA _) (kA _) hi K).comp
    ((closedCells.isWeakEquivalence_ofLoop_app k (smashed A m) _ (fun _ _ => kA _ _) c₀ K).comp ?_)
  exact isWeakEquivalence_relLoopingMap_app k (zeroSection (smashed A m))
    (cellSection (smashed A m)) (unitHom_cellSection _) (fun _ => kA _ _) (fun _ => kA _ _)
    (kanComplex_zeroMaps (smashed A m) (fun _ _ => kA _ _) 0 rfl)
    (kanComplex_cellMaps (smashed A m) (fun _ _ => kA _ _) 0 rfl)
    (fun M => cobar.isWeakEquivalence_unit_app (diagram (smashed A m)) _)
    (isWeakEquivalence_cellSection_app (smashed A m)) K

/-- The Segal maps pass along levelwise weak equivalences of functors out of `Γ` with Kan levels,
in both directions. -/
theorem isWeakEquivalence_segal_iff {X Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (φ : X ⟶ Y)
    (hφ : ∀ m K, HigherCat.IsWeakEquivalence ((φ.app m).app K))
    (kX : ∀ m K, SSet.KanComplex ((X.obj m).obj K))
    (kY : ∀ m K, SSet.KanComplex ((Y.obj m).obj K)) (m : ℕ)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence
        (Pi.lift fun β : Fin m => (X.map (SegalGamma.segalMorphism m β)).app K) ↔
      HigherCat.IsWeakEquivalence
        (Pi.lift fun β : Fin m => (Y.map (SegalGamma.segalMorphism m β)).app K) := by
  have := fun _ : Fin m => kX (1 : ℕ) K
  have := fun _ : Fin m => kY (1 : ℕ) K
  have hp : HigherCat.IsWeakEquivalence
      (Limits.Pi.map fun _ : Fin m => (φ.app (1 : ℕ)).app K) :=
    isWeakEquivalence_pi_map fun _ => hφ _ K
  have sq : (Pi.lift fun β : Fin m => (X.map (SegalGamma.segalMorphism m β)).app K) ≫
      (Limits.Pi.map fun _ : Fin m => (φ.app (1 : ℕ)).app K) =
      (φ.app (m : SegalGamma)).app K ≫
        Pi.lift fun β : Fin m => (Y.map (SegalGamma.segalMorphism m β)).app K := by
    refine Limits.Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_π, ← Category.assoc, Pi.lift_π]
    exact NatTrans.congr_app (φ.naturality (SegalGamma.segalMorphism m β)) K
  exact ⟨fun h => IsWeakEquivalence.of_comp_left (hφ _ K) (sq ▸ h.comp hp),
    fun h => IsWeakEquivalence.of_comp_right hp (sq.symm ▸ (hφ _ K).comp h)⟩

/-- **The looping of a whole symmetric monoidal complete Segal space.**  The maps out of the
looped cells form a symmetric monoidal complete n-fold Segal space. -/
theorem isSymmetricMonoidalComplete_loopingCells (hA : IsSymmetricMonoidalComplete A)
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) (e : (A.obj (0 : ℕ)).Obj) :
    IsSymmetricMonoidalComplete (loopingCells k A) := by
  have cA := hA.1.isWeakEquivalence_toUnit_obj_zero
  have ha := isWeakEquivalence_toRelCells_app A kA
  have hb := isWeakEquivalence_ofLoopGamma_app A kA cA e
  have kB := fun m => kanComplex_iteratedLooping_obj k (x := gammaBase A e m) (kA m)
  have hC : ∀ m, IsCompleteNFoldSegal ((loopingCells k A).obj m) := fun m =>
    (isCompleteNFoldSegal_iff_of_isWeakEquivalence ((toRelCells A).app m) (ha m)
      (kanComplex_loopingCells A kA m) (kanComplex_relCells A kA m)).2
      ((isCompleteNFoldSegal_iff_of_isWeakEquivalence ((ofLoopGamma A e).app m) (hb m)
        (kB m) (kanComplex_relCells A kA m)).1 ((hA.2 m).iteratedLooping k _))
  exact ⟨⟨fun m => (hC m).1, fun m K =>
    (isWeakEquivalence_segal_iff (toRelCells A) ha (kanComplex_loopingCells A kA)
      (kanComplex_relCells A kA) m K).2
      ((isWeakEquivalence_segal_iff (ofLoopGamma A e) hb kB (kanComplex_relCells A kA) m K).1
        ((hA.1.loopGamma e).2 m K))⟩, hC⟩

end Gamma

end CobordismSingularities.LoopingLink
