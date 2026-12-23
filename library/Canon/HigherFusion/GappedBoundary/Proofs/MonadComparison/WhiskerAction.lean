import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.AdjunctionReading
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.MovedAction
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.MovingModuleMap
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.CounitEdge
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.ExactSplitting
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.LegReading

/-!
# Whiskering by the left adjoint followed by the action

For the right module of a strict adjunction, whiskering by the module followed by its action is an
equivalence of the homotopy categories of 2-morphisms, read in the homotopy bicategory as
whiskering followed by the action there.

## Main results

* `HigherFusion.exists_equivalence_whisker_action`
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading
open HigherFusion.SplitColimits (readIso₃ imageCell)
open HigherFusion.AdjunctionCells
open scoped Bicategory

noncomputable section

namespace HigherFusion

/-- An automorphism followed by a comparison conjugates away. -/
theorem inv_comp_whisker_eq {B : Type*} [Bicategory B] {a b : B} {o t : a ⟶ a} {l d : a ⟶ b}
    (r : l ≅ o ≫ l) (j : o ≅ 𝟙 a) (i : d ≅ t ≫ l) (φ : o ⟶ t) (θ : d ⟶ l) :
    (r ≪≫ Bicategory.whiskerRightIso j l ≪≫ λ_ l).inv ≫ (r.hom ≫ φ ▷ l ≫ i.inv) ≫ θ =
      (λ_ l).inv ≫ (j.inv ≫ φ) ▷ l ≫ i.inv ≫ θ := by
  simp only [Iso.trans_inv, Bicategory.whiskerRightIso_inv, Category.assoc,
    Iso.inv_hom_id_assoc, Bicategory.comp_whiskerRight]

/-- An equivalence by whiskering and composition, read through a frame as whiskering followed by
the action. -/
theorem CompSpan.Frame.exists_equivalence_action {m : ℕ} {A D : NUpleSimplicialSpace.{0} (m + 2)}
    {K : Type*} [Bicategory K] {a b : K} {s : CompSpan A D D} {FA : hoCat A ⥤ (a ⟶ a)}
    {FD : hoCat D ⥤ (a ⟶ b)} (F : s.Frame FA FD FD) (hD : IsCompleteNFoldSegal D) [FD.Full]
    [FD.Faithful] {o t : A.Obj} {l d : D.Obj} (τ : s.Point o l l) (σ : s.Point t l d)
    (act : (D.homSpace d l).Obj)
    (h : (s.swap.whiskerFst τ.swap σ.swap (hoCat.mk (D.idHom l)) ⋙
      compRight hD l (hoCat.mk act)).IsEquivalence)
    (j : FA.obj (hoCat.mk o) ≅ 𝟙 a) :
    ∃ E : hoCat (A.homSpace o t) ⥤ hoCat (D.homSpace l l), E.IsEquivalence ∧
      ∀ q : (A.homSpace o t).Obj, FD.map (hoCat.homMk (E.obj (hoCat.mk q)).as) =
        (λ_ (FD.obj (hoCat.mk l))).inv ≫ (j.inv ≫ FA.map (hoCat.homMk q)) ▷ _ ≫
          (F.iso σ).inv ≫ FD.map (hoCat.homMk act) := by
  let κ := F.iso τ ≪≫ Bicategory.whiskerRightIso j _ ≪≫ λ_ _
  obtain ⟨k, hk⟩ := FD.map_surjective κ.inv
  obtain ⟨g, hg⟩ := hoCat.exists_homMk_eq hD.1.isSegalSpace_zeroSlice k
  have hL : (Prod.sectR (hoCat.mk g) (hoCat (D.homSpace l l)) ⋙
      compFunctor hD l l l).IsEquivalence := by
    have : IsIso (FD.map k) := hk ▸ inferInstance
    have : IsIso k := isIso_of_reflects_iso k FD
    have : IsIso (hoCat.homMk g) := hg ▸ this
    exact isEquivalence_compLeft hD g
  refine ⟨_, @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h hL, fun q => ?_⟩
  obtain ⟨I⟩ := nonempty_comp_swap s τ σ
  have hI : hoCat.homMk ((s.swap.whiskerFst τ.swap σ.swap (hoCat.mk (D.idHom l))).obj
      (hoCat.mk q)).as =
      hoCat.homMk ((s.comp τ σ).obj (hoCat.mk q, hoCat.mk (D.idHom l))).as :=
    homMk_eq_of_iso hD (I.app (hoCat.mk (D.idHom l), hoCat.mk q))
  have hid : FD.map (hoCat.homMk (hoCat.mk (D.idHom l)).as) = 𝟙 _ :=
    (congrArg _ (hoCat.homMk_idHom l)).trans (FD.map_id _)
  simp only [Functor.comp_obj, CategoryTheory.Prod.sectR_obj, CategoryTheory.Prod.sectL_obj,
    homMk_compFunctor_obj, Functor.map_comp, hI, F.map_comp, hid, Bicategory.whiskerLeft_id,
    Category.comp_id]
  rw [show hoCat.homMk (hoCat.mk g).as = hoCat.homMk g from rfl, hg, hk]
  exact inv_comp_whisker_eq (F.iso τ) j (F.iso σ) _ _

/-- The comparisons at the witnesses, as a frame of the reading. -/
abbrev readFrame {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)
    (x y z : X.Obj) : (arrowSpan hX x y z).Frame (readHom hX (𝟙 X) x y) (readHom hX (𝟙 X) y z)
      (readHom hX (𝟙 X) x z) :=
  CompSpan.Frame.ofNatural (fun τ => readIso hX (𝟙 X) τ.pt τ.fst_eq τ.snd_eq τ.third_eq)
    fun τ τ' u => readHom_map_named hX (𝟙 X) τ.fst_eq τ.snd_eq τ.third_eq τ'.fst_eq τ'.snd_eq
      τ'.third_eq u

/-- The equivalence at the images of two witnesses of a triangle-read adjunction. -/
theorem exists_equivalence_whisker_read {n : ℕ} {X S : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (ρ : S ⟶ X) {x z : S.Obj}
    {l v : (S.homSpace x z).Obj} {g : (S.homSpace z x).Obj} {t : (S.homSpace x x).Obj}
    {w w' : (S.compSpace x x z).Obj} (wa : objMap (S.compFirst x x z) w = t)
    (wb : objMap (S.compSecond x x z) w = l) (wd : objMap (S.compComposite x x z) w = v)
    (ua : objMap (S.compFirst x x z) w' = S.idHom x)
    (ub : objMap (S.compSecond x x z) w' = l) (ud : objMap (S.compComposite x x z) w' = l)
    {act : ((S.homSpace x z).homSpace v l).Obj}
    (adj : Bicategory.Adjunction ((readHom hX ρ x z).obj (hoCat.mk l))
      ((readHom hX ρ z x).obj (hoCat.mk g)))
    (ψ : (readHom hX ρ x x).obj (hoCat.mk t) ≅
      (readHom hX ρ x z).obj (hoCat.mk l) ≫ (readHom hX ρ z x).obj (hoCat.mk g))
    (h : (readHom hX ρ x z).map (hoCat.homMk act) = (readIso hX ρ w wa wb wd).hom ≫
      ψ.hom ▷ (readHom hX ρ x z).obj (hoCat.mk l) ≫ (α_ _ _ _).hom ≫
        (readHom hX ρ x z).obj (hoCat.mk l) ◁ adj.counit ≫ (ρ_ _).hom)
    (hread : (readHom hX (𝟙 X) (objMap ρ x) (objMap ρ z)).Full ∧
      (readHom hX (𝟙 X) (objMap ρ x) (objMap ρ z)).Faithful)
    (fa : objMap (X.compFirst (objMap ρ x) (objMap ρ x) (objMap ρ z))
      (objMap (compSpaceMap ρ x x z) w) = objMap (homSpaceMap ρ x x) t)
    (fb : objMap (X.compSecond (objMap ρ x) (objMap ρ x) (objMap ρ z))
      (objMap (compSpaceMap ρ x x z) w) = objMap (homSpaceMap ρ x z) l)
    (fd : objMap (X.compComposite (objMap ρ x) (objMap ρ x) (objMap ρ z))
      (objMap (compSpaceMap ρ x x z) w) = objMap (homSpaceMap ρ x z) v)
    (j : (readHom hX (𝟙 X) (objMap ρ x) (objMap ρ x)).obj
      (hoCat.mk (X.idHom (objMap ρ x))) ≅ 𝟙 _) :
    ∃ F : hoCat ((X.homSpace (objMap ρ x) (objMap ρ x)).homSpace (X.idHom (objMap ρ x))
        (objMap (homSpaceMap ρ x x) t)) ⥤
      hoCat ((X.homSpace (objMap ρ x) (objMap ρ z)).homSpace
        (objMap (homSpaceMap ρ x z) l) (objMap (homSpaceMap ρ x z) l)),
      F.IsEquivalence ∧ ∀ (q : ((X.homSpace (objMap ρ x) (objMap ρ x)).homSpace
          (X.idHom (objMap ρ x)) (objMap (homSpaceMap ρ x x) t)).Obj)
        (φ : hoCat.mk (X.idHom (objMap ρ x)) ⟶ hoCat.mk (objMap (homSpaceMap ρ x x) t))
        (χ : hoCat.mk (objMap (homSpaceMap ρ x z) l) ⟶ hoCat.mk (objMap (homSpaceMap ρ x z) l)),
        φ = hoCat.homMk q → χ = hoCat.homMk (F.obj (hoCat.mk q)).as →
        (readHom hX (𝟙 X) (objMap ρ x) (objMap ρ z)).map χ =
          (λ_ ((readHom hX (𝟙 X) (objMap ρ x) (objMap ρ z)).obj
            (hoCat.mk (objMap (homSpaceMap ρ x z) l)))).inv ≫
            (j.inv ≫ (readHom hX (𝟙 X) (objMap ρ x) (objMap ρ x)).map φ) ▷ _ ≫
              (readIso hX (𝟙 X) (objMap (compSpaceMap ρ x x z) w) fa fb fd).inv ≫
                (readHom hX (𝟙 X) (objMap ρ x) (objMap ρ z)).map
                  (hoCat.homMk (objMap (homSpaceMap (homSpaceMap ρ x z) v l) act)) :=
  have := hread.1
  have := hread.2
  let τ := readPoint hX ρ w' ua ub ud
  let τ' : (arrowSpan hX (objMap ρ x) (objMap ρ x) (objMap ρ z)).Point (X.idHom (objMap ρ x))
      (objMap (homSpaceMap ρ x z) l) (objMap (homSpaceMap ρ x z) l) :=
    ⟨τ.pt, τ.fst_eq.trans (objMap_homSpaceMap_idHom ρ x), τ.snd_eq, τ.third_eq⟩
  (CompSpan.Frame.exists_equivalence_action (readFrame hX _ _ _)
    (isCompleteNFoldSegal_homSpace hX _ _) τ' (readPoint hX ρ w wa wb wd) _
    (isEquivalence_whisker_read hX ρ wa wb wd adj ψ h τ') j).elim fun F hF =>
      ⟨F, hF.1, fun q _ _ hφ hχ => hφ.symm ▸ hχ.symm ▸ hF.2 q⟩

/-- Two cells of the free adjunction of one row with the same objects and lengths agree. -/
theorem FreeAdjunctionCell.ext_of_len_zero {a : ℕ} {w w' : FreeAdjunctionCell a 0}
    (ho : w.obj = w'.obj)
    (hl : ∀ i j h, w.len 0 i j h = w'.len 0 i j h) : w = w' := by
  refine FreeAdjunctionCell.ext_of_val ho ?_ fun r s h i j h' x y e => ?_
  · funext r i j h
    fin_cases r
    exact hl i j h
  · obtain rfl : r = s := Subsingleton.elim (α := Fin 1) r s
    rw [w.map_refl, w'.map_refl, e]

/-- Two cells of the free adjunction of one step into words of at most one letter agree when their
objects and lengths do. -/
theorem FreeAdjunctionCell.ext_of_len_one {a : ℕ} {w w' : FreeAdjunctionCell a 1}
    (ho : w.obj = w'.obj)
    (hl : ∀ r i j h, w.len r i j h = w'.len r i j h)
    (h₁ : ∀ i j h, w'.len 1 i j h ≤ 1) : w = w' := by
  refine FreeAdjunctionCell.ext_of_val ho ?_ fun r s h i j h' x y e => ?_
  · funext r i j h
    exact hl r i j h
  · fin_cases r <;> fin_cases s
    · exact (congrArg Fin.val (w.map_refl _ _ _ _ x)).trans
        (e.trans (congrArg Fin.val (w'.map_refl _ _ _ _ y)).symm)
    · refine (Nat.lt_one_iff.1 ?_).trans (Nat.lt_one_iff.1 ?_).symm
      · exact (w.map 0 1 h i j h' x).isLt.trans_le ((hl 1 i j h').trans_le (h₁ i j h'))
      · exact (w'.map 0 1 h i j h' y).isLt.trans_le (h₁ i j h')
    · exact absurd h (by decide)
    · exact (congrArg Fin.val (w.map_refl _ _ _ _ x)).trans
        (e.trans (congrArg Fin.val (w'.map_refl _ _ _ _ y)).symm)


/-- The witness cell of a right module glued is the letter followed by the left adjoint. -/
theorem glueModules_eq_triCell (W : MonadModulesCell 2 0) (h₀ : W.obj 0 = 1) (h₁ : W.obj 1 = 1)
    (h₂ : W.obj 2 = 2) (l₀ : W.len 0 0 1 (Fin.zero_le _) = 1)
    (l₁ : W.len 0 1 2 (by decide) = 1) :
    (W.glueModules : FreeAdjunctionCell 2 0) =
      (triCell 0 2 3 (by decide) (by decide) : FreeAdjunctionCell 2 0) := by
  have l₂ := W.len_add 0 0 1 2 (by decide) (by decide)
  have s := W.len_self 0
  have e₀₂ : W.len 0 0 2 (by decide) = 2 := by omega
  refine FreeAdjunctionCell.ext_of_len_zero ?_ ?_
  · funext i
    fin_cases i <;> simp [MonadModulesCell.glueModules, MonadModulesCell.glueObj, h₀, h₁, h₂] <;>
      decide
  · intro i j h
    change (if W.IsIdle i j then 1 else W.len 0 i j h) = _
    fin_cases i <;> fin_cases j
    · exact (if_neg (by simp [MonadModulesCell.IsIdle, h₀])).trans ((s 0).trans rfl)
    · exact (if_neg (by simp [MonadModulesCell.IsIdle, h₀])).trans (l₀.trans rfl)
    · exact (if_neg (by simp [MonadModulesCell.IsIdle, h₀])).trans (e₀₂.trans rfl)
    · exact absurd h (by decide)
    · exact (if_neg (by simp [MonadModulesCell.IsIdle, h₁])).trans ((s 1).trans rfl)
    · exact (if_neg (by simp [MonadModulesCell.IsIdle, h₁])).trans (l₁.trans rfl)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact (if_pos (by simp [MonadModulesCell.IsIdle, h₂])).trans rfl

/-- The step cell of a right module glued is the action of the monad on the left adjoint. -/
theorem glueModules_eq_stepCell (w : MonadModulesCell 1 1) (h₀ : w.obj 0 = 1) (h₁ : w.obj 1 = 2)
    (l₀ : w.len 0 0 1 (Fin.zero_le _) = 2) (l₁ : w.len 1 0 1 (Fin.zero_le _) = 1) :
    (w.glueModules : FreeAdjunctionCell 1 1) =
      (stepCell counitLeft 0 2 (by decide) : FreeAdjunctionCell 1 1) := by
  refine FreeAdjunctionCell.ext_of_len_one ?_ ?_ (by decide)
  · funext i
    fin_cases i <;> simp [MonadModulesCell.glueModules, MonadModulesCell.glueObj, h₀, h₁] <;> decide
  · intro r i j h
    change (if w.IsIdle i j then 1 else w.len r i j h) = _
    fin_cases i <;> fin_cases j
    · refine (if_neg (by simp [MonadModulesCell.IsIdle, h₀])).trans ((w.len_self r 0).trans ?_)
      fin_cases r <;> rfl
    · refine (if_neg (by simp [MonadModulesCell.IsIdle, h₀])).trans ?_
      fin_cases r
      · exact l₀.trans rfl
      · exact l₁.trans rfl
    · exact absurd h (by decide)
    · refine (if_pos (by simp [MonadModulesCell.IsIdle, h₁])).trans ?_
      fin_cases r <;> rfl

/-- An object is determined by its degenerate vertex. -/
theorem eq_of_objVertex_eq {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} {x y : X.Obj}
    (h : objVertex X x (op (zeroIndex n)) = objVertex X y (op (zeroIndex n))) : x = y := by
  have e : ∀ z : X.Obj, (X.map (fromZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌)
      (objVertex X z (op (zeroIndex n))) = z := fun z => by
    refine (congrArg _ (SSet.yonedaEquiv_const _)).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) (op ⦋0⦌)) z).symm.trans
        ((congrArg (fun t => (X.map t).app (op ⦋0⦌) z) ?_).trans
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (CategoryTheory.Functor.map_id _ _) _) _)))
    exact Quiver.Hom.unop_inj (hom_zeroIndex_ext _ (𝟙 _))
  exact (e x).symm.trans ((congrArg _ h).trans (e y))

variable {X : NUpleSimplicialSpace.{0} 3}

/-- The value of the module of an adjunction at a witness is the triangle of the letter and the
left adjoint. -/
theorem cubeValue_moduleWitness (a : adjunctionShape ⟶ X)
    {W : rightModuleCells₂.obj (op (biIndex 2 0))}
    (hW₀ : W.1.obj (0 : Fin 3) = 1) (hW₁ : W.1.obj (1 : Fin 3) = 1) (hW₂ : W.1.obj (2 : Fin 3) = 2)
    (hl₀ : W.1.len 0 (0 : Fin 3) (1 : Fin 3) (Fin.zero_le _) = 1)
    (hl₁ : W.1.len 0 (1 : Fin 3) (2 : Fin 3) (by decide) = 1) :
    ((X.curry _⦋2⦌).map (fromZero (arrowIndex 0)).op).app (op ⦋0⦌)
        (cubeValue (S := rightModuleCells₂)
          ((truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ a)) W) =
      imageCell a (triCell 0 2 3 (by decide) (by decide)) := by
  rw [cubeValue_truncation]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (((curryMap a).app (op ⦋2⦌)).naturality _) (op ⦋0⦌)) _).symm.trans (congrArg (imageCell a) ?_)
  have e : ∀ v : FreeAdjunctionCell 2 0, v.obj = (MonadModulesCell.glueModules W.1).obj →
      (∀ i j h, v.len 0 i j h = (MonadModulesCell.glueModules W.1).len 0 i j h) →
        v = triCell 0 2 3 (by decide) (by decide) := fun v ho hl =>
    (FreeAdjunctionCell.ext_of_len_zero ho hl).trans
      (glueModules_eq_triCell W.1 hW₀ hW₁ hW₂ hl₀ hl₁)
  exact e _ rfl fun _ _ _ => rfl

/-- The value of the module of an adjunction at the action step is the action. -/
theorem cubeValue_moduleStep (a : adjunctionShape ⟶ X)
    {w : rightModuleCells₂.obj (op (biIndex 1 1))}
    (hw : HasShape w 2 1 0) :
    cubeValue (S := rightModuleCells₂)
        ((truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ a)) w =
      imageCell a (stepCell counitLeft 0 2 (by decide)) := by
  rw [cubeValue_truncation]
  obtain ⟨e₀, e₁, n₀, n₁⟩ := hw
  have p₀ := w.1.last_pos (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)
    (by rw [e₀]; decide) e₁
  have p₁ := w.1.last_pos (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)
    (by rw [e₀]; decide) e₁
  change w.1.len (0 : Fin 2) (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _) -
    (if w.1.obj (1 : Fin 2) = 2 then 1 else 0) = 1 at n₀
  change w.1.len (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _) -
    (if w.1.obj (1 : Fin 2) = 2 then 1 else 0) = 0 at n₁
  rw [if_pos e₁] at n₀ n₁
  refine congrArg (imageCell a) ?_
  have e : ∀ v : FreeAdjunctionCell 1 1, v.obj = (MonadModulesCell.glueModules w.1).obj →
      (∀ r i j h, v.len r i j h = (MonadModulesCell.glueModules w.1).len r i j h) →
        v = stepCell counitLeft 0 2 (by decide) := fun v ho hl => by
    have hg := glueModules_eq_stepCell w.1 e₀ e₁ (Nat.eq_add_of_sub_eq p₀ n₀)
      (Nat.eq_add_of_sub_eq p₁ n₁)
    have key : ∀ g : FreeAdjunctionCell 1 1, g = stepCell counitLeft 0 2 (by decide) →
        v.obj = g.obj → (∀ r i j h, v.len r i j h = g.len r i j h) →
          v = stepCell counitLeft 0 2 (by decide) := fun g eg ho hl => by
      subst eg
      exact FreeAdjunctionCell.ext_of_len_one ho hl (by decide)
    exact key _ hg ho hl
  exact e _ rfl fun _ _ _ _ => rfl

/-- The value at the action step over the two objects is the action read. -/
theorem valueArrow_eq_readAction (a : adjunctionShape ⟶ X)
    (μ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
    {w : rightModuleCells₂.obj (op (biIndex 1 1))}
    (hsq : cubeValue μ w = imageCell a (stepCell counitLeft 0 2 (by decide)))
    (hw : IsOver μ ![objMap a one, objMap a two] w)
    (rA : IsRow μ (arrowsSpan (objMap a one) (objMap a two))
      (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) (objMap (homSpaceMap a one two) leftWord))
    (rT : IsRow μ (arrowsSpan (objMap a one) (objMap a two))
      (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) (objMap (homSpaceMap a one two) left)) :
    valueArrow μ (arrowsSpan (objMap a one) (objMap a two)) w hw rA rT =
      hoCat.homMk (readAction a) := by
  rw [valueArrow_eq_homMk_levelArrow]
  refine congrArg hoCat.homMk ?_
  have hv : ∀ e, cellEnd adjunctionShape e (K := op (arrowIndex 1))
      (stepCell counitLeft 0 2 (by decide)) =
        objVertex adjunctionShape (![one, two] e) _ := fun e => by
    refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
    fin_cases e <;> exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)
  let v₀ := arrowAt (x := one) (y := two) _ hv
  have ev₀ : homCell (S := adjunctionShape) (x := one) (y := two) v₀ =
      stepCell counitLeft 0 2 (by decide) := SplitColimits.homCell_arrowAt _ hv
  have l₀ : rowEnd (adjunctionShape.homSpace one two) 0 v₀ = leftWord := by
    refine homCell_injective hasConstantPaths (Eq.trans ?_ homCell_leftWord.symm)
    rw [homCell_map, ev₀]
    exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)
  have l₁ : rowEnd (adjunctionShape.homSpace one two) 1 v₀ = left := by
    refine homCell_injective hasConstantPaths (Eq.trans ?_ homCell_left.symm)
    rw [homCell_map, ev₀]
    exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)
  have ev : homCell (S := adjunctionShape.homSpace one two) (K := op (zeroIndex 1))
      (levelArrow v₀ l₀ l₁) = v₀ := SplitColimits.homCell_arrowAt _ _
  have ev₁ : twoCell (levelArrow v₀ l₀ l₁) = stepCell counitLeft 0 2 (by decide) := by
    rw [twoCell, ev]
    exact ev₀
  have eact : action = levelArrow v₀ l₀ l₁ :=
    twoCell_injective hasConstantPaths (twoCell_action.trans ev₁.symm)
  refine Eq.trans ?_ ((congrArg (objMap (homSpaceMap (homSpaceMap a one two) leftWord left))
    eact).trans ((congrArg (fun f => objMap f (levelArrow v₀ l₀ l₁))
      (homSpaceMapOfEq_rfl (homSpaceMap a one two) leftWord left).symm).trans
        (homSpaceMapOfEq_levelArrow _ v₀ l₀ l₁ rfl rfl))).symm
  refine levelArrow_congr ?_ _ _ _ _
  have hh := cellEnd_cubeValue μ (arrowsSpan (objMap a one) (objMap a two)) w hw
  exact (valueAt_arrowsSpan μ w hw hh).trans
    ((arrowAt_congr hsq _ fun e => (congrArg (cellEnd X e) hsq.symm).trans
      (hh e)).trans (SplitColimits.homSpaceMap_app_arrowAt a _ hv _).symm)

/-- The equivalence at the image of a strict adjunction. -/
theorem exists_equivalence_whisker_image (hX : IsCompleteNFoldSegal X) (a : adjunctionShape ⟶ X)
    {wt t₁ : (adjunctionShape.compSpace one one two).Obj}
    (hwt : witnessCell (K := op (zeroIndex 2)) wt = triCell 0 2 3 (by decide) (by decide))
    (ha : objMap (adjunctionShape.compFirst one one two) wt = letter)
    (hb : objMap (adjunctionShape.compSecond one one two) wt = left)
    (hd : objMap (adjunctionShape.compComposite one one two) wt = leftWord)
    (o₁ : objMap (adjunctionShape.compFirst one one two) t₁ = adjunctionShape.idHom one)
    (o₂ : objMap (adjunctionShape.compSecond one one two) t₁ = left)
    (o₃ : objMap (adjunctionShape.compComposite one one two) t₁ = left)
    (fa : objMap (X.compFirst (objMap a one) (objMap a one) (objMap a two))
      (objMap (compSpaceMap a one one two) wt) = objMap (homSpaceMap a one one) letter)
    (fb : objMap (X.compSecond (objMap a one) (objMap a one) (objMap a two))
      (objMap (compSpaceMap a one one two) wt) = objMap (homSpaceMap a one two) left)
    (fd : objMap (X.compComposite (objMap a one) (objMap a one) (objMap a two))
      (objMap (compSpaceMap a one one two) wt) = objMap (homSpaceMap a one two) leftWord)
    (hread : (readHom hX (𝟙 X) (objMap a one) (objMap a two)).Full ∧
      (readHom hX (𝟙 X) (objMap a one) (objMap a two)).Faithful)
    (j : (readHom hX (𝟙 X) (objMap a one) (objMap a one)).obj
      (hoCat.mk (X.idHom (objMap a one))) ≅ 𝟙 _) :
    ∃ F : hoCat ((X.homSpace (objMap a one) (objMap a one)).homSpace (X.idHom (objMap a one))
        (objMap (homSpaceMap a one one) letter)) ⥤
      hoCat ((X.homSpace (objMap a one) (objMap a two)).homSpace
        (objMap (homSpaceMap a one two) left) (objMap (homSpaceMap a one two) left)),
      F.IsEquivalence ∧ ∀ (q : ((X.homSpace (objMap a one) (objMap a one)).homSpace
          (X.idHom (objMap a one)) (objMap (homSpaceMap a one one) letter)).Obj)
        (φ : hoCat.mk (X.idHom (objMap a one)) ⟶ hoCat.mk (objMap (homSpaceMap a one one) letter))
        (χ : hoCat.mk (objMap (homSpaceMap a one two) left) ⟶
          hoCat.mk (objMap (homSpaceMap a one two) left)),
        φ = hoCat.homMk q → χ = hoCat.homMk (F.obj (hoCat.mk q)).as →
        (readHom hX (𝟙 X) (objMap a one) (objMap a two)).map χ =
          (λ_ ((readHom hX (𝟙 X) (objMap a one) (objMap a two)).obj
            (hoCat.mk (objMap (homSpaceMap a one two) left)))).inv ≫
            (j.inv ≫ (readHom hX (𝟙 X) (objMap a one) (objMap a one)).map φ) ▷ _ ≫
              readAct hX fa fb fd (hoCat.homMk (readAction a)) := by
  obtain ⟨adj, ψ, h⟩ := exists_adjunction_read hX a ha hb hd hwt
  with_reducible
    exact exists_equivalence_whisker_read hX a ha hb hd o₁ o₂ o₃ adj ψ h hread fa fb fd j

/-- **Whiskering by the left adjoint followed by the action is an equivalence**, read in the
homotopy bicategory. -/
theorem exists_equivalence_whisker_action (hX : IsCompleteNFoldSegal X) (a : adjunctionShape ⟶ X)
    {u z : X.Obj} {W : rightModuleCells₂.obj (op (biIndex 2 0))}
    {w : rightModuleCells₂.obj (op (biIndex 1 1))}
    (hW₀ : W.1.obj (0 : Fin 3) = 1) (hW₁ : W.1.obj (1 : Fin 3) = 1) (hW₂ : W.1.obj (2 : Fin 3) = 2)
    (hl₀ : W.1.len 0 (0 : Fin 3) (1 : Fin 3) (Fin.zero_le _) = 1)
    (hl₁ : W.1.len 0 (1 : Fin 3) (2 : Fin 3) (by decide) = 1)
    (hw : HasShape w 2 1 0)
    (μ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
    (hμ : μ = (truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ a))
    (hw' : IsOver μ ![u, z] w)
    {p : (X.compSpace u u z).Obj} (hp : IsRow μ (compsSpan u u z) W p)
    {t : (X.homSpace u u).Obj} {l tl : (X.homSpace u z).Obj}
    (pa : objMap (X.compFirst u u z) p = t) (pb : objMap (X.compSecond u u z) p = l)
    (pd : objMap (X.compComposite u u z) p = tl)
    (rA : IsRow μ (arrowsSpan u z) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) tl)
    (rT : IsRow μ (arrowsSpan u z) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) l)
    {θ : hoCat.mk tl ⟶ hoCat.mk l} (hθ : θ = valueArrow μ (arrowsSpan u z) w hw' rA rT)
    (j : (readHom hX (𝟙 X) u u).obj (hoCat.mk (X.idHom u)) ≅ 𝟙 _) :
    ∃ F : hoCat ((X.homSpace u u).homSpace (X.idHom u) t) ⥤ hoCat ((X.homSpace u z).homSpace l l),
      F.IsEquivalence ∧ ∀ (q : ((X.homSpace u u).homSpace (X.idHom u) t).Obj)
        (φ : hoCat.mk (X.idHom u) ⟶ hoCat.mk t) (χ : hoCat.mk l ⟶ hoCat.mk l),
        φ = hoCat.homMk q → χ = hoCat.homMk (F.obj (hoCat.mk q)).as →
        (readHom hX (𝟙 X) u z).map χ =
          (Bicategory.leftUnitor ((readHom hX (𝟙 X) u z).obj (hoCat.mk l))).inv ≫
            (j.inv ≫ (readHom hX (𝟙 X) u u).map φ) ▷ _ ≫ readAct hX pa pb pd θ := by
  -- the value at the witness is the triangle of the letter and the left adjoint
  have htri : ((X.curry _⦋2⦌).map (fromZero (arrowIndex 0)).op).app (op ⦋0⦌)
      (cubeValue μ W) = imageCell a (triCell 0 2 3 (by decide) (by decide)) := by
    rw [hμ]
    exact cubeValue_moduleWitness a hW₀ hW₁ hW₂ hl₀ hl₁
  have hend := cellEnd_cubeValue μ (compsSpan u u z) W hp.1
  have hred : ∀ e, cellEnd X e (imageCell a (triCell 0 2 3 (by decide) (by decide))) =
      objVertex X (![u, u, z] e) (op (zeroIndex 2)) := fun e =>
    (congrArg (cellEnd X e) htri.symm).trans ((cellEnd_natural X e _ _).trans
      ((congrArg _ (hend e)).trans (map_objVertex X _ _)))
  have hu : objMap a one = u := eq_of_objVertex_eq ((SplitColimits.cellEnd_imageCell a 0
    (SplitColimits.cellEnd_triCell 0 2 3 _ _ 0)).symm.trans (hred 0))
  have hz : objMap a two = z := eq_of_objVertex_eq ((SplitColimits.cellEnd_imageCell a 2
    (SplitColimits.cellEnd_triCell 0 2 3 _ _ 2)).symm.trans (hred 2))
  subst hu hz
  -- the witness is the image of that of the adjunction
  obtain ⟨wt, hwt, ha, hb, hd⟩ := exists_witness_letterLeft
  let h₀ := fun e => (SplitColimits.cellEnd_triCell 0 2 3 (by decide) (by decide) e).trans
    (congrArg (fun o => objVertex adjunctionShape o _)
      (show ![one, two, one, two, one] (![0, 2, 3] e) = ![one, one, two] e by fin_cases e <;> rfl))
  have hpσ : p = objMap (compSpaceMap a one one two) wt :=
    (hp.eq_witnessAt μ fun e => (congrArg (cellEnd X e) htri).trans (hred e)).trans
      ((SplitColimits.witnessAt_congr htri _ hred).trans
        (SplitColimits.objMap_compSpaceMap_of_witnessCell a hasConstantPaths wt _ hwt h₀ hred).symm)
  subst hpσ
  have fa : objMap (X.compFirst (objMap a one) (objMap a one) (objMap a two))
      (objMap (compSpaceMap a one one two) wt) = objMap (homSpaceMap a one one) letter :=
    objMap_eq_of_comm (compSpaceMap_comp_compFirst a one one two) ha
  have fb : objMap (X.compSecond (objMap a one) (objMap a one) (objMap a two))
      (objMap (compSpaceMap a one one two) wt) = objMap (homSpaceMap a one two) left :=
    objMap_eq_of_comm (compSpaceMap_comp_compSecond a one one two) hb
  have fd : objMap (X.compComposite (objMap a one) (objMap a one) (objMap a two))
      (objMap (compSpaceMap a one one two) wt) = objMap (homSpaceMap a one two) leftWord :=
    objMap_eq_of_comm (compSpaceMap_comp_compComposite a one one two) hd
  obtain rfl : t = objMap (homSpaceMap a one one) letter := pa.symm.trans fa
  obtain rfl : l = objMap (homSpaceMap a one two) left := pb.symm.trans fb
  obtain rfl : tl = objMap (homSpaceMap a one two) leftWord := pd.symm.trans fd
  -- the value at the step is the action
  have hθ' : θ = hoCat.homMk (readAction a) :=
    hθ.trans (valueArrow_eq_readAction a μ (hμ ▸ cubeValue_moduleStep a hw) hw' rA rT)
  subst hθ'
  obtain ⟨t₁, -, o₁, o₂, o₃⟩ := exists_witness_oneLeft
  have hread := SplitColimits.full_and_faithful_readHom hX (objMap a one) (objMap a two)
  with_reducible exact exists_equivalence_whisker_image hX a hwt ha hb hd o₁ o₂ o₃ fa fb fd hread j

end HigherFusion
