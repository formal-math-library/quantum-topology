/-
The corner of a horizontal edge out of a degenerate start, naturally in the label.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ForgetSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.UnitFamilies

/-!
# The first sides forget, naturally in the label

The moves of the first direction, the cells of the horizontal edges of the décalages and their
paths to the rows commute with the changes of label.  A comparison of maps of families over a
pinned point from the label zero only depends on its component there.  So, when the start of a
horizontal edge is pinned to a degenerate point, the value at its end is the value of its row by
one homotopy natural in the label.

## Main results

* `FusionFieldTheory.sameFamily_faces_of_degenerate`: the faces of a degenerate first face.
* `FusionFieldTheory.CosliceTwo.sameFamily_edgeModel_forget`: **the end of an edge is its row, in
  the replacements, naturally in the label.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom)

noncomputable section

namespace FusionFieldTheory

variable {J K : Type} [SmallCategory J] [SmallCategory K] {X₀ X₁ X₂ Y : J ⥤ K ⥤ SSet.{0}}

/-- The point over all indices is a Kan complex. -/
theorem kanComplex_familyUnit_obj (j : J) (k : K) :
    SSet.KanComplex (((𝟙_ (J ⥤ K ⥤ SSet.{0})).obj j).obj k) :=
  inferInstanceAs (SSet.KanComplex (𝟙_ SSet.{0}))

/-- **The faces of a degenerate first face, naturally in the label**: in composable pairs whose
first part is pinned to the degenerate of a point the composite is the second part. -/
theorem sameFamily_faces_of_degenerate (hY : IsFibrantFamily X₁)
    (h₀ : ∀ j k, SSet.KanComplex ((X₀.obj j).obj k))
    (h₂ : ∀ j k, SSet.KanComplex ((X₂.obj j).obj k))
    {d₀ d₁ d₂ : X₂ ⟶ X₁} {s : X₁ ⟶ X₂} {v₀ v₁ : X₁ ⟶ X₀} {t : X₀ ⟶ X₁}
    (hs₀ : s ≫ d₀ = 𝟙 X₁) (hs₁ : s ≫ d₁ = 𝟙 X₁) (hs₂ : s ≫ d₂ = v₀ ≫ t) (ht : t ≫ v₁ = 𝟙 X₀)
    (hsq : ∀ j k, IsHomotopyPullback ((d₂.app j).app k) ((d₀.app j).app k) ((v₁.app j).app k)
      ((v₀.app j).app k))
    (x : 𝟙_ (J ⥤ K ⥤ SSet.{0}) ⟶ X₀) :
    SameFamily (hoFamilyFst d₂ (x ≫ t) ≫ d₀) (hoFamilyFst d₂ (x ≫ t) ≫ d₁) := by
  let σ : hoFamily v₀ x ⟶ hoFamily d₂ (x ≫ t) :=
    hoFamilyMap s (𝟙 _) t hs₂.symm (Category.id_comp _).symm
  have e : ∀ d : X₂ ⟶ X₁, s ≫ d = 𝟙 X₁ →
      σ ≫ hoFamilyFst d₂ (x ≫ t) ≫ d = hoFamilyFst v₀ x := fun d hd ↦ by
    rw [← Category.assoc, hoFamilyMap_fst, Category.assoc, hd, Category.comp_id]
  refine sameFamily_of_precomp hY (i := σ) (fun j k ↦ (Bridge.isWeakEquivalence_iff _).2 ?_)
    (SameFamily.of_eq ((e d₀ hs₀).trans (e d₁ hs₁).symm))
  have := h₀ j k; have := (hY.obj j).kanComplex_obj k; have := h₂ j k
  have := kanComplex_familyUnit_obj (J := J) j k
  have g : ∀ {U V : J ⥤ K ⥤ SSet.{0}} {u v : U ⟶ V}, u = v → (u.app j).app k = (v.app j).app k :=
    fun h ↦ h ▸ rfl
  have hw : (d₂.app j).app k ≫ (v₁.app j).app k = (d₀.app j).app k ≫ (v₀.app j).app k :=
    (hsq j k).w
  have hx : ((x ≫ t).app j).app k ≫ (v₁.app j).app k = 𝟙 _ ≫ (x.app j).app k := by
    refine (Category.assoc _ _ _).trans ((congrArg ((x.app j).app k ≫ ·) (g ht)).trans ?_)
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine IsWeakEquivalence.of_comp_right
    (CosliceTwo.isWeakEquivalence_hoPullback_map_of_isHomotopyPullback
      ((isHomotopyPullback_flip_iff _ _ _ _).1 (hsq j k)) hx) ?_
  refine (congrArg IsWeakEquivalence ?_).mpr (isWeakEquivalence_id _)
  have g₁ : (v₀.app j).app k ≫ (t.app j).app k = (s.app j).app k ≫ (d₂.app j).app k :=
    (g hs₂).symm
  have g₂ : (x.app j).app k ≫ (t.app j).app k = 𝟙 _ ≫ ((x ≫ t).app j).app k :=
    (Category.id_comp _).symm
  refine Eq.trans (b := hoPullback.map ((s.app j).app k) (𝟙 _) ((t.app j).app k) g₁ g₂ ≫
    hoPullback.map ((d₀.app j).app k) (𝟙 _) ((v₁.app j).app k) hw hx) rfl ?_
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
    ((hoPullback.map_congr _ _ (g hs₀) (Category.comp_id _)
      (g ht)).trans (hoPullback.map_id _ _))

/-- A comparison on a pinned family moves along paths of the pinned points. -/
theorem sameFamily_pinned_of_path (hY : IsFibrantFamily Y)
    (hK : ∀ j k, SSet.KanComplex ((X₁.obj j).obj k))
    (h₂ : ∀ j k, SSet.KanComplex ((X₂.obj j).obj k)) {d : X₂ ⟶ X₁} {f g : X₂ ⟶ Y}
    (γ : 𝟙_ (J ⥤ K ⥤ SSet.{0}) ⟶ pathFamily X₁)
    (h : SameFamily (hoFamilyFst d (γ ≫ pathFamilyEval X₁ 1) ≫ f)
      (hoFamilyFst d (γ ≫ pathFamilyEval X₁ 1) ≫ g)) :
    SameFamily (hoFamilyFst d (γ ≫ pathFamilyEval X₁ 0) ≫ f)
      (hoFamilyFst d (γ ≫ pathFamilyEval X₁ 0) ≫ g) := by
  let E := hoFamily (d ≫ constPathFamily X₁) γ
  let ev : ∀ i : Fin 2, E ⟶ hoFamily d (γ ≫ pathFamilyEval X₁ i) := fun i ↦
    hoFamilyMap (𝟙 _) (𝟙 _) (pathFamilyEval X₁ i)
      (by rw [Category.assoc, constPathFamily_eval, Category.comp_id, Category.id_comp])
      (Category.id_comp _).symm
  have e : ∀ i (k : X₂ ⟶ Y), ev i ≫ hoFamilyFst d _ ≫ k =
      hoFamilyFst (d ≫ constPathFamily X₁) γ ≫ k := fun i k ↦ by
    rw [← Category.assoc, hoFamilyMap_fst, Category.comp_id]
  refine sameFamily_of_precomp hY (i := ev 0) (fun j ↦ ?_) ?_
  · refine isWeakEquivalence_hoFamilyMap _ _ _ _ _ j (h₂ j) (kanComplex_familyUnit_obj j)
      (fun k ↦ ?_) (h₂ j) (kanComplex_familyUnit_obj j) (hK j) (fun k ↦ isWeakEquivalence_id _)
      (fun k ↦ isWeakEquivalence_id _) fun k ↦ (Bridge.isWeakEquivalence_iff _).1
        (Canon.pathDiagram.isLevelwiseWeakEquivalence_eval (hK j) 0 k)
    have := hK j k
    exact kanComplex_pathSpace ((X₁.obj j).obj k)
  · have h' := h.comp_left (ev 1)
    rw [e, e] at h'
    rw [e, e]
    exact h'

namespace CosliceTwo

/-- A comparison over a pinned point from the label zero only depends on its component. -/
theorem sameFamily_pinned_of_π₀_eq {F H Y : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (hY : IsFibrantFamily Y) (hH : ∀ r q, SSet.KanComplex ((H.obj r).obj q))
    (hF : ∀ r q, SSet.KanComplex ((F.obj r).obj q)) {d : F ⟶ H} {f g : F ⟶ Y}
    {x x' : ((H.obj ((0 : ℕ) : SegalGamma)).obj (op (zeroIndex 2))) _⦋0⦌}
    (hx : SSet.π₀.mk x = SSet.π₀.mk x')
    (h : SameFamily (hoFamilyFst d (pointFamily H x') ≫ f)
      (hoFamilyFst d (pointFamily H x') ≫ g)) :
    SameFamily (hoFamilyFst d (pointFamily H x) ≫ f)
      (hoFamilyFst d (pointFamily H x) ≫ g) := by
  have := hH ((0 : ℕ) : SegalGamma) (op (zeroIndex 2))
  obtain ⟨e⟩ := Canon.nonempty_edge_of_π₀_mk_eq hx
  obtain ⟨c, hc₀, hc₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨e⟩
  let p : (((pathFamily H).obj ((0 : ℕ) : SegalGamma)).obj (op (zeroIndex 2))) _⦋0⦌ :=
    c.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hp : ∀ (i : Fin 2) {z : ((H.obj ((0 : ℕ) : SegalGamma)).obj (op (zeroIndex 2))) _⦋0⦌},
      c ≫ pathSpace.ev _ i = SSet.const z →
        (((pathFamilyEval H i).app ((0 : ℕ) : SegalGamma)).app _).app (op ⦋0⦌) p = z :=
    fun i _ h ↦ (congrArg (fun t ↦ t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h).trans
      (const_app_vertex _ _)
  rw [← hp 1 hc₁, ← pointFamily_comp] at h
  have key := sameFamily_pinned_of_path hY hH hF _ h
  rw [pointFamily_comp, hp 0 hc₀] at key
  exact key

variable (Z : Canon.GammaSpace.{0} 3)

/-- An operator of the first direction on the cells, over all labels. -/
def stepMoveFamily {a a' : SimplexCategory} (θ : a ⟶ a') : stepFamily Z a' ⟶ stepFamily Z a where
  app r := stepMove Z r θ
  naturality _ _ f := NatTrans.ext (funext fun q ↦ (Z.map_comp _ _).symm.trans ((congrArg Z.map
    (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))).trans (Z.map_comp _ _)))

/-- A move of the place of the décalages, over all labels. -/
def gridDecalageMoveFamily {p p' : Fin 2 → SimplexCategory} (g : p' ⟶ p) :
    gridDecalageFamily Z p ⟶ gridDecalageFamily Z p' where
  app r := gridDecalageMove Z r g
  naturality _ _ f := NatTrans.ext (funext fun q ↦
    (((Codiagonal.decalage ((gridPower Z).obj q)).map f).naturality g.op).symm)

/-- The cells with two steps of the horizontal edges, over all labels. -/
def edgeCellFamily : gridDecalageFamily Z edgeShape ⟶ stepFamily Z ⦋2⦌ where
  app r := edgeCell Z r
  naturality _ _ f := NatTrans.ext (funext fun q ↦
    map_label_chainValue Z (p := edgeShape) f (𝟙 ⦋2⦌) q _)

/-- The cells of the first row read as cells of the target, over all labels. -/
def edgeRowValueFamily : placeRowsFamily Z edgeShape ⟶ stepFamily Z ⦋1⦌ where
  app r := edgeRowValue Z r
  naturality _ _ f := by
    refine NatTrans.ext (funext fun q ↦ ?_)
    exact map_label_gridCellValue Z f (rowCollapse q.unop fun _ ↦ ⦋1⦌)
      (rowGeneric q.unop fun _ ↦ ⦋1⦌)

/-- The paths of horizontal edges, over all labels. -/
def edgePathFamily : gridDecalageFamily Z edgeShape ⟶ pathFamily (stepFamily Z ⦋1⦌) where
  app r := edgePath Z r
  naturality r r' f := by
    refine NatTrans.ext (funext fun q ↦ ?_)
    have h : (legsLabel Z f edgeShape).app q ≫ (fst _ _ ≫ (edgeRowValue Z r').app q) =
        (fst _ _ ≫ (edgeRowValue Z r).app q) ≫ ((stepFamily Z ⦋1⦌).map f).app q :=
      (CartesianMonoidalCategory.tensorHom_fst_assoc _ _ _).trans
        ((congrArg (fst _ _ ≫ ·) (NatTrans.congr_app ((edgeRowValueFamily Z).naturality f) q)).trans
          (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (NatTrans.congr_app (map_label_legsPath Z f edgeShape) q)).trans
      ((Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)))
    exact ((ihom Δ[1]).map_comp _ _).symm.trans
      ((congrArg (ihom Δ[1]).map h).trans ((ihom Δ[1]).map_comp _ _))

variable {Z}
variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ' in
/-- With the first face pinned to a degenerate point from the label zero, the other two faces
agree by one homotopy natural in the label. -/
theorem sameFamily_stepFaces
    {y : (((stepFamily Z ⦋1⦌).obj ((0 : ℕ) : SegalGamma)).obj (op (zeroIndex 2))) _⦋0⦌}
    {u : (((stepFamily Z ⦋0⦌).obj ((0 : ℕ) : SegalGamma)).obj (op (zeroIndex 2))) _⦋0⦌}
    (hy : SSet.π₀.mk y = SSet.π₀.mk
      (((stepMove Z 0 (SimplexCategory.σ (0 : Fin 1))).app _).app (op ⦋0⦌) u)) :
    let F := hoFamilyFst (stepMoveFamily Z (SimplexCategory.δ (2 : Fin 3)))
      (pointFamily (stepFamily Z ⦋1⦌) y)
    SameFamily (F ≫ stepMoveFamily Z (SimplexCategory.δ (0 : Fin 3)))
      (F ≫ stepMoveFamily Z (SimplexCategory.δ (1 : Fin 3))) := by
  have hS := fun n ↦ isFibrantFamily_stepFamily hZ' n
  have hK := fun n r q ↦ ((hS n).obj r).kanComplex_obj q
  have hmove : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (θ' : b ⟶ a) (h : θ ≫ θ' = 𝟙 a),
      stepMoveFamily Z θ' ≫ stepMoveFamily Z θ = 𝟙 _ := fun θ θ' h ↦
    NatTrans.ext (funext fun r ↦
      (stepMove_comp Z r θ θ').trans ((congrArg (stepMove Z r) h).trans (stepMove_id Z r _)))
  have key := sameFamily_faces_of_degenerate (hS ⦋1⦌) (hK ⦋0⦌) (hK ⦋2⦌)
    (d₀ := stepMoveFamily Z (SimplexCategory.δ (0 : Fin 3)))
    (d₁ := stepMoveFamily Z (SimplexCategory.δ (1 : Fin 3)))
    (d₂ := stepMoveFamily Z (SimplexCategory.δ (2 : Fin 3)))
    (s := stepMoveFamily Z (SimplexCategory.σ (0 : Fin 2)))
    (v₀ := stepMoveFamily Z (SimplexCategory.δ (1 : Fin 2)))
    (v₁ := stepMoveFamily Z (SimplexCategory.δ (0 : Fin 2)))
    (t := stepMoveFamily Z (SimplexCategory.σ (0 : Fin 1)))
    (hmove _ _ (SimplexCategory.δ_comp_σ_self (i := (0 : Fin 2))))
    (hmove _ _ (SimplexCategory.δ_comp_σ_succ (i := (0 : Fin 2))))
    (NatTrans.ext (funext fun r ↦ by
      refine (stepMove_comp Z r _ _).trans (Eq.trans ?_ (stepMove_comp Z r _ _).symm)
      congr 1; ext i; fin_cases i <;> rfl))
    (hmove _ _ (SimplexCategory.δ_comp_σ_self (i := (0 : Fin 1))))
    (fun r q ↦ isHomotopyPullback_stepFaces r hZ q) (pointFamily _ u)
  rw [pointFamily_comp] at key
  exact sameFamily_pinned_of_π₀_eq (hS ⦋1⦌) (hK ⦋1⦌) (hK ⦋2⦌) hy key

include hZ hZ' in
/-- **The end of an edge out of a degenerate start is its row**, naturally in the label. -/
theorem sameFamily_edge_forget
    {x : (((gridDecalageFamily Z (sidePlace ⦋0⦌)).obj ((0 : ℕ) : SegalGamma)).obj
      (op (zeroIndex 2))) _⦋0⦌}
    {u : ((stepCells Z 0 ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    (hx : SSet.π₀.mk ((((pointValueFamily Z).app ((0 : ℕ) : SegalGamma)).app _).app (op ⦋0⦌) x) =
      SSet.π₀.mk (((stepMove Z 0 (SimplexCategory.σ (0 : Fin 1))).app _).app (op ⦋0⦌) u)) :
    let F := hoFamilyFst
      (gridDecalageMoveFamily Z (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)))
      (pointFamily (gridDecalageFamily Z (sidePlace ⦋0⦌)) x)
    SameFamily
      (F ≫ gridDecalageMoveFamily Z (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)) ≫
        pointValueFamily Z)
      (F ≫ placeProjFamily Z edgeShape ≫ edgeRowValueFamily Z) := by
  intro F
  have hend : ∀ (e : Fin 2) (i : Fin 3),
      SimplexCategory.δ i = shiftUp.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) →
      gridDecalageMoveFamily Z (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) (𝟙 ⦋0⦌)) ≫
          pointValueFamily Z = edgeCellFamily Z ≫ stepMoveFamily Z (SimplexCategory.δ i) :=
    fun e i h ↦ NatTrans.ext (funext fun r ↦ edgeEnd_pointValue Z r e i h)
  have h₁ : gridDecalageMoveFamily Z (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)) ≫
      pointValueFamily Z = edgeCellFamily Z ≫ stepMoveFamily Z (SimplexCategory.δ (2 : Fin 3)) :=
    hend 0 2 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by
      fin_cases j <;> rfl)))
  have h₂ : pointFamily (gridDecalageFamily Z (sidePlace ⦋0⦌)) x ≫ pointValueFamily Z =
      𝟙 _ ≫ pointFamily (stepFamily Z ⦋1⦌)
        ((((pointValueFamily Z).app ((0 : ℕ) : SegalGamma)).app _).app (op ⦋0⦌) x) :=
    (pointFamily_comp x (pointValueFamily Z)).trans (Category.id_comp _).symm
  let M := hoFamilyMap (edgeCellFamily Z) (𝟙 _) (pointValueFamily Z) h₁ h₂
  have e : ∀ d : stepFamily Z ⦋2⦌ ⟶ stepFamily Z ⦋1⦌,
      M ≫ hoFamilyFst _ _ ≫ d = F ≫ edgeCellFamily Z ≫ d := fun d ↦ by
    rw [← Category.assoc, hoFamilyMap_fst, Category.assoc]
  have h := (sameFamily_stepFaces hZ hZ' hx).comp_left M
  rw [e, e] at h
  rw [hend 1 1 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by
    fin_cases j <;> rfl)))]
  refine h.symm.trans ?_
  have hp := sameFamily_of_paths (isFibrantFamily_stepFamily hZ' ⦋1⦌) (edgePathFamily Z)
  have e₀ : edgePathFamily Z ≫ pathFamilyEval _ 0 =
      edgeCellFamily Z ≫ stepMoveFamily Z (SimplexCategory.δ (0 : Fin 3)) :=
    NatTrans.ext (funext fun r ↦ edgePath_start Z r)
  have e₁ : edgePathFamily Z ≫ pathFamilyEval _ 1 =
      placeProjFamily Z edgeShape ≫ edgeRowValueFamily Z :=
    NatTrans.ext (funext fun r ↦ edgePath_end Z r)
  rw [e₀, e₁] at hp
  exact hp.comp_left F

include hZ hZ' in
/-- **The end of an edge out of a degenerate start is its row, in the replacements, naturally in
the label.** -/
theorem sameFamily_edgeModel_forget
    {φ : gridModelFamily Z (sidePlace ⦋0⦌) ⟶ stepFamily Z ⦋1⦌}
    (hφ : toGridModelFamily Z (sidePlace ⦋0⦌) ≫ φ = pointValueFamily Z)
    {ρ : gridModelFamily Z edgeShape ⟶ stepFamily Z ⦋1⦌}
    (hρ : toGridModelFamily Z edgeShape ≫ ρ =
      placeProjFamily Z edgeShape ≫ edgeRowValueFamily Z)
    {x : ((gridModel Z 0 (sidePlace ⦋0⦌)).obj (op (zeroIndex 2))) _⦋0⦌}
    {u : ((stepCells Z 0 ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    (hx : SSet.π₀.mk (((φ.app ((0 : ℕ) : SegalGamma)).app _).app (op ⦋0⦌) x) = SSet.π₀.mk
      (((stepMove Z 0 (SimplexCategory.σ (0 : Fin 1))).app _).app (op ⦋0⦌) u)) :
    let F := hoFamilyFst
      (gridMoveFamily Z (p := edgeShape) (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)))
      (pointFamily (gridModelFamily Z (sidePlace ⦋0⦌)) x)
    SameFamily
      (F ≫ gridMoveFamily Z (p := edgeShape) (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)) ≫
        φ)
      (F ≫ ρ) := by
  intro F
  have hY := isFibrantFamily_stepFamily hZ' ⦋1⦌
  have kM : ∀ p (r : SegalGamma) q, SSet.KanComplex (((gridModelFamily Z p).obj r).obj q) :=
    fun p r q ↦ Codiagonal.kanComplex_level (isTarget_gridDecalage hZ hZ' q) (op p)
  have kD : ∀ p (r : SegalGamma) q, SSet.KanComplex (((gridDecalageFamily Z p).obj r).obj q) :=
    fun p r q ↦ (isTarget_gridDecalage hZ hZ' q).kan (r, op p)
  have hw : ∀ p (r : SegalGamma) q,
      IsWeakEquivalence (((toGridModelFamily Z p).app r).app q) := fun p r q ↦
    Codiagonal.isWeakEquivalence_toLevels (Codiagonal.decalage ((gridPower Z).obj q)) r (op p)
  obtain ⟨a, ha⟩ := (hw (sidePlace ⦋0⦌) ((0 : ℕ) : SegalGamma)
    (op (zeroIndex 2))).bijective_mapπ₀.2 (SSet.π₀.mk x)
  obtain ⟨x₀, rfl⟩ := SSet.π₀.mk_surjective a
  rw [SSet.mapπ₀_mk] at ha
  refine sameFamily_pinned_of_π₀_eq hY (kM _) (kM _) ha.symm ?_
  have hx₀ := congrArg (SSet.mapπ₀ ((φ.app ((0 : ℕ) : SegalGamma)).app (op (zeroIndex 2)))) ha
  simp only [SSet.mapπ₀_mk] at hx₀
  have key := sameFamily_edge_forget hZ hZ' (x := x₀) (u := u) (Eq.trans (congrArg SSet.π₀.mk
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (NatTrans.congr_app hφ ((0 : ℕ) : SegalGamma)) _) (op ⦋0⦌)) x₀).symm)
    (hx₀.trans hx))
  have hm : ∀ {p p' : Fin 2 → SimplexCategory} (g : p' ⟶ p),
      toGridModelFamily Z p ≫ gridMoveFamily Z g =
        gridDecalageMoveFamily Z g ≫ toGridModelFamily Z p' :=
    fun g ↦ NatTrans.ext (funext fun r ↦ toGridModel_move Z r g)
  let i := hoFamilyMap (f := gridDecalageMoveFamily Z
      (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)))
    (g := pointFamily (gridDecalageFamily Z (sidePlace ⦋0⦌)) x₀)
    (f' := gridMoveFamily Z (p := edgeShape) (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)))
    (g' := pointFamily (gridModelFamily Z (sidePlace ⦋0⦌))
      ((((toGridModelFamily Z _).app ((0 : ℕ) : SegalGamma)).app _).app (op ⦋0⦌) x₀))
    (toGridModelFamily Z edgeShape) (𝟙 _) (toGridModelFamily Z (sidePlace ⦋0⦌))
    (hm _).symm ((pointFamily_comp x₀ _).trans (Category.id_comp _).symm)
  refine sameFamily_of_precomp hY (i := i) (fun r ↦ isWeakEquivalence_hoFamilyMap _ _ _ _ _ r
    (kD _ r) (kanComplex_familyUnit_obj r) (kD _ r) (kM _ r) (kanComplex_familyUnit_obj r)
    (kM _ r) (hw _ r) (fun q ↦ isWeakEquivalence_id _) (hw _ r)) ?_
  rw [← Category.assoc, ← Category.assoc i, hoFamilyMap_fst, Category.assoc, Category.assoc, hρ,
    ← Category.assoc (toGridModelFamily Z edgeShape), hm, Category.assoc, hφ]
  exact key

end CosliceTwo

end FusionFieldTheory
