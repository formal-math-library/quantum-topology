/-
Rows with their values as arrows under the units.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowIdle
import Canon.FusionFieldTheory.Proofs.Extension.RowValuationPath
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.Restrictions

/-!
# Rows as arrows under the units

A row with its value is a lax triangle between the boundaries at its cuts. The triangle of a row
cut in two is the composite of those of the parts, paths of rows give commutative squares, and a
row over a curve joined to an idle one gives an isomorphism, whatever the pins of its two cuts.

## Main results

* `FusionFieldTheory.Extension.IsRowValue.homMk_comp`: **composites**.
* `FusionFieldTheory.Extension.IsRowValue.homMk_path`: **squares of paths**.
* `FusionFieldTheory.Extension.IsRowValue.isIso_homMk_idle`,
  `IsRowValue.isIso_homMk_of_path`: **rows joined to idle ones are isomorphisms**.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open scoped Bicategory SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.Extension

open SimplexCategory (σ δ const)

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a b c : LabelBicat hM m}
  {u : levelPoint (pinned (labelCells M m)) 0}

/-- **The triangle of a row cut in two** is the composite of the triangles of its parts. -/
theorem IsRowValue.homMk_comp (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) {κ : (F.obj (lineIndex m ⦋2⦌)) _⦋0⦌}
    {P : levelPoint (pinned (labelCells M m)) 2}
    (hP : mapPoint (pinnedι _) P = (curveCells φ m 2 0).app (op ⦋0⦌) κ)
    {f : a ⟶ b} {g : b ⟶ c} {l : a ⟶ c} (hf : edgeOf _ P 0 1 = f.edge)
    (hg : edgeOf _ P 1 2 = g.edge) (hl : edgeOf _ P 0 2 = l.edge) {F₀ : e ⟶ a} {F₁ : e ⟶ b}
    {F₂ : e ⟶ c} {Vf : F₀ ≫ f ⟶ F₁} {Vg : F₁ ≫ g ⟶ F₂} {Vl : F₀ ≫ l ⟶ F₂}
    (hVf : IsRowValue W u (cutsAt (δ (2 : Fin 3)) κ) Vf)
    (hVg : IsRowValue W u (cutsAt (δ (0 : Fin 3)) κ) Vg)
    (hVl : IsRowValue W u (cutsAt (δ (1 : Fin 3)) κ) Vl) :
    BicatCoslice.homMk (X := (⟨a, F₀⟩ : BicatCoslice e)) (Y := ⟨c, F₂⟩) l Vl =
      BicatCoslice.homMk (X := (⟨a, F₀⟩ : BicatCoslice e)) (Y := ⟨b, F₁⟩) f Vf ≫
        BicatCoslice.homMk (X := (⟨b, F₁⟩ : BicatCoslice e)) (Y := ⟨c, F₂⟩) g Vg :=
  BicatCoslice.homMk_eq (isoOfCell (rowComp hf hg hl))
    (IsRowValue.comp hW hu hP hf hg hl hVf hVg hVl).symm

/-- **Paths of rows give commutative squares** of triangles and cells of the boundaries. -/
theorem IsRowValue.homMk_path (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0)
    {κ₁ : (F.obj (lineIndex m ⦋1⦌)) _⦋1⦌} {κ κ' : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌}
    (hκ : (F.obj (lineIndex m ⦋1⦌)).δ 1 κ₁ = κ) (hκ' : (F.obj (lineIndex m ⦋1⦌)).δ 0 κ₁ = κ')
    (Γ : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌) _⦋1⦌)
    (hΓ : imageAt (pinnedι _) Γ = (curveCells φ m 1 0).app (op ⦋1⦌) κ₁)
    {Fa Fa' : e ⟶ a} {R R' : a ⟶ b} {Fb Fb' : e ⟶ b}
    (hR : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ 1 Γ = R.edge)
    (hR' : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ 0 Γ = R'.edge)
    {V : Fa ≫ R ⟶ Fb} {V' : Fa' ≫ R' ⟶ Fb'} (hV : IsRowValue W u κ V)
    (hV' : IsRowValue W u κ' V') :
    ∃ (wa : Fa ≅ Fa') (wb : Fb ≅ Fb'),
      IsBoundaryIso W u (cutsAt (const ⦋0⦌ ⦋1⦌ 0) κ₁) (columnAt 0 Γ) wa ∧
      IsBoundaryIso W u (cutsAt (const ⦋0⦌ ⦋1⦌ 1) κ₁) (columnAt 1 Γ) wb ∧
      BicatCoslice.homMk (X := (⟨a, Fa⟩ : BicatCoslice e)) (Y := ⟨b, Fb⟩) R V ≫
          (BicatCoslice.cellIso wb).hom =
        (BicatCoslice.cellIso wa).hom ≫
          BicatCoslice.homMk (X := (⟨a, Fa'⟩ : BicatCoslice e)) (Y := ⟨b, Fb'⟩) R' V' := by
  obtain ⟨wa, η, wb, ha, hb, -, h⟩ := hV.path hW hu hκ hκ' Γ hΓ hR hR' hV'
  refine ⟨wa, wb, ha, hb, ?_⟩
  rw [BicatCoslice.comp_cellIso_hom, BicatCoslice.cellIso_hom_comp]
  refine BicatCoslice.homMk_eq η ?_
  rw [Bicategory.whisker_exchange_assoc]
  exact h.symm

/-- A pinned row moves along a path of curves. -/
theorem exists_pinned_rowPath {κ κ' : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌} (γ : SSet.Edge κ κ')
    (r : levelPoint (pinned (labelCells M m)) 1)
    (hr : mapPoint (pinnedι _) r = (curveCells φ m 1 0).app (op ⦋0⦌) κ)
    {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} :
    ∃ Γ : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌) _⦋1⦌,
      ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ 1 Γ = r ∧
      imageAt (pinnedι _) Γ = (curveCells φ m 1 0).app (op ⦋1⦌) γ.edge ∧
      mapPoint (pinnedι _) (((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ 0 Γ) =
        (curveCells φ m 1 0).app (op ⦋0⦌) κ' := by
  let P := ((pinnedι (labelCells M m)).app (op ⦋1⦌)).app (op ⦋0⦌)
  have : HomotopicalAlgebra.Fibration P :=
    fibration_pinnedι_app (isSegalSpace_cells_row hM m) (op ⦋1⦌) (op ⦋0⦌)
  have hd : ∀ i, ((labelCells M m _⦋1⦌) _⦋0⦌).δ i
      ((curveCells φ m 1 0).app (op ⦋1⦌) γ.edge) =
        (curveCells φ m 1 0).app (op ⦋0⦌) ((F.obj (lineIndex m ⦋1⦌)).δ i γ.edge) :=
    fun i ↦ (NatTrans.naturality_apply (curveCells φ m 1 0) (δ i).op _).symm
  obtain ⟨Γ, hsrc, himg⟩ := Canon.exists_lift_edge P r 1 ((curveCells φ m 1 0).app (op ⦋1⦌) γ.edge)
    ((hd 1).trans ((congrArg _ γ.src_eq).trans hr.symm))
  exact ⟨Γ, hsrc, himg, (NatTrans.naturality_apply P (δ 0).op Γ).trans
    ((congrArg _ himg).trans ((hd 0).trans (congrArg _ γ.tgt_eq)))⟩

section Still

variable {κ₀ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌}

/-- A curve cut several times at one time. -/
abbrev stillCut (n : ℕ) (κ₀ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌) :
    (F.obj (lineIndex m ⦋n⦌)) _⦋0⦌ :=
  cutsAt (const ⦋n⦌ ⦋0⦌ 0) κ₀

/-- The cuts of a curve cut at one time are such cuts. -/
theorem cutsAt_stillCut {n n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) :
    cutsAt θ (stillCut n κ₀) = stillCut n' κ₀ :=
  (cutsAt_cutsAt _ _ κ₀).trans (congrArg (cutsAt · κ₀) (Subsingleton.elim _ _))

/-- Pins of the cuts over one value give the rows at one time. -/
theorem exists_stillRow {n : ℕ} (g : Fin (n + 1) → levelPoint (pinned (labelCells M m)) 0)
    (hg : ∀ i, imageAt (pinnedι _) (g i) = (curveCells φ m 0 0).app (op ⦋0⦌) κ₀) :
    ∃ K : levelPoint (pinned (labelCells M m)) n,
      mapPoint (pinnedι _) K = (curveCells φ m n 0).app (op ⦋0⦌) (stillCut n κ₀) ∧
      ∀ i, levelMap (const ⦋0⦌ ⦋n⦌ i) K = g i := by
  refine exists_pinned_gridFamily (Y := labelCells M m)
    ((curveCells φ m n 0).app (op ⦋0⦌) (stillCut n κ₀)) g fun i ↦ (hg i).trans ?_
  refine Eq.trans ?_ (congrArg (fun t ↦ t.app (op ⦋0⦌) (stillCut n κ₀))
    (curveCells_map φ (const ⦋0⦌ ⦋n⦌ i) (𝟙 ⦋0⦌))).symm
  refine congrArg ((curveCells φ m 0 0).app (op ⦋0⦌)) (Eq.symm ?_)
  exact (cutsAt_stillCut _).trans ((congrArg (cutsAt · κ₀) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
    (cutsAt_id κ₀))

/-- An edge of rows at one time is the row at one time with the pins of its two ends. -/
theorem edgeOf_eq_of_still {n : ℕ} {K : levelPoint (pinned (labelCells M m)) n}
    (hK : mapPoint (pinnedι _) K = (curveCells φ m n 0).app (op ⦋0⦌) (stillCut n κ₀))
    {i j : Fin (n + 1)} (hij : i ≤ j) {r : levelPoint (pinned (labelCells M m)) 1}
    (hr : mapPoint (pinnedι _) r = (curveCells φ m 1 0).app (op ⦋0⦌) (stillCut 1 κ₀))
    (h₀ : levelMap (const ⦋0⦌ ⦋n⦌ i) K = startOf r)
    (h₁ : levelMap (const ⦋0⦌ ⦋n⦌ j) K = endOf r) : edgeOf _ K i j = r := by
  refine pinned_gridFamily_ext ?_ fun v ↦ ?_
  · refine (levelMap_mapPoint (pinnedι _) _ K).symm.trans ((congrArg (levelMap _) hK).trans ?_)
    exact ((congrArg (fun t ↦ t.app (op ⦋0⦌) (stillCut n κ₀))
      (curveCells_map φ _ (𝟙 ⦋0⦌))).trans
        (congrArg ((curveCells φ m 1 0).app (op ⦋0⦌)) (cutsAt_stillCut _))).trans hr.symm
  · obtain ⟨e₀, e₁⟩ := IsPinned.levelMap_edge_vertex K hij
    fin_cases v
    · show levelMap (const ⦋0⦌ ⦋1⦌ 0) _ = levelMap (const ⦋0⦌ ⦋1⦌ 0) r
      rw [show const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = δ (1 : Fin 2) by decide]
      exact e₀.trans h₀
    · show levelMap (const ⦋0⦌ ⦋1⦌ 1) _ = levelMap (const ⦋0⦌ ⦋1⦌ 1) r
      rw [show const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = δ (0 : Fin 2) by decide]
      exact e₁.trans h₁

/-- The triangles of two rows at one time with the pins exchanged compose to the identity. -/
theorem homMk_comp_eq_id_of_still (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) {R : a ⟶ b} {R' : b ⟶ a}
    (hR : mapPoint (pinnedι _) R.edge = (curveCells φ m 1 0).app (op ⦋0⦌) (stillCut 1 κ₀))
    (hR' : mapPoint (pinnedι _) R'.edge = (curveCells φ m 1 0).app (op ⦋0⦌) (stillCut 1 κ₀))
    (h₁ : endOf R.edge = startOf R'.edge) (h₂ : endOf R'.edge = startOf R.edge)
    {Fa : e ⟶ a} {Fb : e ⟶ b} {V : Fa ≫ R ⟶ Fb} {V' : Fb ≫ R' ⟶ Fa}
    (hV : IsRowValue W u (stillCut 1 κ₀) V) (hV' : IsRowValue W u (stillCut 1 κ₀) V') :
    BicatCoslice.homMk (X := (⟨a, Fa⟩ : BicatCoslice e)) (Y := ⟨b, Fb⟩) R V ≫
        BicatCoslice.homMk (X := (⟨b, Fb⟩ : BicatCoslice e)) (Y := ⟨a, Fa⟩) R' V' = 𝟙 _ := by
  set x := startOf R.edge with hxdef
  have hcut : ∀ v : Fin 2, cutsAt (const ⦋0⦌ ⦋1⦌ v) (stillCut 1 κ₀) = κ₀ := fun v ↦
    (cutsAt_stillCut _).trans ((congrArg (cutsAt · κ₀) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
      (cutsAt_id κ₀))
  have hv : ∀ {p q : LabelBicat hM m} (S : p ⟶ q),
      mapPoint (pinnedι _) S.edge = (curveCells φ m 1 0).app (op ⦋0⦌) (stillCut 1 κ₀) →
      imageAt (pinnedι _) (startOf S.edge) = (curveCells φ m 0 0).app (op ⦋0⦌) κ₀ := by
    intro p q S hS
    refine Eq.trans ?_ (congrArg ((curveCells φ m 0 0).app (op ⦋0⦌)) (hcut 0))
    exact (congrArg (imageAt (pinnedι _)) (congrArg (levelMap · S.edge)
      (by decide : δ (1 : Fin 2) = const ⦋0⦌ ⦋1⦌ 0))).trans (imageAt_vertex_of_row hS 0)
  obtain ⟨P, hP, hPv⟩ := exists_stillRow (φ := φ) (κ₀ := κ₀) ![x, startOf R'.edge, x] (by
    intro i
    fin_cases i
    exacts [hv R hR, hv R' hR', hv R hR])
  have hl₁ : mapPoint (pinnedι _) (levelMap (σ (0 : Fin 1)) x) =
      (curveCells φ m 1 0).app (op ⦋0⦌) (stillCut 1 κ₀) := by
    refine (levelMap_mapPoint (pinnedι _) _ x).symm.trans ((congrArg (levelMap _) (hv R hR)).trans
      ((congrArg (fun t : F.obj (lineIndex m ⦋0⦌) ⟶ _ ↦ t.app (op ⦋0⦌) κ₀)
        (curveCells_map φ (σ (0 : Fin 1)) (𝟙 ⦋0⦌))).trans ?_))
    exact congrArg ((curveCells φ m 1 0).app (op ⦋0⦌))
      (congrArg (cutsAt · κ₀) (Subsingleton.elim _ _))
  have hend : ∀ v : Fin 2, levelMap (δ v) (levelMap (σ (0 : Fin 1)) x) = x := fun v ↦
    (IsPinned.levelMap_levelMap (Subsingleton.elim _ (const ⦋0⦌ ⦋0⦌ 0)) x).trans
      (levelMap_const_self x)
  let l : a ⟶ a := ⟨levelMap (σ (0 : Fin 1)) x, (congrArg (markOf _) (hend 1)).trans R.start_eq,
    (congrArg (markOf _) (hend 0)).trans R.start_eq⟩
  have hf : edgeOf _ P 0 1 = R.edge :=
    edgeOf_eq_of_still hP (by decide) hR (hPv 0) ((hPv 1).trans h₁.symm)
  have hg : edgeOf _ P 1 2 = R'.edge :=
    edgeOf_eq_of_still hP (by decide) hR' (hPv 1) ((hPv 2).trans h₂.symm)
  have hl : edgeOf _ P 0 2 = l.edge := edgeOf_eq_of_still hP (by decide) hl₁
    ((hPv 0).trans (hend 1).symm) ((hPv 2).trans (hend 0).symm)
  have hFa : IsBoundary W u κ₀ x Fa.edge := hcut 0 ▸ hV.isBoundary.1
  obtain ⟨Vl, hVl⟩ := exists_isRowValue (R := l) (Fa := Fa) (Fb := Fa) (κ := stillCut 1 κ₀) hW hu
    hl₁ (by rw [hcut 0, show startOf l.edge = x from hend 1]; exact hFa)
    (by rw [hcut 1, show endOf l.edge = x from hend 0]; exact hFa)
  rw [← IsRowValue.homMk_comp hW hu hP hf hg hl (by rw [cutsAt_stillCut]; exact hV)
    (by rw [cutsAt_stillCut]; exact hV') (by rw [cutsAt_stillCut]; exact hVl)]
  have hσ : stillCut 1 κ₀ = cutsAt (σ (0 : Fin 1)) κ₀ :=
    congrArg (cutsAt · κ₀) (Subsingleton.elim _ _)
  obtain ⟨_, h⟩ := IsRowValue.idle (R := l) (x := x) rfl (hσ ▸ hVl)
  rw [eqToHom_refl, Category.comp_id] at h
  rw [BicatCoslice.id_eq_homMk]
  exact BicatCoslice.homMk_eq (idleIso l rfl) h.symm

/-- **A row over a curve cut twice at one time is an isomorphism**, whatever the pins of its two
ends. -/
theorem IsRowValue.isIso_homMk_idle (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) {Fa : e ⟶ a} {R : a ⟶ b} {Fb : e ⟶ b}
    (hR : mapPoint (pinnedι _) R.edge = (curveCells φ m 1 0).app (op ⦋0⦌) (stillCut 1 κ₀))
    {V : Fa ≫ R ⟶ Fb} (hV : IsRowValue W u (stillCut 1 κ₀) V) :
    IsIso (BicatCoslice.homMk (X := (⟨a, Fa⟩ : BicatCoslice e)) (Y := ⟨b, Fb⟩) R V) := by
  have hcut : ∀ v : Fin 2, cutsAt (const ⦋0⦌ ⦋1⦌ v) (stillCut 1 κ₀) = κ₀ := fun v ↦
    (cutsAt_stillCut _).trans ((congrArg (cutsAt · κ₀) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
      (cutsAt_id κ₀))
  have hst : levelMap (const ⦋0⦌ ⦋1⦌ 0) R.edge = startOf R.edge ∧
      levelMap (const ⦋0⦌ ⦋1⦌ 1) R.edge = endOf R.edge :=
    ⟨congrArg (levelMap · R.edge) (by decide), congrArg (levelMap · R.edge) (by decide)⟩
  obtain ⟨r, hr, hrv⟩ := exists_stillRow (φ := φ) (κ₀ := κ₀)
    ![endOf R.edge, startOf R.edge] (by
      intro i
      fin_cases i
      · exact (congrArg (imageAt _) hst.2.symm).trans
          ((imageAt_vertex_of_row hR 1).trans (congrArg _ (hcut 1)))
      · exact (congrArg (imageAt _) hst.1.symm).trans
          ((imageAt_vertex_of_row hR 0).trans (congrArg _ (hcut 0))))
  have hr₀ : startOf r = endOf R.edge :=
    (congrArg (levelMap · r) (by decide : δ (1 : Fin 2) = const ⦋0⦌ ⦋1⦌ 0)).trans (hrv 0)
  have hr₁ : endOf r = startOf R.edge :=
    (congrArg (levelMap · r) (by decide : δ (0 : Fin 2) = const ⦋0⦌ ⦋1⦌ 1)).trans (hrv 1)
  let R' : b ⟶ a := ⟨r, (congrArg (markOf _) hr₀).trans R.end_eq,
    (congrArg (markOf _) hr₁).trans R.start_eq⟩
  obtain ⟨hFa, hFb⟩ := hV.isBoundary
  obtain ⟨V', hV'⟩ := exists_isRowValue (R := R') (Fa := Fb) (Fb := Fa) (κ := stillCut 1 κ₀) hW hu
    hr (by rw [hcut 0, show startOf R'.edge = endOf R.edge from hr₀]; exact hcut 1 ▸ hFb)
    (by rw [hcut 1, show endOf R'.edge = startOf R.edge from hr₁]; exact hcut 0 ▸ hFa)
  exact ⟨_, homMk_comp_eq_id_of_still hW hu hR hr hr₀.symm hr₁ hV hV',
    homMk_comp_eq_id_of_still hW hu hr hR hr₁ hr₀.symm hV' hV⟩

end Still

/-- Pins at the ends of a path of rows keep their marks. -/
theorem markOf_levelMap_δ_of_path (Γ : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌) _⦋1⦌) (v : Fin 2) :
    markOf (pinnedMark _) (levelMap (δ v) (((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ 0 Γ)) =
      markOf (pinnedMark _) (levelMap (δ v) (((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ 1 Γ)) :=
  IsMarked.mark_eq_of_π₀_eq _ ((congrArg SSet.π₀.mk (SSet.δ_naturality_apply _ 0 Γ)).trans
    ((SSet.π₀.sound (SSet.Edge.mk' (faceAt (δ v) Γ))).symm.trans
      (congrArg SSet.π₀.mk (SSet.δ_naturality_apply _ 1 Γ).symm)))

/-- **A row over a curve joined to an idle one is an isomorphism.** -/
theorem IsRowValue.isIso_homMk_of_path (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0)
    (hue : markOf (pinnedMark _) u = e.mark)
    {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌} {κ₀ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌}
    (γ : SSet.Edge κ (stillCut 1 κ₀)) {Fa : e ⟶ a} {R : a ⟶ b} {Fb : e ⟶ b}
    (hR : mapPoint (pinnedι _) R.edge = (curveCells φ m 1 0).app (op ⦋0⦌) κ)
    {V : Fa ≫ R ⟶ Fb} (hV : IsRowValue W u κ V) :
    IsIso (BicatCoslice.homMk (X := (⟨a, Fa⟩ : BicatCoslice e)) (Y := ⟨b, Fb⟩) R V) := by
  obtain ⟨Γ, hΓ₁, hΓ, hΓ₀⟩ := exists_pinned_rowPath (φ := φ) (hM := hM) γ R.edge hR
  let R' : a ⟶ b := ⟨((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ 0 Γ,
    (markOf_levelMap_δ_of_path Γ 1).trans (hΓ₁ ▸ R.start_eq),
    (markOf_levelMap_δ_of_path Γ 0).trans (hΓ₁ ▸ R.end_eq)⟩
  obtain ⟨Fa', hFa'⟩ := exists_isBoundary (a := a) (e := e) hW hu hue
    (x := startOf R'.edge) (κ := cutsAt (const ⦋0⦌ ⦋1⦌ 0) (stillCut 1 κ₀))
    ((congrArg (imageAt _) (congrArg (levelMap · R'.edge)
      (by decide : δ (1 : Fin 2) = const ⦋0⦌ ⦋1⦌ 0))).trans (imageAt_vertex_of_row hΓ₀ 0))
    R'.start_eq
  obtain ⟨Fb', hFb'⟩ := exists_isBoundary (a := b) (e := e) hW hu hue
    (x := endOf R'.edge) (κ := cutsAt (const ⦋0⦌ ⦋1⦌ 1) (stillCut 1 κ₀))
    ((congrArg (imageAt _) (congrArg (levelMap · R'.edge)
      (by decide : δ (0 : Fin 2) = const ⦋0⦌ ⦋1⦌ 1))).trans (imageAt_vertex_of_row hΓ₀ 1))
    R'.end_eq
  obtain ⟨V', hV'⟩ := exists_isRowValue (R := R') hW hu hΓ₀ hFa' hFb'
  obtain ⟨wa, wb, -, -, h⟩ := hV.homMk_path hW hu γ.src_eq γ.tgt_eq Γ hΓ hΓ₁ rfl hV'
  have := hV'.isIso_homMk_idle hW hu hΓ₀
  rw [← Iso.eq_comp_inv] at h
  rw [h]
  infer_instance

end FusionFieldTheory.Extension
