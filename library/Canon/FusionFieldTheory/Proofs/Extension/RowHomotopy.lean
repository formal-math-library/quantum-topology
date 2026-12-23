/-
Values on a pair of rows, there and back, moved along a path of curves.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowArrow
import Canon.FusionFieldTheory.Proofs.Extension.RowRestrict

/-!
# Split values along paths of curves

A curve cut at three times, equal at the outer two, has two rows, there and back. Let their values
be an invertible boundary beside cells into and out of one 1-morphism, split by an isomorphism to
the middle boundary. Along a path of such curves the pins of the cuts move by paths, shared at the
middle and at the outer cuts, so the values at the other end are again of this form, with the two
cells composed with the cells of the paths of the rows. Strict boundaries on the cylinder of a
diagram of curves so move such values between the boundaries at its two ends.

## Main results

* `FusionFieldTheory.Extension.split_of_moves`: moved split values are split.
* `FusionFieldTheory.Extension.exists_rowPair_transport`: **split values move along paths.**
* `FusionFieldTheory.Extension.exists_rowPair_homotopy`: split values move along strict
  homotopies of boundaries.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open SSet.modelCategoryQuillen
open MonoidalCategory (tensorRight)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex lineIndex)
open SimplexCategory (δ const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Bicategory

variable {B : Type*} [Bicategory B] {e a b : B}

/-- A square of values read backwards. -/
theorem move_symm {Fa Fa' : e ⟶ a} {Fb Fb' : e ⟶ b} {f f' : a ⟶ b} (wa : Fa ≅ Fa') (η : f ≅ f')
    (wb : Fb ≅ Fb') {V : Fa ≫ f ⟶ Fb} {V' : Fa' ≫ f' ⟶ Fb'}
    (h : V ≫ wb.hom = wa.hom ▷ f ≫ Fa' ◁ η.hom ≫ V') :
    V' ≫ wb.inv = wa.inv ▷ f' ≫ Fa ◁ η.inv ≫ V := by
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, h, Bicategory.whisker_exchange_assoc]
  simp

/-- **Moved split values are split.** -/
theorem split_of_moves {Fa Fa' : e ⟶ a} {F₁ F₁' : e ⟶ b} {f f' R : a ⟶ b} {g g' : b ⟶ a}
    (wa : Fa ≅ Fa') (wb : F₁ ≅ F₁') (η₁ : f' ≅ f) (η₂ : g' ≅ g) (w : Fa ≫ R ≅ F₁) (cf : f ⟶ R)
    (cg : R ≫ g ⟶ 𝟙 a) {V : Fa' ≫ f' ⟶ F₁'} {V' : F₁' ≫ g' ⟶ Fa'}
    (hV : (Fa ◁ cf ≫ w.hom) ≫ wb.hom = wa.hom ▷ f ≫ Fa' ◁ η₁.inv ≫ V)
    (hV' : (w.inv ▷ g ≫ (α_ _ _ _).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom) ≫ wa.hom =
      wb.hom ▷ g ≫ F₁' ◁ η₂.inv ≫ V') :
    V = Fa' ◁ (η₁.hom ≫ cf) ≫ (Bicategory.whiskerRightIso wa.symm R ≪≫ w ≪≫ wb).hom ∧
      V' = (Bicategory.whiskerRightIso wa.symm R ≪≫ w ≪≫ wb).inv ▷ g' ≫ (α_ _ _ _).hom ≫
        Fa' ◁ (R ◁ η₂.hom ≫ cg) ≫ (ρ_ Fa').hom := by
  constructor
  · rw [← cancel_epi (wa.hom ▷ f ≫ Fa' ◁ η₁.inv), Category.assoc, ← hV]
    simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.symm_hom,
      Bicategory.whiskerLeft_comp, Category.assoc, Bicategory.whiskerLeft_inv_hom_assoc]
    rw [← Bicategory.whisker_exchange_assoc, Bicategory.hom_inv_whiskerRight_assoc]
  · rw [← cancel_epi (wb.hom ▷ g ≫ F₁' ◁ η₂.inv), Category.assoc, ← hV']
    simp only [Iso.trans_inv, Bicategory.whiskerRightIso_inv, Iso.symm_inv,
      Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [Bicategory.whisker_exchange_assoc, Bicategory.hom_inv_whiskerRight_assoc,
      Bicategory.whisker_exchange_assoc, Bicategory.whisker_exchange_assoc,
      Bicategory.associator_naturality_right_assoc,
      Bicategory.whiskerLeft_whiskerLeft_inv_hom_assoc,
      Bicategory.associator_naturality_left_assoc, ← Bicategory.whisker_exchange_assoc,
      Bicategory.rightUnitor_naturality]

end Bicategory

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a b : LabelBicat hM m}
  {u : levelPoint (pinned (labelCells M m)) 0}

/-- Pins at the two ends of a path keep their marks. -/
theorem markOf_δ_path (x : ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋1⦌) (i j : Fin 2) :
    markOf (pinnedMark _) (((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ i x) =
      markOf (pinnedMark _) (((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ j x) := by
  have h := IsMarked.mark_eq_of_π₀_eq (pinnedMark (labelCells M m))
    (SSet.π₀.sound (SSet.Edge.mk' x))
  fin_cases i <;> fin_cases j
  exacts [rfl, h.symm, h, rfl]

/-- A path of pins over the value at a cut of a path, with given pins at one end. -/
theorem exists_pinPath {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} (i : Fin 2)
    (γ : (F.obj (lineIndex m ⦋0⦌)) _⦋1⦌) (x : levelPoint (pinned (labelCells M m)) 0)
    (hx : imageAt (pinnedι _) x =
      (curveCells φ m 0 0).app (op ⦋0⦌) ((F.obj (lineIndex m ⦋0⦌)).δ i γ)) :
    ∃ y : ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋1⦌,
      ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ i y = x ∧
      imageAt (pinnedι _) y = (curveCells φ m 0 0).app (op ⦋1⦌) γ := by
  let P := ((pinnedι (labelCells M m)).app (op ⦋0⦌)).app (op ⦋0⦌)
  have : HomotopicalAlgebra.Fibration P :=
    fibration_pinnedι_app (isSegalSpace_cells_row hM m) (op ⦋0⦌) (op ⦋0⦌)
  exact Canon.exists_lift_edge P x i _
    ((SSet.δ_naturality_apply (curveCells φ m 0 0) i γ).symm.trans hx.symm)

/-- The path of rows over a path of curves with given paths of pins at the cuts. -/
theorem exists_rowPath_of_pins
    (γ : (F.obj (lineIndex m ⦋1⦌)) _⦋1⦌)
    (y : Fin 2 → ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋1⦌)
    (hy : ∀ v, imageAt (pinnedι _) (y v) =
      (curveCells φ m 0 0).app (op ⦋1⦌) (cutsAt (const ⦋0⦌ ⦋1⦌ v) γ))
    (i : Fin 2) {r : a ⟶ b}
    (hr : mapPoint (pinnedι _) r.edge =
      (curveCells φ m 1 0).app (op ⦋0⦌) ((F.obj (lineIndex m ⦋1⦌)).δ i γ))
    (h₀ : ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ i (y 0) = startOf r.edge)
    (h₁ : ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ i (y 1) = endOf r.edge) :
    ∃ Γ : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌) _⦋1⦌,
      imageAt (pinnedι _) Γ = (curveCells φ m 1 0).app (op ⦋1⦌) γ ∧
      (∀ v, columnAt v Γ = y v) ∧
      ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ i Γ = r.edge ∧
      ∀ j : Fin 2, ∃ r' : a ⟶ b, ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ j Γ = r'.edge ∧
        mapPoint (pinnedι _) r'.edge =
          (curveCells φ m 1 0).app (op ⦋0⦌) ((F.obj (lineIndex m ⦋1⦌)).δ j γ) ∧
        startOf r'.edge = ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ j (y 0) ∧
        endOf r'.edge = ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ j (y 1) := by
  obtain ⟨Γ, hΓ, hcol⟩ := exists_pinned_gridFamily (Y := labelCells M m)
    ((curveCells φ m 1 0).app (op ⦋1⦌) γ) y fun v ↦ (hy v).trans
      (congrArg (fun t ↦ t.app (op ⦋1⦌) γ)
        (curveCells_map φ (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌))).symm
  have himg : ∀ j : Fin 2, imageAt (pinnedι _) (((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ j Γ) =
      (curveCells φ m 1 0).app (op ⦋0⦌) ((F.obj (lineIndex m ⦋1⦌)).δ j γ) := fun j ↦
    (SSet.δ_naturality_apply _ j Γ).trans ((congrArg _ hΓ).trans
      (SSet.δ_naturality_apply (curveCells φ m 1 0) j γ).symm)
  have hend : ∀ j v, levelMap (const ⦋0⦌ ⦋1⦌ v)
      (((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ j Γ) =
        ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ j (y v) := fun j v ↦
    (SSet.δ_naturality_apply _ j Γ).trans (congrArg _ (hcol v))
  have hst : ∀ p : levelPoint (pinned (labelCells M m)) 1,
      startOf p = levelMap (const ⦋0⦌ ⦋1⦌ 0) p ∧ endOf p = levelMap (const ⦋0⦌ ⦋1⦌ 1) p :=
    fun p ↦ ⟨congrArg (levelMap · p) (by decide), congrArg (levelMap · p) (by decide)⟩
  have hi : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ i Γ = r.edge := by
    refine pinned_gridFamily_ext ((himg i).trans hr.symm) fun v ↦ (hend i v).trans ?_
    fin_cases v
    · exact h₀.trans (hst _).1
    · exact h₁.trans (hst _).2
  refine ⟨Γ, hΓ, hcol, hi, fun j ↦ ?_⟩
  have hs := (hst (((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ j Γ)).1.trans (hend j 0)
  have ht := (hst (((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ j Γ)).2.trans (hend j 1)
  exact ⟨⟨_, (congrArg (markOf _) hs).trans ((markOf_δ_path (y 0) j i).trans
      ((congrArg (markOf _) h₀).trans r.start_eq)),
    (congrArg (markOf _) ht).trans ((markOf_δ_path (y 1) j i).trans
      ((congrArg (markOf _) h₁).trans r.end_eq))⟩, rfl, himg j, hs, ht⟩

/-- **Split values move along paths.** Along a path of curves cut at three times, equal at the
outer two, the values on the two rows at the end `d` of the form of an invertible boundary beside
cells, split at the middle boundary, give values of this form at the other end. -/
theorem exists_rowPair_transport (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) (hue : markOf (pinnedMark _) u = e.mark)
    (κ₁ : (F.obj (lineIndex m ⦋2⦌)) _⦋1⦌)
    (hout : cutsAt (const ⦋0⦌ ⦋2⦌ 0) κ₁ = cutsAt (const ⦋0⦌ ⦋2⦌ 2) κ₁) (d : Fin 2)
    {f : a ⟶ b} {g : b ⟶ a}
    (hf : mapPoint (pinnedι _) f.edge = (curveCells φ m 1 0).app (op ⦋0⦌)
      (cutsAt (δ (2 : Fin 3)) ((F.obj (lineIndex m ⦋2⦌)).δ d κ₁)))
    (hg : mapPoint (pinnedι _) g.edge = (curveCells φ m 1 0).app (op ⦋0⦌)
      (cutsAt (δ (0 : Fin 3)) ((F.obj (lineIndex m ⦋2⦌)).δ d κ₁)))
    {Fa : e ⟶ a} {F₁ : e ⟶ b} (hFa : DimensionTwo.DualPart.IsInvertible Fa) {R : a ⟶ b}
    {w : Fa ≫ R ≅ F₁} {cf : f ⟶ R} {cg : R ≫ g ⟶ 𝟙 a}
    (hVf : IsRowValue W u (cutsAt (δ (2 : Fin 3)) ((F.obj (lineIndex m ⦋2⦌)).δ d κ₁))
      (Fa ◁ cf ≫ w.hom))
    (hVg : IsRowValue W u (cutsAt (δ (0 : Fin 3)) ((F.obj (lineIndex m ⦋2⦌)).δ d κ₁))
      (w.inv ▷ g ≫ (α_ _ _ _).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom)) :
    ∃ (f' : a ⟶ b) (g' : b ⟶ a) (Fa' : e ⟶ a) (F₁' : e ⟶ b) (w' : Fa' ≫ R ≅ F₁')
      (η₁ : f' ≅ f) (η₂ : g' ≅ g),
      DimensionTwo.DualPart.IsInvertible Fa' ∧
      mapPoint (pinnedι _) f'.edge = (curveCells φ m 1 0).app (op ⦋0⦌)
        (cutsAt (δ (2 : Fin 3)) ((F.obj (lineIndex m ⦋2⦌)).δ d.rev κ₁)) ∧
      mapPoint (pinnedι _) g'.edge = (curveCells φ m 1 0).app (op ⦋0⦌)
        (cutsAt (δ (0 : Fin 3)) ((F.obj (lineIndex m ⦋2⦌)).δ d.rev κ₁)) ∧
      startOf f'.edge = endOf g'.edge ∧ endOf f'.edge = startOf g'.edge ∧
      IsRowValue W u (cutsAt (δ (2 : Fin 3)) ((F.obj (lineIndex m ⦋2⦌)).δ d.rev κ₁))
        (Fa' ◁ (η₁.hom ≫ cf) ≫ w'.hom) ∧
      IsRowValue W u (cutsAt (δ (0 : Fin 3)) ((F.obj (lineIndex m ⦋2⦌)).δ d.rev κ₁))
        (w'.inv ▷ g' ≫ (α_ _ _ _).hom ≫ Fa' ◁ (R ◁ η₂.hom ≫ cg) ≫ (ρ_ Fa').hom) := by
  -- the cuts of the path and of its ends
  let c : Fin 3 → (F.obj (lineIndex m ⦋0⦌)) _⦋1⦌ := fun v ↦ cutsAt (const ⦋0⦌ ⦋2⦌ v) κ₁
  have hδ : ∀ {N : ℕ} (θ : ⦋N⦌ ⟶ ⦋2⦌) (j : Fin 2),
      (F.obj (lineIndex m ⦋N⦌)).δ j (cutsAt θ κ₁) =
        cutsAt θ ((F.obj (lineIndex m ⦋2⦌)).δ j κ₁) :=
    fun θ j ↦ (SSet.δ_naturality_apply _ j κ₁).symm
  have hcc : ∀ {n : ℕ} (θ : ⦋1⦌ ⟶ ⦋2⦌) (v : Fin 2) (k : Fin 3)
      (x : (F.obj (lineIndex m ⦋2⦌)) _⦋n⦌), const ⦋0⦌ ⦋1⦌ v ≫ θ = const ⦋0⦌ ⦋2⦌ k →
      cutsAt (const ⦋0⦌ ⦋1⦌ v) (cutsAt θ x) = cutsAt (const ⦋0⦌ ⦋2⦌ k) x :=
    fun θ v k x h ↦ (cutsAt_cutsAt _ _ x).trans (congrArg (cutsAt · x) h)
  obtain ⟨hFaB, hF₁B⟩ := hVf.isBoundary
  obtain ⟨-, hFaB'⟩ := hVg.isBoundary
  obtain ⟨hF₁B', -⟩ := hVg.isBoundary
  have hcol : ∀ {κ κ' : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌}
      {x x' : levelPoint (pinned (labelCells M m)) 0} {E : levelPoint (pinned (labelCells M m)) 1},
      IsBoundary W u κ x E → IsBoundary W u κ' x' E → x = x' := fun h h' ↦
    (degenerateColumn_zero _).symm.trans ((h.column 1).symm.trans
      ((h'.column 1).trans (degenerateColumn_zero _)))
  have h₀₂ : endOf g.edge = startOf f.edge := hcol hFaB' hFaB
  have h₁₁ : startOf g.edge = endOf f.edge := hcol hF₁B' hF₁B
  -- paths of the pins
  have hst : ∀ p : levelPoint (pinned (labelCells M m)) 1,
      startOf p = levelMap (const ⦋0⦌ ⦋1⦌ 0) p ∧ endOf p = levelMap (const ⦋0⦌ ⦋1⦌ 1) p :=
    fun p ↦ ⟨congrArg (levelMap · p) (by decide), congrArg (levelMap · p) (by decide)⟩
  obtain ⟨y₀, hy₀, hy₀'⟩ := exists_pinPath (φ := φ) (hM := hM) d (c 0) (startOf f.edge)
    ((congrArg (imageAt _) (hst _).1).trans ((imageAt_vertex_of_row hf 0).trans
      (congrArg ((curveCells φ m 0 0).app (op ⦋0⦌))
        ((hcc _ 0 0 _ (by decide)).trans (hδ _ d).symm))))
  obtain ⟨y₁, hy₁, hy₁'⟩ := exists_pinPath (φ := φ) (hM := hM) d (c 1) (endOf f.edge)
    ((congrArg (imageAt _) (hst _).2).trans ((imageAt_vertex_of_row hf 1).trans
      (congrArg ((curveCells φ m 0 0).app (op ⦋0⦌))
        ((hcc _ 1 1 _ (by decide)).trans (hδ _ d).symm))))
  -- paths of the rows
  obtain ⟨Γf, hΓf, hΓfc, hΓfd, hrowf⟩ := exists_rowPath_of_pins (φ := φ) (hM := hM)
    (cutsAt (δ (2 : Fin 3)) κ₁) ![y₀, y₁]
    (Fin.forall_fin_two.2 ⟨hy₀'.trans (congrArg _ (hcc _ 0 0 κ₁ (by decide)).symm),
      hy₁'.trans (congrArg _ (hcc _ 1 1 κ₁ (by decide)).symm)⟩) d (r := f)
    (hf.trans (congrArg _ (hδ _ d).symm)) hy₀ hy₁
  obtain ⟨Γg, hΓg, hΓgc, hΓgd, hrowg⟩ := exists_rowPath_of_pins (φ := φ) (hM := hM)
    (cutsAt (δ (0 : Fin 3)) κ₁) ![y₁, y₀]
    (Fin.forall_fin_two.2 ⟨hy₁'.trans (congrArg _ (hcc _ 0 1 κ₁ (by decide)).symm),
      hy₀'.trans (congrArg _ ((hcc _ 1 2 κ₁ (by decide)).trans hout.symm).symm)⟩) d (r := g)
    (hg.trans (congrArg _ (hδ _ d).symm)) (hy₁.trans h₁₁.symm) (hy₀.trans h₀₂.symm)
  obtain ⟨f', hf'Γ, hf', hf's, hf't⟩ := hrowf d.rev
  obtain ⟨g', hg'Γ, hg', hg's, hg't⟩ := hrowg d.rev
  rw [hδ] at hf' hg'
  -- boundaries and values at the other end
  have hfs : imageAt (pinnedι _) (startOf f'.edge) = (curveCells φ m 0 0).app (op ⦋0⦌)
      (cutsAt (const ⦋0⦌ ⦋1⦌ 0) (cutsAt (δ (2 : Fin 3)) ((F.obj _).δ d.rev κ₁))) :=
    (congrArg (imageAt _) (hst _).1).trans (imageAt_vertex_of_row hf' 0)
  have hft : imageAt (pinnedι _) (endOf f'.edge) = (curveCells φ m 0 0).app (op ⦋0⦌)
      (cutsAt (const ⦋0⦌ ⦋1⦌ 1) (cutsAt (δ (2 : Fin 3)) ((F.obj _).δ d.rev κ₁))) :=
    (congrArg (imageAt _) (hst _).2).trans (imageAt_vertex_of_row hf' 1)
  obtain ⟨Fa', hFa'B⟩ := exists_isBoundary (a := a) (e := e) hW hu hue hfs f'.start_eq
  obtain ⟨F₁', hF₁'B⟩ := exists_isBoundary (a := b) (e := e) hW hu hue hft f'.end_eq
  have hmid : endOf f'.edge = startOf g'.edge := hf't.trans hg's.symm
  have hends : startOf f'.edge = endOf g'.edge := hf's.trans hg't.symm
  have hc₁ : cutsAt (const ⦋0⦌ ⦋1⦌ 0) (cutsAt (δ (0 : Fin 3)) ((F.obj _).δ d.rev κ₁)) =
      cutsAt (const ⦋0⦌ ⦋1⦌ 1) (cutsAt (δ (2 : Fin 3)) ((F.obj _).δ d.rev κ₁)) :=
    (hcc _ 0 1 _ (by decide)).trans (hcc _ 1 1 _ (by decide)).symm
  have hc₂ : cutsAt (const ⦋0⦌ ⦋1⦌ 1) (cutsAt (δ (0 : Fin 3)) ((F.obj _).δ d.rev κ₁)) =
      cutsAt (const ⦋0⦌ ⦋1⦌ 0) (cutsAt (δ (2 : Fin 3)) ((F.obj _).δ d.rev κ₁)) :=
    (hcc _ 1 2 _ (by decide)).trans (((hδ _ d.rev).symm.trans ((congrArg _ hout.symm).trans
      (hδ _ d.rev))).trans (hcc _ 0 0 _ (by decide)).symm)
  obtain ⟨V, hV⟩ := exists_isRowValue (R := f') hW hu hf' hFa'B hF₁'B
  obtain ⟨V', hV'⟩ := exists_isRowValue (R := g') (Fa := F₁') (Fb := Fa') hW hu hg'
    (by rw [hc₁, ← hmid]; exact hF₁'B) (by rw [hc₂, ← hends]; exact hFa'B)
  -- the cells of the paths, in either direction
  have hcols : cutsAt (const ⦋0⦌ ⦋1⦌ 0) (cutsAt (δ (0 : Fin 3)) κ₁) =
        cutsAt (const ⦋0⦌ ⦋1⦌ 1) (cutsAt (δ (2 : Fin 3)) κ₁) ∧
      cutsAt (const ⦋0⦌ ⦋1⦌ 1) (cutsAt (δ (0 : Fin 3)) κ₁) =
        cutsAt (const ⦋0⦌ ⦋1⦌ 0) (cutsAt (δ (2 : Fin 3)) κ₁) :=
    ⟨(hcc _ 0 1 _ (by decide)).trans (hcc _ 1 1 _ (by decide)).symm,
      (hcc _ 1 2 _ (by decide)).trans (hout.symm.trans (hcc _ 0 0 _ (by decide)).symm)⟩
  suffices key : ∃ (wa : Fa ≅ Fa') (wb : F₁ ≅ F₁') (η₁ : f' ≅ f) (η₂ : g' ≅ g),
      (Fa ◁ cf ≫ w.hom) ≫ wb.hom = wa.hom ▷ f ≫ Fa' ◁ η₁.inv ≫ V ∧
      (w.inv ▷ g ≫ (α_ _ _ _).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom) ≫ wa.hom =
        wb.hom ▷ g ≫ F₁' ◁ η₂.inv ≫ V' by
    obtain ⟨wa, wb, η₁, η₂, h₁, h₂⟩ := key
    obtain ⟨e₁, e₂⟩ := split_of_moves wa wb η₁ η₂ w cf cg h₁ h₂
    exact ⟨f', g', Fa', F₁', _, η₁, η₂, hFa.of_iso wa, hf', hg', hends, hmid, e₁ ▸ hV, e₂ ▸ hV'⟩
  obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
  · obtain ⟨wa, η, wb, ha, hb, -, h⟩ :=
      hV.path hW hu (hδ _ 1) (hδ _ 0) Γf hΓf hf'Γ hΓfd hVf
    obtain ⟨wb', η', wa', hb', ha', -, h'⟩ :=
      hV'.path hW hu (hδ _ 1) (hδ _ 0) Γg hΓg hg'Γ hΓgd hVg
    rw [hcols.1, hΓgc] at hb'
    rw [hcols.2, hΓgc] at ha'
    rw [hΓfc] at ha hb
    obtain rfl : wb' = wb := hb'.unique hb
    obtain rfl : wa' = wa := ha'.unique ha
    exact ⟨wa'.symm, wb'.symm, η, η', move_symm _ _ _ h, move_symm _ _ _ h'⟩
  · obtain ⟨wa, η, wb, ha, hb, -, h⟩ :=
      hVf.path hW hu (hδ _ 1) (hδ _ 0) Γf hΓf hΓfd hf'Γ hV
    obtain ⟨wb', η', wa', hb', ha', -, h'⟩ :=
      hVg.path hW hu (hδ _ 1) (hδ _ 0) Γg hΓg hΓgd hg'Γ hV'
    rw [hcols.1, hΓgc] at hb'
    rw [hcols.2, hΓgc] at ha'
    rw [hΓfc] at ha hb
    obtain rfl : wb' = wb := hb'.unique hb
    obtain rfl : wa' = wa := ha'.unique ha
    exact ⟨wa', wb', η.symm, η'.symm, h, h'⟩

/-- **Split values move along homotopies.** For strict boundaries on the cylinder of a diagram of
curves, split values over a curve at one end, with equal outer cuts, give split values over the
same curve at the other end. -/
theorem exists_rowPair_homotopy {Φ : forgetLast ⋙ (F ⋙ tensorRight (Δ[1] : SSet.{0})) ⟶ M}
    {H : joinIndex ⋙ (F ⋙ tensorRight (Δ[1] : SSet.{0})) ⟶ onLevels shiftLevels ⋙ M}
    (hH : IsStrictBoundary Φ H m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) (hue : markOf (pinnedMark _) u = e.mark)
    {φs : Fin 2 → (forgetLast ⋙ F ⟶ M)}
    {Ws : Fin 2 → (joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M)}
    (hφs : ∀ d, SSet.ι₀ ≫ Φ.app d = (φs 0).app d ∧ SSet.ι₁ ≫ Φ.app d = (φs 1).app d)
    (hWs : ∀ d, SSet.ι₀ ≫ H.app d = (Ws 0).app d ∧ SSet.ι₁ ≫ H.app d = (Ws 1).app d)
    (κ : (F.obj (lineIndex m ⦋2⦌)) _⦋0⦌)
    (hout : cutsAt (const ⦋0⦌ ⦋2⦌ 0) κ = cutsAt (const ⦋0⦌ ⦋2⦌ 2) κ) (i : Fin 2)
    {f : a ⟶ b} {g : b ⟶ a}
    (hf : mapPoint (pinnedι _) f.edge =
      (curveCells (φs i) m 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ))
    (hg : mapPoint (pinnedι _) g.edge =
      (curveCells (φs i) m 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ))
    {Fa : e ⟶ a} {F₁ : e ⟶ b} (hFa : DimensionTwo.DualPart.IsInvertible Fa) {R : a ⟶ b}
    {w : Fa ≫ R ≅ F₁} {cf : f ⟶ R} {cg : R ≫ g ⟶ 𝟙 a}
    (hVf : IsRowValue (Ws i) u (cutsAt (δ (2 : Fin 3)) κ) (Fa ◁ cf ≫ w.hom))
    (hVg : IsRowValue (Ws i) u (cutsAt (δ (0 : Fin 3)) κ)
      (w.inv ▷ g ≫ (α_ _ _ _).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom)) :
    ∃ (f' : a ⟶ b) (g' : b ⟶ a) (Fa' : e ⟶ a) (F₁' : e ⟶ b) (w' : Fa' ≫ R ≅ F₁')
      (η₁ : f' ≅ f) (η₂ : g' ≅ g),
      DimensionTwo.DualPart.IsInvertible Fa' ∧
      mapPoint (pinnedι _) f'.edge =
        (curveCells (φs i.rev) m 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ) ∧
      mapPoint (pinnedι _) g'.edge =
        (curveCells (φs i.rev) m 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ) ∧
      startOf f'.edge = endOf g'.edge ∧ endOf f'.edge = startOf g'.edge ∧
      IsRowValue (Ws i.rev) u (cutsAt (δ (2 : Fin 3)) κ) (Fa' ◁ (η₁.hom ≫ cf) ≫ w'.hom) ∧
      IsRowValue (Ws i.rev) u (cutsAt (δ (0 : Fin 3)) κ)
        (w'.inv ▷ g' ≫ (α_ _ _ _).hom ≫ Fa' ◁ (R ◁ η₂.hom ≫ cg) ≫ (ρ_ Fa').hom) := by
  let t : Fin 2 → (F ⟶ F ⋙ tensorRight (Δ[1] : SSet.{0})) :=
    ![{ app := fun _ ↦ SSet.ι₀, naturality := fun _ _ _ ↦ SSet.ι₀_comp _ },
      { app := fun _ ↦ SSet.ι₁, naturality := fun _ _ _ ↦ SSet.ι₁_comp _ }]
  have hφ : ∀ j, φs j = Functor.whiskerLeft forgetLast (t j) ≫ Φ :=
    Fin.forall_fin_two.2
      ⟨NatTrans.ext (funext fun d ↦ (hφs d).1.symm),
        NatTrans.ext (funext fun d ↦ (hφs d).2.symm)⟩
  have hW : ∀ j, Ws j = Functor.whiskerLeft joinIndex (t j) ≫ H :=
    Fin.forall_fin_two.2
      ⟨NatTrans.ext (funext fun d ↦ (hWs d).1.symm),
        NatTrans.ext (funext fun d ↦ (hWs d).2.symm)⟩
  let κ₁ : ((F ⋙ tensorRight (Δ[1] : SSet.{0})).obj (lineIndex m ⦋2⦌)) _⦋1⦌ :=
    ((F.obj (lineIndex m ⦋2⦌)).σ 0 κ, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hκ : ∀ j : Fin 2, ((F ⋙ tensorRight (Δ[1] : SSet.{0})).obj (lineIndex m ⦋2⦌)).δ j.rev κ₁ =
      imageCurve (t j) κ := by
    intro j
    fin_cases j
    · exact Prod.ext (SSet.δ_comp_σ_succ_apply (S := F.obj (lineIndex m ⦋2⦌)) 0 κ)
        (SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by fin_cases k; rfl))))
    · exact Prod.ext (SSet.δ_comp_σ_self_apply (S := F.obj (lineIndex m ⦋2⦌)) 0 κ)
        (SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by fin_cases k; rfl))))
  have hκo : cutsAt (const ⦋0⦌ ⦋2⦌ 0) κ₁ = cutsAt (const ⦋0⦌ ⦋2⦌ 2) κ₁ := by
    refine Prod.ext ?_ rfl
    change cutsAt (const ⦋0⦌ ⦋2⦌ 0) ((F.obj _).σ 0 κ) = cutsAt (const ⦋0⦌ ⦋2⦌ 2) ((F.obj _).σ 0 κ)
    exact (SSet.σ_naturality_apply _ 0 κ).trans ((congrArg _ hout).trans
      (SSet.σ_naturality_apply _ 0 κ).symm)
  have hf₁ : ∀ j, (curveCells (φs j) m 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) κ) =
        (curveCells Φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3))
          (((F ⋙ tensorRight (Δ[1] : SSet.{0})).obj (lineIndex m ⦋2⦌)).δ j.rev κ₁)) ∧
      (curveCells (φs j) m 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ) =
        (curveCells Φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3))
          (((F ⋙ tensorRight (Δ[1] : SSet.{0})).obj (lineIndex m ⦋2⦌)).δ j.rev κ₁)) := by
    intro j
    rw [hκ, cutsAt_imageCurve, cutsAt_imageCurve, hφ j, curveCells_whiskerLeft]
    exact ⟨rfl, rfl⟩
  have hv : ∀ j (θ : ⦋1⦌ ⟶ ⦋2⦌) {p q : LabelBicat hM m} {Fp : e ⟶ p} {S : p ⟶ q} {Fq : e ⟶ q}
      (V : Fp ≫ S ⟶ Fq), IsRowValue (Ws j) u (cutsAt θ κ) V ↔ IsRowValue H u (cutsAt θ
        (((F ⋙ tensorRight (Δ[1] : SSet.{0})).obj (lineIndex m ⦋2⦌)).δ j.rev κ₁)) V := by
    intro j θ p q Fp S Fq V
    rw [hκ, cutsAt_imageCurve, hW j]
    exact isRowValue_whiskerLeft_iff (t j) H
  rw [(hf₁ i).1] at hf
  rw [(hf₁ i).2] at hg
  obtain ⟨f', g', Fa', F₁', w', η₁, η₂, hinv, hf', hg', h₁, h₂, hv₁, hv₂⟩ :=
    exists_rowPair_transport hH hu hue κ₁ hκo i.rev hf hg hFa ((hv i _ _).1 hVf) ((hv i _ _).1 hVg)
  exact ⟨f', g', Fa', F₁', w', η₁, η₂, hinv, hf'.trans (hf₁ i.rev).1.symm,
    hg'.trans (hf₁ i.rev).2.symm, h₁, h₂, (hv i.rev _ _).2 hv₁, (hv i.rev _ _).2 hv₂⟩

end FusionFieldTheory.Extension
