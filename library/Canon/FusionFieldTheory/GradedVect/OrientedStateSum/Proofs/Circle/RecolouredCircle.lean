/-
The values on circles with the colours of a loop from those on the two halves of the constant one.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ColouredChains
import Canon.FusionFieldTheory.Proofs.Extension.RecolouredRows
import Canon.FusionFieldTheory.Proofs.Extension.RowRepins

/-!
# Recoloured circles

A circle with the colours of a loop has the lower half of the constant circle, and its upper half
is reached along a path whose first cut is the fold of a loop at the first of two points beside a
still second point.  So, for a loop of pins over these two points with still second factor, the
value on its row is that on the two halves of the constant circle with, between them, the tensor
of the inverse of the cell of the loop at one point with the identity.

## Main results

* `CobordismLow.Slices.δ_colourEdge_lineEnds`: the path of the two points is a loop.
* `CobordismLow.Slices.recolour_colourEdge`: without colours a path of colours stands still.
* `FusionFieldTheory.CircleValue.exists_rowValue_recolouredCircle`: **recoloured circles.**
* `FusionFieldTheory.CircleValue.exists_rowValue_recolouredCircle_of_forget`: **recoloured circles
  under rows which forget the colours**, with the pins of the points standing still.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherCat.Bridge
open scoped unitInterval

noncomputable section

namespace CobordismLow.Slices

variable {Y : Type} [TopologicalSpace Y] (γ : C(I, Y))

/-- At the two ends of the middle the parameter of a loop is zero or one. -/
theorem turnAt_lineEnds_mem (p) :
    turnAt (Opens.value (D := colouredFrameType ℝ) lineEndsVertex p).2 = 0 ∨
      turnAt (Opens.value (D := colouredFrameType ℝ) lineEndsVertex p).2 = 1 := by
  obtain ⟨-, β, hm, -⟩ := mem_iUnion.1 p.2
  obtain ⟨h₁, h₂⟩ := (BordismFamily.isBordismFamily_total _).mem_box _
    (lineMiddle.family.mem_total_of_mem_part hm) 0
  change 5 / 2 * ((1 + 0 : ℕ) : ℝ) - 3 < p.1.1.2 0 at h₁
  change p.1.1.2 0 < 5 / 2 * ((1 + 0 : ℕ) : ℝ) - 2 at h₂
  norm_num at h₁ h₂
  have hc : p.1.1.1 0 ^ 2 + p.1.1.2 0 ^ 2 = 1 := by
    obtain ⟨-, γ', -, h⟩ := hm
    simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply] at h
    exact (mem_circlePart_of_mem_reindex (a := ⦋0⦌) (mem_iUnion.2 ⟨γ', h⟩)).2
  change turnAt (p.1.1.1 0 / (1 - poleSign 1 * p.1.1.2 0)) = 0 ∨
    turnAt (p.1.1.1 0 / (1 - poleSign 1 * p.1.1.2 0)) = 1
  have hs : 1 - poleSign 1 * p.1.1.2 0 = 1 + p.1.1.2 0 := by
    simp [poleSign]
  rw [hs]
  by_cases h : 0 < p.1.1.1 0
  · exact .inr (turnAt_of_le ((le_div_iff₀ (by linarith)).2 (by nlinarith)))
  · exact .inl (turnAt_of_ge ((div_le_iff₀ (by linarith)).2 (by nlinarith)))

/-- For a loop the path of the two points of the middle ends where it starts. -/
theorem δ_colourEdge_lineEnds (hγ : γ 0 = γ 1) :
    (((Opens.fieldBord (colouredFrameType Y)).obj (DimensionOne.Index.mk 2 0)).δ 0)
        (colourEdge (loopTurn γ) lineEndsVertex) =
      (((Opens.fieldBord (colouredFrameType Y)).obj (DimensionOne.Index.mk 2 0)).δ 1)
        (colourEdge (loopTurn γ) lineEndsVertex) := by
  rw [(δ_colourEdge _ _).1, (δ_colourEdge _ _).2]
  refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ Prod.ext rfl ?_
  change γ (1 * turnAt _) = γ (0 * turnAt _)
  rw [one_mul, zero_mul]
  rcases turnAt_lineEnds_mem ⟨p, hp⟩ with h | h
  · exact congrArg γ h
  · exact (congrArg γ h).trans hγ.symm

/-- With the colours forgotten every path of colours stands still. -/
theorem recolour_colourEdge {X : Type} [TopologicalSpace X] (F : C(I × X, Y))
    {d : Local.Index 1} (c : ((Opens.fieldBord (colouredFrameType X)).obj d) _⦋0⦌) :
    ((recolour (ContinuousMap.const Y PUnit.unit)).app d).app (op ⦋1⦌) (colourEdge F c) =
      ((Opens.fieldBord (colouredFrameType PUnit.{1})).obj d).σ 0
        (((recolour (ContinuousMap.const X PUnit.unit)).app d).app (op ⦋0⦌) c) :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ Prod.ext rfl rfl

end CobordismLow.Slices

namespace FusionFieldTheory.CircleValue

open CobordismLow CobordismLow.Slices
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.Extension
open SimplexCategory (δ const)
open scoped Bicategory

variable {Y : Type} [TopologicalSpace Y] {F : Local.Diagram 1}
  (q : Opens.fieldBord (colouredFrameType Y) ⟶ F) (γ : C(I, Y)) (hγ : γ 0 = γ 1)

include hγ in
/-- **The path of the two middle points is a loop.** -/
theorem δ₀_middlePath :
    (F.obj (lineIndex 2 ⦋0⦌)).δ 0 (middlePath q γ) =
      (F.obj (lineIndex 2 ⦋0⦌)).δ 1 (middlePath q γ) :=
  (NatTrans.naturality_apply (q.app _) (δ (0 : Fin 2)).op _).symm.trans
    ((congrArg _ (δ_colourEdge_lineEnds γ hγ)).trans
      (NatTrans.naturality_apply (q.app _) (δ (1 : Fin 2)).op _))

variable {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}
  {h₁ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {h₂ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk 2 (cellIndex 0 0))}
  {u₁ : levelPoint (pinned (labelCells M 1)) 0} {u₂ : levelPoint (pinned (labelCells M 2)) 0}

set_option maxHeartbeats 1000000 in
include hγ in
/-- **Recoloured circles.**  Let a loop of pins lie over the path of the two middle points, with
still second factor, and let the halves of the constant circle be pinned at the fold of its base.
Then the circle with the colours of the loop has a row with the outer pins of these halves, whose
value is theirs pasted with the tensor of the inverse of the cell of the loop at the first point
with the identity, along a comparison of this row with the composite of the halves. -/
theorem exists_rowValue_recolouredCircle
    (hW₁ : IsStrictBoundary φ W 1 h₁) (hW₂ : IsStrictBoundary φ W 2 h₂)
    (hu₁ : imageAt (pinnedι _) u₁ = headValue h₁ 0) (hu₂ : imageAt (pinnedι _) u₂ = headValue h₂ 0)
    (hfst : labelPin fstLabel u₂ = u₁) (hsnd : labelPin sndLabel u₂ = u₁)
    (hfold : labelPin gammaFold u₂ = u₁)
    {γx : ((pinned (labelCells M 2) _⦋0⦌) _⦋0⦌) _⦋1⦌}
    (hγx : imageAt (pinnedι _) γx = (curveCells φ 2 0 0).app (op ⦋1⦌) (middlePath q γ))
    (hloop : ((pinned (labelCells M 2) _⦋0⦌) _⦋0⦌).δ 0 γx =
      ((pinned (labelCells M 2) _⦋0⦌) _⦋0⦌).δ 1 γx)
    {p : levelPoint (pinned (labelCells M 1)) 0}
    (hstill : labelPin sndLabel γx = ((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).σ 0 p)
    {e₁ e₂ e a₁ a₂ a s o : LabelBicat hM oneLabel} (t : TensorObj hM e₁ e₂ e)
    (t' : TensorObj hM a₁ a₂ a) {Fm : t.pair ⟶ t'.pair}
    (hFm : IsBoundary W u₂ ((F.obj (lineIndex 2 ⦋0⦌)).δ 1 (middlePath q γ))
      (((pinned (labelCells M 2) _⦋0⦌) _⦋0⦌).δ 1 γx) Fm.edge)
    {f : s ⟶ a} {G : a ⟶ o}
    (hf : mapPoint (pinnedι _) f.edge = (curveCells φ 1 1 0).app (op ⦋0⦌)
      (cutsAt (δ (2 : Fin 3)) (circleChain q (ContinuousMap.const UnitCircle (γ 0)))))
    (hG : mapPoint (pinnedι _) G.edge = (curveCells φ 1 1 0).app (op ⦋0⦌)
      (cutsAt (δ (0 : Fin 3)) (circleChain q (ContinuousMap.const UnitCircle (γ 0)))))
    (hfe : endOf f.edge = labelPin gammaFold (((pinned (labelCells M 2) _⦋0⦌) _⦋0⦌).δ 1 γx))
    (hGs : startOf G.edge = labelPin gammaFold (((pinned (labelCells M 2) _⦋0⦌) _⦋0⦌).δ 1 γx))
    {F₀ : e ⟶ s} {F₂ : e ⟶ o}
    {Vf : F₀ ≫ f ⟶ (labelHom hM gammaFold t.fold_eq t'.fold_eq).obj Fm}
    {Vg : (labelHom hM gammaFold t.fold_eq t'.fold_eq).obj Fm ≫ G ⟶ F₂}
    (hVf : IsRowValue W u₁
      (cutsAt (δ (2 : Fin 3)) (circleChain q (ContinuousMap.const UnitCircle (γ 0)))) Vf)
    (hVg : IsRowValue W u₁
      (cutsAt (δ (0 : Fin 3)) (circleChain q (ContinuousMap.const UnitCircle (γ 0)))) Vg) :
    ∃ (w₁ : (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm ≅
        (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm)
      (l : s ⟶ o) (i : l ≅ f ≫ G) (Vl : F₀ ≫ l ⟶ F₂),
      IsBoundaryIso W u₁ (pointLoop q γ) (labelPin fstLabel γx) w₁ ∧
        mapPoint (pinnedι _) l.edge = (curveCells φ 1 1 0).app (op ⦋0⦌)
          (cutsAt (δ (1 : Fin 3)) (circleChain q (loopColour γ hγ))) ∧
        startOf l.edge = startOf f.edge ∧ endOf l.edge = endOf G.edge ∧
        IsRowValue W u₁ (cutsAt (δ (1 : Fin 3)) (circleChain q (loopColour γ hγ))) Vl ∧
        Vl = F₀ ◁ i.hom ≫ (α_ F₀ f G).inv ≫
          (Vf ≫ ((TensorObj.pairIso t t').app Fm).inv ≫
            (TensorObj.tensor t t').map (Prod.mkHom w₁.inv (𝟙 _)) ≫
              ((TensorObj.pairIso t t').app Fm).hom) ▷ G ≫ Vg := by
  set κc := circleChain q (ContinuousMap.const UnitCircle (γ 0))
  set κ := circleChain q (loopColour γ hγ)
  set xP := ((pinned (labelCells M 2) _⦋0⦌) _⦋0⦌).δ 1 γx with hxP
  have hlow : cutsAt (δ (2 : Fin 3)) κ = cutsAt (δ (2 : Fin 3)) κc :=
    cutsAt_circleChain_lower q γ hγ
  -- the cell of the path of boundaries at the two points
  obtain ⟨w, hw⟩ := exists_isBoundaryIso hW₂ hu₂ hγx hFm
    (Fa' := Fm) (by rw [δ₀_middlePath q γ hγ, hloop]; exact hFm)
  obtain ⟨w₁, hw₁, hw₁'⟩ : ∃ w₁, IsBoundaryIso W u₁ (labelCut fstLabel (middlePath q γ))
      (labelPin fstLabel γx) w₁ ∧
      w₁ = (labelHom hM fstLabel t.fst_eq t'.fst_eq).mapIso w :=
    ⟨_, hw.map_label fstLabel hfst t.fst_eq t'.fst_eq, rfl⟩
  -- the still second point
  have hb : IsBoundary W u₁ (stillPoint q γ) p
      ((labelHom hM sndLabel t.snd_eq t'.snd_eq).obj Fm).edge := by
    have h := hFm.map_labelHom sndLabel hsnd t.snd_eq t'.snd_eq
    have e₁ : labelCut sndLabel ((F.obj (lineIndex 2 ⦋0⦌)).δ 1 (middlePath q γ)) =
        stillPoint q γ :=
      (SSet.δ_naturality_apply (F.map (labelLine sndLabel ⦋0⦌)) 1 _).trans
        ((congrArg _ (labelCut_middlePath_snd q γ)).trans
          (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _))
    have e₂ : labelPin sndLabel xP = p :=
      (SSet.δ_naturality_apply (((labelSpace sndLabel).app _).app _) 1 γx).trans
        ((congrArg _ hstill).trans (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _))
    rwa [e₁, e₂] at h
  -- the path of upper halves with pins
  obtain ⟨hGs', hGe'⟩ := imageAt_ends_of_row hG
  have hlast := cutsAt_upperPath_last q γ
  obtain ⟨Γ, hΓ, hΓv⟩ := exists_pinned_gridFamily (Y := labelCells M 1)
    ((curveCells φ 1 1 0).app (op ⦋1⦌) (upperPath q γ))
    ![labelPin gammaFold γx, ((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).σ 0 (endOf G.edge)] (by
      have hcol : ∀ v : Fin 2,
          columnAt v (W := labelCells M 1) (a := 1)
              ((curveCells φ 1 1 0).app (op ⦋1⦌) (upperPath q γ)) =
            (curveCells φ 1 0 0).app (op ⦋1⦌) (cutsAt (const ⦋0⦌ ⦋1⦌ v) (upperPath q γ)) := fun v ↦
        congrArg (fun t : F.obj (lineIndex 1 ⦋1⦌) ⟶ _ ↦ t.app (op ⦋1⦌) (upperPath q γ))
          (curveCells_map φ (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌))
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · refine Eq.trans ?_ ((hcol 0).trans (congrArg _ (cutsAt_upperPath_fold q γ))).symm
        exact (imageAt_labelPin gammaFold γx).trans ((congrArg (imageAt _) hγx).trans
          (congrArg (fun t : F.obj (lineIndex 2 ⦋0⦌) ⟶ _ ↦ t.app (op ⦋1⦌) (middlePath q γ))
            (curveCells_label gammaFold 0 0)))
      · refine Eq.trans ?_ ((hcol 1).trans (congrArg _ hlast)).symm
        exact (SSet.σ_naturality_apply _ 0 _).trans
          ((congrArg _ hGe').trans (SSet.σ_naturality_apply _ 0 _).symm))
  have hΓd : ∀ d i, columnAt i (((pinned (labelCells M 1) _⦋1⦌) _⦋0⦌).δ d Γ) =
      ((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).δ d (columnAt i Γ) := fun d i ↦
    SSet.δ_naturality_apply _ d Γ
  have hc₀ : ∀ d, ((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).δ d (labelPin gammaFold γx) =
      labelPin gammaFold xP := fun d ↦ by
    refine (SSet.δ_naturality_apply (((labelSpace gammaFold).app _).app _) d γx).symm.trans ?_
    fin_cases d
    exacts [congrArg _ hloop, rfl]
  have hΓi : ∀ d, mapPoint (pinnedι _) (((pinned (labelCells M 1) _⦋1⦌) _⦋0⦌).δ d Γ) =
      (curveCells φ 1 1 0).app (op ⦋0⦌) ((F.obj (lineIndex 1 ⦋1⦌)).δ d (upperPath q γ)) := fun d ↦
    (SSet.δ_naturality_apply _ d Γ).trans ((congrArg _ hΓ).trans
      (NatTrans.naturality_apply (curveCells φ 1 1 0) (δ d).op _).symm)
  have hΓG : ((pinned (labelCells M 1) _⦋1⦌) _⦋0⦌).δ 1 Γ = G.edge := by
    refine pinned_gridFamily_ext ((hΓi 1).trans
      ((congrArg _ (δ₁_upperPath q γ)).trans hG.symm)) fun i ↦ ?_
    refine (hΓd 1 i).trans ((congrArg _ (hΓv i)).trans ?_)
    fin_cases i
    · exact (hc₀ 1).trans (hGs.symm.trans (levelMap_const_edge _).1.symm)
    · exact (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _).trans (levelMap_const_edge _).2.symm
  set g' : levelPoint (pinned (labelCells M 1)) 1 := ((pinned (labelCells M 1) _⦋1⦌) _⦋0⦌).δ 0 Γ
  have hgs : startOf g' = labelPin gammaFold xP :=
    (levelMap_const_edge g').1.symm.trans ((hΓd 0 0).trans ((congrArg _ (hΓv 0)).trans (hc₀ 0)))
  have hge : endOf g' = endOf G.edge :=
    (levelMap_const_edge g').2.symm.trans ((hΓd 0 1).trans ((congrArg _ (hΓv 1)).trans
      (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _)))
  let G' : a ⟶ o := ⟨g', (congrArg (markOf _) (hgs.trans hGs.symm)).trans G.start_eq,
    (congrArg (markOf _) hge).trans G.end_eq⟩
  have hG' : mapPoint (pinnedι _) G'.edge =
      (curveCells φ 1 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ) :=
    (hΓi 0).trans (congrArg _ (δ₀_upperPath q γ hγ))
  -- the cuts of the two circles
  have hc : ∀ (c : (F.obj (lineIndex 1 ⦋2⦌)) _⦋0⦌) (θ : ⦋1⦌ ⟶ ⦋2⦌) (v : Fin 2) (i : Fin 3),
      const ⦋0⦌ ⦋1⦌ v ≫ θ = const ⦋0⦌ ⦋2⦌ i →
      cutsAt (const ⦋0⦌ ⦋1⦌ v) (cutsAt θ c) = cutsAt (const ⦋0⦌ ⦋2⦌ i) c :=
    fun c θ v i h ↦ (cutsAt_cutsAt _ _ c).trans (congrArg (cutsAt · c) h)
  have hend : cutsAt (const ⦋0⦌ ⦋1⦌ 1) (cutsAt (δ (0 : Fin 3)) κ) =
      cutsAt (const ⦋0⦌ ⦋1⦌ 1) (cutsAt (δ (0 : Fin 3)) κc) := by
    rw [← δ₀_upperPath q γ hγ]
    exact (SSet.δ_naturality_apply _ 0 _).trans
      ((congrArg _ hlast).trans (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _))
  -- the boundaries of the two rows of the loop
  have hFa : IsBoundary W u₁ (cutsAt (const ⦋0⦌ ⦋1⦌ 0) (cutsAt (δ (0 : Fin 3)) κ))
      (startOf G'.edge) ((labelHom hM gammaFold t.fold_eq t'.fold_eq).obj Fm).edge := by
    have e : cutsAt (const ⦋0⦌ ⦋1⦌ 0) (cutsAt (δ (0 : Fin 3)) κ) =
        labelCut gammaFold ((F.obj (lineIndex 2 ⦋0⦌)).δ 1 (middlePath q γ)) := by
      rw [← δ₀_upperPath q γ hγ, ← δ₀_middlePath q γ hγ]
      exact (SSet.δ_naturality_apply _ 0 _).trans ((congrArg _ (cutsAt_upperPath_fold q γ)).trans
        (SSet.δ_naturality_apply _ 0 _).symm)
    rw [e, show startOf G'.edge = labelPin gammaFold xP from hgs]
    exact hFm.map_labelHom gammaFold hfold t.fold_eq t'.fold_eq
  have hFb : IsBoundary W u₁ (cutsAt (const ⦋0⦌ ⦋1⦌ 1) (cutsAt (δ (0 : Fin 3)) κ))
      (endOf G'.edge) F₂.edge := by
    rw [hend, show endOf G'.edge = endOf G.edge from hge]
    exact hVg.isBoundary.2
  obtain ⟨Vg', hVg'⟩ := exists_isRowValue (R := G') hW₁ hu₁ hG' hFa hFb
  -- the triangle of the loop
  obtain ⟨hfs', hfe'⟩ := imageAt_ends_of_row (hf.trans (congrArg _ hlow.symm))
  obtain ⟨hG's', hG'e'⟩ := imageAt_ends_of_row hG'
  obtain ⟨P, hP, hPv⟩ := exists_gridWithPins (φ := φ) κ
    ![startOf f.edge, endOf f.edge, endOf G'.edge] (by
      intro i
      fin_cases i
      · exact hfs'.trans (congrArg _ (hc κ _ _ 0 (by decide)))
      · exact hfe'.trans (congrArg _ (hc κ _ _ 1 (by decide)))
      · exact hG'e'.trans (congrArg _ (hc κ _ _ 2 (by decide))))
  have hPf : edgeOf _ P 0 1 = f.edge :=
    edgeOf_eq_of_grid hP (by decide) (δ (2 : Fin 3)) (by decide)
      (hf.trans (congrArg _ hlow.symm)) (hPv 0) (hPv 1)
  have hPg : edgeOf _ P 1 2 = G'.edge :=
    edgeOf_eq_of_grid hP (by decide) (δ (0 : Fin 3)) (by decide) hG'
      ((hPv 1).trans (hfe.trans hgs.symm)) (hPv 2)
  obtain ⟨el, er⟩ := IsPinned.levelMap_edge_vertex P (by decide : (0 : Fin 3) ≤ 2)
  let l : s ⟶ o := ⟨edgeOf _ P 0 2, (congrArg (markOf _) (el.trans (hPv 0))).trans f.start_eq,
    (congrArg (markOf _) (er.trans ((hPv 2).trans hge))).trans G.end_eq⟩
  have hls : startOf l.edge = startOf f.edge := el.trans (hPv 0)
  have hle : endOf l.edge = endOf G.edge := er.trans ((hPv 2).trans hge)
  have hl : mapPoint (pinnedι _) l.edge =
      (curveCells φ 1 1 0).app (op ⦋0⦌) (cutsAt (δ (1 : Fin 3)) κ) := by
    refine (levelMap_mapPoint (pinnedι _) _ P).symm.trans ((congrArg (levelMap _) hP).trans ?_)
    refine (congrArg (fun t : F.obj (lineIndex 1 ⦋2⦌) ⟶ _ ↦ t.app (op ⦋0⦌) κ)
      (curveCells_map φ _ (𝟙 ⦋0⦌))).trans
        (congrArg (fun θ ↦ (curveCells φ 1 1 0).app (op ⦋0⦌) (cutsAt θ κ)) (by decide))
  obtain ⟨Vl, hVl⟩ := exists_isRowValue (R := l) (Fa := F₀) (Fb := F₂)
    (κ := cutsAt (δ (1 : Fin 3)) κ) hW₁ hu₁ hl
    (by
      have h := hVf.isBoundary.1
      rw [← hlow, hc κ (δ (2 : Fin 3)) 0 0 (by decide)] at h
      rw [hc κ (δ (1 : Fin 3)) 0 0 (by decide), hls]
      exact h)
    (by
      rw [hc κ (δ (1 : Fin 3)) 1 2 (by decide), ← hc κ (δ (0 : Fin 3)) 1 2 (by decide), hle,
        ← show endOf G'.edge = endOf G.edge from hge]
      exact hFb)
  -- the value
  obtain ⟨η, wb, hwb, -, hV⟩ := IsRowValue.eq_comp_recoloured hW₁ hu₁ gammaFold hfold
    (δ₀_upperPath q γ hγ) (cutsAt_upperPath_fold q γ) hΓ (hΓv 0) t.fold_eq t'.fold_eq hΓG
    (G' := G') rfl hP hPf hPg (l := l) rfl hw (hlow.symm ▸ hVf)
    ((δ₁_upperPath q γ).symm ▸ hVg) hVg' hVl
  obtain rfl : wb = Iso.refl F₂ := by
    refine hwb.unique (isBoundaryIso_refl_of_still (q := 𝟙 F) (W₀ := W) hVg.isBoundary.2 hlast ?_)
    exact hΓv 1
  refine ⟨w₁, l, isoOfCell (rowComp hPf hPg (l := l) rfl) ≪≫
    Bicategory.whiskerLeftIso f η.symm, Vl, labelCut_middlePath_fst q γ ▸ hw₁, hl, hls, hle, hVl,
    ?_⟩
  rw [hV, IsBoundaryIso.fold_inv_eq_of_still hfst hsnd t t' hw (hw₁' ▸ hw.map_label fstLabel hfst
    t.fst_eq t'.fst_eq) hb (labelCut_middlePath_snd q γ) hstill]
  subst hw₁'
  simp

/-- An edge which one of two equal composites stills has a still image under the other. -/
theorem app_eq_σ_δ {A B K L : SSet.{0}} {f : A ⟶ K} {g : K ⟶ L} {f' : A ⟶ B} {g' : B ⟶ L}
    (h : f ≫ g = f' ≫ g') {x : A _⦋1⦌} {c : B _⦋0⦌} (hx : f'.app (op ⦋1⦌) x = B.σ 0 c) :
    g.app (op ⦋1⦌) (f.app (op ⦋1⦌) x) = L.σ 0 (g.app (op ⦋0⦌) (K.δ 1 (f.app (op ⦋1⦌) x))) := by
  have e : g.app (op ⦋1⦌) (f.app (op ⦋1⦌) x) = L.σ 0 (g'.app (op ⦋0⦌) c) :=
    (congrArg (fun t : A ⟶ L ↦ t.app (op ⦋1⦌) x) h).trans
      ((congrArg (g'.app (op ⦋1⦌)) hx).trans (SSet.σ_naturality_apply g' 0 c))
  rw [SSet.δ_naturality_apply g 1, e]
  exact congrArg (L.σ 0) (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _).symm

/-- Where the rows forget the colours, the value on every path of colours stands still. -/
theorem curveCells_colourEdge_of_forget
    {φ₀ : forgetLast ⋙ Opens.fieldBord (colouredFrameType PUnit.{1}) ⟶ M}
    (hφ : Functor.whiskerLeft forgetLast q ≫ φ =
      Functor.whiskerLeft forgetLast (recolour (ContinuousMap.const Y PUnit.unit)) ≫ φ₀)
    {X : Type} [TopologicalSpace X] (G : C(I × X, Y)) {m n : ℕ}
    (c : ((Opens.fieldBord (colouredFrameType X)).obj (lineIndex m ⦋n⦌)) _⦋0⦌) :
    (curveCells φ m n 0).app (op ⦋1⦌)
        ((q.app (lineIndex m ⦋n⦌)).app (op ⦋1⦌) (colourEdge G c)) =
      ((labelCells M m _⦋n⦌) _⦋0⦌).σ 0 ((curveCells φ m n 0).app (op ⦋0⦌)
        ((F.obj (lineIndex m ⦋n⦌)).δ 1
          ((q.app (lineIndex m ⦋n⦌)).app (op ⦋1⦌) (colourEdge G c)))) := by
  have h : q.app (lineIndex m ⦋n⦌) ≫ curveCells φ m n 0 =
      (recolour (ContinuousMap.const Y PUnit.unit)).app (lineIndex m ⦋n⦌) ≫
        curveCells φ₀ m n 0 := by
    let d : Local.Index 2 := Local.Index.mk m (cellIndex n 0)
    let u : lineIndex m ⦋n⦌ ⟶ forgetLast.obj d := lineCell m n 0
    let r := recolour (ContinuousMap.const Y PUnit.unit)
    have e : q.app (forgetLast.obj d) ≫ φ.app d = r.app (forgetLast.obj d) ≫ φ₀.app d :=
      NatTrans.congr_app hφ d
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.app d) (q.naturality u).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ φ₀.app d) (r.naturality u)).trans (Category.assoc _ _ _))))))
  exact app_eq_σ_δ h (recolour_colourEdge G c)

/-- Where the rows forget the colours, the value at the two middle points stands still. -/
theorem curveCells_middlePath_of_forget
    {φ₀ : forgetLast ⋙ Opens.fieldBord (colouredFrameType PUnit.{1}) ⟶ M}
    (hφ : Functor.whiskerLeft forgetLast q ≫ φ =
      Functor.whiskerLeft forgetLast (recolour (ContinuousMap.const Y PUnit.unit)) ≫ φ₀) :
    (curveCells φ 2 0 0).app (op ⦋1⦌) (middlePath q γ) =
      ((labelCells M 2 _⦋0⦌) _⦋0⦌).σ 0
        ((curveCells φ 2 0 0).app (op ⦋0⦌) ((F.obj (lineIndex 2 ⦋0⦌)).δ 1 (middlePath q γ))) :=
  curveCells_colourEdge_of_forget q hφ (loopTurn γ) lineEndsVertex

include hγ in
/-- **Recoloured circles under rows which forget the colours.**  The pins of the two points of the
middle stand still, so the value on the circle with the colours of a loop is that on the halves of
the constant circle with, between them, the tensor of the inverse of the cell of the loop at one
still pinned point with the identity. -/
theorem exists_rowValue_recolouredCircle_of_forget
    {φ₀ : forgetLast ⋙ Opens.fieldBord (colouredFrameType PUnit.{1}) ⟶ M}
    (hφ : Functor.whiskerLeft forgetLast q ≫ φ =
      Functor.whiskerLeft forgetLast (recolour (ContinuousMap.const Y PUnit.unit)) ≫ φ₀)
    (hW₁ : IsStrictBoundary φ W 1 h₁) (hW₂ : IsStrictBoundary φ W 2 h₂)
    (hu₁ : imageAt (pinnedι _) u₁ = headValue h₁ 0) (hu₂ : imageAt (pinnedι _) u₂ = headValue h₂ 0)
    (hfst : labelPin fstLabel u₂ = u₁) (hsnd : labelPin sndLabel u₂ = u₁)
    (hfold : labelPin gammaFold u₂ = u₁)
    {xP : levelPoint (pinned (labelCells M 2)) 0}
    (hxP : imageAt (pinnedι _) xP =
      (curveCells φ 2 0 0).app (op ⦋0⦌) ((F.obj (lineIndex 2 ⦋0⦌)).δ 1 (middlePath q γ)))
    {e₁ e₂ e a₁ a₂ a s o : LabelBicat hM oneLabel} (t : TensorObj hM e₁ e₂ e)
    (t' : TensorObj hM a₁ a₂ a) {Fm : t.pair ⟶ t'.pair}
    (hFm : IsBoundary W u₂ ((F.obj (lineIndex 2 ⦋0⦌)).δ 1 (middlePath q γ)) xP Fm.edge)
    {f : s ⟶ a} {G : a ⟶ o}
    (hf : mapPoint (pinnedι _) f.edge = (curveCells φ 1 1 0).app (op ⦋0⦌)
      (cutsAt (δ (2 : Fin 3)) (circleChain q (ContinuousMap.const UnitCircle (γ 0)))))
    (hG : mapPoint (pinnedι _) G.edge = (curveCells φ 1 1 0).app (op ⦋0⦌)
      (cutsAt (δ (0 : Fin 3)) (circleChain q (ContinuousMap.const UnitCircle (γ 0)))))
    (hfe : endOf f.edge = labelPin gammaFold xP) (hGs : startOf G.edge = labelPin gammaFold xP)
    {F₀ : e ⟶ s} {F₂ : e ⟶ o}
    {Vf : F₀ ≫ f ⟶ (labelHom hM gammaFold t.fold_eq t'.fold_eq).obj Fm}
    {Vg : (labelHom hM gammaFold t.fold_eq t'.fold_eq).obj Fm ≫ G ⟶ F₂}
    (hVf : IsRowValue W u₁
      (cutsAt (δ (2 : Fin 3)) (circleChain q (ContinuousMap.const UnitCircle (γ 0)))) Vf)
    (hVg : IsRowValue W u₁
      (cutsAt (δ (0 : Fin 3)) (circleChain q (ContinuousMap.const UnitCircle (γ 0)))) Vg) :
    ∃ (w₁ : (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm ≅
        (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm)
      (l : s ⟶ o) (i : l ≅ f ≫ G) (Vl : F₀ ≫ l ⟶ F₂),
      IsBoundaryIso W u₁ (pointLoop q γ)
          (((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).σ 0 (labelPin fstLabel xP)) w₁ ∧
        mapPoint (pinnedι _) l.edge = (curveCells φ 1 1 0).app (op ⦋0⦌)
          (cutsAt (δ (1 : Fin 3)) (circleChain q (loopColour γ hγ))) ∧
        startOf l.edge = startOf f.edge ∧ endOf l.edge = endOf G.edge ∧
        IsRowValue W u₁ (cutsAt (δ (1 : Fin 3)) (circleChain q (loopColour γ hγ))) Vl ∧
        Vl = F₀ ◁ i.hom ≫ (α_ F₀ f G).inv ≫
          (Vf ≫ ((TensorObj.pairIso t t').app Fm).inv ≫
            (TensorObj.tensor t t').map (Prod.mkHom w₁.inv (𝟙 _)) ≫
              ((TensorObj.pairIso t t').app Fm).hom) ▷ G ≫ Vg := by
  set γx := ((pinned (labelCells M 2) _⦋0⦌) _⦋0⦌).σ 0 xP with hγx
  have hends : ∀ d : Fin 2, ((pinned (labelCells M 2) _⦋0⦌) _⦋0⦌).δ d γx = xP := by
    intro d
    fin_cases d
    exacts [SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _,
      SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _]
  have himg : imageAt (pinnedι _) γx = (curveCells φ 2 0 0).app (op ⦋1⦌) (middlePath q γ) :=
    (SSet.σ_naturality_apply _ 0 xP).trans
      ((congrArg _ hxP).trans (curveCells_middlePath_of_forget q γ hφ).symm)
  rw [← hends 1] at hFm hfe hGs
  have e : labelPin fstLabel γx =
      ((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).σ 0 (labelPin fstLabel xP) :=
    SSet.σ_naturality_apply _ 0 xP
  rw [← e]
  exact exists_rowValue_recolouredCircle q γ hγ hW₁ hW₂ hu₁ hu₂ hfst hsnd hfold himg
    ((hends 0).trans (hends 1).symm) (SSet.σ_naturality_apply _ 0 xP) t t' hFm hf hG hfe hGs hVf
    hVg

end FusionFieldTheory.CircleValue
