/-
The values on rows along paths of rows.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowPaths
import Canon.FusionFieldTheory.Proofs.Extension.RowValuation

/-!
# Values along paths of rows

A path of curves with a path of pinned rows over it has a path of pinned triangles and squares,
whose ends are the boxes of the rows at the two ends. The paths of the boundaries and of the rows
are invertible cells, and they carry the value on the first row to that on the last. The cell of
the boundary depends only on the path of the cut and of its pin, so rows which share a cut share
its cell.

## Main definitions

* `FusionFieldTheory.Extension.IsBoundaryPath`: the pinned path of boundaries of a path of cuts.
* `FusionFieldTheory.Extension.IsBoundaryIso`: the cell of the path of boundaries.

## Main results

* `FusionFieldTheory.Extension.triangleValue_comp_eq`: values of conjugate lax triangles.
* `FusionFieldTheory.Extension.IsBoundaryIso.unique`: the cell is determined by the path.
* `FusionFieldTheory.Extension.IsRowValue.path`: **values are natural along paths of rows**.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex inRight lineIndex)
open FusionFieldTheory.CircleValue (cellMap)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Marked

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}
  {F F' : a ⟶ b} {g g' : b ⟶ c} {G G' : a ⟶ c} {ω ω' : levelPoint W 2}

/-- **Conjugate lax triangles.** Cells between two triangles on all three sides which carry one
cell out of the long sides to the other carry the first value to the second. -/
theorem triangleValue_comp_eq
    (c₀ : h.isPinned.Cell (edgeOf W ω 0 1) F.edge) [IsIso c₀]
    (c₁ : h.isPinned.Cell (edgeOf W ω 1 2) g.edge) [IsIso c₁]
    (c₀' : h.isPinned.Cell (edgeOf W ω' 0 1) F'.edge) [IsIso c₀']
    (c₁' : h.isPinned.Cell (edgeOf W ω' 1 2) g'.edge) [IsIso c₁']
    (v : h.isPinned.Cell (edgeOf W ω 0 2) G.edge) (v' : h.isPinned.Cell (edgeOf W ω' 0 2) G'.edge)
    (w₀ : h.isPinned.Cell (edgeOf W ω 0 1) (edgeOf W ω' 0 1))
    (w₁ : h.isPinned.Cell (edgeOf W ω 1 2) (edgeOf W ω' 1 2))
    (α : F ⟶ F') (η : g ⟶ g') (β : G ⟶ G') (h₀ : w₀ ≫ c₀' = c₀ ≫ α) (h₁ : w₁ ≫ c₁' = c₁ ≫ η)
    (hv : paste h.isPinned (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2) (by decide)
      (by decide) (by decide) (by decide) w₀ w₁ ≫ v' = v ≫ β) :
    triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀ c₁ v ≫ β =
      α ▷ g ≫ F' ◁ η ≫
        triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀' c₁' v' := by
  have := isIso_bracket (hij := (by decide : (0 : Fin 3) ≤ 1))
    (hjk := (by decide : (1 : Fin 3) ≤ 2)) c₀ c₁
  have e : α ▷ g ≫ F' ◁ η = horCell α η :=
    (horCell_comp α (𝟙 F'.point) (𝟙 g.point) η).trans
      (congrArg₂ horCell (Category.comp_id _) (Category.id_comp _))
  refine (cancel_epi (C := HoPoint (h.isPinned.segal 1))
    (bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀ c₁)).1 ?_
  have hl := bracket_comp_triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀ c₁ v
  have hr := bracket_comp_triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide)
    c₀' c₁' v'
  have hb : CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1))
      (bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀ c₁) (horCell α η) =
      CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1))
        (paste h.isPinned (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2) (by decide)
          (by decide) (by decide) (by decide) w₀ w₁)
        (bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀' c₁') := by
    rw [paste_bracket, h₀, h₁]
    exact bracket_horCell c₀ c₁ α η
  have hlhs := (Category.assoc (obj := HoPoint (h.isPinned.segal 1)) _ _ β).symm.trans
    ((congrArg (fun t ↦ CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1)) t β) hl).trans
      hv.symm)
  have hrhs := (Category.assoc (obj := HoPoint (h.isPinned.segal 1))
      (bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀ c₁) (horCell α η)
      (triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀' c₁' v')).symm.trans
    ((congrArg (fun t ↦ CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1)) t _) hb).trans
      ((Category.assoc _ _ _).trans (congrArg _ hr)))
  refine hlhs.trans (hrhs.symm.trans ?_)
  exact congrArg (fun t ↦ CategoryStruct.comp (obj := HoPoint (h.isPinned.segal 1))
    (bracket (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀ c₁) t)
    ((congrArg (· ≫ _) e.symm).trans (Category.assoc _ _ _))

end Marked

section Simplices

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {a b n : ℕ}

/-- A path standing still at a pinned vertex. -/
abbrev stillPin (u : levelPoint Y 0) : ((Y _⦋0⦌) _⦋0⦌) _⦋1⦌ :=
  ((Y _⦋0⦌) _⦋0⦌).σ 0 u

/-- The two ends of a path standing still. -/
theorem δ_stillPin (u : levelPoint Y 0) (e : Fin 2) :
    ((Y _⦋0⦌) _⦋0⦌).δ e (stillPin u) = u := by
  fin_cases e
  · exact SSet.δ_comp_σ_self_apply (i := 0) u
  · exact SSet.δ_comp_σ_succ_apply (i := 0) u

end Simplices

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m a b n : ℕ}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}

/-- An end of a pinned box of paths is the pinned box at the end. -/
theorem IsPinnedBox.δ {K : ((pinned (labelCells M m) _⦋a + 1⦌) _⦋b⦌) _⦋n + 1⦌}
    {κ : (F.obj (lineIndex m (join ⦋a⦌ ⦋b⦌))) _⦋n + 1⦌}
    {x : Fin (a + 2) → ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋n + 1⦌}
    (h : IsPinnedBox W K κ x) (e : Fin (n + 2)) :
    IsPinnedBox W (((pinned (labelCells M m) _⦋a + 1⦌) _⦋b⦌).δ e K)
      ((F.obj (lineIndex m (join ⦋a⦌ ⦋b⦌))).δ e κ)
      (fun i ↦ ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ e (x i)) where
  image := (SSet.δ_naturality_apply _ e K).trans ((congrArg _ h.image).trans
    (SSet.δ_naturality_apply (boxValue W m a b) e κ).symm)
  column i := (SSet.δ_naturality_apply _ e K).trans ((congrArg _ (h.column i)).trans
    (SSet.δ_naturality_apply _ e (x i)).symm)

/-- The head standing still along a path. -/
theorem imageAt_stillPin {u : levelPoint (pinned (labelCells M m)) 0}
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) :
    imageAt (pinnedι _) (stillPin u) = headValue h₀ 1 := by
  refine (SSet.σ_naturality_apply _ 0 u).trans ((congrArg _ hu).trans ?_)
  refine (SSet.σ_naturality_apply _ 0 _).symm.trans ?_
  exact congrArg (h₀.app (op ⦋1⦌))
    (SSet.yonedaEquiv.symm.injective (CartesianMonoidalCategory.toUnit_unique _ _))

/-- The pinned path of boundaries over a path of cuts with a path of pins. -/
def IsBoundaryPath (W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M)
    (u : levelPoint (pinned (labelCells M m)) 0) (κ : (F.obj (lineIndex m ⦋0⦌)) _⦋1⦌)
    (x : ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋1⦌)
    (E : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌) _⦋1⦌) : Prop :=
  IsPinnedBox W (a := 0) (b := 0) E (cutsAt (SimplexCategory.σ (0 : Fin 1)) κ) ![stillPin u, x]

variable {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a' b' : LabelBicat hM m}
  {u : levelPoint (pinned (labelCells M m)) 0}

/-- The cell of the path of boundaries over a path of cuts with a path of pins. -/
def IsBoundaryIso (W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M)
    (u : levelPoint (pinned (labelCells M m)) 0) (κ : (F.obj (lineIndex m ⦋0⦌)) _⦋1⦌)
    (x : ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋1⦌) {Fa Fa' : e ⟶ a'} (w : Fa ≅ Fa') : Prop :=
  ∃ E, IsBoundaryPath W u κ x E ∧
    HoPoint.arrow (p := Fa.point) (q := Fa'.point) w.hom =
      (pathArrow (SSet.yonedaEquiv.symm E)).map (constMap (pinned (labelCells M m) _⦋1⦌))

/-- The cell of a path of boundaries is determined by the paths of the cut and of its pin. -/
theorem IsBoundaryIso.unique {κ : (F.obj (lineIndex m ⦋0⦌)) _⦋1⦌}
    {x : ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋1⦌} {Fa Fa' : e ⟶ a'} {w w' : Fa ≅ Fa'}
    (hw : IsBoundaryIso W u κ x w) (hw' : IsBoundaryIso W u κ x w') : w = w' := by
  obtain ⟨E, hE, he⟩ := hw
  obtain ⟨E', hE', he'⟩ := hw'
  obtain rfl := hE.unique hE'
  exact Iso.ext (HoPoint.arrow_injective (he.trans he'.symm))

set_option maxHeartbeats 1000000 in
/-- **Values are natural along paths.** Along a path of curves with a path of pinned rows over it
the cells of the paths of the two boundaries and of the rows carry the value on the first row to
that on the last. -/
theorem IsRowValue.path (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0)
    {κ₁ : (F.obj (lineIndex m ⦋1⦌)) _⦋1⦌} {κ κ' : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌}
    (hκ : (F.obj (lineIndex m ⦋1⦌)).δ 1 κ₁ = κ) (hκ' : (F.obj (lineIndex m ⦋1⦌)).δ 0 κ₁ = κ')
    (Γ : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌) _⦋1⦌)
    (hΓ : imageAt (pinnedι _) Γ = (curveCells φ m 1 0).app (op ⦋1⦌) κ₁)
    {Fa Fa' : e ⟶ a'} {R R' : a' ⟶ b'} {Fb Fb' : e ⟶ b'}
    (hR : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ 1 Γ = R.edge)
    (hR' : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ 0 Γ = R'.edge)
    {V : Fa ≫ R ⟶ Fb} {V' : Fa' ≫ R' ⟶ Fb'} (hV : IsRowValue W u κ V)
    (hV' : IsRowValue W u κ' V') :
    ∃ (wa : Fa ≅ Fa') (η : R ≅ R') (wb : Fb ≅ Fb'),
      IsBoundaryIso W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ₁)
        (columnAt 0 Γ) wa ∧
      IsBoundaryIso W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) κ₁)
        (columnAt 1 Γ) wb ∧
      HoPoint.arrow (p := R.point) (q := R'.point) η.hom =
        (pathArrow (SSet.yonedaEquiv.symm Γ)).map (constMap (pinned (labelCells M m) _⦋1⦌)) ∧
      V ≫ wb.hom = wa.hom ▷ R ≫ Fa' ◁ η.hom ≫ V' := by
  let P := pinned (labelCells M m)
  obtain ⟨ω, k, h₀₁, h₁₂, hs, ht, hb, rfl⟩ := hV
  obtain ⟨ω', k', h₀₁', h₁₂', hs', ht', hb', rfl⟩ := hV'
  -- the paths of triangles and squares
  have hx : ∀ i : Fin 2, imageAt (pinnedι _) (columnAt i Γ) =
      (curveCells φ m 0 0).app (op ⦋1⦌) (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) κ₁) := fun i ↦
    (faceAt_imageAt _ _ Γ).symm.trans ((congrArg (faceAt _) hΓ).trans
      (congrArg (fun t ↦ t.app (op ⦋1⦌) κ₁)
        (curveCells_map φ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋0⦌))))
  have cut : ∀ {a b : ℕ} (α : join ⦋a⦌ ⦋b⦌ ⟶ ⦋1⦌) (i : Fin (a + 1)) (j : Fin 2),
      SimplexCategory.const ⦋0⦌ ⦋a⦌ i ≫ inRight ⦋a⦌ ⦋b⦌ ≫ α = SimplexCategory.const ⦋0⦌ ⦋1⦌ j →
        cutValue φ i (cutsAt α κ₁) =
          (curveCells φ m 0 0).app (op ⦋1⦌) (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) κ₁) :=
    fun α i j h ↦ congrArg ((curveCells φ m 0 0).app (op ⦋1⦌))
      ((cutsAt_cutsAt _ _ κ₁).trans (congrArg (cutsAt · κ₁) ((Category.assoc _ _ _).trans h)))
  obtain ⟨Ω, hΩ⟩ := exists_isPinnedBox (a := 1) (b := 0) hW
    (cutsAt (SimplexCategory.σ (0 : Fin 2)) κ₁) ![stillPin u, columnAt 0 Γ, columnAt 1 Γ]
    (imageAt_stillPin hu) (Fin.forall_fin_two.2
      ⟨(hx 0).trans (cut _ 0 0 (by decide)).symm, (hx 1).trans (cut _ 1 1 (by decide)).symm⟩)
  obtain ⟨Q, hQ⟩ := exists_isPinnedBox (a := 0) (b := 1) hW
    (cutsAt (SimplexCategory.σ (1 : Fin 2)) κ₁) ![stillPin u, columnAt 1 Γ]
    (imageAt_stillPin hu) (Fin.forall_fin_one.2 ((hx 1).trans (cut _ 0 1 (by decide)).symm))
  -- their ends
  have hcol : ∀ (d : Fin 2) (i : Fin 2) {R₀ : levelPoint P 1}, (((P _⦋1⦌) _⦋0⦌)).δ d Γ = R₀ →
      ((P _⦋0⦌) _⦋0⦌).δ d (columnAt i Γ) = levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) R₀ :=
    fun d i R₀ h ↦ (SSet.δ_naturality_apply _ d Γ).symm.trans (congrArg _ h)
  have hst : ∀ r : levelPoint P 1,
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) r = startOf r ∧
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) r = endOf r :=
    fun r ↦ ⟨congrArg (levelMap · r) (by decide), congrArg (levelMap · r) (by decide)⟩
  have hend : ∀ (d : Fin 2) {r : a' ⟶ b'} {κd : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌}
      {ωd : levelPoint P 2} {kd : ((P _⦋1⦌) _⦋1⦌) _⦋0⦌},
      ((P _⦋1⦌) _⦋0⦌).δ d Γ = r.edge → (F.obj (lineIndex m ⦋1⦌)).δ d κ₁ = κd →
      IsRowBoxes W u κd (startOf r.edge) (endOf r.edge) ωd kd →
      ((P _⦋2⦌) _⦋0⦌).δ d Ω = ωd ∧ ((P _⦋1⦌) _⦋1⦌).δ d Q = kd := by
    intro d r κd ωd kd hr hκd hbd
    refine ⟨?_, ?_⟩
    · refine IsPinnedBox.unique ?_ hbd.triangle
      have h' := hΩ.δ d
      convert h' using 1
      · exact ((SSet.δ_naturality_apply _ d κ₁).symm.trans (congrArg _ hκd)).symm
      · funext i
        fin_cases i
        · exact (δ_stillPin u d).symm
        · exact ((hcol d 0 hr).trans (hst _).1).symm
        · exact ((hcol d 1 hr).trans (hst _).2).symm
    · refine IsPinnedBox.unique ?_ hbd.square
      have h' := hQ.δ d
      convert h' using 1
      · exact ((SSet.δ_naturality_apply _ d κ₁).symm.trans (congrArg _ hκd)).symm
      · funext i
        fin_cases i
        · exact (δ_stillPin u d).symm
        · exact ((hcol d 1 hr).trans (hst _).2).symm
  obtain ⟨hΩ₀, hQ₀⟩ := hend 1 hR hκ hb
  obtain ⟨hΩ₁, hQ₁⟩ := hend 0 hR' hκ' hb'
  -- their sides
  have hΩQ : rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) Q =
      faceAt (SimplexCategory.δ (1 : Fin 3)) Ω := by
    refine (hQ.row (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (α' := 𝟙 ⦋1⦌) (by decide)
      (x' := ![stillPin u, columnAt 1 Γ]) fun i ↦ rfl).unique ?_
    have h' := hΩ.face (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (α' := 𝟙 ⦋1⦌) (by decide)
      (x' := ![stillPin u, columnAt 1 Γ]) (fun i ↦ by fin_cases i <;> rfl)
    rw [show faceAt (SimplexCategory.δ (1 : Fin 3)) Ω =
        faceAt (shiftMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) Ω from
      congrArg (faceAt · Ω) (by decide)]
    exact h'
  have hfirst : IsBoundaryPath W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ₁) (columnAt 0 Γ)
      (faceAt (SimplexCategory.δ (2 : Fin 3)) Ω) := by
    have h' := hΩ.face (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (α' := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (by decide)
      (x' := ![stillPin u, columnAt 0 Γ]) (fun i ↦ by fin_cases i <;> rfl)
    rw [← cutsAt_cutsAt] at h'
    rw [show faceAt (SimplexCategory.δ (2 : Fin 3)) Ω =
        faceAt (shiftMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) Ω from
      congrArg (faceAt · Ω) (by decide)]
    exact h'
  have hlast : IsBoundaryPath W u (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) κ₁) (columnAt 1 Γ)
      (rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) Q) := by
    have h' := hQ.row (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
      (α' := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (by decide)
      (x' := ![stillPin u, columnAt 1 Γ]) (fun i ↦ rfl)
    rw [← cutsAt_cutsAt] at h'
    exact h'
  have hsecond : faceAt (SimplexCategory.δ (0 : Fin 3)) Ω = Γ := by
    obtain ⟨hi, hc⟩ := hΩ.tail hW
    refine pinned_gridFamily_ext (hi.trans (Eq.trans ?_ hΓ.symm)) fun i ↦
      (hc i).trans ((degenerateColumn_zero _).trans ?_)
    · exact congrArg ((curveCells φ m 1 0).app (op ⦋1⦌)) ((cutsAt_cutsAt (inRight ⦋1⦌ ⦋0⦌) _
        κ₁).trans ((congrArg (cutsAt · κ₁) (by decide : inRight ⦋1⦌ ⦋0⦌ ≫
          SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌)).trans (cutsAt_id κ₁)))
    · fin_cases i <;> rfl
  -- their cells
  have hcst : ∀ {X : SSet.{0}} {K : X _⦋1⦌} {z z' : X _⦋0⦌}, X.δ 1 K = z → X.δ 0 K = z' →
      intervalVertex 0 ≫ SSet.yonedaEquiv.symm K = SSet.const z ∧
        intervalVertex 1 ≫ SSet.yonedaEquiv.symm K = SSet.const z' := by
    rintro X K z z' rfl rfl
    constructor
    · rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    · rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hQΩ : SSet.yonedaEquiv.symm Q ≫ (P _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      SSet.yonedaEquiv.symm Ω ≫ (P.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm hΩQ
  obtain ⟨w₀, w₁, v, i₀, i₁, iv, a₀, a₁, av, hp⟩ := exists_cells_of_trianglePath
    (h := isMarked_label hM m) (hcst hΩ₀ hΩ₁).1 (hcst hΩ₀ hΩ₁).2 (hcst hQ₀ hQ₁).1
    (hcst hQ₀ hQ₁).2 hQΩ (r := Fb.edge) (r' := Fb'.edge)
    (v := HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k hs ht) (HoPoint.arrow_edgeHom _ _ _)
    (v' := HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k' hs' ht') (HoPoint.arrow_edgeHom _ _ _)
  rw [SSet.yonedaEquiv_symm_comp] at a₀ a₁ av
  let wa : Fa ≅ Fa' := isoOfCell (eqToIso (congrArg HoPoint.mk h₀₁.symm) ≪≫ asIso w₀ ≪≫
    eqToIso (congrArg HoPoint.mk h₀₁'))
  let η : R ≅ R' := isoOfCell (eqToIso (congrArg HoPoint.mk h₁₂.symm) ≪≫ asIso w₁ ≪≫
    eqToIso (congrArg HoPoint.mk h₁₂'))
  have hconj : ∀ {p q p' q' : HoPoint ((isMarked_label hM m).isPinned.segal 1)} (hp : p' = p)
      (hq : q = q') (w : p ⟶ q), HoPoint.arrow (eqToHom hp ≫ w ≫ eqToHom hq) = HoPoint.arrow w := by
    rintro p q p' q' rfl rfl w
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hcancel : ∀ {p q p' q' : HoPoint ((isMarked_label hM m).isPinned.segal 1)} (hp : p = p')
      (hq : q = q') (w : p ⟶ q),
      eqToHom hp ≫ eqToHom hp.symm ≫ w ≫ eqToHom hq = w ≫ eqToHom hq := by
    rintro p q p' q' rfl rfl w
    rw [eqToHom_refl, Category.id_comp, Category.id_comp]
  refine ⟨wa, η, isoOfCell (asIso v), ⟨_, hfirst, ?_⟩, ⟨_, hlast, av⟩, ?_, ?_⟩
  · exact (hconj (congrArg HoPoint.mk h₀₁.symm) (congrArg HoPoint.mk h₀₁') w₀).trans a₀
  · exact ((hconj (congrArg HoPoint.mk h₁₂.symm) (congrArg HoPoint.mk h₁₂') w₁).trans a₁).trans
      (congrArg (fun t ↦ (pathArrow (SSet.yonedaEquiv.symm t)).map
        (constMap (pinned (labelCells M m) _⦋1⦌))) hsecond)
  · refine triangleValue_comp_eq (h := isMarked_label hM m) _ _ _ _ _ _ w₀ w₁ wa.hom η.hom v ?_ ?_
      hp
    · exact (hcancel (congrArg HoPoint.mk h₀₁) (congrArg HoPoint.mk h₀₁') w₀).symm
    · exact (hcancel (congrArg HoPoint.mk h₁₂) (congrArg HoPoint.mk h₁₂') w₁).symm

end FusionFieldTheory.Extension
