import Canon.Geometry.Manifold.GenericMap.SheetData
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Contractible

namespace GenericMap.WideningProbe.SheetData2DStrip

open Set
open scoped Manifold ContDiff Topology

/-- The empty 2-dimensional graphic in `X`. -/
def emptyGraphic (X : Set (Fin 2 → ℝ)) : Graphic2D X where
  Curve := Empty
  curve := fun c => c.elim
  foldIndex := fun c => c.elim
  morse := ∅
  morseIndex := fun p => (Finset.notMem_empty _ p.2).elim
  cusp := ∅
  cuspIndex := fun p => (Finset.notMem_empty _ p.2).elim
  subset := by simp
  isPreconnected := fun c => c.elim
  isLocalGraph := fun c => c.elim
  closure_subset := fun c => c.elim
  disjoint := fun c => c.elim
  disjoint_morse_cusp := by simp
  transverse := fun c => c.elim
  no_triple := fun c => (c 0).elim
  morse_model := fun p => (Finset.notMem_empty _ p.2).elim
  cusp_model := fun p => (Finset.notMem_empty _ p.2).elim

/-- The empty graphic has empty locus. -/
theorem emptyGraphic_locus (X : Set (Fin 2 → ℝ)) : (emptyGraphic X).locus = ∅ := by
  simp [Graphic2D.locus, emptyGraphic]

/-- Every set is non-singular for the empty graphic. -/
theorem emptyGraphic_kindIn (X V : Set (Fin 2 → ℝ)) : (emptyGraphic X).kindIn V = .folds 0 := by
  rw [Graphic2D.kindIn, emptyGraphic_locus]
  simp [emptyGraphic]

/-- The identity is a flag chart at every point. -/
theorem isFlagChartAt_id (b : Fin 3 → ℝ) : IsFlagChartAt id b :=
  { contDiffOn := ⟨univ, Filter.univ_mem, contDiffOn_id⟩
    hasFDerivAt := ⟨ContinuousLinearEquiv.refl ℝ _, hasFDerivAt_id b⟩
    comp_two := fun _ _ h => h
    comp_one := fun _ _ h _ => h
    pos := fun i => by rw [fderiv_id]; simp }

/-- Fold data with no arcs: a plain sheet set. -/
abbrev foldsZero (S : Type) [Finite S] : FoldsSheetData 0 :=
  { S := S, T := Fin.elim0, card_T := fun k => k.elim0 }

/-- The one-member sheet datum over a set `V` with `V \ Ψ` preconnected and holding a point `y₀`,
and with `κ V = .folds 0`; a finite sheet set `S`. -/
def oneChartSheetData {X : Type} [TopologicalSpace X] (Ψ : Set X) (κ : Set X → LocalKind)
    (V : Set X) (hV : IsPreconnected (V \ Ψ)) (y₀ : X) (hy₀ : y₀ ∈ V \ Ψ)
    (hκ : κ V = .folds 0) (S : Type) [Finite S] : SheetData Ψ κ (fun _ : Unit => V) :=
  have : PreconnectedSpace ↥(V \ Ψ) := Subtype.preconnectedSpace hV
  { loc := fun _ => .folds (foldsZero S)
    kind_loc := fun _ => hκ.symm
    region := fun _ =>
      { toFun := fun _ => Fin.elim0, invFun := fun _ => .mk ⟨y₀, hy₀⟩,
        left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun _ => funext fun k => k.elim0 }
    glue := fun _ _ _ => Equiv.refl _
    cocycle := by intros; exact Equiv.ext fun _ => rfl }

/-- Sheet data for the empty graphic in a convex `X ∋ 0`: one chart `X`, a finite sheet set `S`. -/
noncomputable def oneChart (X : Set (Fin 2 → ℝ)) (hX : Convex ℝ X) (h0 : (0 : Fin 2 → ℝ) ∈ X)
    (S : Type) [Finite S] : SheetData2D (emptyGraphic X) (fun _ : Unit => X) :=
  { toSheetData := oneChartSheetData _ _ X
      (by simpa [emptyGraphic_locus] using hX.isPreconnected)
      0 (by simpa [emptyGraphic_locus] using h0) (emptyGraphic_kindIn X X) S
    isOpen := fun _ => ⟨univ, isOpen_univ, by simp⟩
    iUnion_eq := iUnion_const _
    no_quadruple := by
      intro e; exact absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    triple := fun _ => by simp [emptyGraphic]
    double := fun i j h => absurd (Subsingleton.elim i j) h
    contractible := fun _ => hX.contractibleSpace ⟨0, h0⟩
    model := fun _ => ⟨[], by rw [emptyGraphic_kindIn]; rfl, 0,
      ⟨by convert h0 using 1; ext i; fin_cases i <;> rfl, mem_univ _⟩, id, isFlagChartAt_id 0,
      rfl, contDiffOn_id, injOn_id _, by simp [emptyGraphic_locus, prism], fun _ => by
        simp [Graphic2D.foldLocus, emptyGraphic, prism]⟩
    arcs := { wall := fun _ a => Empty.elim a, lower_side := fun _ a => Empty.elim a,
              upper_side := fun _ a => Empty.elim a, glue_incl := fun _ _ a => Empty.elim a
              wall_injOn := fun _ x => x.1.elim } }

/-- The strip `ℝ × [0, 1]` is convex. -/
theorem convex_strip : Convex ℝ strip := by
  intro x hx y hy a b ha hb hab
  simp only [strip, mem_ofPred_eq, mem_Icc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  constructor <;> nlinarith

/-- `0` lies in the strip. -/
theorem zero_mem_strip : (0 : Fin 2 → ℝ) ∈ strip := by
  simp [strip]

/-- The witness: sheet data with two sheets for the empty graphic in the strip `ℝ × [0, 1]`, the
whole strip its one chart. Degenerate in its graphic, which is empty. -/
noncomputable def stripSheetData : SheetData2D (emptyGraphic strip) (fun _ : Unit => strip) :=
  oneChart strip convex_strip zero_mem_strip (Fin 2)

/-- Fact (1): there is `SheetData2D` for the empty graphic in the strip, the strip its one chart. -/
theorem sheetData2D_strip :
    Nonempty (SheetData2D (emptyGraphic strip) (fun _ : Unit => strip)) :=
  ⟨stripSheetData⟩

/-- Fact (2): the region is not the plane: `(0, 2)` lies off the strip, so `X = univ` of
Definition 1.34 fails. -/
theorem strip_ne_univ : strip ≠ (univ : Set (Fin 2 → ℝ)) := by
  intro h
  have hm : (![0, 2] : Fin 2 → ℝ) ∈ strip := h ▸ mem_univ _
  norm_num [strip] at hm

/-- Fact (2), proved through the witness's field `iUnion_eq` (the statement names no
witness): the union of its cover is the strip, so it is
not the plane. -/
theorem stripSheetData_iUnion_ne_univ : (⋃ _ : Unit, strip) ≠ (univ : Set (Fin 2 → ℝ)) := by
  rw [stripSheetData.iUnion_eq]
  exact strip_ne_univ

/-- Both facts at one instance: there is 2D sheet data over a region `X` that is not `ℝ²`. -/
theorem exists_sheetData2D_ne_univ : ∃ (X : Set (Fin 2 → ℝ)) (G : Graphic2D X),
    X ≠ univ ∧ Nonempty (SheetData2D G (fun _ : Unit => X)) :=
  ⟨strip, emptyGraphic strip, strip_ne_univ, sheetData2D_strip⟩

/-- The printed case `X = univ` back: there is sheet data for the empty graphic in `ℝ²`, the plane
its one chart (the proof's witness has two sheets; the statement names no sheet count). -/
theorem sheetData2D_univ :
    Nonempty (SheetData2D (emptyGraphic univ) (fun _ : Unit => (univ : Set (Fin 2 → ℝ)))) :=
  ⟨oneChart univ convex_univ (mem_univ _) (Fin 2)⟩

end GenericMap.WideningProbe.SheetData2DStrip
