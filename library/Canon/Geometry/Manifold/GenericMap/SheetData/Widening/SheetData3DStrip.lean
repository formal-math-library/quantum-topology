import Canon.Geometry.Manifold.GenericMap.SheetData
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Contractible

namespace GenericMap.WideningProbe.SheetData3DStrip

open Set
open scoped Manifold ContDiff Topology

/-- The empty 2-dimensional graphic in `X` (the ends of the empty 3-dimensional graphic). -/
def emptyGraphic2 (X : Set (Fin 2 → ℝ)) : Graphic2D X where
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

/-- The empty 3-dimensional graphic in `X × I`. -/
def emptyGraphic3 (X : Set (Fin 2 → ℝ)) : Graphic3D X where
  Sheet := Empty
  sheet := fun s => s.elim
  sheetIndex := fun s => s.elim
  Arc := Empty
  arc := fun a => a.elim
  arcLabel := fun a => a.elim
  point := ∅
  pointLabel := fun p => (Finset.notMem_empty _ p.2).elim
  ends := fun _ => emptyGraphic2 X
  subset := by simp
  sheet_isPreconnected := fun s => s.elim
  arc_isPreconnected := fun a => a.elim
  sheet_isLocalGraph := fun s => s.elim
  arc_isLocalGraph := fun a => a.elim
  closure_sheet := fun s => s.elim
  closure_arc := fun a => a.elim
  disjoint_arc := fun a => a.elim
  disjoint_point := by simp
  transverse := fun s => s.elim
  transverse_branch := fun _ _ _ hg => hg.2.2.choose.elim
  transverse_arc := fun s => s.elim
  no_quadruple := fun _ _ hg => (hg 0).2.2.choose.elim
  finite_events := finite_empty.subset fun _ ⟨_, _, hg, _⟩ => hg.2.2.choose.elim
  transverse_triple := fun _ _ hg => (hg 0).2.2.choose.elim
  nondegenerate_inversion := fun _ _ _ hg => hg.2.2.choose.elim
  arc_model := fun a => a.elim
  point_model := fun p => (Finset.notMem_empty _ p.2).elim
  point_interior := by simp
  ends_fold := fun _ _ => by simp [Graphic2D.foldLocus, emptyGraphic2]
  ends_morse := fun _ _ => by simp [Graphic2D.morseLocus, emptyGraphic2]
  ends_cusp := fun _ _ => by simp [Graphic2D.cuspLocus, emptyGraphic2]

/-- The empty 3D graphic has empty locus. -/
theorem emptyGraphic3_locus (X : Set (Fin 2 → ℝ)) : (emptyGraphic3 X).locus = ∅ := by
  simp [Graphic3D.locus, emptyGraphic3]

/-- Every set is non-singular for the empty 3D graphic. -/
theorem emptyGraphic3_kindIn (X : Set (Fin 2 → ℝ)) (V : Set (Fin 3 → ℝ)) :
    (emptyGraphic3 X).kindIn V = .folds 0 := by
  have hp : ∀ p : (emptyGraphic3 X).point, False := fun p => Finset.notMem_empty p.1 p.2
  have hs : ∀ s : (emptyGraphic3 X).Sheet, False := fun s => Empty.elim s
  have ha : ∀ a : (emptyGraphic3 X).Arc, False := fun a => Empty.elim a
  unfold Graphic3D.kindIn
  split_ifs with h1 h2 h3 h4 h5 h6
  · obtain ⟨p, -⟩ := h1; exact (hp p).elim
  · obtain ⟨s, -⟩ := h2; exact (hs s).elim
  · rcases h3 with ⟨a, -⟩ | ⟨p, -⟩
    · exact (ha a).elim
    · exact (hp p).elim
  · obtain ⟨q, -, g, hg, -⟩ := h4; exact (hs (hg 0).2.2.choose).elim
  · rcases h5 with ⟨q, -, g, hg, -⟩ | ⟨s, -⟩
    · exact (hs (hg 0).2.2.choose).elim
    · exact (hs s).elim
  · obtain ⟨x, -, hx⟩ := h6; rw [emptyGraphic3_locus] at hx; exact absurd hx (notMem_empty x)
  · rfl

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

/-- The one-member sheet datum over a set `V` with `V \ Ψ` preconnected and holding `y₀`, and with
`κ V = .folds 0`; finite sheet set `S`. -/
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

/-- `X × I` is convex for convex `X`. -/
theorem convex_prism {X : Set (Fin 2 → ℝ)} (hX : Convex ℝ X) :
    Convex ℝ (prism X (Icc (0 : ℝ) 1)) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1⟩ : 0 ≤ x 2 ∧ x 2 ≤ 1 := hx.2
  obtain ⟨hy0, hy1⟩ : 0 ≤ y 2 ∧ y 2 ≤ 1 := hy.2
  refine ⟨?_, ?_, ?_⟩
  · have h := hX hx.1 hy.1 ha hb hab
    convert h using 1
    ext i
    fin_cases i <;> simp
  · show 0 ≤ a * x 2 + b * y 2
    nlinarith
  · show a * x 2 + b * y 2 ≤ 1
    nlinarith

/-- `0 ∈ X × I` for `0 ∈ X`. -/
theorem zero_mem_prism {X : Set (Fin 2 → ℝ)} (h0 : (0 : Fin 2 → ℝ) ∈ X) :
    (0 : Fin 3 → ℝ) ∈ prism X (Icc 0 1) :=
  ⟨by convert h0 using 1; ext i; fin_cases i <;> rfl, le_rfl, zero_le_one⟩

/-- 3D sheet data for the empty graphic in `X × I`, `X` convex holding `0`: one chart `X × I`,
sheets `S`. -/
noncomputable def oneChart (X : Set (Fin 2 → ℝ)) (hX : Convex ℝ X) (h0 : (0 : Fin 2 → ℝ) ∈ X)
    (S : Type) [Finite S] : SheetData3D (emptyGraphic3 X) (fun _ : Unit => prism X (Icc 0 1)) :=
  { toSheetData := oneChartSheetData _ _ (prism X (Icc 0 1))
      (by rw [emptyGraphic3_locus, sdiff_empty]; exact (convex_prism hX).isPreconnected) 0
      (by rw [emptyGraphic3_locus, sdiff_empty]; exact zero_mem_prism h0)
      (emptyGraphic3_kindIn X _) S
    isOpen := fun _ => ⟨univ, isOpen_univ, (univ_inter _).symm⟩
    iUnion_eq := iUnion_const _
    no_quintuple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    quadruple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    triple := fun e => absurd (e.injective (Subsingleton.elim (e 0) (e 1))) (by decide)
    double := fun i j h => absurd (Subsingleton.elim i j) h
    contractible := fun _ => (convex_prism hX).contractibleSpace ⟨0, zero_mem_prism h0⟩
    model := fun _ => ⟨[], by
      rw [emptyGraphic3_kindIn]
      exact ⟨rfl, 0, zero_mem_prism h0, id, isFlagChartAt_id 0, rfl, contDiffOn_id, injOn_id _,
        by simp [emptyGraphic3_locus], fun _ => by simp [emptyGraphic3]⟩⟩
    arcs := { wall := fun _ a => Empty.elim a, lower_side := fun _ a => Empty.elim a,
              upper_side := fun _ a => Empty.elim a, glue_incl := fun _ _ a => Empty.elim a
              wall_injOn := fun _ x => x.1.elim }
    middle := fun _ s => s.elim }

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

/-- The witness: 3D sheet data with two sheets for the empty graphic in `strip × I`, the whole of
it one chart. Degenerate in its graphic, which is empty. -/
noncomputable def stripSheetData :
    SheetData3D (emptyGraphic3 strip) (fun _ : Unit => prism strip (Icc 0 1)) :=
  oneChart strip convex_strip zero_mem_strip (Fin 2)

/-- Fact (1): `SheetData3D` holds of the empty graphic in `strip × I` and a cover of `strip × I`. -/
theorem sheetData3D_strip :
    Nonempty (SheetData3D (emptyGraphic3 strip) (fun _ : Unit => prism strip (Icc 0 1))) :=
  ⟨stripSheetData⟩

/-- Fact (2): the region is not the plane: `(0, 2)` lies off the strip, so `X = univ` of
Definition 1.36 fails. -/
theorem strip_ne_univ : strip ≠ (univ : Set (Fin 2 → ℝ)) := by
  intro h
  have hm : (![0, 2] : Fin 2 → ℝ) ∈ strip := h ▸ mem_univ _
  norm_num [strip] at hm

/-- Fact (2) for the cover of the witness: its union is not `ℝ² × I`: `(0, 2, 0)`
lies in `ℝ² × I` and off the union. -/
theorem stripSheetData_iUnion_ne : (⋃ _ : Unit, prism strip (Icc (0 : ℝ) 1)) ≠
    prism univ (Icc 0 1) := by
  rw [stripSheetData.iUnion_eq]
  intro h
  have hm : (![0, 2, 0] : Fin 3 → ℝ) ∈ prism strip (Icc 0 1) :=
    h ▸ ⟨mem_univ _, show (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 from ⟨le_rfl, zero_le_one⟩⟩
  have h2 : (2 : ℝ) ≤ 1 := hm.1.2
  norm_num at h2

/-- Both facts at one instance: there is 3D sheet data over `X × I` for a region `X` that is not
`ℝ²`. -/
theorem exists_sheetData3D_ne_univ : ∃ (X : Set (Fin 2 → ℝ)) (G : Graphic3D X),
    X ≠ univ ∧ Nonempty (SheetData3D G (fun _ : Unit => prism X (Icc 0 1))) :=
  ⟨strip, emptyGraphic3 strip, strip_ne_univ, sheetData3D_strip⟩

/-- The printed case `X = univ` back: 3D sheet data for the empty graphic in `ℝ² × I` (built with
two sheets). -/
theorem sheetData3D_univ :
    Nonempty (SheetData3D (emptyGraphic3 univ) (fun _ : Unit => prism univ (Icc 0 1))) :=
  ⟨oneChart univ convex_univ (mem_univ _) (Fin 2)⟩

end GenericMap.WideningProbe.SheetData3DStrip
