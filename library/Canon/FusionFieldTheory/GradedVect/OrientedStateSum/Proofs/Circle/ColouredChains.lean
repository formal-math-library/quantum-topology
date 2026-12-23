/-
A cut circle with a loop of colours as the constant one with its upper half moved along a path.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CirclePairing
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorFunctor
import Canon.FusionFieldTheory.Proofs.Extension.RowLabel

/-!
# Coloured circles as chains

A loop of colours gives colours on the circle which are still below the middle interval of the
cut.  So the circle with these colours has the lower half of the constant one, and a path of
upper halves runs from the constant upper half to its own.  The source of this path is the fold
of a path of two coloured points, the first moving along the loop and the second still, and its
target is still.

In a diagram of lines under the coloured curves these are two chains of two rows and a path of
second rows of the shape asked by the values on recoloured rows.

## Main definitions

* `CobordismLow.Slices.loopColour`: the colours of a loop on the circle.
* `CobordismLow.Slices.loopTurn`: the path of colours of upper halves.
* `CobordismLow.Slices.middlePoint`: the two coloured points of the middle.
* `FusionFieldTheory.CircleValue.circleChain`, `upperPath`, `middlePath`: their images in lines.

## Main results

* `CobordismLow.Slices.map_lowerEdge_loopColour`: **the lower halves are one.**
* `CobordismLow.Slices.colourEdge_lineEnds_fst`, `colourEdge_lineEnds_snd`: **the two factors.**
* `FusionFieldTheory.CircleValue.cutsAt_upperPath_fold`: **the first cut is the fold.**
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open scoped unitInterval

noncomputable section

namespace CobordismLow.Slices

variable {X X' Y : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]

/-! ### Edges of moving colours -/

/-- The ends of the edge of a path of colours are the colours at the ends of the path. -/
theorem δ_colourEdge (F : C(I × X, Y)) {d : Local.Index 1}
    (c : ((Opens.fieldBord (colouredFrameType X)).obj d) _⦋0⦌) :
    (((Opens.fieldBord (colouredFrameType Y)).obj d).δ 1) (colourEdge F c) =
        ((recolour (colourAt F 0)).app d).app _ c ∧
      (((Opens.fieldBord (colouredFrameType Y)).obj d).δ 0) (colourEdge F c) =
        ((recolour (colourAt F 1)).app d).app _ c := by
  let S := (Opens.fieldBord (colouredFrameType X)).obj d
  have hend : ∀ j : Fin 2, (((Opens.fieldBord (colouredFrameType Y)).obj d).δ j) (colourEdge F c) =
      ((colourHomotopy F).app d).app (op ⦋0⦌)
        (c, SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (n := 0) j)) := fun j ↦ by
    refine (NatTrans.naturality_apply ((colourHomotopy F).app d)
      (SimplexCategory.δ j).op _).symm.trans
      (congrArg (((colourHomotopy F).app d).app (op ⦋0⦌)) (Prod.ext ?_ rfl))
    refine ((Functor.map_comp_apply S _ _ c).symm.trans ?_)
    rw [← op_comp, Subsingleton.elim (SimplexCategory.δ j ≫ SimplexCategory.σ 0) (𝟙 ⦋0⦌), op_id,
      Functor.map_id_apply]
  refine ⟨(hend 1).trans ?_, (hend 0).trans ?_⟩
  · refine Eq.trans (congrArg (((colourHomotopy F).app d).app (op ⦋0⦌))
      (?_ : _ = (SSet.ι₀.app (op ⦋0⦌) c)))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_colourHomotopy F d) (op ⦋0⦌)) c)
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ ?_)
    fin_cases i
    rfl
  · refine Eq.trans (congrArg (((colourHomotopy F).app d).app (op ⦋0⦌))
      (?_ : _ = (SSet.ι₁.app (op ⦋0⦌) c)))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_colourHomotopy F d) (op ⦋0⦌)) c)
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i ↦ ?_)
    fin_cases i
    rfl

/-- The edge of a path of colours is natural in the index. -/
theorem map_colourEdge (F : C(I × X, Y)) {d d' : Local.Index 1} (u : d ⟶ d')
    (c : ((Opens.fieldBord (colouredFrameType X)).obj d) _⦋0⦌) :
    ((Opens.fieldBord (colouredFrameType Y)).map u).app (op ⦋1⦌) (colourEdge F c) =
      colourEdge F (((Opens.fieldBord (colouredFrameType X)).map u).app (op ⦋0⦌) c) := by
  refine (ConcreteCategory.congr_hom
    (NatTrans.congr_app ((colourHomotopy F).naturality u) (op ⦋1⦌)) _).symm.trans ?_
  refine congrArg (((colourHomotopy F).app d').app (op ⦋1⦌)) (Prod.ext ?_ rfl)
  exact NatTrans.naturality_apply ((Opens.fieldBord (colouredFrameType X)).map u)
    (SimplexCategory.σ (n := 0) 0).op c

/-- The edge of a path of colours only sees the colours which occur. -/
theorem colourEdge_eq_colourEdge_recolour (F : C(I × X, Y)) (G : C(I × X', Y)) (g : C(X, X'))
    {d : Local.Index 1} (c : ((Opens.fieldBord (colouredFrameType X)).obj d) _⦋0⦌)
    (h : ∀ (s : I) (p),
      F (s, (Opens.value (D := colouredFrameType X) c p).2) =
        G (s, g (Opens.value (D := colouredFrameType X) c p).2)) :
    colourEdge F c = colourEdge G (((recolour g).app d).app (op ⦋0⦌) c) :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ Prod.ext rfl (h _ _)

/-- The edge of colours which stand still is degenerate. -/
theorem colourEdge_eq_σ (F : C(I × X, Y)) (g : C(X, Y)) {d : Local.Index 1}
    (c : ((Opens.fieldBord (colouredFrameType X)).obj d) _⦋0⦌)
    (h : ∀ (s : I) (p), F (s, (Opens.value (D := colouredFrameType X) c p).2) =
      g (Opens.value (D := colouredFrameType X) c p).2) :
    colourEdge F c =
      ((Opens.fieldBord (colouredFrameType Y)).obj d).σ 0 (((recolour g).app d).app (op ⦋0⦌) c) :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ Prod.ext rfl (h _ _)

/-! ### The colours of a loop -/

/-- The parameter of a loop at a point of the line: it turns between `-1/2` and `1/2`. -/
def turnAt : C(ℝ, I) :=
  ⟨fun r ↦ Set.projIcc 0 1 zero_le_one (r + 1 / 2), continuous_projIcc.comp (by fun_prop)⟩

/-- Right of the turn the parameter is one. -/
theorem turnAt_of_le {r : ℝ} (h : 1 / 2 ≤ r) : turnAt r = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)

/-- Left of the turn the parameter is zero. -/
theorem turnAt_of_ge {r : ℝ} (h : r ≤ -(1 / 2)) : turnAt r = 0 :=
  Set.projIcc_of_le_left zero_le_one (by linarith)

/-- The colours of a loop on the circle: still on the lower half, they turn on the upper one. -/
def loopColour (γ : C(I, Y)) (hγ : γ 0 = γ 1) : C(UnitCircle, Y) where
  toFun z := if 0 ≤ z.1.2 then γ (turnAt (z.1.1 / (1 + max z.1.2 0))) else γ 0
  continuous_toFun := by
    refine Continuous.if_le ?_ continuous_const continuous_const (by fun_prop) fun z hz ↦ ?_
    · exact γ.continuous.comp (turnAt.continuous.comp (Continuous.div (by fun_prop) (by fun_prop)
        fun z ↦ by positivity))
    · rw [← hz, max_self, add_zero, div_one]
      have h := z.2
      rw [← hz, zero_pow two_ne_zero, add_zero, sq_eq_one_iff] at h
      rcases h with h | h
      · rw [h, turnAt_of_le (by norm_num), hγ]
      · rw [h, turnAt_of_ge (by norm_num)]

variable (γ : C(I, Y)) (hγ : γ 0 = γ 1)

/-- Below the upper end of the middle interval the colour is still. -/
theorem loopColour_of_lt (z : UnitCircle) (hz : z.1.2 < 1 / 2) : loopColour γ hγ z = γ 0 := by
  change (if 0 ≤ z.1.2 then γ (turnAt (z.1.1 / (1 + max z.1.2 0))) else γ 0) = γ 0
  split_ifs with h
  · rw [max_eq_left h]
    rcases le_total 0 z.1.1 with h' | h'
    · rw [turnAt_of_le ((le_div_iff₀ (by linarith)).2 (by nlinarith [z.2])), hγ]
    · rw [turnAt_of_ge ((div_le_iff₀ (by linarith)).2 (by nlinarith [z.2]))]
  · rfl

/-- Along the upper elbow the colour is the loop at the parameter of the line. -/
theorem loopColour_circlePoint (r : ℝ) :
    loopColour γ hγ (circlePoint 1 r) = γ (turnAt r) := by
  have hr : r ^ 2 + 1 ≠ 0 := by positivity
  have ht : (circlePoint 1 r).1.2 = (1 - r ^ 2) / (r ^ 2 + 1) := by
    show poleSign 1 * ((r ^ 2 - 1) / (r ^ 2 + 1)) = _
    simp only [poleSign, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    ring
  change (if 0 ≤ (circlePoint 1 r).1.2 then
    γ (turnAt ((circlePoint 1 r).1.1 / (1 + max (circlePoint 1 r).1.2 0))) else γ 0) = _
  split_ifs with h
  · rw [max_eq_left h, ht]
    refine congrArg (fun x ↦ γ (turnAt x)) ?_
    show 2 * r / (r ^ 2 + 1) / (1 + (1 - r ^ 2) / (r ^ 2 + 1)) = r
    field_simp
    ring
  · rw [ht, not_le, div_neg_iff] at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · nlinarith [sq_nonneg r]
    · rcases le_total 0 r with h' | h'
      · rw [turnAt_of_le (by nlinarith), hγ]
      · rw [turnAt_of_ge (by nlinarith)]

/-- The path of colours along the line, from the base of a loop to its turn. -/
def loopTurn : C(I × ℝ, Y) :=
  γ.comp ⟨fun z ↦ z.1 * turnAt z.2, by fun_prop⟩

/-- It starts at the base. -/
theorem colourAt_loopTurn_zero :
    colourAt (loopTurn γ) 0 = ContinuousMap.const ℝ (γ 0) :=
  ContinuousMap.ext fun r ↦ congrArg γ (zero_mul (turnAt r))

/-- It ends at the colours of the loop along the upper elbow. -/
theorem colourAt_loopTurn_one :
    colourAt (loopTurn γ) 1 = (loopColour γ hγ).comp (circlePoint 1) :=
  ContinuousMap.ext fun r ↦
    (congrArg γ (one_mul (turnAt r))).trans (loopColour_circlePoint γ hγ r).symm

/-! ### The halves -/

/-- The lower edge of the cut of a circle. -/
def lowerEdge : DimensionOne.Index.mk 1 2 ⟶ DimensionOne.Index.mk 1 1 :=
  (𝟙 _, Quiver.Hom.op fun _ ↦ SimplexCategory.Hom.mk (shortEdge 0))

/-- Circles whose colours agree below the upper end of the middle interval have one lower
half. -/
theorem map_lowerEdge_congr (g g' : C(UnitCircle, Y))
    (h : ∀ z : UnitCircle, z.1.2 < 1 / 2 → g z = g' z) :
    ((Opens.fieldBord (colouredFrameType Y)).map lowerEdge).app (op ⦋0⦌) (circleVertex g) =
      ((Opens.fieldBord (colouredFrameType Y)).map lowerEdge).app (op ⦋0⦌) (circleVertex g') := by
  rw [Opens.fieldBord_map_apply, Opens.fieldBord_map_apply]
  refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ Prod.ext rfl (h _ ?_)
  obtain ⟨-, h₂⟩ := (BordismFamily.isBordismFamily_total _).mem_box p hp 0
  change p.1.2 0 < 5 / 2 * ((shortEdge 0 1 : Fin 3) : ℝ) - 2 at h₂
  rw [show ((shortEdge 0 1 : Fin 3) : ℕ) = 0 + 1 from rfl] at h₂
  norm_num at h₂
  exact h₂

/-- **The lower halves are one**: that of the circle with the colours of a loop is that of the
constant circle. -/
theorem map_lowerEdge_loopColour :
    ((Opens.fieldBord (colouredFrameType Y)).map lowerEdge).app (op ⦋0⦌)
        (circleVertex (loopColour γ hγ)) =
      ((Opens.fieldBord (colouredFrameType Y)).map lowerEdge).app (op ⦋0⦌)
        (circleVertex (ContinuousMap.const UnitCircle (γ 0))) :=
  map_lowerEdge_congr _ _ fun z hz ↦ loopColour_of_lt γ hγ z hz

/-- The path of upper halves. -/
abbrev upperEdgePath : ((Opens.fieldBord (colouredFrameType Y)).obj
    (DimensionOne.Index.mk 1 1)) _⦋1⦌ :=
  colourEdge (loopTurn γ) lineArrowVertex

/-- It starts at the constant upper half. -/
theorem δ₁_upperEdgePath :
    ((Opens.fieldBord (colouredFrameType Y)).obj (DimensionOne.Index.mk 1 1)).δ 1
        (upperEdgePath γ) =
      ((Opens.fieldBord (colouredFrameType Y)).map upperEdge).app (op ⦋0⦌)
        (circleVertex (ContinuousMap.const UnitCircle (γ 0))) := by
  rw [map_circleVertex_upper, ContinuousMap.const_comp, ← colourAt_loopTurn_zero]
  exact (δ_colourEdge _ _).1

/-- It ends at the upper half of the circle with the colours of the loop. -/
theorem δ₀_upperEdgePath :
    ((Opens.fieldBord (colouredFrameType Y)).obj (DimensionOne.Index.mk 1 1)).δ 0
        (upperEdgePath γ) =
      ((Opens.fieldBord (colouredFrameType Y)).map upperEdge).app (op ⦋0⦌)
        (circleVertex (loopColour γ hγ)) := by
  rw [map_circleVertex_upper, ← colourAt_loopTurn_one γ hγ]
  exact (δ_colourEdge _ _).2

/-- The two points of the middle, with one colour for all. -/
def middlePoint (β : Fin 2) :
    ((Opens.fieldBord (colouredFrameType PUnit.{1})).obj (DimensionOne.Index.mk 1 0)) _⦋0⦌ :=
  ((recolour (ContinuousMap.const ℝ PUnit.unit)).app _).app (op ⦋0⦌)
    (((Opens.fieldBord (colouredFrameType ℝ)).map (DimensionOne.pointArrow β)).app (op ⦋0⦌)
      lineEndsVertex)

/-- The source of the path of upper halves is the fold of the path of the two ends. -/
theorem map_upperEdgePath_source :
    ((Opens.fieldBord (colouredFrameType Y)).map (DimensionOne.endArrow 1)).app (op ⦋1⦌)
        (upperEdgePath γ) =
      ((Opens.fieldBord (colouredFrameType Y)).map DimensionOne.foldTwo).app (op ⦋1⦌)
        (colourEdge (loopTurn γ) lineEndsVertex) := by
  rw [map_colourEdge, map_colourEdge]
  exact congrArg _ map_lineElbow_source

/-- The colours of the first point are right of the turn, those of the second left of it. -/
theorem turnAt_lineEnds (β : Fin 2) (p) :
    turnAt (Opens.value (D := colouredFrameType ℝ)
      (((Opens.fieldBord (colouredFrameType ℝ)).map (DimensionOne.pointArrow β)).app (op ⦋0⦌)
        lineEndsVertex) p).2 = ![1, 0] β := by
  have hp := p.2
  simp only [Opens.fieldBord_map_apply] at hp
  obtain ⟨δ, hbox, γ, hγ, β', hm, hlab⟩ := mem_iUnion.1 hp
  have ht := (BordismFamily.isBordismFamily_total _).mem_box _
    (lineMiddle.family.mem_total_of_mem_part hm) 0
  obtain ⟨h₁, h₂⟩ := ht
  change 5 / 2 * ((1 + 0 : ℕ) : ℝ) - 3 < p.1.1.2 0 at h₁
  change p.1.1.2 0 < 5 / 2 * ((1 + 0 : ℕ) : ℝ) - 2 at h₂
  norm_num at h₁ h₂
  have hc : p.1.1.1 0 ^ 2 + p.1.1.2 0 ^ 2 = 1 := by
    obtain ⟨-, γ', -, h⟩ := hm
    simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply] at h
    exact (mem_circlePart_of_mem_reindex (a := ⦋0⦌) (mem_iUnion.2 ⟨γ', h⟩)).2
  have hγβ : (γ : Fin 2) = β := by
    by_contra hne
    simp only [DimensionOne.pointArrow, Bridge.toCanonGamma_map_segalMorphism] at hγ
    exact Option.some_ne_none δ (hγ.symm.trans (if_neg hne))
  change turnAt (p.1.1.1 0 / (1 - poleSign 1 * p.1.1.2 0)) = _
  have hs : 1 - poleSign 1 * p.1.1.2 0 = 1 + p.1.1.2 0 := by
    simp [poleSign]
  have hlab' : cond (decide (0 < p.1.1.1 0)) (0 : Fin 2) 1 = β :=
    (Option.some_injective _ hlab).trans hγβ
  rw [hs]
  by_cases h : 0 < p.1.1.1 0
  · rw [decide_eq_true h] at hlab'
    subst hlab'
    exact turnAt_of_le ((le_div_iff₀ (by linarith)).2 (by nlinarith))
  · rw [decide_eq_false h] at hlab'
    subst hlab'
    exact turnAt_of_ge ((div_le_iff₀ (by linarith)).2 (by nlinarith))

/-- **The first factor**: the first point moves along the loop. -/
theorem colourEdge_lineEnds_fst :
    ((Opens.fieldBord (colouredFrameType Y)).map (DimensionOne.pointArrow 0)).app (op ⦋1⦌)
        (colourEdge (loopTurn γ) lineEndsVertex) =
      colourEdge (γ.comp ⟨Prod.fst, continuous_fst⟩) (middlePoint 0) := by
  rw [map_colourEdge]
  exact colourEdge_eq_colourEdge_recolour _ _ _ _ fun s p ↦
    congrArg γ ((congrArg (s * ·) (turnAt_lineEnds 0 p)).trans (mul_one s))

/-- **The second factor**: the second point is still. -/
theorem colourEdge_lineEnds_snd :
    ((Opens.fieldBord (colouredFrameType Y)).map (DimensionOne.pointArrow 1)).app (op ⦋1⦌)
        (colourEdge (loopTurn γ) lineEndsVertex) =
      ((Opens.fieldBord (colouredFrameType Y)).obj (DimensionOne.Index.mk 1 0)).σ 0
        (((recolour (ContinuousMap.const PUnit.{1} (γ 0))).app _).app (op ⦋0⦌)
          (middlePoint 1)) := by
  rw [map_colourEdge, colourEdge_eq_σ (loopTurn γ) (ContinuousMap.const ℝ (γ 0)) _ fun s p ↦
    congrArg γ ((congrArg (s * ·) (turnAt_lineEnds 1 p)).trans (mul_zero s))]
  rfl

/-- The target of an upper half has no points, whatever the colours. -/
theorem total_map_lineArrow_target :
    ((((Opens.fieldBord (colouredFrameType ℝ)).map (DimensionOne.endArrow 0)).app (op ⦋0⦌)
        lineArrowVertex) : StructuredFamily (fieldStructure (colouredFrameType ℝ)) 1
          (fun _ ↦ 0) ⦋0⦌).family.total = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun p h ↦ ?_
  have hp : p ∈ ((((Opens.fieldBord (colouredFrameType ℝ)).map DimensionOne.unitArrow).app
      (op ⦋0⦌) lineUnitVertex) : StructuredFamily (fieldStructure (colouredFrameType ℝ)) 1
        (fun _ ↦ 0) ⦋0⦌).family.total :=
    (congrArg (fun t : StructuredFamily (fieldStructure (colouredFrameType ℝ)) 1
      (fun _ ↦ 0) ⦋0⦌ ↦ t.family.total) map_lineElbow_target).subset h
  simp only [Opens.fieldBord_map_apply] at hp
  obtain ⟨_, _, γ, _⟩ := mem_iUnion.1 hp
  exact γ.elim0

/-- The target of a path of upper halves is still, being empty, whatever the colours. -/
theorem map_colourEdge_target (F : C(I × ℝ, Y)) (y : Y) :
    ((Opens.fieldBord (colouredFrameType Y)).map (DimensionOne.endArrow 0)).app (op ⦋1⦌)
        (colourEdge F lineArrowVertex) =
      ((Opens.fieldBord (colouredFrameType Y)).obj (DimensionOne.Index.mk 1 0)).σ 0
        (((Opens.fieldBord (colouredFrameType Y)).map (DimensionOne.endArrow 0)).app (op ⦋0⦌)
          (((Opens.fieldBord (colouredFrameType Y)).map upperEdge).app (op ⦋0⦌)
            (circleVertex (ContinuousMap.const UnitCircle y)))) := by
  rw [map_circleVertex_upper, ContinuousMap.const_comp, map_colourEdge,
    colourEdge_eq_σ F (ContinuousMap.const ℝ y)]
  · rfl
  · exact fun s p ↦ absurd (total_map_lineArrow_target.subset p.2) (Set.notMem_empty _)

/-- The target of the path of upper halves is still. -/
theorem map_upperEdgePath_target :
    ((Opens.fieldBord (colouredFrameType Y)).map (DimensionOne.endArrow 0)).app (op ⦋1⦌)
        (upperEdgePath γ) =
      ((Opens.fieldBord (colouredFrameType Y)).obj (DimensionOne.Index.mk 1 0)).σ 0
        (((Opens.fieldBord (colouredFrameType Y)).map (DimensionOne.endArrow 0)).app (op ⦋0⦌)
          (((Opens.fieldBord (colouredFrameType Y)).map upperEdge).app (op ⦋0⦌)
            (circleVertex (ContinuousMap.const UnitCircle (γ 0))))) :=
  map_colourEdge_target (loopTurn γ) (γ 0)

end CobordismLow.Slices

namespace FusionFieldTheory.CircleValue

open CobordismLow CobordismLow.Slices
open CobordismLow.DimensionTwo.DualPart (fstLabel sndLabel)
open FusionFieldTheory.Codiagonal (lineIndex lineMap)
open FusionFieldTheory.Extension (cutsAt labelCut labelLine)
open SimplexCategory (δ const)

variable {Y : Type} [TopologicalSpace Y] {F : Local.Diagram 1}
  (q : Opens.fieldBord (colouredFrameType Y) ⟶ F)

/-- Cutting commutes with a map of diagrams of lines. -/
theorem cutsAt_app {F₁ F₂ : Local.Diagram 1} (f : F₁ ⟶ F₂) {m n : ℕ} {p r : SimplexCategory}
    (α : p ⟶ r) (x : (F₁.obj (lineIndex m r)) _⦋n⦌) :
    cutsAt α ((f.app _).app (op ⦋n⦌) x) = (f.app _).app (op ⦋n⦌) (cutsAt α x) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (lineMap m α)) (op ⦋n⦌)) x).symm

/-- Changing labels commutes with a map of diagrams of lines. -/
theorem labelCut_app {F₁ F₂ : Local.Diagram 1} (f : F₁ ⟶ F₂) {m m' n : ℕ}
    (g : @Quiver.Hom HigherCat.SegalGamma _ m m') {r : SimplexCategory}
    (x : (F₁.obj (lineIndex m r)) _⦋n⦌) :
    labelCut g ((f.app _).app (op ⦋n⦌) x) = (f.app _).app (op ⦋n⦌) (labelCut g x) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (labelLine g r)) (op ⦋n⦌)) x).symm

/-- A coloured circle as a chain of two rows. -/
def circleChain (g : C(UnitCircle, Y)) : (F.obj (lineIndex 1 ⦋2⦌)) _⦋0⦌ :=
  (q.app (lineIndex 1 ⦋2⦌)).app (op ⦋0⦌) (circleVertex g)

variable (γ : C(I, Y)) (hγ : γ 0 = γ 1)

/-- The path of second rows from the constant circle to that of a loop. -/
def upperPath : (F.obj (lineIndex 1 ⦋1⦌)) _⦋1⦌ :=
  (q.app (lineIndex 1 ⦋1⦌)).app (op ⦋1⦌) (upperEdgePath γ)

/-- The path of the two points of the middle, over two labels. -/
def middlePath : (F.obj (lineIndex 2 ⦋0⦌)) _⦋1⦌ :=
  (q.app (lineIndex 2 ⦋0⦌)).app (op ⦋1⦌) (colourEdge (loopTurn γ) lineEndsVertex)

/-- The point of the middle moved along the loop. -/
def pointLoop : (F.obj (lineIndex 1 ⦋0⦌)) _⦋1⦌ :=
  (q.app (lineIndex 1 ⦋0⦌)).app (op ⦋1⦌)
    (colourEdge (γ.comp ⟨Prod.fst, continuous_fst⟩) (middlePoint 0))

/-- The still point of the middle. -/
def stillPoint : (F.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌ :=
  (q.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌)
    (((recolour (ContinuousMap.const PUnit.{1} (γ 0))).app _).app (op ⦋0⦌) (middlePoint 1))

/-- The first rows are one. -/
theorem cutsAt_circleChain_lower :
    cutsAt (δ (2 : Fin 3)) (circleChain q (loopColour γ hγ)) =
      cutsAt (δ (2 : Fin 3)) (circleChain q (ContinuousMap.const UnitCircle (γ 0))) := by
  have e : δ (2 : Fin 3) = SimplexCategory.Hom.mk (shortEdge 0) := by decide
  refine ((cutsAt_app q _ _).trans ?_).trans (cutsAt_app q _ _).symm
  rw [e]
  exact congrArg _ (map_lowerEdge_loopColour γ hγ)

/-- The path of second rows starts at that of the constant circle. -/
theorem δ₁_upperPath :
    (F.obj (lineIndex 1 ⦋1⦌)).δ 1 (upperPath q γ) =
      cutsAt (δ (0 : Fin 3)) (circleChain q (ContinuousMap.const UnitCircle (γ 0))) := by
  have e : δ (0 : Fin 3) = SimplexCategory.Hom.mk (shortEdge 1) := by decide
  refine Eq.trans ?_ (cutsAt_app q _ _).symm
  rw [e]
  exact (NatTrans.naturality_apply (q.app _) (δ (1 : Fin 2)).op _).symm.trans
    (congrArg _ (δ₁_upperEdgePath γ))

/-- It ends at that of the circle with the colours of the loop. -/
theorem δ₀_upperPath :
    (F.obj (lineIndex 1 ⦋1⦌)).δ 0 (upperPath q γ) =
      cutsAt (δ (0 : Fin 3)) (circleChain q (loopColour γ hγ)) := by
  have e : δ (0 : Fin 3) = SimplexCategory.Hom.mk (shortEdge 1) := by decide
  refine Eq.trans ?_ (cutsAt_app q _ _).symm
  rw [e]
  exact (NatTrans.naturality_apply (q.app _) (δ (0 : Fin 2)).op _).symm.trans
    (congrArg _ (δ₀_upperEdgePath γ hγ))

/-- **The first cut of the path is the fold** of the path of two points. -/
theorem cutsAt_upperPath_fold :
    cutsAt (const ⦋0⦌ ⦋1⦌ 0) (upperPath q γ) = labelCut gammaFold (middlePath q γ) := by
  have e : const ⦋0⦌ ⦋1⦌ 0 = δ (1 : Fin 2) := by decide
  refine ((cutsAt_app q _ _).trans ?_).trans (labelCut_app q _ _).symm
  rw [e]
  exact congrArg _ (map_upperEdgePath_source γ)

/-- Its last cut is still. -/
theorem cutsAt_upperPath_last :
    cutsAt (const ⦋0⦌ ⦋1⦌ 1) (upperPath q γ) =
      (F.obj (lineIndex 1 ⦋0⦌)).σ 0 (cutsAt (const ⦋0⦌ ⦋1⦌ 1)
        (cutsAt (δ (0 : Fin 3)) (circleChain q (ContinuousMap.const UnitCircle (γ 0))))) := by
  have e : const ⦋0⦌ ⦋1⦌ 1 = δ (0 : Fin 2) := by decide
  have e' : δ (0 : Fin 3) = SimplexCategory.Hom.mk (shortEdge 1) := by decide
  refine ((cutsAt_app q _ _).trans ?_).trans (congrArg ((F.obj (lineIndex 1 ⦋0⦌)).σ 0)
    ((congrArg (cutsAt _) (cutsAt_app q _ _)).trans (cutsAt_app q _ _))).symm
  rw [e, e']
  exact (congrArg _ (map_upperEdgePath_target γ)).trans
    (NatTrans.naturality_apply (q.app _) (SimplexCategory.σ (n := 0) 0).op _)

/-- **The first factor is the loop**. -/
theorem labelCut_middlePath_fst :
    labelCut fstLabel (middlePath q γ) = pointLoop q γ := by
  refine (labelCut_app q _ _).trans ?_
  exact congrArg _ (colourEdge_lineEnds_fst γ)

/-- **The second factor is still**. -/
theorem labelCut_middlePath_snd :
    labelCut sndLabel (middlePath q γ) = (F.obj (lineIndex 1 ⦋0⦌)).σ 0 (stillPoint q γ) := by
  refine (labelCut_app q _ _).trans ?_
  exact (congrArg _ (colourEdge_lineEnds_snd γ)).trans
    (NatTrans.naturality_apply (q.app _) (SimplexCategory.σ (n := 0) 0).op _)

end FusionFieldTheory.CircleValue
