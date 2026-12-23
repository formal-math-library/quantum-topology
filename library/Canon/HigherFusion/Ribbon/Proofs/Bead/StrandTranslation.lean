import Canon.HigherFusion.Ribbon.Proofs.Bead.StrandValues
import Canon.TangleGeneral.Continuous.Proofs.Member
import Canon.TangleGeneral.Labels.Proofs.LabelMargin

/-!
# Translated strands

A configuration of one point with a colour and the identity chain of the zones, between standard
intervals translated with it, is in the component of the standard strand of that colour: the
translations by the multiples of its offset are a path between them.

## Main results

* `HigherFusion.Bead.mem_union_strandPoint`, `label_strandPoint`: the standard strand.
* `HigherFusion.Bead.π₀_mk_eq_strandPoint`: translated strands are in its component.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.DimensionZero (apply_eq_basePoint)
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart labelModel union_eq_part)

noncomputable section

namespace HigherFusion.Bead

variable (S : Type) [TopologicalSpace S] (c : ℕ) (s : S)

/-- The labelled tangle of the standard strand, before reading it as continuous families. -/
private def strandTangle :
    LabelledSimplex (r := 0) (e := 2) (n := 0) (pathStart (chainPlane S c ⦋c⦌))
      (fun i ↦ (colourIndex ⦋c⦌ i.castSucc).len) 0 :=
  (LabelledSimplex.pointFamily _
    ((strandColour S c (𝟙 ⦋c⦌)).comp (ContinuousMap.const (ExtSimplex 0) s))
    (fun _ ↦ apply_eq_basePoint _ _) fun i ↦ (HigherCat.cellIndex (2 + 0) 2 i).len).reindex
      fun i ↦ (colourPlace c i).toOrderHom

/-- The standard strand is read from that tangle. -/
private theorem strandPoint_val (a : Canon.TopologicalSimplex 0) :
    (strandPoint S c s).1 a = simplexMembers (strandTangle S c s) (stdToExt a) :=
  rfl

/-- The identification of the first two places keeps the numbers of the intervals. -/
theorem val_colourPlace (i : Fin (2 + 0)) (j : Fin ((colourIndex ⦋c⦌ i.castSucc).len + 1)) :
    ((colourPlace c i).toOrderHom j : ℕ) = (j : ℕ) := by
  fin_cases i <;> rfl

/-- The intervals of the standard strand. -/
theorem lo_strandPoint (a : Canon.TopologicalSimplex 0) (i : Fin (2 + 0))
    (j : Fin ((colourIndex ⦋c⦌ i.castSucc).len + 1)) :
    ((strandPoint S c s).1 a).base.lo i j = 4 * ((j : ℕ) : ℝ) - 3 := by
  rw [strandPoint_val]
  change 4 * (((colourPlace c i).toOrderHom j : ℕ) : ℝ) - 3 = _
  rw [val_colourPlace]

/-- Their right ends. -/
theorem hi_strandPoint (a : Canon.TopologicalSimplex 0) (i : Fin (2 + 0))
    (j : Fin ((colourIndex ⦋c⦌ i.castSucc).len + 1)) :
    ((strandPoint S c s).1 a).base.hi i j = 4 * ((j : ℕ) : ℝ) - 1 := by
  rw [strandPoint_val]
  change 4 * (((colourPlace c i).toOrderHom j : ℕ) : ℝ) - 1 = _
  rw [val_colourPlace]

/-- The standard strand is the origin. -/
theorem mem_union_strandPoint {a : Canon.TopologicalSimplex 0}
    {e : Canon.Bordism.Ambient (2 + 0)} :
    e ∈ ((strandPoint S c s).1 a).base.union ↔ e = 0 := by
  rw [strandPoint_val]
  refine mem_union_stableTuple.trans ⟨?_, ?_⟩
  · rintro ⟨h₀, ⟨-, h, -⟩, -⟩
    exact Prod.ext h₀ (funext fun b ↦ h b)
  · rintro rfl
    refine ⟨rfl, ⟨rfl, fun b ↦ rfl, fun i ↦ ?_⟩, fun i ↦ ?_⟩
    · change 4 * ((0 : ℕ) : ℝ) - 3 < 0 ∧ (0 : ℝ) < 4 * (((HigherCat.cellIndex (2 + 0) 2 i).len :
        ℕ) : ℝ) - 1
      fin_cases i <;> norm_num [HigherCat.cellIndex]
    · change 4 * (((colourPlace c i).toOrderHom 0 : ℕ) : ℝ) - 3 < 0 ∧ (0 : ℝ) <
        4 * (((colourPlace c i).toOrderHom (Fin.last _) : ℕ) : ℝ) - 1
      erw [val_colourPlace, val_colourPlace]
      fin_cases i <;> norm_num [colourIndex, HigherCat.initFunctor]

/-- The label of the standard strand. -/
theorem label_strandPoint (a : Canon.TopologicalSimplex 0) :
    ((strandPoint S c s).1 a).label 0 = some (strandLabel S c ⦋c⦌ (s, chainOf (𝟙 ⦋c⦌))) := by
  have h := (mem_union_strandPoint S c s (a := a)).2 rfl
  rw [strandPoint_val] at h ⊢
  exact label_simplexMembers_of_mem _ h

/-- The translations of the standard strand. -/
private def strandTranslate (d : C(Canon.TopologicalSimplex 1, Fin (2 + 0) → ℝ)) :
    ((chainColoured S c).obj (op (colourIndex ⦋c⦌))) _⦋1⦌ :=
  ⟨fun t ↦ ((strandPoint S c s).1 (stdSimplex.vertex 0)).affineTime 1 (d t),
    ((strandPoint S c s).2.comp (ContinuousMap.const _ (stdSimplex.vertex 0))).affineTime
      (ContinuousMap.const _ 1) d fun _ _ ↦ one_pos⟩

/-- **Translated strands are in the component of the standard one.** -/
theorem π₀_mk_eq_strandPoint (x : ((chainColoured S c).obj (op (colourIndex ⦋c⦌))) _⦋0⦌)
    (d : Fin (2 + 0) → ℝ) (hlo : ∀ a i j, (x.1 a).base.lo i j = 4 * ((j : ℕ) : ℝ) - 3 + d i)
    (hhi : ∀ a i j, (x.1 a).base.hi i j = 4 * ((j : ℕ) : ℝ) - 1 + d i)
    (hmem : ∀ a e, e ∈ (x.1 a).base.union ↔ e = (0, d))
    (hlabel : ∀ a, (x.1 a).label (0, d) = some (strandLabel S c ⦋c⦌ (s, chainOf (𝟙 ⦋c⦌)))) :
    SSet.π₀.mk x = SSet.π₀.mk (strandPoint S c s) := by
  let t : C(Canon.TopologicalSimplex 1, Fin (2 + 0) → ℝ) :=
    ⟨fun a ↦ a.1 1 • d, ((continuous_apply 1).comp continuous_subtype_val).smul continuous_const⟩
  have : Subsingleton (Canon.TopologicalSimplex 0) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  refine (SSet.π₀.sound (SSet.Edge.mk (strandTranslate S c s t) ?_ ?_)).symm
  · refine Subtype.ext (funext fun a ↦ ?_)
    rw [show a = stdSimplex.vertex 0 from Subsingleton.elim (α := Canon.TopologicalSimplex 0) _ _]
    change ((strandPoint S c s).1 _).affineTime 1
      (t (stdSimplex.map (SimplexCategory.δ 1).toOrderHom (stdSimplex.vertex 0))) = _
    have h0 : t (stdSimplex.map (SimplexCategory.δ 1).toOrderHom (stdSimplex.vertex 0)) = 0 := by
      change (stdSimplex.map (S := ℝ) _ (stdSimplex.vertex 0)).1 1 • d = 0
      rw [stdSimplex.map_vertex, show (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = 0 from rfl]
      simp
    exact (congrArg (((strandPoint S c s).1 _).affineTime 1) h0).trans
      (TangMember.affineTime_one _)
  · refine Subtype.ext (funext fun a ↦ ?_)
    rw [show a = stdSimplex.vertex 0 from Subsingleton.elim (α := Canon.TopologicalSimplex 0) _ _]
    change ((strandPoint S c s).1 _).affineTime 1
      (t (stdSimplex.map (SimplexCategory.δ 0).toOrderHom (stdSimplex.vertex 0))) = _
    have h1 : t (stdSimplex.map (SimplexCategory.δ 0).toOrderHom (stdSimplex.vertex 0)) = d := by
      change (stdSimplex.map (S := ℝ) _ (stdSimplex.vertex 0)).1 1 • d = d
      rw [stdSimplex.map_vertex, show (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 = 1 from rfl]
      simp
    rw [h1]
    refine TangMember.ext (FamilyMember.ext (funext fun i ↦ funext fun j ↦ ?_)
      (funext fun i ↦ funext fun j ↦ ?_) (funext fun β ↦ Set.ext fun e ↦ ?_)) (funext fun e ↦ ?_)
    · change 1 * _ + d i = _
      rw [lo_strandPoint, hlo, one_mul]
    · change 1 * _ + d i = _
      rw [hi_strandPoint, hhi, one_mul]
    · rw [Subsingleton.elim β 0]
      change e ∈ affinePointTime 1 d '' _ ↔ _
      rw [← union_eq_part, ← union_eq_part, hmem]
      constructor
      · rintro ⟨e', he', rfl⟩
        obtain rfl := (mem_union_strandPoint S c s).1 he'
        simp [affinePointTime]
      · rintro rfl
        exact ⟨0, (mem_union_strandPoint S c s).2 rfl, by simp [affinePointTime]⟩
    · change Option.map _ (((strandPoint S c s).1 _).label _) = _
      by_cases he : e = (0, d)
      · subst he
        rw [hlabel, show affinePointTime (1 : Fin (2 + 0) → ℝ)⁻¹ (-(d / 1))
          ((0, d) : Canon.Bordism.Ambient (2 + 0)) = 0 by simp [affinePointTime, Prod.ext_iff]; rfl,
          label_strandPoint]
        exact congrArg some (scaleLabel_one _)
      · rw [IsTangFamily.label_eq_none (strandPoint S c s).2 _ _ fun h ↦ he ?_,
          IsTangFamily.label_eq_none x.2 _ _ fun h ↦ he ((hmem _ e).1 h)]
        · rfl
        · have h' := (mem_union_strandPoint S c s).1 h
          refine Prod.ext (congrArg Prod.fst h' :) (funext fun i ↦ ?_)
          have := congrFun (congrArg Prod.snd h') i
          simp [affinePointTime] at this
          linarith

end HigherFusion.Bead

end
