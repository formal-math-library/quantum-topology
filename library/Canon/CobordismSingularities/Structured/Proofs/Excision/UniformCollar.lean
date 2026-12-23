import Canon.CobordismLow.Structured.Proofs.Assembly.Compact
import Canon.CobordismLow.Structured.Proofs.Tower.Robust
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandKan
import Canon.CobordismSingularities.Structured.Proofs.Excision.BandOfCollar

/-!
# Structured configurations with one collar width

A family trimmed by a scale below one lies over a compact part of its box, so its top collar has
one width.  Hence the configurations whose top collar has one width over the whole box include
locally in all configurations: halving the intervals is local on both.

## Main definitions

* `CobordismSingularities.Structured.Excision.uniformCollarSub X`: configurations with one top
  collar width.

## Main results

* `CobordismSingularities.Structured.Excision.isExcisionClass_uniformCollarSub`: a class.
* `CobordismSingularities.Structured.Excision.isLocal_uniformCollarSub_le`: the inclusion is local.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord fieldBord_map_apply)
open CobordismSingularities.Excision (IsExcisionClass IsRestrictionClosed isPartRestriction_trim
  isPartRestriction_reindex)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k : ℕ} {X : ConfigShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- One width passes to smaller widths. -/
theorem HasCollarWidth.mono {σ : StructuredFamily (fieldStructure (configType X)) m K a} {c c' : ℝ}
    (h : HasCollarWidth σ c) (hle : c' ≤ c) : HasCollarWidth σ c' :=
  fun β z hz hzi hzc ↦ h β z hz hzi (hzc.trans_le hle)

/-- **Trimmed configurations have one width.** -/
theorem IsConfig.exists_collarWidth_trim
    {σ : StructuredFamily (fieldStructure (configType X)) m K a} (hσ : IsConfig σ)
    (r : Tower.Scale a.len) (hr : ∀ s, r.1 s < 1) :
    ∃ c, 0 < c ∧ HasCollarWidth (Tower.trim r σ) c := by
  have hT : ∀ β, ∃ c, 0 < c ∧ ∀ (i : Fin (k + 1)) (z : Point n a.len × ConfigValue X),
      timeParam z.1 ∈ Tower.closedTimeBox (Tower.trimGrid r σ.family.intervals) →
        codim z.2 ≤ i → z.1.1.1 (radialCoord (k + 1) i) < c →
          (z ∈ strata σ β ↔ z ∈ coneSet i (strata σ β)) := fun β ↦
    (hσ β).exists_collarWidth (Tower.isCompact_closedTimeBox _)
      (Tower.closedTimeBox_trimGrid_subset_box r hr _)
  choose c hc hwidth using hT
  refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin m) ↦ o.elim 1 c),
    (Finset.lt_inf'_iff _).2 fun o _ ↦ ?_,
    hasCollarWidth_of_restriction (isPartRestriction_trim r σ) fun β z hz hzi hzc ↦ ?_⟩
  · cases o with
    | none => exact one_pos
    | some β => exact hc β
  refine hwidth β (Fin.last k) _ (fun i ↦ ⟨(hz i).1.le, (hz i).2.le⟩) hzi ?_
  rw [show radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ) = 0 from Nat.sub_self _]
  exact hzc.trans_le
    (Finset.inf'_le (fun o : Option (Fin m) ↦ o.elim 1 c) (Finset.mem_univ (some β)))

variable (X) in
/-- The families whose top collar has one width over the box. -/
def collarWidthSub : Local.Sub (fieldBord (configType X)) :=
  Local.Sub.ofMem
    (fun {_ _} σ ↦ ∃ c, 0 < c ∧
      HasCollarWidth (σ : StructuredFamily (fieldStructure (configType X)) _ _ _) c)
    (fun f _ ⟨c, hc, h⟩ ↦ ⟨c, hc, h.of_restriction (isPartRestriction_reindex _ _ _ f.unop)⟩)
    (fun {_ _} f {L} σ ⟨c, hc, h⟩ ↦ (fieldBord_map_apply f (L := L) σ).symm ▸
      ⟨c, hc, h.of_restriction (isPartRestriction_reindex _ _ _ (𝟙 _))⟩)

variable (X) in
/-- The configurations whose top collar has one width over the box. -/
def uniformCollarSub : Local.Sub (fieldBord (configType X)) :=
  Local.Sub.inter (configSub X) (collarWidthSub X)

variable (X) in
/-- One width is kept by restrictions. -/
theorem isRestrictionClosed_collarWidthSub : IsRestrictionClosed (collarWidthSub X) :=
  fun _ _ _ _ h ⟨c, hc, hσ⟩ ↦ ⟨c, hc, hσ.of_restriction h⟩

variable (X) in
/-- One width is glued over closed covers: finitely many of the widths suffice. -/
theorem isGlued_collarWidthSub : IsGlued (collarWidthSub X) := by
  intro d l l' u x ι e v _ h hcov
  let σ : StructuredFamily (fieldStructure (configType X)) _ _ ⦋l⦌ := x
  have h' : ∀ j, ∃ c, 0 < c ∧
      HasCollarWidth (DimensionOne.pullField (a := ⦋e j⦌) (b := ⦋l⦌) (v j) σ) c := h
  choose c hc hwidth using h'
  choose J hJ using hcov
  obtain ⟨T, hT⟩ := (isCompact_univ (X := Canon.TopologicalSimplex l')).elim_nhds_subcover
    (fun s ↦ {t | u t ∈ range u → ∃ j ∈ J s, u t ∈ range (v j)})
    fun s _ ↦ (u.continuous.tendsto s).eventually (hJ s)
  classical
  refine ⟨(insert none ((T.biUnion J).image some)).inf' (Finset.insert_nonempty _ _)
    (fun o : Option ι ↦ o.elim 1 c), (Finset.lt_inf'_iff _).2 fun o _ ↦ ?_, ?_⟩
  · cases o with
    | none => exact one_pos
    | some j => exact hc j
  let τ : StructuredFamily (fieldStructure (configType X)) _ _ ⦋l'⦌ :=
    DimensionOne.pullField (a := ⦋l'⦌) (b := ⦋l⦌) u σ
  refine hasCollarWidth_of_restriction (σ := σ) (τ := τ)
    (CobordismSingularities.Excision.isPartRestriction_pullField σ u) fun β z hz hzi hzc ↦ ?_
  obtain ⟨s, hs, hsz⟩ := mem_iUnion₂.1 (hT.2 (mem_univ z.1.2))
  obtain ⟨j, hj, t, ht⟩ := hsz ⟨_, rfl⟩
  have hzbox : ((z.1.1.2, t) : (Fin n → ℝ) × Canon.TopologicalSimplex (e j)) ∈
      (DimensionOne.pullField (a := ⦋e j⦌) (b := ⦋l⦌) (v j) σ).family.intervals.box := by
    show ((z.1.1.2, v j t) : (Fin n → ℝ) × Canon.TopologicalSimplex l) ∈ σ.family.intervals.box
    rw [ht]
    exact hz
  have hw := hwidth j β ((((z.1.1.1, z.1.1.2), t) : Point n (e j)), z.2) hzbox hzi
    (hzc.trans_le (Finset.inf'_le (fun o : Option ι ↦ o.elim 1 c) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨s, hs, hj⟩)))))
  have e₁ := mem_strata_atParam (DimensionOne.pullField (a := ⦋e j⦌) (b := ⦋l⦌) (v j) σ) t β
    z.1.1.2 (z.1.1.1, z.2)
  have e₂ := mem_coneSet_atParam (DimensionOne.pullField (a := ⦋e j⦌) (b := ⦋l⦌) (v j) σ) t β
    (Fin.last k) z.1.1.2 (z.1.1.1, z.2)
  rw [← e₁, ← e₂] at hw
  change memberPoint X z.1.1.2 (z.1.1.1, z.2) ∈ strata (Generic.atParam σ (v j t)) β ↔
    memberPoint X z.1.1.2 (z.1.1.1, z.2) ∈
      coneSet (Fin.last k) (strata (Generic.atParam σ (v j t)) β) at hw
  rw [mem_strata_atParam, mem_coneSet_atParam, ht] at hw
  exact hw

variable (X) in
/-- The configurations with one width are configurations. -/
theorem uniformCollarSub_le : uniformCollarSub X ≤ configSub X :=
  fun _ _ _ h ↦ h.1

variable (X) in
/-- **The configurations with one width form a class for excision.** -/
theorem isExcisionClass_uniformCollarSub (hW : HasGluedSmoothWalls X) :
    IsExcisionClass (uniformCollarSub X) :=
  IsExcisionClass.of_glued (IsGlued.inter (isGlued_configSub X hW) (isGlued_collarWidthSub X))
    (IsRestrictionClosed.inter (isRestrictionClosed_configSub X)
      (isRestrictionClosed_collarWidthSub X))

/-- A halved configuration has one width. -/
theorem mem_uniformCollarSub_halve {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {x : ((fieldBord (configType X)).obj d).obj L} (h : (configSub X).Mem x) :
    (uniformCollarSub X).Mem (Tower.trim (Tower.halfScale L.unop.len) x) :=
  ⟨IsConfig.of_restriction (isPartRestriction_trim _ _) h,
    IsConfig.exists_collarWidth_trim h _ fun _ ↦ one_half_lt_one⟩

variable (X) in
/-- **The configurations with one collar width include locally in all.** -/
theorem isLocal_uniformCollarSub_le (hW : HasGluedSmoothWalls X) :
    Local.IsLocal (Local.Sub.homOfLE (uniformCollarSub_le X)) :=
  Local.IsLocal.of_comp_comp (α := Local.Sub.homOfLE (uniformCollarSub_le X))
    (β := Tower.halve (configSub X) (uniformCollarSub X) fun h ↦ mem_uniformCollarSub_halve h)
    (Tower.isLocal_halve (isExcisionClass_uniformCollarSub X hW).trim)
    (Tower.isLocal_halve (isExcisionClass_configSub X hW).trim)

end CobordismSingularities.Structured.Excision
