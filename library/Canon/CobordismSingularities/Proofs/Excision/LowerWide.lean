import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers
import Canon.CobordismSingularities.Proofs.Excision.BandClass
import Canon.CobordismSingularities.Proofs.Excision.ClassInter
import Canon.CobordismSingularities.Proofs.Excision.PartsKan
import Canon.CobordismSingularities.Proofs.Excision.UniformCollar
import Canon.CobordismSingularities.Proofs.Excision.ValueParts

/-!
# Configurations with the deepest stratum absent, and their distance from its place

A configuration without the stratum of the greatest codimension has, after halving its box, a
positive distance from the wall where that stratum would lie.  So the configurations at distance
more than `1 / (j + 1)` exhaust those without this stratum, up to halving.  At distance more than
`1` the band is absent, so there forgetting the band is an isomorphism.

## Main definitions

* `CobordismSingularities.Excision.aboveSub k j`: all points have top radial above `1 / (j + 1)`.
* `CobordismSingularities.Excision.lowerBandSub X`: the configurations with a band without the
  deepest stratum.

## Main results

* `CobordismSingularities.Excision.isLocal_above_zero_le`: locality from the steps of a chain.
* `CobordismSingularities.Excision.exists_above_halve`: halved members have a distance.
* `CobordismSingularities.Excision.isIso_forget_wide`: forgetting the band far from the wall.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Tower (pointSub)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

section Generic

variable {n : ℕ} {D : FieldType n}

/-- The points with values whose top radial is above `1 / (j + 1)`. -/
def aboveSet (D : FieldType n) (j : ℕ) : Set (Canon.Bordism.Ambient n × D.Value) :=
  {w | 1 / ((j : ℝ) + 1) < |coordPart n w.1.1 0|}

/-- Being above a distance is an open condition. -/
theorem isOpen_aboveSet (D : FieldType n) (j : ℕ) : IsOpen (aboveSet D j) :=
  isOpen_lt continuous_const
    ((continuous_apply _).comp (continuous_fst.comp continuous_fst)).abs

/-- The families all of whose points are above the distance `1 / (j + 1)`. -/
def aboveSub (D : FieldType n) (j : ℕ) : Local.Sub (fieldBord D) :=
  pointSub (isPointProperty_valuePoint (isOpen_aboveSet D j))

/-- Membership speaks of each point. -/
theorem mem_aboveSub {j : ℕ} {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {x : ((fieldBord D).obj d).obj L} : (aboveSub D j).Mem x ↔
      ∀ p : (StructuredFamily.family (x : StructuredFamily (fieldStructure D) _ _ _)).total,
        1 / ((j : ℝ) + 1) < |coordPart n p.1.1.1 0| :=
  Iff.rfl

/-- The distances pass to smaller ones. -/
theorem aboveSub_mono (D : FieldType n) {i j : ℕ} (h : i ≤ j) : aboveSub D i ≤ aboveSub D j :=
  fun _ _ _ hx ↦ mem_aboveSub.2 fun p ↦
    lt_of_le_of_lt (Nat.one_div_le_one_div h) (mem_aboveSub.1 hx p)

variable (Z : Local.Sub (fieldBord D))

/-- The members of a class above a distance. -/
def aboveIn (j : ℕ) : Local.Sub (fieldBord D) :=
  Local.Sub.inter (aboveSub D j) Z

variable {Z}

/-- They form a class for excision with the class. -/
theorem IsExcisionClass.aboveIn (hZ : IsExcisionClass Z) (j : ℕ) :
    IsExcisionClass (Excision.aboveIn Z j) :=
  hZ.inter (Tower.isHereditary_pointSub _ 0) fun x h p ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    exact h p.1.2 ⟨(p.1.1, stdSimplex.vertex 0), mem_iUnion.2 ⟨β, hβ⟩⟩

/-- The inclusion of a level in the next. -/
theorem aboveIn_le_succ (Z : Local.Sub (fieldBord D)) (j : ℕ) :
    aboveIn Z j ≤ aboveIn Z (j + 1) :=
  fun _ _ x h ↦ ⟨aboveSub_mono D (Nat.le_succ j) x h.1, h.2⟩

/-- **Locality from the steps.** When each step of the chain is local and halved members of the
class lie in the chain, the members above the distance one include locally in the class. -/
theorem isLocal_above_zero_le (hZ : IsExcisionClass Z)
    (hstep : ∀ j, Local.IsLocal (Local.Sub.homOfLE (aboveIn_le_succ Z j)))
    (hhalf : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} {x : ((fieldBord D).obj d).obj L},
      Z.Mem x → ∃ j, (aboveSub D j).Mem (Tower.trim (Tower.halfScale L.unop.len) x)) :
    Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_right (aboveSub D 0) Z)) := by
  let S := Local.Sub.iUnion (aboveIn Z)
  have hle : S ≤ Z := fun _ _ _ ⟨_, h⟩ ↦ h.2
  have htrim : Tower.IsTrimClosed S := fun r _ ⟨j, h⟩ ↦ ⟨j, (hZ.aboveIn j).trim r h⟩
  have h₁ : Local.IsLocal (Local.Sub.homOfLE hle) :=
    Local.IsLocal.of_comp_comp (α := Local.Sub.homOfLE hle)
      (β := Tower.halve Z S fun h ↦
        let ⟨j, hj⟩ := hhalf h
        ⟨j, hj, hZ.trim _ h⟩)
      (Tower.isLocal_halve htrim) (Tower.isLocal_halve hZ.trim)
  have h₂ := (Local.Sub.isLocal_of_chain (aboveIn Z) (aboveIn_le_succ Z) hstep).comp h₁
  rwa [Local.Sub.homOfLE_comp] at h₂

end Generic

variable {n k : ℕ} (X : SingularityShape n (k + 1))

/-- The configurations with a band without the deepest stratum. -/
def lowerBandSub : Local.Sub (fieldBord (bandType X)) :=
  Local.Sub.inter (memberSub (isMemberInvariant_isBand X))
    (anyWeight (BandWeight X) (lowerSub X))

/-- They form a class for excision. -/
theorem isExcisionClass_lowerBandSub : IsExcisionClass (lowerBandSub X) :=
  isExcisionClass_bandInter X (isExcisionClass_lowerSub X)

/-- **Halved members have a distance.** A halved configuration without deepest stratum stays
above a distance from the wall. -/
theorem exists_above_halve {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {x : ((fieldBord (configType X)).obj d).obj L} (h : (lowerSub X).Mem x) :
    ∃ j, (aboveSub (configType X) j).Mem (Tower.trim (Tower.halfScale L.unop.len) x) := by
  let y : StructuredFamily (fieldStructure (configType X)) _ _ _ :=
    Tower.trim (Tower.halfScale L.unop.len) x
  obtain ⟨hy, hcod⟩ : (lowerSub X).Mem
      (Tower.trim (Tower.halfScale L.unop.len) x : ((fieldBord (configType X)).obj d).obj L) :=
    ⟨isTrimClosed_configSub X _ h.1, fun p ↦ by
      have hr := isPartRestriction_trim (Tower.halfScale L.unop.len)
        (x : StructuredFamily (fieldStructure (configType X)) _ _ _)
      rw [hr.value_eq p.1 p.2 (hr.mem_total p.2)]
      exact h.2 ⟨_, hr.mem_total p.2⟩⟩
  obtain ⟨c, hc, hband⟩ := (mem_uniformCollarSub_halve (x := x) h.1).2
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hc
  refine ⟨j, mem_aboveSub.2 fun p ↦ hj.trans_le (not_lt.1 fun hlt ↦ ?_)⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  have hk : codim (value y p) ≤ k := hcod p
  let w : (ℕ → ℝ) × ConfigValue X := (foldedCoord p.1.1.1 (value y p), value y p)
  have hmem : memberPoint X p.1.1.2 w ∈ strata (Generic.atParam y p.1.2) β :=
    (mem_strata_atParam y p.1.2 β p.1.1.2 w).2 ⟨p.1, hβ, rfl⟩
  obtain ⟨zS, hzS, lab, hlab, -⟩ := (hband _ ((y.family.isBordismFamily β).mem_box p.1 hβ) β w hk
    (by
    show fold _ _ (radialCoord (k + 1) (Fin.last k)) < c
    rw [show radialCoord (k + 1) (Fin.last k) = 0 by simp [radialCoord], fold,
      if_pos (by omega)]
    exact hlt)).1 hmem
  obtain ⟨q, hq, rfl⟩ := hzS
  have hq' := hcod (DimensionOne.pullPoint (ContinuousMap.const _ p.1.2) y.family
    ⟨q, (Generic.atParam y p.1.2).family.mem_total_of_mem_part hq⟩)
  have e : codim (value (Generic.atParam y p.1.2)
      ⟨q, (Generic.atParam y p.1.2).family.mem_total_of_mem_part hq⟩) = k + 1 := by
    exact (congrArg (fun v : Σ j, X.Label j ↦ (v.1 : ℕ)) hlab).trans rfl
  exact absurd (e.symm.trans_le hq') (by omega)

/-- Forgetting the band keeps the distances. -/
theorem mapsInto_forget_wide : Local.Sub.MapsInto (forgetWeight (configType X) (BandWeight X))
    (aboveIn (lowerBandSub X) 0) (aboveIn (lowerSub X) 0) :=
  fun _ h ↦ ⟨h.1, h.2.2⟩

/-- Forgetting the band keeps the absence of the deepest stratum. -/
theorem mapsInto_forget_lower : Local.Sub.MapsInto (forgetWeight (configType X) (BandWeight X))
    (lowerBandSub X) (lowerSub X) :=
  fun _ h ↦ h.2

/-- **Far from the wall the band is absent.** Above the distance one forgetting the band is an
isomorphism. -/
theorem isIso_forget_wide : IsIso (Local.Sub.restrictMap
    (forgetWeight (configType X) (BandWeight X)) _ _ (mapsInto_forget_wide X)) := by
  have hpt : ∀ d L, IsIso (((Local.Sub.restrictMap (forgetWeight (configType X) (BandWeight X))
      _ _ (mapsInto_forget_wide X)).app d).app L) := fun d L ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun x x' e ↦ ?_, fun z ↦ ?_⟩
    · have he : (StructuredFamily.family
          (x.1 : StructuredFamily (fieldStructure (bandType X)) _ _ _)) = StructuredFamily.family
          (x'.1 : StructuredFamily (fieldStructure (bandType X)) _ _ _) :=
        congrArg (fun w ↦ Sigma.fst w.1) e
      have hzero : ∀ (y : ((aboveIn (lowerBandSub X) 0).toDiagram.obj d).obj L)
          (p : (StructuredFamily.family
            (y.1 : StructuredFamily (fieldStructure (bandType X)) _ _ _)).total),
          (value (y.1 : StructuredFamily (fieldStructure (bandType X)) _ _ _) p).2 = 0 := by
        intro y p
        obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
        have hr : 1 < |coordPart n p.1.1.1 0| := by simpa using mem_aboveSub.1 y.2.1 p
        exact (mem_memberSub.1 y.2.2.1 p.1.2).off
          ⟨(p.1.1, stdSimplex.vertex 0), mem_iUnion.2 ⟨β, hβ⟩⟩ (Or.inr hr.le)
      exact Subtype.ext (StructuredFamily.eq_of_value_eq he fun p hp hp' ↦ Prod.ext
        (StructuredFamily.value_congr (congrArg Subtype.val e) hp hp' :)
        ((hzero x ⟨p, hp⟩).trans (hzero x' ⟨p, hp'⟩).symm))
    · let z' : StructuredFamily (fieldStructure (configType X)) _ _ _ := z.1
      let y : ((fieldBord (bandType X)).obj d).obj L := ⟨z'.1, ({
        value := fun p ↦ (value (D := configType X) z' p, 0)
        continuous_value := (z'.2 : TangentField (configType X) _).continuous_value.prodMk
          continuous_const
        isAdmissible := fun p ↦
          ⟨(z'.2 : TangentField (configType X) _).isAdmissible p, trivial⟩ } :
        TangentField (bandType X) _)⟩
      have hy : (aboveIn (lowerBandSub X) 0).Mem y := by
        refine ⟨fun p ↦ z.2.1 p, mem_memberSub.2 fun s ↦ ?_, z.2.2⟩
        have habs : ∀ p : (Generic.atParam
            (y : StructuredFamily (fieldStructure (bandType X)) _ _ _) s).family.total,
            1 < |coordPart n p.1.1.1 0| := fun p ↦ by
          have h₁ : 1 / (((0 : ℕ) : ℝ) + 1) < |coordPart n p.1.1.1 0| := mem_aboveSub.1 z.2.1
            (DimensionOne.pullPoint (ContinuousMap.const _ s) z'.family p)
          simpa using h₁
        exact ⟨fun p _ hp ↦ absurd (habs p) (not_lt.2 hp),
          fun p _ _ _ hp ↦ absurd (habs p) (not_lt.2 hp),
          fun p _ _ hp ↦ absurd (habs p) (by simp [hp]), fun _ _ ↦ rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  have hd : ∀ d, IsIso ((Local.Sub.restrictMap (forgetWeight (configType X) (BandWeight X))
      _ _ (mapsInto_forget_wide X)).app d) := fun d ↦ by
    have := hpt d
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end CobordismSingularities.Excision
