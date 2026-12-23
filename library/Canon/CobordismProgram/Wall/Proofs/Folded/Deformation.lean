import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Deformation
import Canon.CobordismProgram.Wall.Proofs.Collar.Cover
import Canon.CobordismProgram.Wall.Proofs.Folded.Keeps
import Canon.CobordismProgram.Wall.Proofs.Folded.Small

/-!
# Deforming a wall into a standard collar

A labelled family with a wall deforms into one with a standard collar in three stages: the frames
are sheared, the intervals are halved, and the halved family is straightened along the flattening.
A property of single members kept by the three operations is kept all along the deformation, and
along maps of parameters into which the family has a collar the deformed families have one.

## Main results

* `CobordismProgram.Folded.exists_straightening`.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismGeneral (labelType)
open CobordismLow.DimensionOne (pullField pullFamily)
open CobordismLow.Generic (atParam)
open CobordismLow.Tower (Deformation Scale trim halfScale)
open CobordismProgram.Excision (IsAdmissible)
open CobordismProgram.Collar (HasCollar exists_concatenation_collar)
open scoped Simplicial unitInterval

noncomputable section

namespace CobordismProgram.Folded

variable {n m : ℕ} {k : Fin (n + 1) → ℕ} {a b : SimplexCategory} {L : Type} [TopologicalSpace L]
  {δ : ℝ} {x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b}

/-- Shearing commutes with pullbacks. -/
theorem pullField_sheared (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
    (r : C(TopologicalSimplex b.len, I))
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) :
    pullField u (sheared x r) = sheared (pullField u x) (r.comp u) :=
  rfl

/-- Shearing by zero changes nothing. -/
theorem sheared_eq_self (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b)
    {r : C(TopologicalSimplex b.len, I)} (hr : ∀ t, r t = 0) : sheared x r = x :=
  StructuredFamily.eq_of_value_eq rfl fun p hp _ ↦ by
    refine Prod.ext ?_ rfl
    show Fold.shearFrame (r p.2 : ℝ) _ = _
    rw [hr]
    exact Fold.shearFrame_zero _

/-- At the beginning straightening is halving after shearing. -/
theorem straighten_zero (h : IsStraightenable x δ) {r : C(TopologicalSimplex b.len, I)}
    (hr : ∀ t, r t = 0) :
    straighten h r = trim (halfScale b.len) (sheared x (ContinuousMap.const _ 1)) := by
  have hlow : ∀ p : Point (n + 1) b.len, lower δ r p = p := fun p ↦ by simp [lower, hr]
  have hsrc : ∀ p : Point (n + 1) b.len, source δ r p = p := fun p ↦ by
    rw [source, hlow]
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
    rcases eq_or_ne j 0 with rfl | hj <;> simp [Fold.positionPoint, flatChange, *]
  have hfam : (straighten h r).family =
      (trim (halfScale b.len) (sheared x (ContinuousMap.const _ 1))).family := by
    refine BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
    rw [CobordismLow.Tower.mem_trim_part_iff]
    exact and_congr Iff.rfl (by rw [hsrc]; rfl)
  refine StructuredFamily.eq_of_value_eq hfam fun p hp hp' ↦ ?_
  have hx : p ∈ x.family.total := hsrc p ▸ (sourcePoint h r ⟨p, hp⟩).2
  have hpt : sourcePoint h r ⟨p, hp⟩ = ⟨p, hx⟩ := Subtype.ext (hsrc p)
  refine Prod.ext (funext fun i ↦ ?_)
    (congrArg (fun q ↦ (CobordismLow.Opens.value x q).2) hpt)
  show raiseTangent h.pos r (lower δ r p)
    (Fold.foldFrame (rateAt r p) (CobordismLow.Opens.value x (sourcePoint h r ⟨p, hp⟩)).1 i) =
      Fold.shearFrame 1 (CobordismLow.Opens.value x ⟨p, hx⟩).1 i
  rw [hpt, show rateAt r p = 1 by simp [rateAt, hr], Fold.shearFrame_one]
  simp [raiseTangent, tangentMap_raiseMove, hr]

/-- The scales from one down to one half. -/
def scaleAlong (r : C(TopologicalSimplex a.len, I)) : Scale a.len :=
  ⟨⟨fun t ↦ 1 - (r t : ℝ) / 2, by fun_prop⟩, fun t ↦ by
    have h₁ := (r t).2.1
    have h₂ := (r t).2.2
    constructor <;> simp only [ContinuousMap.coe_mk] <;> linarith⟩

/-- The halving deformation. -/
def halving (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b) :
    Deformation x (trim (halfScale b.len) x) where
  family _ u r := trim (scaleAlong r) (pullField u x)
  natural u r v := by
    rw [CobordismLow.Tower.pullField_trim]
    rfl
  start {a} u r hr := by
    have h1 : scaleAlong r = CobordismLow.Tower.Scale.one a.len :=
      Subtype.ext (ContinuousMap.ext fun t ↦ by simp [scaleAlong, CobordismLow.Tower.Scale.one, hr])
    simp only [h1, CobordismLow.Tower.trim_one]
  finish {a} u r hr := by
    rw [CobordismLow.Tower.pullField_trim]
    refine congrArg (fun s ↦ trim s (pullField u x)) (Subtype.ext (ContinuousMap.ext fun t ↦ ?_))
    show 1 - (r t : ℝ) / 2 = 1 / 2
    rw [hr]
    norm_num

/-- The shearing deformation. -/
def shearing (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b) :
    Deformation x (sheared x (ContinuousMap.const _ 1)) where
  family _ u r := sheared (pullField u x) r
  natural _ _ _ := rfl
  start u r hr := sheared_eq_self _ hr
  finish u r hr := by
    rw [pullField_sheared]
    exact congrArg (sheared _) (ContinuousMap.ext fun t ↦ hr t)

/-- The straightening deformation. -/
def straightening (h : IsStraightenable x δ) :
    Deformation (trim (halfScale b.len) (sheared x (ContinuousMap.const _ 1)))
      (straighten h (ContinuousMap.const _ 1)) where
  family _ u r := straighten (h.pull u) r
  natural u r v := pullField_straighten (h.pull u) r v
  start u r hr := by
    rw [straighten_zero (h.pull u) hr, CobordismLow.Tower.pullField_trim, pullField_sheared]
    rfl
  finish u r hr := by
    rw [pullField_straighten]
    exact congrArg (straighten (h.pull u)) (ContinuousMap.ext fun t ↦ hr t)

/-- A trimmed family has a collar when the family has one. -/
theorem hasCollar_trim {z : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a}
    (h : HasCollar z) (r : Scale a.len) : HasCollar (trim r z) :=
  h.piece (CobordismLow.Tower.isPiece_trim r z)

/-- **A wall deforms into a standard collar.** A labelled family with a wall which can be
straightened deforms into one with a collar, keeping collars and every property of members which
the sheared, the halved and the straightened members have. -/
theorem exists_straightening (h : IsStraightenable x δ) :
    ∃ G : Deformation x (straighten h (ContinuousMap.const _ 1)),
      HasCollar (straighten h (ContinuousMap.const _ 1)) ∧
      (∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)),
        HasCollar (pullField u x) → ∀ r, HasCollar (G.family a u r)) ∧
      ∀ (Q : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k ⦋0⦌ → Prop)
        (S : Set (TopologicalSimplex b.len)),
        (∀ s ∈ S, ∀ r, Q (sheared (atParam x s) r)) →
        (∀ s ∈ S, ∀ r, Q (trim r (sheared (atParam x s) (ContinuousMap.const _ 1)))) →
        (∀ s ∈ S, ∀ (h' : IsStraightenable (atParam x s) δ) r, Q (straighten h' r)) →
        G.KeepsOver Q S := by
  obtain ⟨G₂, hG₂, hG₂'⟩ := exists_concatenation_collar (shearing x)
    (halving (sheared x (ContinuousMap.const _ 1)))
  obtain ⟨G, hG, hG'⟩ := exists_concatenation_collar G₂ (straightening h)
  refine ⟨G, hasCollar_straighten h _ (Or.inl fun _ ↦ rfl), fun u hu ↦ ?_,
    fun Q S hshear htrim hstraight ↦ hG Q S (hG₂ Q S ?_ ?_) ?_⟩
  · refine hG' u (hG₂' u (fun r ↦ hasCollar_sheared hu r) fun r ↦ ?_) fun r ↦
      hasCollar_straighten (h.pull u) r (Or.inr hu)
    refine hasCollar_trim ?_ _
    rw [pullField_sheared]
    exact hasCollar_sheared hu _
  · exact fun s hs r ↦ hshear s hs _
  · intro s hs r
    exact htrim s hs _
  · exact fun s hs r ↦ hstraight s hs _ _

end CobordismProgram.Folded
