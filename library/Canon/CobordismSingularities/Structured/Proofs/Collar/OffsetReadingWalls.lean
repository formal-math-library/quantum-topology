import Canon.CobordismSingularities.Structured.Proofs.Collar.GluedIdentification
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedStrata
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingLinks
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingPoints

/-!
# The walls of an identification over the points of the double

Over a point of the double next to the wall and a representative, an identification gives for each
point and vector of a link an offset and a vector in the coordinates of the link.  They are
supported and signed as the strata; moved with a radial coordinate within a band; and on a corner
they are over those of the point of the deeper stratum.

## Main definitions

* `CobordismSingularities.Collar.pointWalls ω x u`: the walls over the folded point.

## Main results

* `IsIdentificationOn.exists_pointWall`, `pointWall_support`: the walls.
* `IsIdentificationOn.exists_translatedWidth`: the bands near a point.
* `IsIdentificationOn.corner_pointWall`: the corners.
-/

open CategoryTheory Set Canon.Bordism
open CobordismSingularities.Excision (fold)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep Walls IsWalls IsTranslated
  IsLinkData boxComb)
open HigherBord (extendZero)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  {Q : Set (Canon.TopologicalSimplex a.len)}
  {x : Point n a.len} {v : Excision.ConfigValue (pointShape n k)}
  {u : X.Frame (Fin.last k).succ}

/-- The walls over the moved folded point and a frame. -/
abbrev pointWalls (ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n) (x : Point n a.len)
    (u : X.Frame (Fin.last k).succ) : Walls n :=
  ω ((collarMove k (fold 1 x.1.1), x.1.2), x.2) u

/-- The moved folded point with the representative of its walls is identified. -/
theorem IsLiftOver.exists_mem_identifiedReps (h : IsLiftOver σ x v u) :
    ∃ β, ((((collarMove k (fold 1 x.1.1), x.1.2), x.2) : Point n a.len),
      (⟨u, moveFrame k v.2, pointWalls ω x u⟩ : StratumRep X (Fin.last k).succ)) ∈
        identifiedReps σ ω β k :=
  let ⟨β, hβ⟩ := h.exists_mem_movedLift
  ⟨β, _, hβ, rfl⟩

variable (hω : IsIdentificationOn σ ω Q) (hl : IsLiftOver σ x v u) (hQ : x.2 ∈ Q)
include hω hl hQ

/-- The walls over a point are walls. -/
theorem IsIdentificationOn.isWalls_pointWalls :
    IsWalls (Fin.last k) (⟨u, moveFrame k v.2, pointWalls ω x u⟩ :
      StratumRep X (Fin.last k).succ) :=
  let ⟨β, hβ⟩ := hl.exists_mem_identifiedReps (ω := ω)
  hω.walls β k _ hβ hQ

/-- Offsets and vectors of walls are in the coordinates of the link and of the stratum. -/
theorem IsIdentificationOn.pointWall_support {j : Fin (k + 1)} {w}
    (hw : w ∈ pointWalls ω x u j) :
    linkEmb (k + 1) k (linkBack k w.2.1) = w.2.1 ∧ linkEmb (k + 1) k (linkBack k w.2.2) = w.2.2 ∧
      (∀ p, p ∉ stratumCoords k (j : ℕ) → linkBack k w.2.1 p = 0 ∧ linkBack k w.2.2 p = 0) ∧
      ∀ p < k - (j : ℕ), 0 ≤ linkBack k w.2.1 p := by
  obtain ⟨β, hβ⟩ := hl.exists_mem_identifiedReps (ω := ω)
  have hW := hω.walls β k _ hβ hQ
  refine ⟨linkEmb_linkBack_of_support fun p hp ↦ (hW.support j w hw p hp).1,
    linkEmb_linkBack_of_support fun p hp ↦ (hW.support j w hw p hp).2, fun p hp ↦ ?_,
    fun p hp ↦ hω.nonneg β k _ hβ hQ j w hw _ ?_⟩
  · refine hω.support β k _ hβ hQ j w hw _ fun h' ↦ hp ?_
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
    · rw [h0]
      rcases lt_or_ge p k with h | h
      exacts [Or.inl (by omega), Or.inr ⟨h, by simp⟩]
    · have hj := j.is_le
      have hm : linkCoord (k + 1) k p ∈ Extend.linkSlots (k + 1) k ((j : ℕ) - 1) := by
        refine ⟨by rwa [Nat.sub_add_cancel h0], fun h'' ↦ ?_⟩
        have := (Extend.mem_range_linkCoord (k := k + 1) (i := k) (by omega)).1
          ⟨p, rfl⟩
        exact h''.elim this.2 this.1
      rw [Extend.linkCoord_mem_linkSlots (by omega) (by omega), Nat.sub_add_cancel h0] at hm
      exact hm
  · rw [linkCoord_of_lt (show p < k by omega)]
    omega

/-- Every point and vector of a link has a wall. -/
theorem IsIdentificationOn.exists_pointWall {j : Fin (k + 1)} {e : ℕ → ℝ} {r}
    (he : (e, r) ∈ X.link (Fin.last k) u j) {U : Ambient n}
    (hU : U ∈ Submodule.span ℝ (range r.vec)) :
    ∃ pt V : ℕ → ℝ, ((e, U), (linkEmb (k + 1) k pt, linkEmb (k + 1) k V)) ∈
      pointWalls ω x u j := by
  obtain ⟨⟨pt, V⟩, ho⟩ := ((hω.isWalls_pointWalls hl hQ).domain j e U).2 ⟨r, he, hU⟩
  obtain ⟨h₁, h₂, -⟩ := hω.pointWall_support hl hQ ho
  exact ⟨linkBack k pt, linkBack k V, by rw [h₁, h₂]; exact ho⟩

/-- A point lies on a corner exactly when its offset does. -/
theorem IsIdentificationOn.pointWall_eq_zero_iff {j : Fin (k + 1)} {i : Fin k}
    (hji : j ≤ i.castSucc) {w} (hw : w ∈ pointWalls ω x u j) :
    w.1.1 (radialCoord k i) = 0 ↔ linkBack k w.2.1 (radialCoord k i) = 0 := by
  obtain ⟨β, hβ⟩ := hl.exists_mem_identifiedReps (ω := ω)
  rw [Fin.le_def, Fin.val_castSucc] at hji
  rw [hω.corner β k _ hβ hQ i j hji w hw]
  simp only [linkBack, Function.comp_apply]
  rw [linkCoord_of_lt (show radialCoord k i < k by have := i.isLt; unfold radialCoord; omega)]
  have := i.isLt
  rw [show radialCoord k i + (k + 1 - k) = radialCoord (k + 1) i by unfold radialCoord; omega]

/-- **On a corner** the offsets and the vectors of the directions of the box are those of the
deeper stratum, in its coordinates, and have no radial component. -/
theorem IsIdentificationOn.corner_pointWall {j : Fin (k + 1)} {i : Fin k} {c : ℝ} {e : ℕ → ℝ}
    (hc : InCollar u i j c e)
    (h0 : e (radialCoord k i) = 0) {b : Fin n → ℝ} (hb : ∀ d : Fin n, (d : ℕ) < k → b d = 0)
    {pt V : ℕ → ℝ} (hw : ((e, (0, b)), (pt, V)) ∈ pointWalls ω x u j) {pt₀ V₀ : ℕ → ℝ}
    (hw₀ : (((stratumCoords k ((i : ℕ) + 1)).indicator e, (0, b)), (pt₀, V₀)) ∈
      pointWalls ω x u ((i : ℕ) + 1)) :
    linkBack k V (radialCoord k i) = 0 ∧ ∀ p ∈ stratumCoords k ((i : ℕ) + 1),
      linkBack k pt p = linkBack k pt₀ p ∧ linkBack k V p = linkBack k V₀ p := by
  obtain ⟨r₀, hr₀, hwall⟩ := hc.corner
  obtain ⟨w, hwr, he, hwu, hbox⟩ := hwall h0 b hb
  obtain ⟨β, hβ⟩ := hl.exists_mem_identifiedReps (ω := ω)
  have hW := hω.walls β k _ hβ hQ
  set e₀ := (stratumCoords k ((i : ℕ) + 1)).indicator e
  have hi : (i : ℕ) + 1 ≤ k := i.isLt
  have hmem : (w.1, (pt - pt₀, V - V₀)) ∈
      Structured.Excision.compWalls (pointWalls ω x u) e₀ r₀ j := by
    refine ⟨w.2.1, 0, pt₀, V₀, pt, V, ?_, ?_, ?_, rfl⟩
    · rw [← hwu]; exact hwr
    · show ((e₀, boxComb ((i : ℕ) + 1) r₀.vec w.1.2.2), (pt₀, V₀)) ∈ pointWalls ω x u ((i : ℕ) + 1)
      rw [hbox]; exact hw₀
    · show ((e₀ + w.2.1, ((0 : ℕ → ℝ), (0 : Fin n → ℝ)) + boxComb ((i : ℕ) + 1) r₀.vec w.1.2.2),
        (pt, V)) ∈ pointWalls ω x u j
      rw [hbox, ← he]
      simpa using hw
  have hns := hω.nested β k _ hβ hQ i e₀ r₀ hr₀ j _ hmem
  have hout : ∀ p, p ∈ stratumCoords k ((i : ℕ) + 1) ∨ p = radialCoord k i →
      linkCoord (k + 1) k p ∉ range (linkCoord (k + 1) i) := by
    intro p hp hr
    obtain ⟨h₁, h₂⟩ := (Extend.mem_range_linkCoord (k := k + 1) (i := (i : ℕ)) (by omega)).1 hr
    rcases hp with hp | rfl
    · exact h₁ (linkCoord_mem_stratumCoords hi (Nat.le_succ k) hp)
    · refine h₂ ?_
      rw [linkCoord_of_lt (show radialCoord k i < k by unfold radialCoord; omega)]
      unfold radialCoord
      omega
  refine ⟨?_, fun p hp ↦ ?_⟩
  · have h₁ := (hns _ (hout _ (.inr rfl))).2
    have h₂ := ((hω.pointWall_support hl hQ (j := i.succ) hw₀).2.2.1 (radialCoord k i)
      (by rw [Fin.val_succ]; exact Extend.radialCoord_notMem_stratumCoords i.isLt)).2
    simp only [Pi.sub_apply, sub_eq_zero] at h₁
    exact h₁.trans h₂
  · have h₁ := hns _ (hout _ (.inl hp))
    simp only [Pi.sub_apply, sub_eq_zero] at h₁
    exact h₁

omit hl hQ

/-- **The width of the bands near a point.** -/
theorem IsIdentificationOn.exists_translatedWidth
    {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len}
    (hq₀ : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ x v u, IsLiftOver σ x v u → x.2 ∈ Q →
      timeParam x ∈ O → ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ e U pt V,
        ((e, U), (linkEmb (k + 1) k pt, linkEmb (k + 1) k V)) ∈ pointWalls ω x u j →
        e (radialCoord k i) = 0 → ∀ r b : ℝ, 0 ≤ r → r < c →
          ((Pi.single (radialCoord k i) r + e, (Pi.single (radialCoord k i) b, 0) + U),
            (linkEmb (k + 1) k (Pi.single (radialCoord k i) r + pt),
              linkEmb (k + 1) k (Pi.single (radialCoord k i) b + V))) ∈ pointWalls ω x u j := by
  classical
  choose O hO hmem c hc htr using fun i : Fin k ↦ hω.translated i q₀ hq₀
  refine ⟨⋂ i, O i, isOpen_iInter_of_finite hO, mem_iInter.2 hmem,
    Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin k) ↦ o.elim 1 c),
    (Finset.lt_inf'_iff _).2 fun o _ ↦ o.rec one_pos hc,
    fun x v u hl hQ hxO i j hji e U pt V hw h0 r b hr hrc ↦ ?_⟩
  obtain ⟨β, hβ⟩ := hl.exists_mem_identifiedReps (ω := ω)
  rw [Fin.le_def, Fin.val_castSucc] at hji
  have h := htr i β k _ hβ hQ (mem_iInter.1 hxO i) j hji e U _ _ hw h0 r b hr
    (hrc.trans_le (Finset.inf'_le _ (Finset.mem_univ (some i))))
  have hemb : ∀ (t : ℝ) (q : ℕ → ℝ), linkEmb (k + 1) k (Pi.single (radialCoord k i) t + q) =
      Pi.single (radialCoord (k + 1) i) t + linkEmb (k + 1) k q := by
    intro t q
    rw [linkEmb_add k.le_succ]
    congr 1
    funext p
    have hrad : linkCoord (k + 1) k (radialCoord k i) = radialCoord (k + 1) i := by
      have := i.isLt
      rw [linkCoord_of_lt (show radialCoord k i < k by unfold radialCoord; omega)]
      unfold radialCoord
      omega
    by_cases hp : ∃ q, linkCoord (k + 1) k q = p
    · obtain ⟨q, rfl⟩ := hp
      rw [linkEmb_apply_linkCoord k.le_succ, ← hrad]
      simp [Pi.single_apply, (linkCoord_injective (Nat.le_succ k)).eq_iff]
    · rw [linkEmb_eq_zero fun q hq ↦ hp ⟨q, hq⟩]
      rw [Pi.single_eq_of_ne fun h' ↦ hp ⟨_, hrad.trans h'.symm⟩]
  rw [hemb, hemb]
  exact h

end CobordismSingularities.Collar
