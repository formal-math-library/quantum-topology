/-
Diagrams with standard ends and the same writhes differ by delta moves.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.DeltaClasses.DeltaLevels
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Linked
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.StandardEnds

/-!
# Writhes decide a diagram up to delta moves

Two diagrams that present framed tangles with standard ends join the same places of the boundary
by the components of one name.  If the writhes of all pairs of components agree as well, the two
bent words have one form, and so the words of slabs differ by delta steps.

## Main results

* `FiniteTypeFoundations.eqvGen_deltaStep_of_writhe_eq`.
-/

open TangleB Autonomous.WordCat

noncomputable section

namespace FiniteTypeFoundations

namespace QTangleDecomposition

variable {X : Type}

/-- The places at which arcs enter and leave decide the labelled ends of a boundary line. -/
theorem point_transfer {D D' : QTangleDecomposition X} (hc : ∀ x, D'.closed x = D.closed x)
    (he : ∀ x, D.closed x = false → D'.entryPlace x = D.entryPlace x)
    (hx : ∀ x, D.closed x = false → D'.exitPlace x = D.exitPlace x) (top : Bool) {p : ℕ}
    (hs : (D.lineCut top, p) ∈ QTangle.points D.top D.levels) :
    (D'.lineCut top, p) ∈ QTangle.points D'.top D'.levels ∧
      D'.isUp (D'.lineCut top, p) = D.isUp (D.lineCut top, p) ∧
      D'.compAt (D'.lineCut top, p) = D.compAt (D.lineCut top, p) := by
  obtain ⟨x, hcl, hm, hcase⟩ := D.exists_place top hs
  have hcl' : D'.closed x = false := (hc x).trans hcl
  rw [D.compAt_eq_some_iff.2 hm]
  suffices (D'.lineCut top, p) ∈ D'.walk x ∧
      D'.isUp (D'.lineCut top, p) = D.isUp (D.lineCut top, p) from
    ⟨(D'.walk_nodup x).2 _ this.1, this.2, D'.compAt_eq_some_iff.2 this.1⟩
  rcases hcase with ⟨hu, hp⟩ | ⟨hu, hp⟩
  · have h := (he x hcl).trans hp
    have hh : (D'.walk x).headD (0, 0) = (D'.lineCut top, p) := by
      rw [D'.head_eq_of_entryPlace hcl', h]
      rfl
    refine ⟨hh ▸ D'.walk_head_mem x, ?_⟩
    rw [hu, ← hh]
    have h1 := congrArg Prod.fst h
    simp only [entryPlace] at h1
    rw [← h1, Bool.not_not]
  · have h := (hx x hcl).trans hp
    have hh : (D'.walk x).getLastD (0, 0) = (D'.lineCut top, p) := by
      rw [D'.last_eq_of_exitPlace hcl', h]
      rfl
    refine ⟨hh ▸ D'.walk_last_mem x, ?_⟩
    rw [hu, ← hh]
    exact congrArg Prod.fst h

/-- Diagrams whose arcs have the same places have the same labelled ends on both lines. -/
theorem cutEnds_lineCut_eq {D D' : QTangleDecomposition X} (hc : ∀ x, D'.closed x = D.closed x)
    (he : ∀ x, D.closed x = false → D'.entryPlace x = D.entryPlace x)
    (hx : ∀ x, D.closed x = false → D'.exitPlace x = D.exitPlace x) (top : Bool) :
    D'.cutEnds D'.compAt (D'.lineCut top) = D.cutEnds D.compAt (D.lineCut top) := by
  have hlt : ∀ (E : QTangleDecomposition X) p, (E.lineCut top, p) ∈ QTangle.points E.top E.levels ↔
      p < ((QTangle.dirs E.top E.levels).getD (E.lineCut top) []).length := fun E p => by
    rw [QTangle.mem_points]
    exact and_iff_right (E.lineCut_le top)
  have h1 := fun p => point_transfer (p := p) hc he hx top
  have h2 := fun p => point_transfer (D := D') (D' := D) (p := p) (fun x => (hc x).symm)
    (fun x h => (he x ((hc x).symm.trans h)).symm) (fun x h => (hx x ((hc x).symm.trans h)).symm) top
  have hn : ((QTangle.dirs D'.top D'.levels).getD (D'.lineCut top) []).length =
      ((QTangle.dirs D.top D.levels).getD (D.lineCut top) []).length := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
    · exact lt_irrefl _ ((hlt D _).1 (h2 _ ((hlt D' _).2 h)).1)
    · exact lt_irrefl _ ((hlt D' _).1 (h1 _ ((hlt D _).2 h)).1)
  unfold cutEnds
  rw [hn]
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨-, hu, hcomp⟩ := h1 p ((hlt D p).2 (List.mem_range.1 hp))
  rw [hu, hcomp]

theorem levelTangle_zero (D : QTangleDecomposition X) :
    D.levelTangle 0 = DeltaTangle.mk (bend (D.cutSigns D.levels.length) D.slabWord)
      (isPath_bend (D.isPath_slabsBelow (Nat.zero_le _))) := by
  rw [levelTangle, DeltaTangle.push_mk _ ((D.isPath_slabsBelow (Nat.zero_le _)).addRight _)]
  exact DeltaTangle.mk_congr (by rw [slabsBelow_zero]; rfl)

variable [Fintype X] [DecidableEq X]

/-- Diagrams with the same places of arcs and the same writhes differ by delta steps. -/
theorem eqvGen_deltaStep (D D' : QTangleDecomposition X) (hc : ∀ x, D'.closed x = D.closed x)
    (he : ∀ x, D.closed x = false → D'.entryPlace x = D.entryPlace x)
    (hx : ∀ x, D.closed x = false → D'.exitPlace x = D.exitPlace x)
    (hw : ∀ u v, D.writhe u v = D'.writhe u v) :
    Relation.EqvGen (DeltaStep (boundarySigns D.bottom) (boundarySigns D.top))
      D.slabWord D'.slabWord := by
  have hb := cutEnds_lineCut_eq hc he hx false
  have ht := cutEnds_lineCut_eq hc he hx true
  simp only [lineCut, Bool.false_eq_true, if_false, if_true] at hb ht
  obtain ⟨C, Λ, hF, hC, hΛ⟩ := D.exists_hasForm
  obtain ⟨C', Λ', hF', hC', hΛ'⟩ := D'.exists_hasForm
  have hperm : C'.Perm C := (List.perm_ext_iff_of_nodup hF'.nodup_circles hF.nodup_circles).2
    fun o => by simp only [hC, hC', hc]
  have heq : D'.levelTangle 0 = D.levelTangle 0 := by
    have hΛeq : ∀ H : Option X → Option X → ℤ, (∀ a b, H a b = H b a) → Λ' H = Λ H := fun H hH => by
      have h1 := D.two_mul_weightBelow hH
      have h2 := D'.two_mul_weightBelow hH
      simp only [← hw] at h2
      rw [hΛ H hH, hΛ' H hH]
      omega
    have h := (hF'.perm_circles hperm).congr hΛeq
    simp only [levelEnds, ht, hb] at h
    exact h.unique hF
  rw [levelTangle_zero, levelTangle_zero] at heq
  have key : ∀ {v w : List Bool} {W W' : List (Slab RibbonCat.sig)} (h : IsPath v W w)
      (v' w' : List Bool) (h' : IsPath v' W' w'), v' = v → w' = w →
      DeltaTangle.mk (bend v' W') (isPath_bend h') = DeltaTangle.mk (bend v W) (isPath_bend h) →
        Relation.EqvGen (DeltaStep v w) W W' := by
    rintro v w W W' h v' w' h' rfl rfl e
    exact eqvGen_deltaStep_of_bend_eq h h' e.symm
  have hv := congrArg (List.map Prod.snd) hb
  have hwt := congrArg (List.map Prod.snd) ht
  rw [map_snd_cutEnds, map_snd_cutEnds] at hv hwt
  rw [← D.cutSigns_length, ← D.cutSigns_zero]
  exact key (D.isPath_slabsBelow (Nat.zero_le _)) _ _ (D'.isPath_slabsBelow (Nat.zero_le _)) hv
    hwt heq

theorem Presents.closed_eq_isRight {a c : ℕ} {Y : Type} {D : QTangleDecomposition Y}
    {e : Y ≃ Fin a ⊕ Fin c} {L : FramedTangleB a c} (hD : D.Presents e L) (y : Y) :
    D.closed y = (e y).isRight := by
  obtain ⟨T, z, hT, -⟩ := hD.exists_endsMatch
  exact hT.closed y

end QTangleDecomposition

variable {g f k : ℕ}

/-- **Writhes decide the word of a diagram with standard ends up to delta steps.** -/
theorem eqvGen_deltaStep_of_writhe_eq {S S' : FramedTangleB (g + f) k}
    (hS : HasStandardEnds S) (hS' : HasStandardEnds S')
    {D D' : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
    (hD : D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S)
    (hD' : D'.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S')
    (hw : ∀ u v, D.writhe u v = D'.writhe u v) :
    Relation.EqvGen (DeltaStep (boundarySigns D.bottom) (boundarySigns D.top))
      D.slabWord D'.slabWord := by
  refine QTangleDecomposition.eqvGen_deltaStep D D' (fun x => ?_) (fun x hx => ?_) (fun x hx => ?_) hw
  · rw [hD'.closed_eq_isRight, hD.closed_eq_isRight]
  all_goals
    rw [hD.closed_eq_isRight] at hx
    rcases x with a | c
    · first
        | exact (hS'.entryPlace_eq hD' rfl).trans (hS.entryPlace_eq hD rfl).symm
        | exact (hS'.exitPlace_eq hD' rfl).trans (hS.exitPlace_eq hD rfl).symm
    · simp at hx

end FiniteTypeFoundations

end
