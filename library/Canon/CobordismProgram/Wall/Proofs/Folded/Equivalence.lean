import Canon.CobordismLow.DimensionTwo.Proofs.Small.Local
import Canon.CobordismProgram.Wall.Proofs.Collar.Filler
import Canon.CobordismProgram.Wall.Proofs.Folded.Deformation

/-!
# A standard collar costs nothing

Among the labelled bordisms with a side condition which gives them a wall and which shears and
straightenings keep, those with a standard collar include by a weak equivalence at every index:
a family with a collar over the boundary straightens to one with a collar, and over each face,
where it has one, it keeps it.  This holds for the bordisms with a wall and for those of each
class of the filtration by the critical data on it.

## Main results

* `CobordismProgram.Folded.isWeakEquivalence_inter_collarSub`, `isLocal_inter_collarSub`: the
  comparison.
* `CobordismProgram.Folded.isLocal_collar_labelledWallSide`, `isLocal_collar_wallDataSub`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow CobordismProgram.Excision
open CobordismGeneral (labelType CriticalData IsOpenCondition)
open CobordismLow.DimensionOne (pullField pullField_pullField)
open CobordismLow.Generic (atParam)
open CobordismProgram.Collar (HasCollar collarSub)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Folded

variable {n : ℕ} {L : Type} [TopologicalSpace L]

/-- A face of a simplex has a retraction. -/
theorem exists_δ_comp_eq_id {l : ℕ} (j : Fin (l + 2)) :
    ∃ s : ⦋l + 1⦌ ⟶ ⦋l⦌, SimplexCategory.δ j ≫ s = 𝟙 _ := by
  induction j using Fin.cases with
  | zero => exact ⟨SimplexCategory.σ 0, SimplexCategory.δ_comp_σ_self' (by rfl)⟩
  | succ i => exact ⟨SimplexCategory.σ i, SimplexCategory.δ_comp_σ_succ⟩

/-- **A standard collar costs nothing.** For a side condition which shears keep and straightenings
by some small rise keep, the bordisms with it and a standard collar include among all with it by
a weak equivalence at every index. -/
theorem isWeakEquivalence_inter_collarSub (S : Side (labelType (n + 1) L))
    (hshear : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ}
      (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k ⦋0⦌) r,
        IsAdmissible S x → IsAdmissible S (sheared x r))
    (hstraighten : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} {l : ℕ}
      (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k ⦋l⦌), IsAdmissible S x →
        ∃ (δ : ℝ) (_ : IsStraightenable x δ),
          ∀ s (h' : IsStraightenable (atParam x s) δ) r, IsAdmissible S (straighten h' r))
    (d : Local.Index (n + 1)) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE
      (show Local.Sub.inter (sideSub S) (collarSub n L) ≤ sideSub S from
        fun _ _ _ h ↦ h.1)).app d) := by
  have := Strata.kanComplex_sideSub S d
  have := Collar.kanComplex_inter_collarSub (sideSub S) (d := d) fun x ↦
    ⟨fun h s ↦ mem_pull_sideSub S _ h, fun h ↦ Strata.isAdmissible_of_atParam _ h⟩
  refine (Stage.fieldPullbacks (labelType (n + 1) L)).isWeakEquivalence_homOfLE_of_deformations
    (show Local.Sub.inter (sideSub S) (collarSub n L) ≤ sideSub S from fun _ _ _ h ↦ h.1)
    (fun {_ _ _} u {_} h ↦ mem_pull_sideSub S u h) fun {l} x hxS hx ↦ ?_
  let x' : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ ⦋l⦌ := x
  obtain ⟨δ, h, hstraight⟩ := hstraighten x' hxS
  obtain ⟨G, hy, hcol, hkeep⟩ := exists_straightening h
  have hall := hkeep (IsAdmissible S) univ (fun s _ r ↦ hshear _ r (mem_pull_sideSub S _ hxS))
    (fun s _ r ↦ isTrimClosed_sideSub S (d := d) r (hshear _ _ (mem_pull_sideSub S _ hxS)))
    fun s _ h' r ↦ hstraight s h' r
  let Φ : ∀ {a : ℕ}, C(TopologicalSimplex a, I × TopologicalSimplex l) →
      ((Opens.fieldBord (labelType (n + 1) L)).obj d) _⦋a⦌ := fun {a} w ↦
    G.family ⦋a⦌ (ContinuousMap.snd.comp w) (ContinuousMap.fst.comp w)
  have hΦ : ∀ {a : ℕ} (w : C(TopologicalSimplex a, I × TopologicalSimplex l)),
      IsAdmissible S (Φ w : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ ⦋a⦌) :=
    fun w ↦ Strata.isAdmissible_of_atParam _ fun t ↦ by
      rw [G.atParam_family]
      exact hall _ (mem_univ _) _
  refine ⟨Φ, fun {a a'} α w ↦ (DimensionOne.pullField_map α _).symm.trans
      (G.natural _ _ (TopologicalSimplex.map α)), fun u ↦ G.start _ _ fun _ ↦ rfl,
    fun w ↦ hΦ w, fun {a} w hw ↦ ⟨hΦ w, ?_⟩⟩
  let C : Option (Fin (l + 1)) → Set (TopologicalSimplex a) := fun o ↦
    o.elim {t | (w t).1 = 1} fun j ↦ {t | (w t).2.1 j = 0}
  have hC : ∀ o, IsClosed (C o) := fun o ↦ by
    rcases o with - | j
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq ((continuous_apply j).comp (continuous_subtype_val.comp
        (continuous_snd.comp w.continuous))) continuous_const
  refine Collar.hasCollar_of_members hC (fun t ↦ (hw t).elim (fun h ↦ ⟨none, h⟩)
    fun ⟨j, h⟩ ↦ ⟨some j, h⟩) _ fun o ho ↦ ?_
  rcases o with - | j
  · exact ⟨pullField (a := ⦋a⦌) (ContinuousMap.snd.comp w) _,
      hy.piece (Stage.isPiece_pullField 0 _ _), fun t ht ↦ by
        rw [G.atParam_family, show ContinuousMap.fst.comp w t = 1 from ht, G.member_one]
        exact (pullField_pullField (ContinuousMap.const _ t) (ContinuousMap.snd.comp w) _).symm⟩
  · cases l with
    | zero =>
      obtain ⟨t, ht⟩ := ho
      have h₁ := (w t).2.2.2
      rw [Fin.sum_univ_one, Subsingleton.elim (α := Fin 1) 0 j] at h₁
      exact absurd ((Eq.symm ht).trans h₁) zero_ne_one
    | succ l =>
      obtain ⟨s, hs⟩ := exists_δ_comp_eq_id j
      let p : C(TopologicalSimplex a, TopologicalSimplex l) :=
        (TopologicalSimplex.map s).comp (ContinuousMap.snd.comp w)
      refine ⟨G.family ⦋a⦌ ((TopologicalSimplex.map (SimplexCategory.δ j)).comp p)
        (ContinuousMap.fst.comp w), hcol _ ?_ _, fun t ht ↦ ?_⟩
      · have hface := hx (SimplexCategory.δ j) fun hs ↦ by
          obtain ⟨i, hi⟩ := hs j
          exact Fin.succAbove_ne j i hi
        rw [← (Stage.fieldPullbacks (labelType (n + 1) L)).pull_map (a := l) (b := l + 1)
          (SimplexCategory.δ j) x] at hface
        have h₂ := Collar.mem_pull_collarSub p hface.2
        rw [(Stage.fieldPullbacks (labelType (n + 1) L)).pull_pull] at h₂
        exact h₂
      · rw [G.atParam_family, G.atParam_family]
        refine congrArg (fun z ↦ G.member z _) ?_
        obtain ⟨u, hu⟩ := Canon.TopologicalSimplex.exists_map_δ_eq j _ ht
        show (w t).2 = TopologicalSimplex.map (SimplexCategory.δ j)
          (TopologicalSimplex.map s (w t).2)
        rw [← hu, show TopologicalSimplex.map s (TopologicalSimplex.map (SimplexCategory.δ j) u) =
          TopologicalSimplex.map (SimplexCategory.δ j ≫ s) u by
            rw [TopologicalSimplex.map_comp]; rfl, hs]
        simp

/-- For a side condition which gives a wall and which shears and straightenings keep, the bordisms
with it and a standard collar are local among all with it. -/
theorem isLocal_inter_collarSub (S : Side (labelType (n + 1) L))
    (hS : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
      (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a),
        IsAdmissible S x → IsAdmissible (labelledWallSide n L) x)
    (hshear : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ}
      (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k ⦋0⦌) r,
        IsAdmissible S x → IsAdmissible S (sheared x r))
    (hstraight : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} {δ : ℝ}
      (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k ⦋0⦌)
      (h : IsStraightenable x δ) r, IsAdmissible S x → IsAdmissible S (straighten h r)) :
    Local.IsLocal (Local.Sub.homOfLE
      (show Local.Sub.inter (sideSub S) (collarSub n L) ≤ sideSub S from fun _ _ _ h ↦ h.1)) :=
  Local.isLocal_of_levelwise fun d ↦
    isWeakEquivalence_inter_collarSub S hshear (fun x hx ↦ by
      obtain ⟨δ, h⟩ := exists_isStraightenable x (hS x hx)
      exact ⟨δ, h, fun s h' r ↦ hstraight _ h' r
        (hx.piece_top (Stage.isPiece_pullField _ _ _))⟩) d

variable (n L) in
/-- The labelled bordisms with a wall and a standard collar are local among those with a wall. -/
theorem isLocal_collar_labelledWallSide :
    Local.IsLocal (Local.Sub.homOfLE
      (show Local.Sub.inter (sideSub (labelledWallSide n L)) (collarSub n L) ≤
        sideSub (labelledWallSide n L) from fun _ _ _ h ↦ h.1)) :=
  isLocal_inter_collarSub _ (fun _ h ↦ h) (fun _ r h ↦ isAdmissible_sheared h r)
    fun _ h' r h ↦ isAdmissible_straighten h' r h

/-- The labelled bordisms with critical data on the wall in an open class and a standard collar
are local among those with these data. -/
theorem isLocal_collar_wallDataSub {Q : CriticalData (n + 1) → Prop} (hQ : IsOpenCondition Q) :
    Local.IsLocal (Local.Sub.homOfLE
      (show Local.Sub.inter (wallDataSub hQ) (collarSub (n + 1)) ≤ wallDataSub hQ from
        fun _ _ _ h ↦ h.1)) :=
  isLocal_inter_collarSub _ (fun _ h ↦ isAdmissible_labelledWallSide h)
    (fun _ r h ↦ isAdmissible_wallData_sheared h r)
    fun _ h' r h ↦ isAdmissible_wallData_straighten h' r h

end CobordismProgram.Folded
