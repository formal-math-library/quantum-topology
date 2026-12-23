import Canon.Lemmas.Checks.PointedMorita.Proofs.SliceCuts
import Canon.Lemmas.Checks.PointedMorita.Proofs.UnionSquares
import Canon.Lemmas.Checks.Proofs.FactorizationHomology.FactorizationUnions
import Canon.Lemmas.Checks.Proofs.PointedMorita.ParallelCuts

/-!
# The boxes between parallel cuts and their union

A box that two parallel marked hyperplanes cut is itself cut along closed slabs between them.  The
union of the boxes between the slabs is the complement of the slabs, so a factorization algebra is
multiplicative for it.

## Main definitions and results

* `FactorizationHomology.openBox`, `FactorizationHomology.slab`: boxes and slabs.
* `FactorizationHomology.cutGridUnion`: the inclusions of the boxes between the slabs in their
  union.
* `FactorizationHomology.isCoCartesianEdge_cutGridUnion`: factorization algebras send them to
  coCartesian edges.
-/

open CategoryTheory SSet Simplicial MonoidalCategory TopologicalSpace InfinityCat Opposite Limits
open Checks.PointedMorita

noncomputable section

namespace FactorizationHomology

open LineRow

variable {k : ℕ} {lo hi : Fin (k + 1) → ℝ} {y z : ℕ → ℝ}

/-- The open box with given ends. -/
def openBox (lo hi : Fin (k + 1) → ℝ) : Opens (ULift.{0} (Fin (k + 1) → ℝ)) :=
  ⟨{x | ∀ d, lo d < x.down d ∧ x.down d < hi d}, by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun d => IsOpen.preimage
      (f := fun x : ULift.{0} (Fin (k + 1) → ℝ) => x.down d)
      ((continuous_apply d).comp continuous_uliftDown) (isOpen_Ioo (a := lo d) (b := hi d))⟩

/-- The closed slabs on which the first coordinate lies in `[y i, z i]`. -/
def slab (k : ℕ) (y z : ℕ → ℝ) (i : ℕ) : Closeds (ULift.{0} (Fin (k + 1) → ℝ)) :=
  ⟨{x | y i ≤ x.down 0 ∧ x.down 0 ≤ z i}, IsClosed.preimage
    (f := fun x : ULift.{0} (Fin (k + 1) → ℝ) => x.down 0)
    ((continuous_apply 0).comp continuous_uliftDown) (isClosed_Icc (a := y i) (b := z i))⟩

/-- The slabs are disjoint. -/
theorem pairwise_disjoint_slab (h : IsParallelCut lo hi y z) :
    Pairwise (Function.onFun Disjoint fun i =>
      (slab k y z i : Set (ULift.{0} (Fin (k + 1) → ℝ)))) := by
  have key : ∀ i j, i < j →
      Disjoint (slab k y z i : Set (ULift.{0} (Fin (k + 1) → ℝ))) (slab k y z j) :=
    fun i j hij => Set.disjoint_left.2 fun x hx hx' =>
      absurd (hx'.1.trans hx.2) (not_le.2 (h.gap i j hij))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h' | h'
  exacts [key i j h', (key j i h').symm]

/-- The boxes between the cuts lie in the whole box without the slabs. -/
theorem box_le_sliceCut (h : IsParallelCut lo hi y z) (K : CutSet) (i) :
    (Grid.toFam.obj (cutGridObj h K)).mem i ≤ sliceCut (openBox lo hi) (slab k y z) K := by
  intro x hx
  have hx' (c : DeltaN.Cell (cutGridObj h K).shape)
      (hc : ∀ d, (cutGridObj h K).lo d (c d) < x.down d ∧ x.down d < (cutGridObj h K).hi d (c d)) :
      x ∈ sliceCut (openBox lo hi) (slab k y z) K := by
    obtain ⟨h₁, h₂⟩ : cutEnds (lo 0) (hi 0) z K (Fin.castSucc (c 0)) < x.down 0 ∧
      x.down 0 < cutEnds (lo 0) (hi 0) y K (Fin.succ (c 0)) := hc 0
    refine ⟨fun d => ?_, fun hs => ?_⟩
    · induction d using Fin.cases with
      | zero =>
        exact ⟨((strictMono_cutEnds h.right K).monotone (Fin.zero_le _)).trans_lt h₁,
          (h₂.trans_le ((strictMono_cutEnds h.left K).monotone (Fin.le_last _))).trans_eq
            cutEnds_last⟩
      | succ j => exact hc j.succ
    · obtain ⟨i, hK, h₃, h₄⟩ := Set.mem_iUnion₂.1 hs
      have e₁ : y i = cutEnds (lo 0) (hi 0) y K (K.enum.symm ⟨i, hK⟩).castSucc.succ := by
        rw [cutEnds_mid, OrderIso.apply_symm_apply]
      have e₂ : z i = cutEnds (lo 0) (hi 0) z K (K.enum.symm ⟨i, hK⟩).castSucc.succ := by
        rw [cutEnds_mid, OrderIso.apply_symm_apply]
      rw [e₁] at h₃
      rw [e₂] at h₄
      have h₅ := (strictMono_cutEnds h.left K).lt_iff_lt.1 (h₃.trans_lt h₂)
      have h₆ := (strictMono_cutEnds h.right K).lt_iff_lt.1 (h₁.trans_le h₄)
      exact absurd h₅ (not_lt.2 (Fin.castSucc_lt_iff_succ_le.1 h₆))
  exact hx' _ hx

/-- A point of the whole box outside the slabs lies in one of the boxes between them. -/
theorem exists_mem_box (h : IsParallelCut lo hi y z) (K : CutSet) {x}
    (hx : x ∈ sliceCut (openBox lo hi) (slab k y z) K) :
    ∃ i, x ∈ (Grid.toFam.obj (cutGridObj h K)).mem i := by
  obtain ⟨hx, hx'⟩ := hx
  by_contra! H
  have H' (e : Fin (K.1.card - 1 + 2)) (h₁ : cutEnds (lo 0) (hi 0) z K e.castSucc < x.down 0) :
      cutEnds (lo 0) (hi 0) y K e.succ ≤ x.down 0 := by
    by_contra! h₂
    let c : DeltaN.Cell (cutGridObj h K).shape := fun d =>
      Fin.cases (motive := fun d => Fin ((cutShape k K).left.shape d).len) e
        (fun _ => (0 : Fin 1)) d
    refine H (DeltaN.cellEquiv _ c) fun d => ?_
    change (cutGridObj h K).lo d ((DeltaN.cellEquiv _).symm (DeltaN.cellEquiv _ c) d) < _ ∧
      _ < (cutGridObj h K).hi d ((DeltaN.cellEquiv _).symm (DeltaN.cellEquiv _ c) d)
    rw [Equiv.symm_apply_apply]
    induction d using Fin.cases with
    | zero => exact ⟨h₁, h₂⟩
    | succ j => exact hx j.succ
  have key : ∀ e : Fin (K.1.card - 1 + 2 + 1), cutEnds (lo 0) (hi 0) z K e < x.down 0 := fun e => by
    induction e using Fin.induction with
    | zero => exact (hx 0).1
    | succ e ih =>
      have h₁ := H' e ih
      induction e using Fin.lastCases with
      | last => exact absurd (h₁.trans_lt (hx 0).2) (cutEnds_last.symm ▸ lt_irrefl _)
      | cast l =>
        rw [cutEnds_mid] at h₁ ⊢
        exact lt_of_not_ge fun h₂ => hx' (Set.mem_iUnion₂.2 ⟨_, (K.enum l).2, h₁, h₂⟩)
  exact lt_asymm (hx 0).2 (cutEnds_last.symm.trans_lt (key _))

/-- The inclusions of the boxes between the cuts in their union. -/
def cutGridUnion (h : IsParallelCut lo hi y z) :
    cutGrid h ⋙ Grid.toFam ⟶ sliceFunctor (openBox lo hi) (slab k y z) where
  app K := ⟨fun _ => some (0 : Fin 1), fun i _ _ => box_le_sliceCut h K.unop i,
    fun i i' _ _ _ hne => ((cutGridObj h K.unop).disjoint_box hne).preimage _⟩
  naturality K L f := Subtype.ext (funext fun i => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (DeltaN.cut_map_ne_none_of_isActive
      (f := ((cutGrid h).map f).1.left)
        (DeltaN.ActCell.isActive_val (longChain k) ((cutCells k).map f.unop)) i)
    exact congrArg (Option.bind · fun _ => some (0 : Fin 1)) hj)

variable {C : SymmetricMonoidalInfinityCategory.{0}}
  {F : nerve (OpenFam (ULift.{0} (Fin (k + 1) → ℝ))) ⟶ C.total}

/-- A factorization algebra sends the inclusions of the boxes between the cuts in their union to a
coCartesian edge. -/
theorem isCoCartesianEdge_cutGridUnion (hF : IsFactorizationAlgebra C F)
    (h : IsParallelCut lo hi y z) (K : CutSet) :
    IsCoCartesianEdge C.proj (F.app _ (ComposableArrows.mk₁ ((cutGridUnion h).app (op K)))) :=
  Checks.FactorizationUnions.isCoCartesianEdge_app_of_unions hF _ fun _ _ hx => by
    obtain ⟨i, hi⟩ := exists_mem_box h K hx
    exact ⟨i, congrArg some (Subsingleton.elim (α := Fin 1) _ _), hi⟩

end FactorizationHomology
