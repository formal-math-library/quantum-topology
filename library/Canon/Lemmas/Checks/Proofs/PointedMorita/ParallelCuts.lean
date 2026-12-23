import Canon.Lemmas.Checks.PointedMorita.Proofs.CompositeChains
import Canon.Lemmas.Checks.PointedMorita.Proofs.CutCocone
import Canon.Lemmas.Checks.Proofs.PointedMorita.ParallelHyperplanes

/-!
# Grids between parallel cuts

A box in Euclidean space that two parallel marked hyperplanes cut is itself cut along finitely many
parallel closed slabs between them.  The boxes between the slabs are a grid over the two-sided bar
construction in the first direction.

## Main definitions and results

* `FactorizationHomology.IsParallelCut`: a box with slabs between the two marked hyperplanes.
* `FactorizationHomology.cutGrid`: the grids of the boxes between the slabs.
* `FactorizationHomology.cutGridCocone`: these grids lie in the grid with the whole box.
* `FactorizationHomology.nerveCocone_cutGridCocone`: it is the cocone of the bar construction.
-/

open CategoryTheory SSet Simplicial MonoidalCategory TopologicalSpace InfinityCat Opposite Limits
open Checks.OperadicExtension (longMorphism)
open Checks.PointedMorita

noncomputable section

namespace FactorizationHomology

open LineRow

variable {k : ℕ} {lo hi : Fin (k + 1) → ℝ} {y z : ℕ → ℝ}

/-- A box that both marked hyperplanes cut, and disjoint closed intervals `[y i, z i]` between
them. -/
structure IsParallelCut (lo hi : Fin (k + 1) → ℝ) (y z : ℕ → ℝ) : Prop where
  left : IsCut (lo 0) (hi 0) y
  right : IsCut (lo 0) (hi 0) z
  lt : ∀ i, y i < z i
  gap : ∀ i j, i < j → z i < y j
  lo_gt : ∀ d, -1 < lo d
  hi_lt : hi 0 < 2
  lo_lt_hi : ∀ d, lo d < hi d
  hi_succ_lt : ∀ d : Fin k, hi d.succ < 1

/-- The factorisations of the long morphism for the sets of cuts. -/
def cutCells (k : ℕ) : CutSet ⥤ DeltaN.ActCell (longChain.{0} k) :=
  CutSet.count ⋙ HigherCat.Bridge.downFunctor 1 ⋙ barSimplices ⋙ DeltaN.ActCell.ofBar longMorphism ⋙
    extendCells (ξ := longChain k) isCellularMap_longChain_succ

/-- They are those of the two-sided bar construction in the first direction. -/
theorem nerveMap_cutCells (k : ℕ) :
    nerveMap (cutCells k).op = nerveMap CutSet.count.op ≫ chainCells k :=
  rfl

/-- The shape of the boxes between the cuts. -/
abbrev cutShape (k : ℕ) (K : CutSet) : Over (DeltaN.of.{0} (chainIndex 2 (k + 1))) :=
  (DeltaN.ActCell.toOver (longChain k)).obj ((cutCells k).obj K)

/-- The ends of the intervals between the cuts lie where the bar construction sends them. -/
theorem cutEnds_mem {a b : ℝ} {x : ℕ → ℝ} (h : IsCut a b x) (ha : -1 < a) (hb : b < 2) (K : CutSet)
    (e : Fin (K.1.card - 1 + 3)) :
    ((DeltaN.barCellFun (K.1.card - 1) e : ℕ) : ℝ) - 1 < cutEnds a b x K e ∧
      cutEnds a b x K e < ((DeltaN.barCellFun (K.1.card - 1) e : ℕ) : ℝ) := by
  induction e using Fin.cases with
  | zero =>
    change ((0 : ℕ) : ℝ) - 1 < a ∧ a < ((0 : ℕ) : ℝ)
    rw [Nat.cast_zero, zero_sub]
    exact ⟨ha, h.neg⟩
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [DeltaN.barCellFun_last, cutEnds_last]
      change ((2 : ℕ) : ℝ) - 1 < b ∧ b < ((2 : ℕ) : ℝ)
      have := h.one_lt
      rw [Nat.cast_two]
      constructor <;> linarith
    | cast l =>
      rw [DeltaN.barCellFun_mid, cutEnds_mid]
      change ((1 : ℕ) : ℝ) - 1 < _ ∧ _ < ((1 : ℕ) : ℝ)
      rw [Nat.cast_one, sub_self]
      exact ⟨h.pos _, h.lt_one _⟩

/-- The ends of the intervals between the cuts increase. -/
theorem strictMono_cutEnds {a b : ℝ} {x : ℕ → ℝ} (h : IsCut a b x) (K : CutSet) :
    StrictMono (cutEnds a b x K) :=
  (h.isEnds K).strictMono

/-- The intervals between the slabs are not empty. -/
theorem cutEnds_castSucc_lt_succ (h : IsParallelCut lo hi y z) (K : CutSet)
    (e : Fin (K.1.card - 1 + 2)) :
    cutEnds (lo 0) (hi 0) z K e.castSucc < cutEnds (lo 0) (hi 0) y K e.succ := by
  induction e using Fin.cases with
  | zero =>
    exact h.left.neg.trans ((h.left.pos _).trans_eq (cutEnds_mid 0).symm)
  | succ i =>
    rw [← Fin.succ_castSucc, cutEnds_mid]
    induction i using Fin.lastCases with
    | last => exact ((h.right.lt_one _).trans h.right.one_lt).trans_eq cutEnds_last.symm
    | cast l =>
      rw [Fin.succ_castSucc, cutEnds_mid]
      exact h.gap _ _ (K.enum.strictMono Fin.castSucc_lt_succ)

/-- There is a gap between two intervals between the slabs. -/
theorem cutEnds_succ_lt_castSucc (h : IsParallelCut lo hi y z) (K : CutSet)
    {e e' : Fin (K.1.card - 1 + 2)} (hlt : e < e') :
    cutEnds (lo 0) (hi 0) y K e.succ < cutEnds (lo 0) (hi 0) z K e'.castSucc := by
  refine lt_of_lt_of_le ?_ ((strictMono_cutEnds h.right K).monotone
    (show e.succ ≤ e'.castSucc from hlt))
  induction e using Fin.lastCases with
  | last => exact absurd hlt (not_lt.2 (Fin.le_last _))
  | cast l =>
    rw [cutEnds_mid, cutEnds_mid]
    exact h.lt _

/-- The lower ends of the boxes between the cuts. -/
def cutLower (lo hi : Fin (k + 1) → ℝ) (z : ℕ → ℝ) (K : CutSet) (d : Fin (k + 1)) :
    Fin ((cutShape k K).left.shape d).len → ℝ :=
  Fin.cases (motive := fun d => Fin ((cutShape k K).left.shape d).len → ℝ)
    (fun l => cutEnds (lo 0) (hi 0) z K l.castSucc) (fun j _ => lo j.succ) d

/-- The upper ends of the boxes between the cuts. -/
def cutUpper (lo hi : Fin (k + 1) → ℝ) (y : ℕ → ℝ) (K : CutSet) (d : Fin (k + 1)) :
    Fin ((cutShape k K).left.shape d).len → ℝ :=
  Fin.cases (motive := fun d => Fin ((cutShape k K).left.shape d).len → ℝ)
    (fun l => cutEnds (lo 0) (hi 0) y K l.succ) (fun j _ => hi j.succ) d

theorem parallelLower_succ (j : Fin k) (p) : parallelLower k j.succ p = -1 := by
  have hp : (p : ℕ) = 0 := Nat.le_zero.1 (Nat.le_of_lt_succ p.is_lt)
  rw [parallelLower, hp, Nat.cast_zero, zero_sub]

theorem parallelUpper_succ (j : Fin k) (p) : parallelUpper k j.succ p = 1 :=
  if_neg (Fin.succ_ne_zero j)

/-- The grid of the boxes between the cuts. -/
def cutGridObj (h : IsParallelCut lo hi y z) (K : CutSet) : ParallelGrid k :=
  ⟨⟨cutShape k K, cutLower lo hi z K, cutUpper lo hi y K⟩, fun d l => by
    induction d using Fin.cases with
    | zero =>
      have h₁ := cutEnds_mem h.right (h.lo_gt 0) h.hi_lt K (Fin.castSucc l)
      have h₂ := cutEnds_mem h.left (h.lo_gt 0) h.hi_lt K (Fin.succ l)
      exact ⟨h₁.1, h₁.2, h₂.1, h₂.2, cutEnds_castSucc_lt_succ h K l⟩
    | succ j =>
      rw [parallelLower_succ, parallelLower_succ, parallelUpper_succ, parallelUpper_succ]
      exact ⟨h.lo_gt _, (h.lo_lt_hi _).trans (h.hi_succ_lt j), (h.lo_gt _).trans (h.lo_lt_hi _),
        h.hi_succ_lt j, h.lo_lt_hi _⟩, fun d l l' hl => by
    induction d using Fin.cases with
    | zero => exact cutEnds_succ_lt_castSucc h K hl
    | succ j =>
      have : Subsingleton (Fin ((cutShape k K).left.shape j.succ).len) :=
        inferInstanceAs (Subsingleton (Fin 1))
      exact absurd hl (Subsingleton.elim l l' ▸ lt_irrefl _)⟩

/-- The functor of the grids of boxes between the cuts. -/
def cutGrid (h : IsParallelCut lo hi y z) : CutSetᵒᵖ ⥤ ParallelGrid k where
  obj K := cutGridObj h K.unop
  map {K L} f := ⟨(DeltaN.ActCell.toOver (longChain k)).map ((cutCells k).map f.unop),
    fun d l l' hl => by
      induction d using Fin.cases with
      | zero =>
        obtain ⟨h₁, h₂⟩ := (HigherCat.cutIndex_eq_succ_iff _ _ _).1 hl
        constructor
        · change cutEnds (lo 0) (hi 0) z L.unop (Fin.castSucc l') ≤
            cutEnds (lo 0) (hi 0) z K.unop (Fin.castSucc l)
          rw [← cutEnds_barFun (leOfHom f.unop)]
          exact (strictMono_cutEnds h.right K.unop).monotone (Fin.le_castSucc_iff.2 h₁)
        · change cutEnds (lo 0) (hi 0) y K.unop (Fin.succ l) ≤
            cutEnds (lo 0) (hi 0) y L.unop (Fin.succ l')
          rw [← cutEnds_barFun (leOfHom f.unop)]
          exact (strictMono_cutEnds h.left K.unop).monotone h₂
      | succ j => exact ⟨le_rfl, le_rfl⟩⟩
  map_id K := Subtype.ext ((congrArg (DeltaN.ActCell.toOver (longChain k)).map
    ((cutCells k).map_id K.unop)).trans ((DeltaN.ActCell.toOver (longChain k)).map_id _))
  map_comp f g := Subtype.ext ((congrArg (DeltaN.ActCell.toOver (longChain k)).map
    ((cutCells k).map_comp g.unop f.unop)).trans
      ((DeltaN.ActCell.toOver (longChain k)).map_comp _ _))

/-- The grid with one box, around both marked hyperplanes. -/
def wholeGrid (h : IsParallelCut lo hi y z) : ParallelGrid k :=
  ⟨⟨Over.mk (longChain k), fun d _ => lo d, fun d _ => hi d⟩, fun d l => by
    induction d using Fin.cases with
    | zero =>
      change Fin 1 at l
      obtain rfl := Subsingleton.elim l 0
      change ((0 : ℕ) : ℝ) - 1 < lo 0 ∧ lo 0 < ((0 : ℕ) : ℝ) ∧ ((2 : ℕ) : ℝ) - 1 < hi 0 ∧
        hi 0 < ((2 : ℕ) : ℝ) ∧ lo 0 < hi 0
      rw [Nat.cast_zero, zero_sub, Nat.cast_two]
      have := h.left.one_lt
      exact ⟨h.lo_gt 0, h.left.neg, by linarith, h.hi_lt, h.lo_lt_hi 0⟩
    | succ j =>
      rw [parallelLower_succ, parallelLower_succ, parallelUpper_succ, parallelUpper_succ]
      exact ⟨h.lo_gt _, (h.lo_lt_hi _).trans (h.hi_succ_lt j), (h.lo_gt _).trans (h.lo_lt_hi _),
        h.hi_succ_lt j, h.lo_lt_hi _⟩, fun d l l' hl => by
    have : Subsingleton (Fin ((Over.mk (longChain.{0} k)).left.shape d).len) :=
      inferInstanceAs (Subsingleton (Fin 1))
    exact absurd hl (Subsingleton.elim l l' ▸ lt_irrefl _)⟩

/-- The boxes between the cuts lie in the whole box. -/
def cutGridCocone (h : IsParallelCut lo hi y z) : Cocone (cutGrid h) where
  pt := wholeGrid h
  ι :=
    { app := fun K => ⟨((DeltaN.ActCell.cocone (longChain k)).ι.app
          (op ((cutCells k).obj K.unop))).unop, fun d l l' hl => by
        induction d using Fin.cases with
        | zero =>
          constructor
          · change lo 0 ≤ cutEnds (lo 0) (hi 0) z K.unop (Fin.castSucc l)
            exact (strictMono_cutEnds h.right K.unop).monotone (Fin.zero_le _)
          · change cutEnds (lo 0) (hi 0) y K.unop (Fin.succ l) ≤ hi 0
            exact ((strictMono_cutEnds h.left K.unop).monotone (Fin.le_last _)).trans_eq
              cutEnds_last
        | succ j => exact ⟨le_rfl, le_rfl⟩⟩
      naturality := fun K L f => Subtype.ext (Quiver.Hom.op_inj
        ((DeltaN.ActCell.cocone (longChain k)).ι.naturality ((cutCells k).map f.unop).op)) }

/-- The cocone of the grids between the cuts lies over that of the factorisations. -/
theorem nerveCocone_cutGridCocone (h : IsParallelCut lo hi y z) :
    nerveCocone (cutGridCocone h) ≫ nerveMap Grid.toOver =
      nerveMap CutSet.count.op ▷ Δ[1] ≫ chainCells k ▷ Δ[1] ≫
        nerveCocone (DeltaN.ActCell.cocone (longChain k)) := by
  refine Eq.trans ?_ (comp_whiskerRight_assoc _ _ _ _)
  rw [nerveCocone_comp_nerveMap, ← nerveMap_cutCells, nerveCocone, nerveCocone,
    whiskerRight_nerveMap_comp_nerveHomotopy]
  rfl

end FactorizationHomology
