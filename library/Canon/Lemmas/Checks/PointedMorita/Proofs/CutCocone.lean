/-
The rows of intervals between cuts and the two-sided bar construction.
-/
import Canon.Lemmas.Checks.PointedMorita.CutRows
import Canon.Lemmas.Checks.PointedMorita.LineRowChains
import Canon.Lemmas.Checks.Proofs.HigherCat.Operadic.Extension

/-!
# The rows of intervals between cuts

An interval around the marked points `0` and `1` is cut at finitely many points between them.  The
rows of the intervals between the cuts lie in the whole interval, and the cocone that they form is
the cocone of the two-sided bar construction over the number of cuts.  The union of the intervals
is the whole interval without the cuts.

## Main definitions and results

* `FactorizationHomology.LineRow.cutCocone`: the rows between the cuts lie in the whole interval.
* `FactorizationHomology.LineRow.nerveCocone_cutCocone`: it is the cocone of the bar construction.
* `FactorizationHomology.LineRow.cutUnion`: the inclusions of the intervals in their union.
-/

open CategoryTheory SSet Simplicial MonoidalCategory TopologicalSpace InfinityCat Opposite Limits
open Checks.OperadicExtension (longMorphism barCells)
open Canon (MultiSimplex)

namespace FactorizationHomology.LineRow

variable {a b : ℝ} {x : ℕ → ℝ}

/-- The ends of an interval around the marked points. -/
theorem isEnds_whole (ha : a < 0) (hb : 1 < b) : IsEnds (Over.mk longMorphism.{0}) ![a, b] := by
  refine ⟨Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun e k hk => ?_, fun e k hk => ?_⟩
  · change Fin 1 at i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (ha.trans one_pos).trans hb
  · change Fin 2 at e
    match e with
    | 0 => exact absurd hk (Fin.not_lt_zero _)
    | 1 =>
      have : (k : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ k.is_lt
      exact this.trans_lt hb
  · change Fin 2 at e
    match e with
    | 0 => exact ha.trans_le k.val.cast_nonneg
    | 1 => exact absurd (Fin.le_def.1 hk) (not_le.2 k.is_lt)

/-- The interval from `a` to `b` as a row. -/
def wholeRow (ha : a < 0) (hb : 1 < b) : LineRow 2 :=
  between (isEnds_whole ha hb)

/-- The intervals between the cuts lie in the whole interval. -/
def cutCocone (h : IsCut a b x) : Cocone (cutRow h) where
  pt := wholeRow h.neg h.one_lt
  ι :=
    { app := fun K => betweenMap (h.isEnds K.unop) (isEnds_whole h.neg h.one_lt)
        (Over.homMk (show DeltaN.corolla.{0} 1 ⟶ (DeltaN.barOverObj (CutSet.count.obj K.unop)).left
          from MultiSimplex.endsMap _) (barSimplices.obj (CutSet.count.obj K.unop).shape).property.2)
        fun d => by
          change Fin 1 at d
          obtain rfl : d = 0 := Subsingleton.elim _ _
          exact ⟨le_rfl, (cutEnds_last (K := K.unop)).le⟩
      naturality := fun K L f => Subtype.ext (Over.OverMorphism.ext
        ((MultiSimplex.endsMap_comp
          (barSimplices.map ((HigherCat.Bridge.downFunctor 1).map
            (CutSet.count.map f.unop))).hom.2).trans (Category.id_comp _).symm)) }

/-- The cocone of the rows between the cuts lies over that of the bar construction. -/
theorem nerveCocone_cutCocone (h : IsCut a b x) : nerveCocone (cutCocone h) ≫ nerveMap toOver =
    nerveMap CutSet.count.op ▷ Δ[1] ≫ barCells ▷ Δ[1] ≫
      nerveCocone (DeltaN.ActCell.cocone longMorphism) := by
  have : nerveMap CutSet.count.op ≫ barCells = nerveMap (CutSet.count.op ⋙
      (HigherCat.Bridge.downFunctor 1 ⋙ barSimplices ⋙ DeltaN.ActCell.ofBar longMorphism).op) := rfl
  refine Eq.trans ?_ (comp_whiskerRight_assoc _ _ _ _)
  rw [nerveCocone_comp_nerveMap, this, nerveCocone, nerveCocone,
    whiskerRight_nerveMap_comp_nerveHomotopy]
  rfl

/-! ### The union of the intervals between the cuts -/

/-- A point of the interval that is no cut lies in one of the intervals between the cuts. -/
theorem exists_mem_part (h : IsCut a b x) (K : CutSet) {y : ℝ}
    (hy : y ∈ cutOpen ⟨Set.Ioo a b, isOpen_Ioo⟩ x K) :
    ∃ c, y ∈ ((cutRow h).obj (op K)).part c := by
  obtain ⟨⟨ha, hb⟩, hx⟩ := hy
  by_contra! H
  have key : ∀ e : Fin (K.1.card - 1 + 2 + 1), cutEnds a b x K e < y := fun e => by
    induction e using Fin.induction with
    | zero => exact ha
    | succ e ih =>
      refine lt_of_le_of_ne (not_lt.1 fun h' => H (toCell e) ⟨ih, h'⟩) ?_
      induction e using Fin.lastCases with
      | last => exact cutEnds_last.trans_ne hb.ne'
      | cast l =>
        rw [cutEnds_mid]
        exact fun h' => hx ⟨_, (K.enum l).2, h'⟩
  exact lt_asymm hb (cutEnds_last.symm.trans_lt (key _))

/-- The intervals between the cuts contain no cut. -/
theorem part_le_cutOpen (h : IsCut a b x) (K : CutSet) (c) :
    ((cutRow h).obj (op K)).part c ≤ cutOpen ⟨Set.Ioo a b, isOpen_Ioo⟩ x K := by
  have hm := (h.isEnds K).strictMono
  rintro y ⟨h₁, h₂⟩
  refine ⟨⟨(hm.monotone (Fin.zero_le _)).trans_lt h₁,
    (h₂.trans_le (hm.monotone (Fin.le_last _))).trans_eq cutEnds_last⟩, ?_⟩
  rintro ⟨i, hi, rfl⟩
  have e : x i = cutEnds a b x K (K.enum.symm ⟨i, hi⟩).castSucc.succ := by
    rw [cutEnds_mid, OrderIso.apply_symm_apply]
  rw [e] at h₁ h₂
  exact absurd (hm.lt_iff_lt.1 h₂) (not_lt.2 (Fin.castSucc_lt_iff_succ_le.1 (hm.lt_iff_lt.1 h₁)))

/-- The inclusions of the intervals between the cuts in their union. -/
def cutUnion (h : IsCut a b x) : cutRow h ⋙ toFam ⟶ cutFunctor ⟨Set.Ioo a b, isOpen_Ioo⟩ x where
  app K := ⟨fun _ => some (0 : Fin 1), fun _ _ _ => part_le_cutOpen h K.unop _,
    fun i i' _ _ _ hne => disjoint_part _ fun e =>
      hne ((DeltaN.cellEquiv ((cutRow h).obj K).cells.left.shape).symm.injective e)⟩
  naturality K L f := Subtype.ext (funext fun i => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (DeltaN.cut_map_ne_none_of_isActive
      (f := (DeltaN.barOver.map (CutSet.count.map f.unop)).left)
      (fun _ => ⟨rfl, DeltaN.barFun_last _⟩) i)
    exact congrArg (Option.bind · fun _ => some (0 : Fin 1)) hj)

end FactorizationHomology.LineRow
