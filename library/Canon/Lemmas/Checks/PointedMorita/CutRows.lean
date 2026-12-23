/-
Rows of intervals between finitely many cuts.
-/
import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.Checks.PointedMorita.CutOpens
import Canon.Lemmas.Checks.PointedMorita.LineRows
import Canon.Lemmas.InfinityCat.DeltaCut

/-!
# Rows of intervals between finitely many cuts

An interval that contains the marked points `0` and `1` is cut at finitely many points between
them.  The intervals between the cuts are a row of intervals over the two-sided bar construction.

## Main definitions

* `FactorizationHomology.LineRow.between`: the row of the intervals between given points.
* `FactorizationHomology.LineRow.cutRow`: the row of the intervals between the cuts.
-/

open CategoryTheory Opposite Simplicial TopologicalSpace InfinityCat

namespace FactorizationHomology.LineRow

/-! ### Rows between given points -/

section Between

variable {N : ℕ} {X Y : Over (DeltaN.of.{0} fun _ : Fin 1 => ⦋N⦌)}

/-- The points `y` are *ends* for a row over `X`: they increase and lie in the pieces of the line
to which `X` sends the gaps. -/
structure IsEnds (X : Over (DeltaN.of.{0} fun _ : Fin 1 => ⦋N⦌))
    (y : Fin ((X.left.shape 0).len + 1) → ℝ) : Prop where
  strictMono : StrictMono y
  lt : ∀ e (k : Fin N), k.castSucc < (X.hom 0).toOrderHom e → (k : ℝ) < y e
  gt : ∀ e (k : Fin N), (X.hom 0).toOrderHom e ≤ k.castSucc → y e < k

/-- The row of the intervals between given points. -/
def between {y : Fin ((X.left.shape 0).len + 1) → ℝ} (hy : IsEnds X y) : LineRow N where
  cells := X
  part c := ⟨Set.Ioo (y (c 0).castSucc) (y (c 0).succ), isOpen_Ioo⟩
  isPart _ := ⟨_, _, hy.strictMono Fin.castSucc_lt_succ, rfl, fun k => ⟨fun h => (hy.lt _ k h).le,
    fun h h' => ⟨hy.gt _ k h, hy.lt _ k h'⟩, fun h => (hy.gt _ k h).le⟩⟩
  lt c c' h _ hx _ hx' := hx.2.trans_le ((hy.strictMono.monotone
    (show (c 0).succ ≤ (c' 0).castSucc from h)).trans hx'.1.le)

/-- A morphism of rows between given points. -/
def betweenMap {y : Fin ((X.left.shape 0).len + 1) → ℝ} {z : Fin ((Y.left.shape 0).len + 1) → ℝ}
    (hy : IsEnds X y) (hz : IsEnds Y z) (f : Y ⟶ X)
    (h : ∀ d : Fin (Y.left.shape 0).len, z d.castSucc ≤ y ((f.left 0).toOrderHom d.castSucc) ∧
      y ((f.left 0).toOrderHom d.succ) ≤ z d.succ) : between hy ⟶ between hz :=
  ⟨f, fun c d hcd => by
    have hcd := (DeltaN.cutCell_eq_some_iff _ c d).1 hcd 0
    exact Set.Ioo_subset_Ioo ((h _).1.trans (hy.strictMono.monotone hcd.1))
      ((hy.strictMono.monotone hcd.2).trans (h _).2)⟩

end Between

/-! ### Rows between cuts -/

/-- The ends `a` and `b` of an interval with the cuts `x i` in between, for `i` in `K`. -/
def cutEnds (a b : ℝ) (x : ℕ → ℝ) (K : CutSet) : Fin (K.1.card - 1 + 3) → ℝ :=
  Fin.cases a (Fin.lastCases b fun l => x (K.enum l))

section Cuts

variable {a b a' b' : ℝ} {x : ℕ → ℝ} {K L : CutSet}

@[simp]
theorem cutEnds_zero : cutEnds a b x K 0 = a :=
  rfl

@[simp]
theorem cutEnds_last : cutEnds a b x K (Fin.last (K.1.card - 1 + 1)).succ = b := by
  change (Fin.cases a (Fin.lastCases b fun l => x (K.enum l)) _ : ℝ) = b
  rw [Fin.cases_succ, Fin.lastCases_last]

@[simp]
theorem cutEnds_mid (l : Fin (K.1.card - 1 + 1)) :
    cutEnds a b x K l.castSucc.succ = x (K.enum l) := by
  change (Fin.cases a (Fin.lastCases b fun l => x (K.enum l)) _ : ℝ) = _
  rw [Fin.cases_succ, Fin.lastCases_castSucc]

/-- The cuts stay in their places when further cuts are made. -/
theorem cutEnds_barFun (h : K ≤ L) (i : Fin (K.1.card - 1 + 3)) :
    cutEnds a b x L (DeltaN.barFun (CutSet.place h) i) = cutEnds a b x K i := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.lastCases with
    | last => rw [DeltaN.barFun_last, cutEnds_last, cutEnds_last]
    | cast l => rw [DeltaN.barFun_mid, cutEnds_mid, cutEnds_mid, CutSet.enum_place]

/-- The interval from `a` to `b` contains the marked points `0` and `1`, and the cuts `x` are an
increasing sequence between them. -/
structure IsCut (a b : ℝ) (x : ℕ → ℝ) : Prop where
  neg : a < 0
  one_lt : 1 < b
  strictMono : StrictMono x
  pos : ∀ i, 0 < x i
  lt_one : ∀ i, x i < 1

theorem IsCut.isEnds (h : IsCut a b x) (K : CutSet) :
    IsEnds (DeltaN.barOverObj (CutSet.count.obj K)) (cutEnds a b x K) := by
  have hval : ∀ e, ((DeltaN.barOverObj (CutSet.count.obj K)).hom 0).toOrderHom e =
      DeltaN.barCellFun (K.1.card - 1) e := fun _ => rfl
  refine ⟨Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun e k hk => ?_, fun e k hk => ?_⟩
  · change Fin (K.1.card - 1 + 2) at i
    change cutEnds a b x K i.castSucc < cutEnds a b x K i.succ
    induction i using Fin.cases with
    | zero => exact h.neg.trans (h.pos _) |>.trans_eq (cutEnds_mid 0).symm
    | succ i =>
      rw [← Fin.succ_castSucc, cutEnds_mid]
      induction i using Fin.lastCases with
      | last => exact ((h.lt_one _).trans h.one_lt).trans_eq cutEnds_last.symm
      | cast l =>
        rw [Fin.succ_castSucc, cutEnds_mid]
        exact h.strictMono (K.enum.strictMono Fin.castSucc_lt_succ)
  · rw [hval] at hk
    change Fin (K.1.card - 1 + 3) at e
    induction e using Fin.cases with
    | zero => exact absurd hk (Fin.not_lt_zero _)
    | succ i =>
      induction i using Fin.lastCases with
      | last =>
        rw [cutEnds_last]
        have : (k : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ k.is_lt
        exact this.trans_lt h.one_lt
      | cast l =>
        rw [DeltaN.barCellFun_mid] at hk
        obtain rfl : k = 0 := Fin.ext (by simpa using Fin.lt_def.1 hk)
        rw [cutEnds_mid, Fin.val_zero, Nat.cast_zero]
        exact h.pos _
  · rw [hval] at hk
    change Fin (K.1.card - 1 + 3) at e
    induction e using Fin.cases with
    | zero => exact h.neg.trans_le k.val.cast_nonneg
    | succ i =>
      induction i using Fin.lastCases with
      | last =>
        rw [DeltaN.barCellFun_last] at hk
        exact absurd (Fin.le_def.1 hk) (not_le.2 k.is_lt)
      | cast l =>
        rw [DeltaN.barCellFun_mid] at hk
        obtain rfl : k = 1 := le_antisymm (Fin.le_last k) (Fin.le_def.1 hk)
        rw [cutEnds_mid, Fin.val_one, Nat.cast_one]
        exact h.lt_one _

/-- The row of the intervals between the cuts. -/
def cutRow (h : IsCut a b x) : CutSetᵒᵖ ⥤ LineRow 2 where
  obj K := between (h.isEnds K.unop)
  map {K L} f := betweenMap (h.isEnds K.unop) (h.isEnds L.unop)
    (DeltaN.barOver.map (CutSet.count.map f.unop)) fun _ =>
      ⟨(cutEnds_barFun (leOfHom f.unop) _).ge, (cutEnds_barFun (leOfHom f.unop) _).le⟩
  map_id K := Subtype.ext ((congrArg DeltaN.barOver.map (CutSet.count.map_id K.unop)).trans
    (DeltaN.barOver.map_id _))
  map_comp f g := Subtype.ext ((congrArg DeltaN.barOver.map
    (CutSet.count.map_comp g.unop f.unop)).trans (DeltaN.barOver.map_comp _ _))

end Cuts

end FactorizationHomology.LineRow
