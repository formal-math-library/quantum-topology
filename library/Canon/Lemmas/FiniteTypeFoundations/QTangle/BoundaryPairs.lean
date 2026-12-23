import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.StandardEnds
import Canon.Lemmas.FiniteTypeFoundations.QTangle.WritheParity

/-!
# The boundary lines of a diagram of a surgery presentation

A diagram of a surgery presentation carries on its first cut the two ends of every top arc next to
each other, in the order of the arcs, and on its last cut those of the bottom arcs.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.IsPictureAt.isLeft_of_mem_walk_boundary`: no circle
  reaches a boundary cut.
* `FiniteTypeFoundations.QTangleDecomposition.Presents.cutComponents_boundary`: the pairs.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set Filter TangleB
open scoped Topology

variable {g f k : ℕ}

/-- The points of pairs stand in the order of their numbers, the left one first. -/
theorem pairRank_eq {n : ℕ} (j : Fin n) (r : Bool) : pairRank n j r = 2 * (j : ℕ) + r.toNat := by
  have hp : ∀ (i : Fin n) (r : Bool),
      pairPoint n i r = (((2 * (i : ℕ) + r.toNat : ℕ) : ℝ) + 3 / 2) / ((n : ℝ) + 1) - 1 := by
    intro i r
    cases r <;> simp only [pairPoint, Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true,
      if_false, if_true] <;> push_cast <;> ring
  have hk : ∀ (i : Fin n) (r : Bool), 2 * (i : ℕ) + r.toNat < 2 * n := fun i r => by
    have := i.2
    have := r.toNat_le
    omega
  rw [pairRank, ← InjOn.ncard_image (f := fun p : Fin n × Bool => 2 * (p.1 : ℕ) + p.2.toNat),
    ← Nat.card_Iio (2 * (j : ℕ) + r.toNat), ← ncard_coe_finset, Finset.coe_Iio]
  · congr 1
    ext m
    constructor
    · rintro ⟨⟨i, d⟩, hlt, rfl⟩
      simpa [hp, div_lt_div_iff_of_pos_right (show (0 : ℝ) < (n : ℝ) + 1 by positivity),
        -Nat.cast_add, -Nat.cast_mul] using hlt
    · intro hm
      rw [mem_Iio] at hm
      have := hk j r
      refine ⟨(⟨m / 2, by omega⟩, decide (m % 2 = 1)), ?_, ?_⟩
      · rcases Nat.mod_two_eq_zero_or_one m with e | e <;>
          simp only [mem_ofPred_eq, hp, e, decide_true, decide_false, Bool.toNat_true,
            Bool.toNat_false, zero_ne_one, Nat.cast_lt, sub_lt_sub_iff_right, add_lt_add_iff_right,
            div_lt_div_iff_of_pos_right (show (0 : ℝ) < (n : ℝ) + 1 by positivity)] <;> omega
      · rcases Nat.mod_two_eq_zero_or_one m with e | e <;> simp [e] <;> omega
  · rintro ⟨i, d⟩ - ⟨i', d'⟩ - he
    cases d <;> cases d' <;> simp at he <;> simp <;> first | exact Fin.ext (by omega) | omega

namespace QTangleDecomposition

variable {X : Type} {a c : ℕ} {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c}

/-- No circle reaches the first or the last cut of a picture. -/
theorem IsPictureAt.isLeft_of_mem_walk_boundary {T : TangleB a c} {z : ℕ → ℝ}
    (h : D.IsPictureAt e T z) {x : X} {j i : ℕ} (hj : j = 0 ∨ j = D.levels.length)
    (hs : (j, i) ∈ D.walk x) : ∃ l, e x = Sum.inl l := by
  rcases hx : e x with l | l
  · exact ⟨l, rfl⟩
  exfalso
  have hjn : j ≤ D.levels.length := by rcases hj with rfl | rfl <;> omega
  obtain ⟨t, -, hz, -⟩ := (h.cut ⟨j, Nat.lt_succ_of_le hjn⟩).2 x i hs
  rw [hx] at hz
  set g : ℝ → ℝ := fun τ => (T.comp (Sum.inr l) τ).2.2
  have hper : Function.Periodic g 1 := fun τ => congrArg (fun p => p.2.2) (T.circle_periodic l τ)
  have hc : Continuous g := (T.contDiff_comp_height _).continuous
  have hint : ∀ q, q ∈ interior (familyDomain (a := a) (c := c) (Sum.inr l)) := fun q => by
    show q ∈ interior (univ : Set ℝ)
    rw [interior_univ]
    exact mem_univ q
  have hcrit : ∀ {q w}, (IsLocalMax g q ∨ IsLocalMin g q) → T.IsLevelWord 0 T.width (g q) w →
      False := fun {q w} hq hw => by
    refine (DrawnTangle.eventually_place (T := T) (κ := Sum.inr l) hw (hint q)).2.2.2 ?_
    rw [← T.deriv_comp_height]
    exact hq.elim IsLocalMax.deriv_eq_zero IsLocalMin.deriv_eq_zero
  rcases hj with rfl | rfl
  · obtain ⟨q, -, hq⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      (hc.continuousOn (s := Icc (0 : ℝ) 1))
    have hmax : ∀ y, g y ≤ g q := fun y => by
      obtain ⟨u, hu, e'⟩ := hper.exists_mem_Ico₀ zero_lt_one y
      exact e' ▸ hq (Ico_subset_Icc_self hu)
    obtain ⟨w, hw⟩ := h.above.forall_isLevelWord_of_nil (g q)
      ⟨hz.symm.le.trans (hmax t), (DrawnTangle.height_mem_Ioo (T := T) (hint q)).2.le⟩
    exact hcrit (Or.inl (Eventually.of_forall hmax)) hw
  · obtain ⟨q, -, hq⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
      (hc.continuousOn (s := Icc (0 : ℝ) 1))
    have hmin : ∀ y, g q ≤ g y := fun y => by
      obtain ⟨u, hu, e'⟩ := hper.exists_mem_Ico₀ zero_lt_one y
      exact e' ▸ hq (Ico_subset_Icc_self hu)
    obtain ⟨w, hw⟩ := h.below.forall_isLevelWord_of_nil (g q)
      ⟨(DrawnTangle.height_mem_Ioo (T := T) (hint q)).1.le, (hmin t).trans hz.le⟩
    exact hcrit (Or.inr (Eventually.of_forall hmin)) hw

/-- A list that holds a pair for every entry of another at twice its place, and no more, is the
list of the pairs. -/
theorem eq_flatMap_pairs {Y : Type*} : ∀ (L l : List Y),
    (∀ m < 2 * l.length, L[m]? = l[m / 2]?) → L.length ≤ 2 * l.length →
      L = l.flatMap fun y => [y, y]
  | L, [], _, hl => List.eq_nil_of_length_eq_zero (by simpa using hl)
  | L, y :: l, h, hl => by
    have h0 := h 0 (by simp)
    have h1 := h 1 (by simp; omega)
    simp only [List.getElem?_cons_zero, show 1 / 2 = 0 from rfl] at h0 h1
    rcases L with - | ⟨u, - | ⟨v, L⟩⟩
    · simp at h0
    · simp at h1
    · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h0 h1
      subst h0 h1
      rw [List.flatMap_cons, eq_flatMap_pairs L l (fun m hm => ?_) (by simp at hl; omega)]
      · rfl
      · have h2 := h (m + 2) (by simp; omega)
        rw [show (m + 2) / 2 = m / 2 + 1 by omega] at h2
        simpa using h2

variable {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)} {S : FramedTangleB (g + f) k}
  {B : BottomTopTangle g f}

/-- A point of a boundary cut is an end of an arc of that side, at the place of the end. -/
theorem Presents.exists_endPlace (hS : IsSurgeryOn S B)
    (hD : D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S) {top : Bool}
    {x : ArcIndex g f ⊕ Fin k} {i : ℕ}
    (hs : ((if top then 0 else D.levels.length), i) ∈ D.walk x) :
    ∃ y b, x = Sum.inl y ∧ y.isTop = top ∧ (endPlace y b).2 = i := by
  obtain ⟨T, z, hT, hm⟩ := hD.exists_endsMatch
  obtain ⟨l, hl⟩ := hT.isLeft_of_mem_walk_boundary (by cases top <;> simp) hs
  obtain ⟨y, rfl⟩ : ∃ y, x = Sum.inl y := by
    rcases x with y | y
    · exact ⟨y, rfl⟩
    · simp at hl
  obtain rfl : finSumFinEquiv y = l := Sum.inl_injective hl
  set b : Bool :=
    if top then D.isUp (0, i) else !D.isUp (D.levels.length, i)
  obtain ⟨htop, hrank⟩ := hT.isTopEnd_iff_endRank (x := Sum.inl y) rfl (b := b) (top := top) rfl
    (k := i) hs (by cases top <;> simp [b])
  refine ⟨y, b, rfl, ?_, ?_⟩
  · rw [Bool.eq_iff_iff]
    exact ((hS.hasStandardEnds.isTopEnd_iff y b).symm.trans
      (hm.1 (finSumFinEquiv y, b))).trans htop
  · rw [← hS.hasStandardEnds.endRank_eq, ← hrank]
    exact endRank_eq_of_endsMatch hm (finSumFinEquiv y, b)

/-- An end of an arc is the point of the boundary cut of its side at its place. -/
theorem Presents.mem_walk_endPlace (hS : IsSurgeryOn S B)
    (hD : D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S)
    (y : ArcIndex g f) (b : Bool) :
    ((if y.isTop then 0 else D.levels.length), (endPlace y b).2) ∈ D.walk (Sum.inl y) := by
  have hcl : D.closed (Sum.inl y) = false := by
    obtain ⟨T, z, hT, -⟩ := hD.exists_endsMatch
    rw [hT.closed]
    rfl
  have hside : (endPlace y b).1 = y.isTop := by rcases y with j | j <;> rfl
  cases b
  · have := D.head_eq_of_entryPlace hcl
    rw [hS.hasStandardEnds.entryPlace_eq hD (x := Sum.inl y) rfl, hside] at this
    exact this ▸ D.walk_head_mem _
  · have := D.last_eq_of_exitPlace hcl
    rw [hS.hasStandardEnds.exitPlace_eq hD (x := Sum.inl y) rfl, hside] at this
    exact this ▸ D.walk_last_mem _

/-- **The boundary cuts carry pairs**: the two ends of every top arc stand next to each other on
the first cut, in the order of the arcs, and those of the bottom arcs on the last one. -/
theorem Presents.cutComponents_boundary (hS : IsSurgeryOn S B)
    (hD : D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S) :
    D.cutComponents 0 =
        (List.ofFn fun j : Fin g => (Sum.inl (Sum.inl j) : ArcIndex g f ⊕ Fin k)).flatMap
          (fun x => [x, x]) ∧
      D.cutComponents (Fin.last _) =
        (List.ofFn fun j : Fin f => (Sum.inl (Sum.inr j) : ArcIndex g f ⊕ Fin k)).flatMap
          (fun x => [x, x]) := by
  have side : ∀ (top : Bool) (n : ℕ) (emb : Fin n → ArcIndex g f)
      (J : Fin (D.levels.length + 1)), (J : ℕ) = (if top then 0 else D.levels.length) →
      (∀ j, (emb j).isTop = top) →
      (∀ (y : ArcIndex g f) b, y.isTop = top → (endPlace y b).2 < 2 * n) →
      (∀ m, (hm : m < 2 * n) → ∃ b, (endPlace (emb ⟨m / 2, by omega⟩) b).2 = m) →
      D.cutComponents J =
        (List.ofFn fun j : Fin n => (Sum.inl (emb j) : ArcIndex g f ⊕ Fin k)).flatMap
          (fun x => [x, x]) := by
    intro top n emb J hJ hemb hbound hsurj
    refine eq_flatMap_pairs _ _ (fun m hm => ?_) ?_
    · rw [List.length_ofFn] at hm
      obtain ⟨b, hb⟩ := hsurj m hm
      have hmem := hD.mem_walk_endPlace hS (emb ⟨m / 2, by omega⟩) b
      rw [hemb, hb, ← hJ] at hmem
      rw [D.getElem?_cutComponents hmem, List.getElem?_eq_getElem (by simp; omega),
        List.getElem_ofFn]
    · rw [List.length_ofFn]
      by_contra hlt
      obtain ⟨x, hx⟩ : ∃ x, (D.cutComponents J)[2 * n]? = some x :=
        ⟨_, List.getElem?_eq_getElem (not_le.1 hlt)⟩
      have hmem := D.mem_walk_of_getElem?_cutComponents hx
      rw [hJ] at hmem
      obtain ⟨y, b, -, hy, hk⟩ := hD.exists_endPlace hS hmem
      exact (hbound y b hy).ne hk
  constructor
  · refine side true g Sum.inl 0 rfl (fun _ => rfl) (fun y b hy => ?_) fun m hm =>
      ⟨decide (m % 2 = 1), by
        rcases Nat.mod_two_eq_zero_or_one m with e | e <;>
          simp [endPlace, pairRank_eq, e]  <;> omega⟩
    rcases y with j | j <;> simp [ArcIndex.isTop] at hy
    have := j.2
    cases b <;> simp [endPlace, pairRank_eq]
    all_goals omega
  · refine side false f Sum.inr _ rfl (fun _ => rfl) (fun y b hy => ?_) fun m hm =>
      ⟨decide (m % 2 = 0), by
        rcases Nat.mod_two_eq_zero_or_one m with e | e <;>
          simp [endPlace, pairRank_eq, e] <;> omega⟩
    rcases y with j | j <;> simp [ArcIndex.isTop] at hy
    have := j.2
    cases b <;> simp [endPlace, pairRank_eq]
    all_goals omega

end QTangleDecomposition

end FiniteTypeFoundations

end
