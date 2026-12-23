/-
Surgery on a circle along pairs of points.
-/
import Canon.BorderedFloer.PointedMatchedCircle
import Canon.Lemmas.Topology.IntervalCycle

/-!
# Surgery on a circle along pairs of points

Points of the oriented circle are matched in pairs. Surgery removes a small open arc about every
point and glues in arcs that join the end before a point to the end after the other point of its
pair. The result is a single circle exactly when the gaps between the points lie on one cycle, in
which a gap is followed by the one after the partner of its end.

## Main definitions

* `BorderedFloer.SurgeredCircle`: the circle after surgery.

## Main results

* `BorderedFloer.SurgeredCircle.eventually_nonempty_homeomorph_iff`: the criterion for a single
  circle.
-/

open Equiv Set Topology unitInterval Filter

noncomputable section

namespace BorderedFloer

/-- The circle without the open arcs of angle `ε` on both sides of the points of `P`. -/
def cutCircle (P : Finset Circle) (ε : ℝ) : Set Circle :=
  {x | ∀ p ∈ P, x / p ∉ Circle.centeredArc ε}

/-- The ends of the arcs that surgery glues in. The arc of `p` starts at the end before `p` and
stops at the end after the other point of the pair of `p`. -/
inductive IsArcEnd {P : Finset Circle} {m : ℕ} (M : P → Fin m) (ε : ℝ) :
    cutCircle P ε ⊕ P × I → cutCircle P ε ⊕ P × I → Prop
  | start (p : P) (x : cutCircle P ε) (hx : (x : Circle) = p * Circle.exp (-ε)) :
      IsArcEnd M ε (.inl x) (.inr (p, 0))
  | stop (p q : P) (hq : q ≠ p) (hM : M q = M p) (x : cutCircle P ε)
      (hx : (x : Circle) = q * Circle.exp ε) : IsArcEnd M ε (.inr (p, 1)) (.inl x)

/-- The circle after surgery along the pairs of points of a matching `M`: the open arcs of angle `ε`
on both sides of every point are removed, and new arcs are glued in. -/
abbrev SurgeredCircle {P : Finset Circle} {m : ℕ} (M : P → Fin m) (ε : ℝ) : Type :=
  Quot (IsArcEnd M ε)

namespace SurgeredCircle

variable {n : ℕ} (t : Fin (n + 1) → ℝ) (ε : ℝ)

/-- The angles `t`, followed by the first of them after one turn. -/
def turn : Fin (n + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) t (t 0 + 2 * Real.pi)

/-- The angles between two points, away from both by `ε`. -/
def gap (i : Fin (n + 1)) (s : I) : ℝ :=
  turn t i.castSucc + ε + s * (turn t i.succ - turn t i.castSucc - 2 * ε)

@[simp]
theorem turn_castSucc (i : Fin (n + 1)) : turn t i.castSucc = t i :=
  Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i

@[simp]
theorem turn_last : turn t (Fin.last (n + 1)) = t 0 + 2 * Real.pi :=
  Fin.snoc_last (α := fun _ => ℝ) _ _

variable {t ε}

/-- The angles are increasing. -/
theorem strictMono_turn (ht : StrictMono t) (hl : t (Fin.last n) < t 0 + 2 * Real.pi) :
    StrictMono (turn t) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  rw [turn_castSucc]
  induction i using Fin.lastCases with
  | last => simpa [Fin.succ_last] using hl
  | cast i =>
    rw [Fin.succ_castSucc, turn_castSucc]
    exact ht (Fin.castSucc_lt_succ)

/-- The angle that follows `t i` belongs to the next point of the circle. -/
theorem exp_turn_succ (i : Fin (n + 1)) :
    Circle.exp (turn t i.succ) = Circle.exp (t (finRotate (n + 1) i)) := by
  induction i using Fin.lastCases with
  | last => rw [finRotate_last, Fin.succ_last, turn_last, Circle.periodic_exp]
  | cast i => rw [Fin.succ_castSucc, turn_castSucc, finRotate_apply, Fin.coeSucc_eq_succ]

/-- The points between two neighbours, away from both by `ε`, are away from all points. -/
theorem exp_mem_cutCircle {P : Finset Circle} (ht : StrictMono t)
    (hl : t (Fin.last n) < t 0 + 2 * Real.pi) (hP : ∀ x, x ∈ P ↔ ∃ i, Circle.exp (t i) = x)
    {i : Fin (n + 1)} {x : ℝ} (h : x ∈ Icc (turn t i.castSucc + ε) (turn t i.succ - ε)) :
    Circle.exp x ∈ cutCircle P ε := by
  rintro p hp ⟨r, hr, hx⟩
  obtain ⟨j, rfl⟩ := (hP p).1 hp
  rw [mem_ofPred_eq, abs_lt] at hr
  rw [eq_div_iff_mul_eq', ← Circle.exp_add, eq_comm, Circle.exp_eq_exp] at hx
  obtain ⟨m, hm⟩ := hx
  have hpi := Real.pi_pos
  have hT := strictMono_turn ht hl
  obtain h1 | rfl | h1 : m ≤ -1 ∨ m = 0 ∨ 1 ≤ m := by omega
  · have h2 : (m : ℝ) ≤ -1 := by exact_mod_cast h1
    have h3 := ht.monotone (Fin.le_last j)
    have h4 := ht.monotone (Fin.zero_le i)
    rw [turn_castSucc] at h
    nlinarith [h.1, hr.2]
  · rcases le_or_gt j i with hji | hji
    · have h3 := ht.monotone hji
      rw [turn_castSucc] at h
      simp only [Int.cast_zero, zero_mul, add_zero] at hm
      linarith [h.1, hr.2]
    · have h3 := hT.monotone (Fin.succ_le_castSucc_iff.2 hji)
      rw [turn_castSucc] at h3
      simp only [Int.cast_zero, zero_mul, add_zero] at hm
      linarith [h.2, hr.1]
  · have h2 : (1 : ℝ) ≤ m := by exact_mod_cast h1
    have h3 := ht.monotone (Fin.zero_le j)
    have h4 := hT.monotone (Fin.le_last i.succ)
    rw [turn_last] at h4
    nlinarith [h.2, hr.1]

variable {P : Finset Circle}

/-- The angles of a gap. -/
theorem gap_mem (h : ∀ i : Fin (n + 1), 2 * ε < turn t i.succ - turn t i.castSucc)
    (i : Fin (n + 1)) (s : I) :
    gap t ε i s ∈ Icc (turn t i.castSucc + ε) (turn t i.succ - ε) := by
  have h1 := h i
  have h2 := s.2.1
  have h3 := s.2.2
  rw [gap]
  constructor <;> nlinarith

/-- Different places in the gaps are different points of the circle. -/
theorem gap_injective (ht : StrictMono t) (hl : t (Fin.last n) < t 0 + 2 * Real.pi) (hε : 0 < ε)
    (h : ∀ i : Fin (n + 1), 2 * ε < turn t i.succ - turn t i.castSucc) {i j : Fin (n + 1)}
    {s r : I} (he : Circle.exp (gap t ε i s) = Circle.exp (gap t ε j r)) : i = j ∧ s = r := by
  have hT := strictMono_turn ht hl
  have hmem : ∀ i s, gap t ε i s ∈ Icc (t 0 + ε) (t 0 + 2 * Real.pi - ε) := fun i s => by
    have h1 := gap_mem h i s
    have h2 := hT.monotone (Fin.le_last i.succ)
    have h3 := ht.monotone (Fin.zero_le i)
    rw [turn_last] at h2
    rw [turn_castSucc] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have heq : gap t ε i s = gap t ε j r :=
    Circle.exp_injOn_Icc (by linarith) (hmem i s) (hmem j r) he
  have hlt : ∀ {i j : Fin (n + 1)} {s r : I}, i < j → gap t ε i s < gap t ε j r := by
    intro i j s r hij
    have h1 := hT.monotone (Fin.succ_le_castSucc_iff.2 hij)
    linarith [(gap_mem h i s).2, (gap_mem h j r).1]
  obtain rfl : i = j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd heq (hlt hij).ne
    · exact hij
    · exact absurd heq (hlt hij).ne'
  refine ⟨rfl, Subtype.ext ?_⟩
  have h1 := h i
  rw [gap, gap, add_right_inj] at heq
  exact mul_right_cancel₀ (by linarith : turn t i.succ - turn t i.castSucc - 2 * ε ≠ 0) heq

/-- The gaps are the whole circle without the open arcs. -/
theorem exists_gap (h : ∀ i : Fin (n + 1), 2 * ε < turn t i.succ - turn t i.castSucc)
    (hP : ∀ x, x ∈ P ↔ ∃ i, Circle.exp (t i) = x) {x : Circle} (hx : x ∈ cutCircle P ε) :
    ∃ i s, Circle.exp (gap t ε i s) = x := by
  -- the last point before `x`
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ico (t 0) (t 0 + 2 * Real.pi), Circle.exp θ = x := by
    obtain ⟨θ, hθ, h1⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos (Complex.arg x) (t 0)
    exact ⟨θ, hθ, by rw [← h1, Circle.exp_arg]⟩
  obtain ⟨i, hi, hi'⟩ : ∃ i : Fin (n + 1), turn t i.castSucc ≤ θ ∧ θ < turn t i.succ := by
    obtain ⟨i, hi⟩ := (toFinite {i | t i ≤ θ}).exists_maximal ⟨0, hθ.1⟩
    refine ⟨i, by simpa using hi.prop, ?_⟩
    induction i using Fin.lastCases with
    | last => simpa [Fin.succ_last] using hθ.2
    | cast i =>
      rw [Fin.succ_castSucc, turn_castSucc]
      by_contra h1
      exact (hi.le_of_ge (not_lt.1 h1) (Fin.castSucc_lt_succ).le).not_gt Fin.castSucc_lt_succ
  have hcut : ∀ a : ℝ, Circle.exp a ∈ P → ε ≤ |θ - a| := fun a ha => by
    by_contra hlt
    exact hx _ ha ⟨θ - a, not_le.1 hlt, by rw [Circle.exp_sub]⟩
  have h1 : ε ≤ θ - turn t i.castSucc := by
    have h1 := hcut (turn t i.castSucc) ((hP _).2 ⟨i, by rw [turn_castSucc]⟩)
    rwa [abs_of_nonneg (sub_nonneg.2 hi)] at h1
  have h2 : ε ≤ turn t i.succ - θ := by
    have h1 := hcut (turn t i.succ) ((hP _).2 ⟨_, (exp_turn_succ i).symm⟩)
    rwa [abs_sub_comm, abs_of_pos (sub_pos.2 hi')] at h1
  have h3 := h i
  refine ⟨i, ⟨(θ - turn t i.castSucc - ε) / (turn t i.succ - turn t i.castSucc - 2 * ε),
    div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
  rw [gap, div_mul_cancel₀ _ (by linarith)]
  congr 1
  ring

/-- The order of the pieces of the surgered circle: the gap `i` is followed by an arc, and the arc
by the gap `ν i`. -/
def nextPiece {J : Type*} (ν : Perm J) : Perm (J × Bool) where
  toFun
    | (i, false) => (i, true)
    | (i, true) => (ν i, false)
  invFun
    | (i, false) => (ν.symm i, true)
    | (i, true) => (i, false)
  left_inv := by rintro ⟨i, _ | _⟩ <;> simp
  right_inv := by rintro ⟨i, _ | _⟩ <;> simp

/-- A map that carries neighbours on a cycle to points of one cycle carries every cycle into a
cycle. -/
theorem sameCycle_of_map {α β : Type*} {μ : Perm α} {τ : Perm β} {f : α → β}
    (h : ∀ a, τ.SameCycle (f a) (f (μ a))) {a b : α} (hab : μ.SameCycle a b) :
    τ.SameCycle (f a) (f b) := by
  obtain ⟨z, rfl⟩ := hab
  induction z with
  | zero => exact .refl _ _
  | succ z ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
    exact ih.trans (h _)
  | pred z ih =>
    refine ih.trans ?_
    have h1 := h ((μ ^ (-(z : ℤ) - 1)) a)
    rw [← Perm.mul_apply, ← zpow_one_add, add_sub_cancel] at h1
    exact h1.symm

/-- Gaps and arcs together lie on one cycle exactly when the gaps do. -/
theorem sameCycle_nextPiece_iff {J : Type*} {ν : Perm J} :
    (∀ a b, (nextPiece ν).SameCycle a b) ↔ ∀ i j, ν.SameCycle i j := by
  constructor
  · intro h i j
    refine sameCycle_of_map (f := Prod.fst) ?_ (h (i, false) (j, false))
    rintro ⟨i, _ | _⟩
    · exact .refl _ _
    · exact ⟨1, rfl⟩
  · intro h
    have h0 : ∀ i, (nextPiece ν).SameCycle (i, false) (i, true) := fun i => ⟨1, rfl⟩
    have h1 : ∀ i j, (nextPiece ν).SameCycle (i, false) (j, false) := fun i j =>
      sameCycle_of_map (f := fun i => (i, false)) (fun i => (h0 i).trans ⟨1, rfl⟩) (h i j)
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩
    · exact h1 i j
    · exact (h1 i j).trans (h0 j)
    · exact (h0 i).symm.trans (h1 i j)
    · exact (h0 i).symm.trans ((h1 i j).trans (h0 j))

variable {m : ℕ} {M : P → Fin m}

/-- The surgered circle is made of the gaps and the arcs, glued end to end. -/
theorem nonempty_homeomorph_pieces (ht : StrictMono t)
    (hl : t (Fin.last n) < t 0 + 2 * Real.pi) (hε : 0 < ε)
    (h : ∀ i : Fin (n + 1), 2 * ε < turn t i.succ - turn t i.castSucc)
    (hP : ∀ x, x ∈ P ↔ ∃ i, Circle.exp (t i) = x) {N : Fin (n + 1) → Fin m}
    (hN : ∀ i (p : P), Circle.exp (t i) = p → N i = M p)
    (hN2 : ∀ i, (Finset.univ.filter fun q => N q = i).card = 2) {ν : Perm (Fin (n + 1))}
    (hν : ∀ i, ν i = surgeryNext N i) :
    Nonempty (Quot (EndToEnd (nextPiece ν)) ≃ₜ SurgeredCircle M ε) := by
  let pt : Fin (n + 1) → P := fun i =>
    ⟨Circle.exp (turn t i.succ), (hP _).2 ⟨_, (exp_turn_succ i).symm⟩⟩
  let f : (Fin (n + 1) × Bool) × I → cutCircle P ε ⊕ P × I := fun a => match a with
    | ((i, false), s) => .inl ⟨Circle.exp (gap t ε i s), exp_mem_cutCircle ht hl hP (gap_mem h i s)⟩
    | ((i, true), s) => .inr (pt i, s)
  have hf : Continuous f := by
    refine continuous_prod_of_discrete_left.2 ?_
    rintro ⟨i, _ | _⟩
    · refine continuous_inl.comp (Continuous.subtype_mk (Circle.exp.continuous.comp ?_) _)
      unfold gap
      fun_prop
    · exact continuous_inr.comp (by fun_prop)
  have hpt : ∀ i, (pt i : Circle) = Circle.exp (t (finRotate (n + 1) i)) := exp_turn_succ
  have hexp : ∀ {i j}, Circle.exp (t i) = Circle.exp (t j) → i = j := fun {i j} h1 =>
    ht.injective (Circle.exp_injOn_Ico (a := t 0) (b := t 0 + 2 * Real.pi) (by linarith)
      ⟨ht.monotone (Fin.zero_le i), (ht.monotone (Fin.le_last i)).trans_lt hl⟩
      ⟨ht.monotone (Fin.zero_le j), (ht.monotone (Fin.le_last j)).trans_lt hl⟩ h1)
  have hpti : pt.Injective := fun i j hij => (finRotate (n + 1)).injective
    (hexp ((hpt i).symm.trans ((congrArg Subtype.val hij).trans (hpt j))))
  have hbij : f.Bijective := by
    constructor
    · rintro ⟨⟨i, _ | _⟩, s⟩ ⟨⟨j, _ | _⟩, r⟩ hab
      · obtain ⟨rfl, rfl⟩ := gap_injective ht hl hε h (congrArg Subtype.val (Sum.inl_injective hab))
        rfl
      · cases hab
      · cases hab
      · obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective hab)
        rw [hpti h1]
    · rintro (⟨x, hx⟩ | ⟨⟨p, hp⟩, s⟩)
      · obtain ⟨i, s, rfl⟩ := exists_gap h hP hx
        exact ⟨((i, false), s), rfl⟩
      · obtain ⟨i, rfl⟩ := (hP p).1 hp
        refine ⟨(((finRotate (n + 1)).symm i, true), s), ?_⟩
        simp only [f]
        congr 2
        refine Subtype.ext ((hpt _).trans ?_)
        rw [apply_symm_apply]
  have hgap0 : ∀ i, gap t ε i 0 = t i + ε := fun i => by simp [gap]
  have hgap1 : ∀ i, gap t ε i 1 = turn t i.succ - ε := fun i => by
    simp only [gap, Icc.coe_one]
    ring
  have hrel : ∀ a b, EndToEnd (nextPiece ν) a b ↔ IsArcEnd M ε (f a) (f b) := by
    intro a b
    constructor
    · rintro ⟨ha, rfl⟩
      obtain ⟨⟨i, _ | _⟩, s⟩ := a <;> obtain rfl : s = 1 := ha
      · refine .start (pt i) _ ?_
        change Circle.exp (gap t ε i 1) = _
        rw [← Circle.exp_add, hgap1, sub_eq_add_neg]
      · obtain ⟨h1, h2, -⟩ := matchingPartner_spec hN2 (finRotate (n + 1) i)
        refine .stop (pt i) ⟨Circle.exp (t (ν i)), (hP _).2 ⟨_, rfl⟩⟩ (fun h3 => h1 ?_) ?_ _ ?_
        · rw [← surgeryNext, ← hν]
          exact hexp ((congrArg Subtype.val h3).trans (hpt i))
        · rw [← hN (ν i) _ rfl, ← hN _ (pt i) (hpt i).symm, hν]
          exact h2
        · change Circle.exp (gap t ε (ν i) 0) = _
          rw [← Circle.exp_add, hgap0]
    · obtain ⟨⟨i, _ | _⟩, s⟩ := a <;> obtain ⟨⟨j, _ | _⟩, r⟩ := b <;> intro h1
      · exact nomatch h1
      · change IsArcEnd M ε (.inl _) (.inr _) at h1
        cases h1 with
        | start _ _ hx =>
          obtain ⟨rfl, rfl⟩ : i = j ∧ s = 1 := gap_injective ht hl hε h (hx.trans (by
            rw [hgap1, sub_eq_add_neg, Circle.exp_add]))
          exact ⟨rfl, rfl⟩
      · change IsArcEnd M ε (.inr _) (.inl _) at h1
        cases h1 with
        | stop _ q hq hM _ hx =>
          obtain ⟨l, hlq⟩ := (hP q).1 q.2
          obtain ⟨rfl, rfl⟩ : j = l ∧ r = 0 := gap_injective ht hl hε h (hx.trans (by
            rw [hgap0, Circle.exp_add, hlq]))
          have h2 := (matchingPartner_spec hN2 (finRotate (n + 1) i)).2.2 j (fun h3 => hq ?_) ?_
          · rw [← surgeryNext, ← hν] at h2
            exact ⟨rfl, by rw [h2]; rfl⟩
          · exact Subtype.ext (by rw [← hlq, hpt, h3])
          · rw [hN j q hlq, hM, hN _ (pt i) (hpt i).symm]
      · exact nomatch h1
  let e := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
  exact ⟨⟨Quot.congr e.toEquiv hrel, continuous_quot_map (fun a b => (hrel a b).1) e.continuous,
    continuous_quot_map (fun a b h1 => (hrel _ _).2 (by
      change IsArcEnd M ε (e (e.symm a)) (e (e.symm b))
      rwa [e.apply_symm_apply, e.apply_symm_apply])) e.symm.continuous⟩⟩

/-- Every gap follows only one other. -/
theorem surgeryNext_injective {n m : ℕ} {N : Fin n → Fin m}
    (hN : ∀ i, (Finset.univ.filter fun q => N q = i).card = 2) : (surgeryNext N).Injective := by
  have h1 := matchingPartner_spec hN
  have h2 : (matchingPartner N).LeftInverse (matchingPartner N) := fun p =>
    ((h1 _).2.2 p (h1 p).1.symm (h1 p).2.1.symm).symm
  exact h2.injective.comp (finRotate n).injective

/-- **Surgery that gives a single circle.** Let the points of a matching be numbered in the order in
which they are met after the point `b`. For small `ε` the surgered circle is a single circle exactly
when `BorderedFloer.surgeryNext` passes through all gaps. -/
theorem eventually_nonempty_homeomorph_iff {n m : ℕ} {P : Finset Circle} {M : P → Fin m}
    {b : Circle} {p : Fin n ≃ P} (hp : StrictMono fun i => b.angleDiff (p i))
    (hM : ∀ i, (Finset.univ.filter fun q => M (p q) = i).card = 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Nonempty (SurgeredCircle M ε ≃ₜ Circle) ↔
      ∀ i j, ∃ r, (surgeryNext fun i => M (p i))^[r] i = j := by
  obtain _ | n := n
  · -- without points nothing is cut
    have : IsEmpty P := p.symm.isEmpty
    refine .of_forall fun ε => ⟨fun _ i => i.elim0, fun _ => ⟨?_⟩⟩
    exact
      { toFun := Quot.lift (Sum.elim Subtype.val fun a => isEmptyElim a.1) (by
          rintro _ _ (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p)
        invFun x := Quot.mk _ (.inl ⟨x, fun p hp => isEmptyElim (⟨p, hp⟩ : P)⟩)
        left_inv := by
          rintro ⟨x | a⟩
          · rfl
          · exact isEmptyElim a.1
        right_inv _ := rfl
        continuous_toFun := continuous_quot_lift _ (continuous_subtype_val.sumElim
          (continuous_of_const fun a => isEmptyElim a.1))
        continuous_invFun := continuous_quot_mk.comp (continuous_inl.comp (by fun_prop)) }
  set t : Fin (n + 1) → ℝ := fun i => b.angleDiff (p i) + Complex.arg b with ht'
  have ht : StrictMono t := hp.add_const _
  have hl : t (Fin.last n) < t 0 + 2 * Real.pi := by
    have h1 := Circle.angleDiff_lt_two_pi b (p (Fin.last n))
    have h2 := Circle.angleDiff_nonneg b (p 0)
    simp only [ht']
    linarith
  have hte : ∀ i, Circle.exp (t i) = p i := fun i => by
    simp [ht', Circle.exp_add]
  have hP : ∀ x, x ∈ P ↔ ∃ i, Circle.exp (t i) = x := fun x => by
    simp only [hte]
    exact ⟨fun hx => ⟨p.symm ⟨x, hx⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (p i).2⟩
  let ν : Perm (Fin (n + 1)) := Equiv.ofBijective _
    (Finite.injective_iff_bijective.1 (surgeryNext_injective hM))
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε ∧ ∀ i : Fin (n + 1), 2 * ε < turn t i.succ - turn t i.castSucc := by
    refine eventually_mem_nhdsWithin.and (eventually_all.2 fun i => nhdsWithin_le_nhds ?_)
    have h1 := strictMono_turn ht hl i.castSucc_lt_succ
    filter_upwards [Iio_mem_nhds (half_pos (sub_pos.2 h1))] with ε hε
    linarith [mem_Iio.1 hε]
  filter_upwards [hsmall] with ε ⟨hε, h⟩
  obtain ⟨e⟩ := nonempty_homeomorph_pieces (M := M) (N := fun i => M (p i)) (ν := ν) ht hl hε h hP
    (fun i q hq => congrArg M (Subtype.ext ((hte i).symm.trans hq))) hM fun i => rfl
  have h1 : Nonempty (SurgeredCircle M ε ≃ₜ Circle) ↔
      Nonempty (Quot (EndToEnd (nextPiece ν)) ≃ₜ Circle) :=
    ⟨fun ⟨f⟩ => ⟨e.trans f⟩, fun ⟨f⟩ => ⟨e.symm.trans f⟩⟩
  rw [h1, EndToEnd.nonempty_homeomorph_circle_iff, sameCycle_nextPiece_iff]
  refine forall₂_congr fun i j => ⟨fun h2 => ?_, fun ⟨r, hr⟩ => ⟨r, ?_⟩⟩
  · obtain ⟨r, -, hr⟩ := h2.exists_pow_eq'
    exact ⟨r, by rw [← hr, ← Perm.iterate_eq_pow]; rfl⟩
  · rw [zpow_natCast, ← hr, ← Perm.iterate_eq_pow]
    rfl

end SurgeredCircle

end BorderedFloer
