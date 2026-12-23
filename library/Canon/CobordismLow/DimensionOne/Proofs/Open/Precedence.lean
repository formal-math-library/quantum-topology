import Canon.CobordismLow.DimensionOne.Proofs.Open.ArcTime
import Canon.CobordismLow.DimensionOne.Proofs.Open.CrossingPoints
import Canon.CobordismLow.DimensionOne.Proofs.Open.Path

/-!
# The precedence of crossings

A crossing comes before another when the framing flows from the first to the second, or when both
are one point and the levels go in the direction of its sign.  When each crossing lies on a curve
of the member along the framing, injective and proper, this is a precedence: its classes follow
one another by steps from outer slab to outer slab.

## Main definitions

* `CobordismLow.DimensionOne.Flows`: a framing path leads from one point to another.
* `CobordismLow.DimensionOne.Before`: the precedence of named crossings.
* `CobordismLow.DimensionOne.IsMemberCurve`: a curve along a member in the direction of the
  framing.

## Main results

* `CobordismLow.DimensionOne.isPrecedence_before`: the precedence of an open member.
-/

open CategoryTheory Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} {σ : BordismFamily 1 m k a.len}
  {φ : Framing σ.total} {s : Canon.TopologicalSimplex a.len}

/-- A framing path leads from the first point to the second. -/
def Flows (φ : Framing σ.total) (s : Canon.TopologicalSimplex a.len)
    (e e' : Canon.Bordism.Ambient 1) : Prop :=
  ∃ γ c d, c < d ∧ IsFramingPath φ s γ (Icc c d) ∧ γ c = e ∧ γ d = e'

/-- The levels go in the direction of the sign of the first crossing. -/
def TieLess {n : ℕ} (p q : Lists.Pt n) : Prop :=
  if p.1.2 then p.1.1 < q.1.1 else q.1.1 < p.1.1

/-- A named crossing comes before another: the framing flows from the first to the second, or
both are one point and the levels go in the direction of its sign. -/
def Before (σ : BordismFamily 1 m k a.len) (φ : Framing σ.total)
    (s : Canon.TopologicalSimplex a.len) (p q : Lists.Pt (k 0)) : Prop :=
  IsCrossing σ φ s p ∧ IsCrossing σ φ s q ∧
    (Flows φ s (crossingPos σ s p).1 (crossingPos σ s q).1 ∨
      (crossingPos σ s p = crossingPos σ s q ∧ TieLess p q))

/-- A point reached by flowing lies in the part of the start. -/
theorem Flows.mem_part {e e' : Canon.Bordism.Ambient 1} (h : Flows φ s e e') {β : Fin m}
    (he : (e, s) ∈ σ.part β) : (e', s) ∈ σ.part β := by
  obtain ⟨γ, c, d, hcd, hγ, rfl, rfl⟩ := h
  have hc : ContinuousOn (fun x => ((γ x, s) : Point 1 a.len)) (Icc c d) :=
    hγ.continuousOn.prodMk continuousOn_const
  let A := fun β => {x ∈ Icc c d | (γ x, s) ∈ σ.part β}
  have hA : ∀ β, IsClosed (A β) := fun β => by
    have he : A β = Icc c d ∩ (fun x => ((γ x, s) : Point 1 a.len)) ⁻¹' closure (σ.part β) := by
      ext x
      refine ⟨fun hx => ⟨hx.1, subset_closure hx.2⟩, fun hx => ⟨hx.1, ?_⟩⟩
      exact (σ.isBordismFamily β).isClosed _ hx.2
        (σ.isBordismFamily_total.mem_box _ (hγ.mem hx.1))
    rw [he]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
  by_contra hd
  obtain ⟨γ', hγ'⟩ := mem_iUnion.1 (hγ.mem (right_mem_Icc.2 hcd.le))
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc (A β)
    (⋃ δ ∈ {δ | δ ≠ β}, A δ) (hA β) ((toFinite _).isClosed_biUnion fun δ _ => hA δ)
    (fun x hx => by
      obtain ⟨δ, hδ⟩ := mem_iUnion.1 (hγ.mem hx)
      by_cases hδβ : δ = β
      · exact Or.inl ⟨hx, hδβ ▸ hδ⟩
      · exact Or.inr (mem_biUnion hδβ ⟨hx, hδ⟩))
    ⟨c, left_mem_Icc.2 hcd.le, left_mem_Icc.2 hcd.le, he⟩
    ⟨d, right_mem_Icc.2 hcd.le, mem_biUnion (x := γ') (fun e' => hd (e' ▸ hγ'))
      ⟨right_mem_Icc.2 hcd.le, hγ'⟩⟩
  obtain ⟨δ, hδ, hxδ⟩ := mem_iUnion₂.1 hx'
  exact disjoint_left.1 (σ.disjoint (Ne.symm hδ)) hx.2 hxδ.2

/-- Crossings in the relation of precedence have one label. -/
theorem Before.crossingLab_eq {p q : Lists.Pt (k 0)} (h : Before σ φ s p q) :
    crossingLab σ s p = crossingLab σ s q := by
  obtain ⟨hp, hq, h⟩ := h
  rw [hp.crossingLab_eq, hq.crossingLab_eq]
  have hm := mem_part_crossingLabel σ (⟨_, hp.mem⟩ : crossings σ p.1.1)
  refine congrArg some (crossingLabel_eq σ ?_).symm
  rcases h with h | ⟨h, -⟩
  · exact h.mem_part hm
  · change crossingPos σ s q ∈ _
    rw [← h]
    exact hm

/-- An injective parametrisation of the part of a member through a point by the line, in the
direction of the framing, which contains the paths of the framing through its points and whose
time is a time curve. -/
structure IsMemberCurve (σ : BordismFamily 1 m k a.len) (φ : Framing σ.total)
    (s : Canon.TopologicalSimplex a.len) (C : ℝ → Canon.Bordism.Ambient 1) : Prop where
  /-- The curve is injective. -/
  injective : Function.Injective C
  /-- It lies in the member. -/
  mem : ∀ x, (C x, s) ∈ σ.total
  /-- Its time is a time curve for the intervals. -/
  isTimeCurve : IsTimeCurve (fun j => (σ.intervals 0).lo j s) (fun j => (σ.intervals 0).hi j s)
    fun x => (C x).2 0
  /-- On the intervals its time increases exactly at the positive points. -/
  increasesAt_iff : ∀ x j, (C x).2 0 ∈ Icc ((σ.intervals 0).lo j s) ((σ.intervals 0).hi j s) →
    (IncreasesAt (fun y => (C y).2 0) x ↔ isPositive φ ⟨(C x, s), mem x⟩ = true)
  /-- It flows forwards. -/
  flows : ∀ {x y}, x < y → Flows φ s (C x) (C y)
  /-- Every point flowed to from one of its points is a later point of it. -/
  exists_of_flows_left : ∀ {x e}, Flows φ s (C x) e → ∃ y, x < y ∧ C y = e
  /-- Every point flowing to one of its points is an earlier point of it. -/
  exists_of_flows_right : ∀ {x e}, Flows φ s e (C x) → ∃ y, y < x ∧ C y = e

variable {C : ℝ → Canon.Bordism.Ambient 1} {p q : Lists.Pt (k 0)} {x y : ℝ}

/-- At a crossing the time of the curve is the centre of its level. -/
theorem time_of_eq (hp : C x = (crossingPos σ s p).1) :
    (C x).2 0 = (σ.intervals 0).midTime p.1.1 s :=
  congrArg (fun e => e.2 0) hp

namespace IsMemberCurve

variable (hC : IsMemberCurve σ φ s C)

include hC

/-- The sign of a crossing says whether the time increases along the curve. -/
theorem sign_iff (hpc : IsCrossing σ φ s p) (hp : C x = (crossingPos σ s p).1) :
    (p.1.2 = true ↔ IncreasesAt (fun y => (C y).2 0) x) ∧
      (p.1.2 = false ↔ DecreasesAt (fun y => (C y).2 0) x) := by
  have hj : (C x).2 0 ∈ Icc ((σ.intervals 0).lo p.1.1 s) ((σ.intervals 0).hi p.1.1 s) :=
    time_of_eq hp ▸ Ioo_subset_Icc_self ((σ.intervals 0).midTime_mem_Ioo _ _)
  obtain ⟨h₁, h₂⟩ := hpc
  have hs : p.1.2 = isPositive φ ⟨(C x, s), hC.mem x⟩ :=
    h₂.trans (congrArg (isPositive φ) (Subtype.ext (Prod.ext hp.symm rfl)))
  have hi : p.1.2 = true ↔ IncreasesAt (fun y => (C y).2 0) x := by
    rw [hs, ← hC.increasesAt_iff x _ hj]
  refine ⟨hi, fun h => (hC.isTimeCurve.regular x _ hj).resolve_left fun h' => ?_, fun h => ?_⟩
  · rw [hi.2 h'] at h
    exact Bool.noConfusion h
  · by_contra hne
    exact (hi.1 (Bool.eq_true_of_not_eq_false hne)).not_decreasesAt h

/-- A crossing lies at every meeting of the curve with a centre. -/
theorem exists_crossing (x : ℝ) (j : Fin (k 0 + 1))
    (hx : (C x).2 0 = (σ.intervals 0).midTime j s) :
    ∃ r, IsCrossing σ φ s r ∧ r.1.1 = j ∧ C x = (crossingPos σ s r).1 := by
  refine ⟨((j, isPositive φ ⟨(C x, s), hC.mem x⟩), (C x).1), ?_, rfl,
    Prod.ext rfl (time_ext hx)⟩
  have he : crossingPos σ s ((j, isPositive φ ⟨(C x, s), hC.mem x⟩), (C x).1) = (C x, s) :=
    Prod.ext (Prod.ext rfl (time_ext hx.symm)) rfl
  refine ⟨he.symm ▸ hC.mem x, ?_⟩
  simp only [he]

/-- On the curve the precedence is the order of the parameters, and at one point that of the
levels in the direction of the sign. -/
theorem before_iff (hpc : IsCrossing σ φ s p) (hqc : IsCrossing σ φ s q)
    (hp : C x = (crossingPos σ s p).1) (hq : C y = (crossingPos σ s q).1) :
    Before σ φ s p q ↔ x < y ∨ (x = y ∧ TieLess p q) := by
  constructor
  · rintro ⟨-, -, h | ⟨h, ht⟩⟩
    · rw [← hp] at h
      obtain ⟨z, hz, hzq⟩ := hC.exists_of_flows_left h
      exact Or.inl (hC.injective (hzq.trans hq.symm) ▸ hz)
    · exact Or.inr ⟨hC.injective (hp.trans ((congrArg Prod.fst h).trans hq.symm)), ht⟩
  · rintro (h | ⟨rfl, ht⟩)
    · exact ⟨hpc, hqc, Or.inl (hp ▸ hq ▸ hC.flows h)⟩
    · exact ⟨hpc, hqc, Or.inr ⟨Prod.ext (hp.symm.trans hq) rfl, ht⟩⟩

/-- What is comparable with a crossing of the curve lies on the curve. -/
theorem exists_of_before (hp : C x = (crossingPos σ s p).1)
    (h : Before σ φ s p q ∨ Before σ φ s q p) : ∃ y, C y = (crossingPos σ s q).1 := by
  rcases h with ⟨-, -, h | ⟨h, -⟩⟩ | ⟨-, -, h | ⟨h, -⟩⟩
  · obtain ⟨y, -, hy⟩ := hC.exists_of_flows_left (hp ▸ h)
    exact ⟨y, hy⟩
  · exact ⟨x, hp.trans (congrArg Prod.fst h)⟩
  · obtain ⟨y, -, hy⟩ := hC.exists_of_flows_right (hp ▸ h)
    exact ⟨y, hy⟩
  · exact ⟨x, hp.trans (congrArg Prod.fst h).symm⟩

/-- Crossings at one point of the curve have one sign. -/
theorem sign_eq (hpc : IsCrossing σ φ s p) (hqc : IsCrossing σ φ s q)
    (hp : C x = (crossingPos σ s p).1) (hq : C x = (crossingPos σ s q).1) : p.1.2 = q.1.2 := by
  obtain ⟨h₁, h₂⟩ := hC.sign_iff hpc hp
  obtain ⟨h₁', h₂'⟩ := hC.sign_iff hqc hq
  cases hb : p.1.2
  · exact (h₂'.2 (h₂.1 hb)).symm
  · exact (h₁'.2 (h₁.1 hb)).symm

omit hC in
/-- Crossings at one point with one level are equal. -/
theorem eq_of_level (hpc : IsCrossing σ φ s p) (hqc : IsCrossing σ φ s q)
    (hp : C x = (crossingPos σ s p).1) (hq : C x = (crossingPos σ s q).1)
    (hl : p.1.1 = q.1.1) : p = q :=
  hpc.eq_of_site hqc (Prod.ext hl (congrArg Prod.fst (hp.symm.trans hq)))

/-- Crossings of the curve are equal or comparable. -/
theorem comparable (hpc : IsCrossing σ φ s p) (hqc : IsCrossing σ φ s q)
    (hp : C x = (crossingPos σ s p).1) (hq : C y = (crossingPos σ s q).1) :
    p = q ∨ Before σ φ s p q ∨ Before σ φ s q p := by
  rw [hC.before_iff hpc hqc hp hq, hC.before_iff hqc hpc hq hp]
  rcases lt_trichotomy x y with h | rfl | h
  · exact Or.inr (Or.inl (Or.inl h))
  · rcases lt_trichotomy p.1.1 q.1.1 with hl | hl | hl
    · cases hb : p.1.2
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, by
          rw [TieLess, ← hC.sign_eq hpc hqc hp hq, hb]; simpa using hl⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, by rw [TieLess, hb]; simpa using hl⟩))
    · exact Or.inl (eq_of_level hpc hqc hp hq hl)
    · cases hb : p.1.2
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, by rw [TieLess, hb]; simpa using hl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, by
          rw [TieLess, ← hC.sign_eq hpc hqc hp hq, hb]; simpa using hl⟩))
  · exact Or.inr (Or.inr (Or.inl h))

section Step

variable (hpc : IsCrossing σ φ s p) (hqc : IsCrossing σ φ s q)
  (hx : C x = (crossingPos σ s p).1) (hy : C y = (crossingPos σ s q).1)
  (hno : ∀ r, ¬ (Before σ φ s p r ∧ Before σ φ s r q))

include hpc hqc hx hy hno

/-- No meeting of the curve with a centre lies strictly between successive crossings. -/
theorem false_of_between {z : ℝ} {j : Fin (k 0 + 1)}
    (hz : (C z).2 0 = (σ.intervals 0).midTime j s) (hxz : x ≤ z) (hzy : z ≤ y)
    (h₁ : z = x → if p.1.2 then p.1.1 < j else j < p.1.1)
    (h₂ : z = y → if q.1.2 then j < q.1.1 else q.1.1 < j) : False := by
  obtain ⟨r, hrc, rfl, hr⟩ := hC.exists_crossing z j hz
  refine hno r ⟨(hC.before_iff hpc hrc hx hr).2 ?_, (hC.before_iff hrc hqc hr hy).2 ?_⟩
  · exact hxz.lt_or_eq.imp_right fun e => ⟨e, h₁ e.symm⟩
  · refine hzy.lt_or_eq.imp_right fun e => ⟨e, ?_⟩
    subst e
    rw [TieLess, hC.sign_eq hrc hqc hr hy]
    exact h₂ rfl

/-- Of the levels at the first of two successive crossings its own is the last. -/
theorem not_level_left (hxy : x < y) (j : Fin (k 0 + 1))
    (hj : (σ.intervals 0).midTime j s = (C x).2 0) : ¬ if p.1.2 then p.1.1 < j else j < p.1.1 :=
  fun hlt => hC.false_of_between hpc hqc hx hy hno hj.symm le_rfl hxy.le (fun _ => hlt)
    fun e => absurd e hxy.ne

/-- Of the levels at the second of two successive crossings its own is the first. -/
theorem not_level_right (hxy : x < y) (j : Fin (k 0 + 1))
    (hj : (σ.intervals 0).midTime j s = (C y).2 0) : ¬ if q.1.2 then j < q.1.1 else q.1.1 < j :=
  fun hlt => hC.false_of_between hpc hqc hx hy hno hj.symm hxy.le le_rfl
    (fun e => absurd e.symm hxy.ne) fun _ => hlt

/-- Between successive crossings the time is no centre. -/
theorem notMem_centres {z : ℝ} (hz : z ∈ Ioo x y) :
    (C z).2 0 ∉ range fun j => (σ.intervals 0).midTime j s := by
  rintro ⟨j, hj⟩
  exact hC.false_of_between hpc hqc hx hy hno hj.symm hz.1.le hz.2.le
    (fun e => absurd e hz.1.ne') fun e => absurd e hz.2.ne

omit hpc hqc hx hno in
/-- At a crossing the time of the curve increases or decreases. -/
theorem regular_of_eq :
    IncreasesAt (fun u => (C u).2 0) y ∨ DecreasesAt (fun u => (C u).2 0) y :=
  hC.isTimeCurve.regular y q.1.1
    (time_of_eq hy ▸ Ioo_subset_Icc_self ((σ.intervals 0).midTime_mem_Ioo _ _))

/-- The step after a crossing where the time decreases. -/
theorem inn_eq_out_of_false (hxy : x < y) (hb : p.1.2 = false) : q.1.inn = p.1.out := by
  have hmono := (σ.intervals 0).monotone_midTime s
  have hp2 := hC.sign_iff hpc hx
  have hq2 := hC.sign_iff hqc hy
  obtain ⟨-, h₂ | ⟨hlt, hdec, hleast⟩⟩ := hC.isTimeCurve.next_hit_of_decreasesAt
    (L := range fun j => (σ.intervals 0).midTime j s) ⟨p.1.1, (time_of_eq hx).symm⟩ rfl
    (hp2.2.1 hb) hxy ⟨q.1.1, (time_of_eq hy).symm⟩
      (fun _ hz => hC.notMem_centres hpc hqc hx hy hno hz)
      (hC.regular_of_eq hy)
  · have hs : q.1.2 = true := hq2.1.2 h₂.2
    have he₁ := hC.not_level_left hpc hqc hx hy hno hxy q.1.1 ((time_of_eq hy).symm.trans h₂.1)
    have he₂ := hC.not_level_right hpc hqc hx hy hno hxy p.1.1
      ((time_of_eq hx).symm.trans h₂.1.symm)
    rw [hb] at he₁
    rw [hs] at he₂
    simp only [Bool.false_eq_true, if_false, if_true, not_lt] at he₁ he₂
    simp [Lists.Mark.inn, Lists.Mark.out, hb, hs, le_antisymm he₁ he₂]
  · have hs : q.1.2 = false := hq2.2.2 hdec
    have hlt' : q.1.1 < p.1.1 := lt_of_not_ge fun hle => hlt.not_ge
      (by rw [time_of_eq hx, time_of_eq hy]; exact hmono hle)
    by_contra hne
    simp [Lists.Mark.inn, Lists.Mark.out, hb, hs] at hne
    have hj₁ : (σ.intervals 0).midTime ⟨q.1.1 + 1, by omega⟩ s ≤ (C x).2 0 :=
      time_of_eq hx ▸ hmono (show (⟨q.1.1 + 1, by omega⟩ : Fin (k 0 + 1)) ≤ p.1.1 from by
        rw [Fin.le_def]; exact hlt')
    rcases hj₁.eq_or_lt with he | hlt₁
    · refine hC.not_level_left hpc hqc hx hy hno hxy _ he ?_
      rw [hb]
      simp only [Bool.false_eq_true, if_false]
      rw [Fin.lt_def]
      change q.1.1.1 + 1 < p.1.1.1
      have : q.1.1.1 < p.1.1.1 := hlt'
      omega
    · have h₁ := hleast _ (mem_range_self _) hlt₁
      refine hC.not_level_right hpc hqc hx hy hno hxy ⟨q.1.1 + 1, by omega⟩
        (le_antisymm h₁ ((time_of_eq hy).trans_le (hmono ?_))) ?_
      · rw [Fin.le_def]; exact Nat.le_succ _
      · rw [hs]
        simp [Fin.lt_def]

/-- The step after a crossing where the time increases. -/
theorem inn_eq_out_of_true (hxy : x < y) (hb : p.1.2 = true) : q.1.inn = p.1.out := by
  have hmono := (σ.intervals 0).monotone_midTime s
  have hp2 := hC.sign_iff hpc hx
  have hq2 := hC.sign_iff hqc hy
  obtain ⟨-, h₂ | ⟨hlt, hinc, hleast⟩⟩ := hC.isTimeCurve.next_hit_of_increasesAt
    (L := range fun j => (σ.intervals 0).midTime j s) ⟨p.1.1, (time_of_eq hx).symm⟩ rfl
    (hp2.1.1 hb) hxy ⟨q.1.1, (time_of_eq hy).symm⟩
      (fun _ hz => hC.notMem_centres hpc hqc hx hy hno hz)
      (hC.regular_of_eq hy)
  · have hs : q.1.2 = false := hq2.2.2 h₂.2
    have he₁ := hC.not_level_left hpc hqc hx hy hno hxy q.1.1 ((time_of_eq hy).symm.trans h₂.1)
    have he₂ := hC.not_level_right hpc hqc hx hy hno hxy p.1.1
      ((time_of_eq hx).symm.trans h₂.1.symm)
    rw [hb] at he₁
    rw [hs] at he₂
    simp only [Bool.false_eq_true, if_false, if_true, not_lt] at he₁ he₂
    simp [Lists.Mark.inn, Lists.Mark.out, hb, hs, le_antisymm he₁ he₂]
  · have hs : q.1.2 = true := hq2.1.2 hinc
    have hlt' : p.1.1 < q.1.1 := lt_of_not_ge fun hle => hlt.not_ge
      (by rw [time_of_eq hx, time_of_eq hy]; exact hmono hle)
    by_contra hne
    simp [Lists.Mark.inn, Lists.Mark.out, hb, hs] at hne
    have hq0 : q.1.1.1 - 1 < k 0 + 1 := by omega
    have hj₁ : (C x).2 0 ≤ (σ.intervals 0).midTime ⟨q.1.1 - 1, hq0⟩ s :=
      time_of_eq hx ▸ hmono (show p.1.1 ≤ (⟨q.1.1 - 1, hq0⟩ : Fin (k 0 + 1)) from by
        rw [Fin.le_def]
        change p.1.1.1 ≤ q.1.1.1 - 1
        have : p.1.1.1 < q.1.1.1 := hlt'
        omega)
    rcases hj₁.eq_or_lt with he | hlt₁
    · refine hC.not_level_left hpc hqc hx hy hno hxy _ he.symm ?_
      rw [hb]
      simp only [if_true]
      rw [Fin.lt_def]
      change p.1.1.1 < q.1.1.1 - 1
      have : p.1.1.1 < q.1.1.1 := hlt'
      omega
    · have h₁ := hleast _ (mem_range_self _) hlt₁
      refine hC.not_level_right hpc hqc hx hy hno hxy ⟨q.1.1 - 1, hq0⟩
          (le_antisymm ((hmono ?_).trans_eq (time_of_eq hy).symm) h₁) ?_
      · rw [Fin.le_def]; exact Nat.sub_le _ _
      · rw [hs]
        simp only [if_true]
        rw [Fin.lt_def]
        change q.1.1.1 - 1 < q.1.1.1
        have : p.1.1.1 < q.1.1.1 := hlt'
        omega

/-- The step between two levels at one point. -/
theorem inn_eq_out_of_eq (hxy : x = y) (ht : TieLess p q) : q.1.inn = p.1.out := by
  subst hxy
  have hmono := (σ.intervals 0).monotone_midTime s
  have hs := hC.sign_eq hpc hqc hx hy
  have hpq : (σ.intervals 0).midTime p.1.1 s = (σ.intervals 0).midTime q.1.1 s :=
    (time_of_eq hx).symm.trans (time_of_eq hy)
  by_contra hne
  unfold TieLess at ht
  cases hb : p.1.2 <;> rw [hb] at ht hs <;>
    simp only [Bool.false_eq_true, if_false, if_true] at ht <;>
    simp [Lists.Mark.inn, Lists.Mark.out, hb, ← hs] at hne <;> rw [Fin.lt_def] at ht
  · have hj : (σ.intervals 0).midTime ⟨q.1.1 + 1, by omega⟩ s = (C x).2 0 :=
      le_antisymm (time_of_eq hx ▸ hmono (Fin.le_def.2 ht))
        ((time_of_eq hy).trans_le (hmono (Fin.le_def.2 (Nat.le_succ _))))
    refine hC.false_of_between hpc hqc hx hy hno hj.symm le_rfl le_rfl (fun _ => ?_) fun _ => ?_
    · rw [hb]
      simp only [Bool.false_eq_true, if_false]
      rw [Fin.lt_def]
      change q.1.1.1 + 1 < p.1.1.1
      omega
    · rw [← hs]
      simp [Fin.lt_def]
  · have hj : (σ.intervals 0).midTime ⟨q.1.1 - 1, by omega⟩ s = (C x).2 0 :=
      le_antisymm ((hmono (Fin.le_def.2 (Nat.sub_le _ _))).trans_eq (time_of_eq hy).symm)
        ((time_of_eq hx).trans_le (hmono (Fin.le_def.2 (show p.1.1.1 ≤ q.1.1.1 - 1 by omega))))
    refine hC.false_of_between hpc hqc hx hy hno hj.symm le_rfl le_rfl (fun _ => ?_) fun _ => ?_
    · rw [hb]
      simp only [if_true]
      rw [Fin.lt_def]
      change p.1.1.1 < q.1.1.1 - 1
      omega
    · rw [← hs]
      simp only [if_true]
      rw [Fin.lt_def]
      change q.1.1.1 - 1 < q.1.1.1
      omega

end Step

end IsMemberCurve

variable (hcurve : ∀ p, IsCrossing σ φ s p →
  ∃ C x, IsMemberCurve σ φ s C ∧ C x = (crossingPos σ s p).1)

include hcurve

/-- No crossing comes before itself. -/
theorem before_irrefl (p : Lists.Pt (k 0)) : ¬ Before σ φ s p p := fun h => by
  obtain ⟨C, x, hC, hx⟩ := hcurve p h.1
  rcases (hC.before_iff h.1 h.1 hx hx).1 h with h | ⟨-, h⟩
  · exact lt_irrefl x h
  · unfold TieLess at h
    split_ifs at h <;> exact lt_irrefl _ h

/-- The precedence is transitive. -/
theorem before_trans {p q r : Lists.Pt (k 0)} (h : Before σ φ s p q) (h' : Before σ φ s q r) :
    Before σ φ s p r := by
  obtain ⟨C, x, hC, hx⟩ := hcurve p h.1
  obtain ⟨y, hy⟩ := hC.exists_of_before hx (Or.inl h)
  obtain ⟨z, hz⟩ := hC.exists_of_before hy (Or.inl h')
  rcases (hC.before_iff h.1 h.2.1 hx hy).1 h with hxy | ⟨rfl, ht⟩ <;>
    rcases (hC.before_iff h'.1 h'.2.1 hy hz).1 h' with hyz | ⟨hyz, ht'⟩ <;>
    refine (hC.before_iff h.1 h'.2.1 hx hz).2 ?_
  · exact Or.inl (hxy.trans hyz)
  · exact Or.inl (hyz ▸ hxy)
  · exact Or.inl hyz
  · refine Or.inr ⟨hyz, ?_⟩
    rw [TieLess, ← hC.sign_eq h.1 h.2.1 hx hy] at ht'
    rw [TieLess] at ht ⊢
    split_ifs with hs <;> simp only [hs, if_true, Bool.false_eq_true, if_false] at ht ht'
    · exact ht.trans ht'
    · exact ht'.trans ht

/-- The next crossing starts in the slab into which the previous one leads. -/
theorem before_step {p q : Lists.Pt (k 0)} (h : Before σ φ s p q)
    (hno : ∀ r, ¬ (Before σ φ s p r ∧ Before σ φ s r q)) : q.1.inn = p.1.out := by
  obtain ⟨hpc, hqc, -⟩ := id h
  obtain ⟨C, x, hC, hx⟩ := hcurve p hpc
  obtain ⟨y, hy⟩ := hC.exists_of_before hx (Or.inl h)
  rcases (hC.before_iff hpc hqc hx hy).1 h with hxy | ⟨hxy, ht⟩
  · cases hb : p.1.2
    · exact hC.inn_eq_out_of_false hpc hqc hx hy hno hxy hb
    · exact hC.inn_eq_out_of_true hpc hqc hx hy hno hxy hb
  · exact hC.inn_eq_out_of_eq hpc hqc hx hy hno hxy ht

/-- A crossing is followed exactly when it does not lead to an outer slab. -/
theorem exists_before_right_iff (hpc : IsCrossing σ φ s p) :
    (∃ q, Before σ φ s p q) ↔ ¬ Lists.IsEnd (k 0) p.1.out := by
  obtain ⟨C, x, hC, hx⟩ := hcurve p hpc
  have hmono := (σ.intervals 0).monotone_midTime s
  have hp2 := hC.sign_iff hpc hx
  have hmid := fun j => (σ.intervals 0).midTime_mem_Ioo j s
  have hlo : ∀ j, (σ.intervals 0).lo 0 s < (σ.intervals 0).midTime j s := fun j =>
    ((σ.intervals 0).monotone_lo s (Fin.zero_le j)).trans_lt (hmid j).1
  have hhi : ∀ j, (σ.intervals 0).midTime j s < (σ.intervals 0).hi (Fin.last (k 0)) s := fun j =>
    (hmid j).2.trans_le ((σ.intervals 0).monotone_hi s (Fin.le_last j))
  constructor
  · rintro ⟨q, hq⟩ hend
    obtain ⟨y, hy⟩ := hC.exists_of_before hx (Or.inl hq)
    rcases (hC.before_iff hpc hq.2.1 hx hy).1 hq with hxy | ⟨-, ht⟩
    · rcases hend with he | he <;> cases hb : p.1.2 <;> simp [Lists.Mark.out, hb] at he
      · have h0 : p.1.1 = 0 := he
        refine (hC.isTimeCurve.lt_of_decreasesAt_zero (c := (C x).2 0)
          (by rw [time_of_eq hx, h0]; exact Ioo_subset_Icc_self (hmid 0)) rfl (hp2.2.1 hb)
          hxy).not_ge ?_
        rw [time_of_eq hx, time_of_eq hy, h0]
        exact hmono (Fin.zero_le _)
      · omega
      · have h0 : p.1.1 = Fin.last (k 0) := Fin.ext he
        refine (hC.isTimeCurve.lt_of_increasesAt_last (c := (C x).2 0)
          (by rw [time_of_eq hx, h0]; exact Ioo_subset_Icc_self (hmid _)) rfl (hp2.1.1 hb)
          hxy).not_ge ?_
        rw [time_of_eq hx, time_of_eq hy, h0]
        exact hmono (Fin.le_last _)
    · unfold TieLess at ht
      rcases hend with he | he <;> cases hb : p.1.2 <;> simp [Lists.Mark.out, hb] at he <;>
        rw [hb] at ht <;> simp only [Bool.false_eq_true, if_false, if_true, Fin.lt_def] at ht <;>
        first
          | omega
          | (rw [he] at ht; simp at ht)
  · intro hne
    have hgen : ∀ j, (if p.1.2 then p.1.1 < j else j < p.1.1) →
        ((σ.intervals 0).midTime j s = (C x).2 0 ∨
          ∃ y, x < y ∧ ((C y).2 0 = (C x).2 0 ∨ (C y).2 0 = (σ.intervals 0).midTime j s)) →
        ∃ q, Before σ φ s p q := by
      rintro j hj (he | ⟨y, hxy, hy⟩)
      · obtain ⟨r, hrc, rfl, hr⟩ := hC.exists_crossing x j he.symm
        exact ⟨r, (hC.before_iff hpc hrc hx hr).2 (Or.inr ⟨rfl, hj⟩)⟩
      · obtain ⟨j', hj'⟩ : ∃ j', (C y).2 0 = (σ.intervals 0).midTime j' s :=
          hy.elim (fun e => ⟨p.1.1, e.trans (time_of_eq hx)⟩) fun e => ⟨j, e⟩
        obtain ⟨r, hrc, -, hr⟩ := hC.exists_crossing y j' hj'
        exact ⟨r, (hC.before_iff hpc hrc hx hr).2 (Or.inl hxy)⟩
    cases hb : p.1.2
    · have hpos : 0 < p.1.1.1 := Nat.pos_of_ne_zero fun e =>
        hne (Or.inl (by simp [Lists.Mark.out, hb, e]))
      refine hgen ⟨p.1.1 - 1, by omega⟩ (by
        rw [hb]
        simp only [Bool.false_eq_true, if_false, Fin.lt_def]
        omega) ?_
      rcases (hmono (show (⟨p.1.1 - 1, by omega⟩ : Fin (k 0 + 1)) ≤ p.1.1 from
        Fin.le_def.2 (Nat.sub_le _ _))).eq_or_lt with he | hlt
      · exact Or.inl (he.trans (time_of_eq hx).symm)
      · exact Or.inr (hC.isTimeCurve.exists_hit_after_decreasesAt (c := (C x).2 0) (hlo _)
          (by rw [time_of_eq hx]; exact hlt) (by rw [time_of_eq hx]; exact hhi _) rfl (hp2.2.1 hb))
    · have hlast : p.1.1.1 < k 0 := lt_of_le_of_ne (Fin.is_le _) fun e =>
        hne (Or.inr (by simp [Lists.Mark.out, hb, e]))
      refine hgen ⟨p.1.1 + 1, by omega⟩ (by
        rw [hb]
        simp only [if_true, Fin.lt_def]
        omega) ?_
      rcases (hmono (show p.1.1 ≤ (⟨p.1.1 + 1, by omega⟩ : Fin (k 0 + 1)) from
        Fin.le_def.2 (Nat.le_succ _))).eq_or_lt with he | hlt
      · exact Or.inl (he.symm.trans (time_of_eq hx).symm)
      · exact Or.inr (hC.isTimeCurve.exists_hit_after_increasesAt (c := (C x).2 0)
          (by rw [time_of_eq hx]; exact hlo _) (by rw [time_of_eq hx]; exact hlt) (hhi _) rfl
          (hp2.1.1 hb))

/-- A crossing follows another exactly when it does not come from an outer slab. -/
theorem exists_before_left_iff (hpc : IsCrossing σ φ s p) :
    (∃ q, Before σ φ s q p) ↔ ¬ Lists.IsEnd (k 0) p.1.inn := by
  obtain ⟨C, x, hC, hx⟩ := hcurve p hpc
  have hrev := hC.isTimeCurve.comp_neg
  have hmono := (σ.intervals 0).monotone_midTime s
  have hp2 := hC.sign_iff hpc hx
  have hmid := fun j => (σ.intervals 0).midTime_mem_Ioo j s
  have hlo : ∀ j, (σ.intervals 0).lo 0 s < (σ.intervals 0).midTime j s := fun j =>
    ((σ.intervals 0).monotone_lo s (Fin.zero_le j)).trans_lt (hmid j).1
  have hhi : ∀ j, (σ.intervals 0).midTime j s < (σ.intervals 0).hi (Fin.last (k 0)) s := fun j =>
    (hmid j).2.trans_le ((σ.intervals 0).monotone_hi s (Fin.le_last j))
  have hdec : p.1.2 = true → DecreasesAt (fun y => (C (-y)).2 0) (-x) := fun hb => by
    rw [← increasesAt_comp_neg_iff]
    simpa using hp2.1.1 hb
  have hinc : p.1.2 = false → IncreasesAt (fun y => (C (-y)).2 0) (-x) := fun hb =>
    increasesAt_comp_neg_iff.2 (hp2.2.1 hb)
  constructor
  · rintro ⟨q, hq⟩ hend
    obtain ⟨y, hy⟩ := hC.exists_of_before hx (Or.inr hq)
    rcases (hC.before_iff hq.1 hpc hy hx).1 hq with hyx | ⟨hyx, ht⟩
    · rcases hend with he | he <;> cases hb : p.1.2 <;> simp [Lists.Mark.inn, hb] at he
      · have h0 : p.1.1 = 0 := he
        refine (hrev.lt_of_decreasesAt_zero (c := (C x).2 0)
          (by rw [time_of_eq hx, h0]; exact Ioo_subset_Icc_self (hmid 0)) (by simp) (hdec hb)
          (neg_lt_neg hyx)).not_ge ?_
        rw [neg_neg, time_of_eq hx, time_of_eq hy, h0]
        exact hmono (Fin.zero_le _)
      · have h0 : p.1.1 = Fin.last (k 0) := Fin.ext he
        refine (hrev.lt_of_increasesAt_last (c := (C x).2 0)
          (by rw [time_of_eq hx, h0]; exact Ioo_subset_Icc_self (hmid _)) (by simp) (hinc hb)
          (neg_lt_neg hyx)).not_ge ?_
        rw [neg_neg, time_of_eq hx, time_of_eq hy, h0]
        exact hmono (Fin.le_last _)
      · omega
    · unfold TieLess at ht
      rw [hC.sign_eq hq.1 hpc (hyx ▸ hy) hx] at ht
      rcases hend with he | he <;> cases hb : p.1.2 <;> simp [Lists.Mark.inn, hb] at he <;>
        rw [hb] at ht <;> simp only [Bool.false_eq_true, if_false, if_true, Fin.lt_def] at ht <;>
        first
          | omega
          | (rw [he] at ht; simp at ht)
  · intro hne
    have hgen : ∀ j, (if p.1.2 then j < p.1.1 else p.1.1 < j) →
        ((σ.intervals 0).midTime j s = (C x).2 0 ∨
          ∃ y, -x < y ∧ ((C (-y)).2 0 = (C x).2 0 ∨ (C (-y)).2 0 = (σ.intervals 0).midTime j s)) →
        ∃ q, Before σ φ s q p := by
      rintro j hj (he | ⟨y, hxy, hy⟩)
      · obtain ⟨r, hrc, rfl, hr⟩ := hC.exists_crossing x j he.symm
        refine ⟨r, (hC.before_iff hrc hpc hr hx).2 (Or.inr ⟨rfl, ?_⟩)⟩
        rwa [TieLess, hC.sign_eq hrc hpc hr hx]
      · obtain ⟨j', hj'⟩ : ∃ j', (C (-y)).2 0 = (σ.intervals 0).midTime j' s :=
          hy.elim (fun e => ⟨p.1.1, e.trans (time_of_eq hx)⟩) fun e => ⟨j, e⟩
        obtain ⟨r, hrc, -, hr⟩ := hC.exists_crossing (-y) j' hj'
        exact ⟨r, (hC.before_iff hrc hpc hr hx).2 (Or.inl (neg_lt.1 hxy))⟩
    cases hb : p.1.2
    · have hlast : p.1.1.1 < k 0 := lt_of_le_of_ne (Fin.is_le _) fun e =>
        hne (Or.inr (by simp [Lists.Mark.inn, hb, e]))
      refine hgen ⟨p.1.1 + 1, by omega⟩ (by
        rw [hb]
        simp only [Bool.false_eq_true, if_false, Fin.lt_def]
        omega) ?_
      rcases (hmono (show p.1.1 ≤ (⟨p.1.1 + 1, by omega⟩ : Fin (k 0 + 1)) from
        Fin.le_def.2 (Nat.le_succ _))).eq_or_lt with he | hlt
      · exact Or.inl (he.symm.trans (time_of_eq hx).symm)
      · exact Or.inr (hrev.exists_hit_after_increasesAt (c := (C x).2 0)
          (by rw [time_of_eq hx]; exact hlo _) (by rw [time_of_eq hx]; exact hlt) (hhi _)
          (by simp) (hinc hb))
    · have hpos : 0 < p.1.1.1 := Nat.pos_of_ne_zero fun e =>
        hne (Or.inl (by simp [Lists.Mark.inn, hb, e]))
      refine hgen ⟨p.1.1 - 1, by omega⟩ (by
        rw [hb]
        simp only [if_true, Fin.lt_def]
        omega) ?_
      rcases (hmono (show (⟨p.1.1 - 1, by omega⟩ : Fin (k 0 + 1)) ≤ p.1.1 from
        Fin.le_def.2 (Nat.sub_le _ _))).eq_or_lt with he | hlt
      · exact Or.inl (he.trans (time_of_eq hx).symm)
      · exact Or.inr (hrev.exists_hit_after_decreasesAt (c := (C x).2 0) (hlo _)
          (by rw [time_of_eq hx]; exact hlt) (by rw [time_of_eq hx]; exact hhi _) (by simp)
          (hdec hb))

/-- The precedence of the crossings of an open member is a precedence. -/
theorem isPrecedence_before :
    Lists.IsPrecedence (crossingPts σ φ s) (crossingLab σ s) (Before σ φ s) where
  mem h := ⟨(mem_crossingPts σ φ s).2 h.1, (mem_crossingPts σ φ s).2 h.2.1⟩
  injOn_site _ hp _ hq e :=
    ((mem_crossingPts σ φ s).1 hp).eq_of_site ((mem_crossingPts σ φ s).1 hq) e
  isSome_label _ hp := by simp [((mem_crossingPts σ φ s).1 hp).crossingLab_eq]
  irrefl := before_irrefl hcurve
  trans := before_trans hcurve
  label_eq h := h.crossingLab_eq
  linear_after {p q r} h h' := by
    obtain ⟨C, x, hC, hx⟩ := hcurve p h.1
    obtain ⟨y, hy⟩ := hC.exists_of_before hx (Or.inl h)
    obtain ⟨z, hz⟩ := hC.exists_of_before hx (Or.inl h')
    exact hC.comparable h.2.1 h'.2.1 hy hz
  linear_before {p q r} h h' := by
    obtain ⟨C, x, hC, hx⟩ := hcurve p h.2.1
    obtain ⟨y, hy⟩ := hC.exists_of_before hx (Or.inr h)
    obtain ⟨z, hz⟩ := hC.exists_of_before hx (Or.inr h')
    exact hC.comparable h.1 h'.1 hy hz
  step := before_step hcurve
  exists_after_iff p hp := exists_before_right_iff hcurve ((mem_crossingPts σ φ s).1 hp)
  exists_before_iff p hp := exists_before_left_iff hcurve ((mem_crossingPts σ φ s).1 hp)

end CobordismLow.DimensionOne
