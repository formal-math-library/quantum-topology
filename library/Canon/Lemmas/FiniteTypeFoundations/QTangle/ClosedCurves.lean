import Canon.Lemmas.FiniteTypeFoundations.GaussLinking.CloseTo
import Canon.Lemmas.Analysis.GaussLinking.PushOff
import Canon.Lemmas.Analysis.GaussLinking.Symmetry
import Canon.Lemmas.Tangle.Box
import Canon.Lemmas.Tangle.Ext
import Canon.Lemmas.Tangle.MarkMove
import Canon.Lemmas.Tangle.MorseWordBasic
import Canon.Lemmas.Tangle.StrandLinking

/-!
# The closed curves of a tangle whose arcs return

When both ends of every arc of a tangle lie on one face, and those of different arcs on a face do
not separate each other, the arcs are closed by tents outside the box, in the plane of the
diagram, to disjoint closed curves with no further double points in the diagram.

## Main definitions

* `TangleB.HasPairedEnds`: both ends of an arc on one face, different arcs apart.
* `TangleB.tent`: an arc closed outside the box.
* `TangleB.closedCurve`: the closed curves of all components.

## Main results

* `TangleB.closedCurve_ne`: they are disjoint.
* `TangleB.gaussLinking_closeUp_eq_tent`: closing behind or in front of the diagram links the same.
-/

open Set GaussLinking Function TangleB.Curve
open scoped ContDiff Topology

noncomputable section

namespace TangleB

variable {a c : ℕ} (T : TangleB a c)

/-- Both ends of every arc are on one face, and the intervals spanned by the ends of different arcs
of one face are disjoint. -/
def HasPairedEnds : Prop :=
  (∀ i, (T.arc i 0).2.2 = (T.arc i 1).2.2) ∧
    ∀ i j, i ≠ j → (T.arc i 0).2.2 = (T.arc j 0).2.2 →
      ∀ p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
        (1 - p) * (T.arc i 0).1 + p * (T.arc i 1).1 ≠ (1 - q) * (T.arc j 0).1 + q * (T.arc j 1).1

/-- The unit step out of the box at the face of the initial point of an arc. -/
def outward (i : Fin a) : ℝ :=
  if (T.arc i 0).2.2 = 0 then -1 else 1

/-- An arc closed outside the box by the segment between its ends, lifted by one unit. -/
def tent (i : Fin a) : ℝ → ℝ × ℝ × ℝ :=
  closeTo (fun p => (1 - p) • T.arc i 0 + p • T.arc i 1 + (0, 0, T.outward i)) (T.arc i)

/-- The closed curves of the components: the tents of the arcs and the closed components. -/
def closedCurve : Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim T.tent T.circle

/-- The closed curves are smooth. -/
theorem contDiff_closedCurve (κ : Fin a ⊕ Fin c) : ContDiff ℝ ∞ (T.closedCurve κ) := by
  rcases κ with i | j
  · have hW : ContDiff ℝ ∞ fun p : ℝ =>
        (1 - p) • T.arc i 0 + p • T.arc i 1 + ((0 : ℝ), (0 : ℝ), T.outward i) := by fun_prop
    exact contDiff_closeTo (n := ⊤) hW (T.arc_contDiff i)
  · exact T.circle_contDiff j

/-- The closed curves have period `1`. -/
theorem closedCurve_periodic (κ : Fin a ⊕ Fin c) : Periodic (T.closedCurve κ) 1 := by
  rcases κ with i | j
  · exact closeTo_periodic (fun p => (1 - p) • T.arc i 0 + p • T.arc i 1 + (0, 0, T.outward i))
      (T.arc i)
  · exact T.circle_periodic j

/-- An end of an arc is in the plane of the diagram. -/
theorem arc_end_snd_fst (i : Fin a) {e : ℝ} (he : e = 0 ∨ e = 1) : (T.arc i e).2.1 = 0 := by
  rcases he with rfl | rfl
  · exact (T.arc_zero_mem i).2.2.1
  · exact (T.arc_one_mem i).2.2.1

/-- On a face an arc is in the plane of the diagram. -/
theorem arc_snd_fst_of_face (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : (T.arc i t).2.2 = 0 ∨ (T.arc i t).2.2 = T.height) : (T.arc i t).2.1 = 0 :=
  T.arc_end_snd_fst i <| hz.elim (T.eq_zero_or_eq_one_of_arc_snd_snd_eq_zero i ht)
    (T.eq_zero_or_eq_one_of_arc_snd_snd_eq_height i ht)

variable {T}

/-- A point of a tent is a point of the arc inside the box, or lies outside in the plane of the
diagram, over the segment between the ends. -/
theorem tent_cases (hT : ∀ i, (T.arc i 0).2.2 = (T.arc i 1).2.2) (i : Fin a) (τ : ℝ) :
    (closeParam τ ∈ Ioo (0 : ℝ) 1 ∧ closeOffset τ = 0 ∧ T.tent i τ = T.arc i (closeParam τ)) ∨
      ∃ p ∈ Icc (0 : ℝ) 1, ∃ o ∈ Icc (0 : ℝ) 1, T.tent i τ =
        ((1 - p) * (T.arc i 0).1 + p * (T.arc i 1).1, 0, (T.arc i 0).2.2 + o * T.outward i) := by
  have hline : ∀ p : ℝ, (1 - p) • T.arc i 0 + p • T.arc i 1 =
      ((1 - p) * (T.arc i 0).1 + p * (T.arc i 1).1, 0, (T.arc i 0).2.2) := fun p => by
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · simp [T.arc_end_snd_fst i (Or.inl rfl), T.arc_end_snd_fst i (Or.inr rfl)]
    · simp [← hT i]; ring
  have hend : closeParam τ = 0 ∨ closeParam τ = 1 →
      T.arc i (closeParam τ) = (1 - closeParam τ) • T.arc i 0 + closeParam τ • T.arc i 1 := by
    rintro (h | h) <;> simp [h]
  rcases eq_zero_or_eq_one_or_mem_Ioo (closeParam_mem_Icc τ) with h | h | h
  rotate_left 2
  · rcases eq_or_ne (closeOffset τ) 0 with h0 | h0
    · exact Or.inl ⟨h, h0, by simp [tent, closeTo, h0]⟩
    · obtain h1 | h1 | h1 := (closeOffset_or_closeParam τ).resolve_left h0
      · refine Or.inr ⟨_, closeParam_mem_Icc τ, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        rw [tent, closeTo, h1, one_smul, add_sub_cancel, hline]
        simp
      · exact absurd h1 h.1.ne'
      · exact absurd h1 h.2.ne
  all_goals
    refine Or.inr ⟨_, closeParam_mem_Icc τ, closeOffset τ, closeOffset_mem_Icc τ, ?_⟩
    simp only [tent, closeTo]
    rw [hend (by simp [h]), hline]
    ext <;> simp

/-- A lifted point over the ends of an arc is not inside the levels of the box. -/
theorem outside_notMem_Ioo (i : Fin a) {o : ℝ} (ho : 0 ≤ o) :
    (T.arc i 0).2.2 + o * T.outward i ∉ Ioo (0 : ℝ) T.height := by
  intro h
  rcases (T.arc_zero_mem i).2.2.2 with h0 | h0
  · rw [outward, if_pos h0, h0] at h
    linarith [h.1]
  · rw [outward, if_neg (by rw [h0]; exact T.height_pos.ne'), h0] at h
    linarith [h.2]

/-- A point of a closed curve inside the levels of the box is a point of its component; the others
are in the plane of the diagram. -/
theorem closedCurve_cases (hT : ∀ i, (T.arc i 0).2.2 = (T.arc i 1).2.2) (κ : Fin a ⊕ Fin c)
    (τ : ℝ) :
    (∃ σ ∈ interior (familyDomain κ), T.closedCurve κ τ = T.comp κ σ) ∨
      (T.closedCurve κ τ).2.1 = 0 ∧ (T.closedCurve κ τ).2.2 ∉ Ioo (0 : ℝ) T.height := by
  rcases κ with i | j
  · rcases tent_cases hT i τ with ⟨h, -, e⟩ | ⟨p, -, o, ho, e⟩
    · exact Or.inl ⟨_, by rwa [show familyDomain (a := a) (c := c) (Sum.inl i) = Icc 0 1 from rfl,
        interior_Icc], e⟩
    · exact Or.inr (by rw [show T.closedCurve (Sum.inl i) τ = _ from e]
                       exact ⟨rfl, outside_notMem_Ioo i ho.1⟩)
  · exact Or.inl ⟨τ, by
      rw [show familyDomain (a := a) (c := c) (Sum.inr j) = univ from rfl, interior_univ]
      exact mem_univ τ, rfl⟩

/-- The height of an inner point of a component is inside the levels of the box. -/
theorem comp_height_mem_Ioo {κ : Fin a ⊕ Fin c} {σ : ℝ} (hσ : σ ∈ interior (familyDomain κ)) :
    (T.comp κ σ).2.2 ∈ Ioo (0 : ℝ) T.height := by
  rcases κ with i | j
  · rw [show familyDomain (a := a) (c := c) (Sum.inl i) = Icc 0 1 from rfl, interior_Icc] at hσ
    exact ⟨(T.arc_mem_openBox i σ hσ).2.2.2.2.1, (T.arc_mem_openBox i σ hσ).2.2.2.2.2⟩
  · exact T.circle_snd_snd_mem_Ioo j σ

/-- **The closed curves are disjoint.** -/
theorem closedCurve_ne (hT : T.HasPairedEnds) {κ κ' : Fin a ⊕ Fin c} (hκ : κ ≠ κ') (s t : ℝ) :
    T.closedCurve κ s ≠ T.closedCurve κ' t := by
  intro he
  rcases closedCurve_cases hT.1 κ s with ⟨σ, hσ, e⟩ | h <;>
    rcases closedCurve_cases hT.1 κ' t with ⟨σ', hσ', e'⟩ | h'
  · exact hκ (T.exists_period_of_comp_eq (interior_subset hσ) (interior_subset hσ')
      (e.symm.trans (he.trans e'))).1
  · exact h'.2 (by rw [← he, e]; exact comp_height_mem_Ioo hσ)
  · exact h.2 (by rw [he, e']; exact comp_height_mem_Ioo hσ')
  · rcases κ with i | i
    swap
    · exact h.2 (T.circle_snd_snd_mem_Ioo i s)
    rcases κ' with j | j
    swap
    · exact h'.2 (T.circle_snd_snd_mem_Ioo j t)
    have key : ∀ (i : Fin a) (s : ℝ), (T.tent i s).2.2 ∉ Ioo (0 : ℝ) T.height →
        ∃ p ∈ Icc (0 : ℝ) 1, ∃ o ∈ Icc (0 : ℝ) 1, T.tent i s =
          ((1 - p) * (T.arc i 0).1 + p * (T.arc i 1).1, 0, (T.arc i 0).2.2 + o * T.outward i) :=
      fun i s hn => (tent_cases hT.1 i s).resolve_left fun ⟨hm, _, e⟩ => hn (e ▸
        ⟨(T.arc_mem_openBox i _ hm).2.2.2.2.1, (T.arc_mem_openBox i _ hm).2.2.2.2.2⟩)
    obtain ⟨p, hp, o, ho, ep⟩ := key i s h.2
    obtain ⟨q, hq, o', ho', eq'⟩ := key j t h'.2
    have he' : T.tent i s = T.tent j t := he
    rw [ep, eq'] at he'
    simp only [Prod.mk.injEq, true_and] at he'
    refine hT.2 i j (fun e => hκ (e ▸ rfl)) ?_ p hp q hq he'.1
    have hh := T.height_pos
    rcases (T.arc_zero_mem i).2.2.2 with h0 | h0 <;> rcases (T.arc_zero_mem j).2.2.2 with h1 | h1
    · rw [h0, h1]
    · simp only [outward, h0, h1, if_pos, hh.ne', if_false] at he'
      linarith [he'.2, ho.1, ho'.1]
    · simp only [outward, h0, h1, if_pos, hh.ne', if_false] at he'
      linarith [he'.2, ho.1, ho'.1]
    · rw [h0, h1]

/-- An inner point of a component is on its closed curve once a period, the curve passing it with
a positive multiple of the velocity. -/
theorem exists_time (hT : ∀ i, (T.arc i 0).2.2 = (T.arc i 1).2.2) {κ : Fin a ⊕ Fin c} {σ : ℝ}
    (hσ : σ ∈ interior (familyDomain κ)) :
    ∃ τ d : ℝ, 0 < d ∧ T.closedCurve κ τ = T.comp κ σ ∧
      deriv (T.closedCurve κ) τ = d • deriv (T.comp κ) σ ∧
      ∀ τ', T.closedCurve κ τ' = T.comp κ σ → ∃ n : ℤ, τ' = τ + n := by
  rcases κ with i | j
  · have hσ' : σ ∈ Ioo (0 : ℝ) 1 := by
      rwa [show familyDomain (a := a) (c := c) (Sum.inl i) = Icc 0 1 from rfl, interior_Icc] at hσ
    obtain ⟨τ, -, hτ, ⟨d, hd, hder, -⟩, h0, -, huniq⟩ := exists_closeParam_eq hσ'
    refine ⟨τ, d, hd, ?_, ?_, fun τ' he => ?_⟩
    · simp [closedCurve, tent, closeTo, hτ, h0.self_of_nhds, comp]
    · have hev : T.tent i =ᶠ[𝓝 τ] fun t => T.arc i (closeParam t) :=
        h0.mono fun t ht => by simp [tent, closeTo, ht]
      exact (hev.deriv_eq).trans
        ((hτ ▸ ((T.arc_contDiff i).differentiable (by simp) σ).hasDerivAt :
          HasDerivAt (T.arc i) (deriv (T.arc i) σ) (closeParam τ)).scomp τ hder).deriv
    · rcases tent_cases hT i τ' with ⟨hp, ho, e⟩ | ⟨p, -, o, hoo, e⟩
      · obtain ⟨-, hpσ⟩ :=
          T.arc_injective i i _ (Ioo_subset_Icc_self hp) _ (Ioo_subset_Icc_self hσ')
          (e.symm.trans he)
        obtain ⟨m, hm⟩ := huniq τ' hpσ
        rcases hm with ⟨hm, -⟩ | ⟨-, hm⟩
        · exact ⟨m, hm⟩
        · simp [ho] at hm
      · exact absurd (comp_height_mem_Ioo (T := T) hσ) (by
          rw [← he, show T.closedCurve (Sum.inl i) τ' = _ from e]
          exact outside_notMem_Ioo i hoo.1)
  · refine ⟨σ, 1, one_pos, rfl, (one_smul ℝ _).symm, fun τ' he => ?_⟩
    obtain ⟨-, n, hn⟩ := T.circle_eq_imp he
    exact ⟨n, by linarith⟩

/-- An arc lies on its tent. -/
theorem exists_tent_eq (hT : ∀ i, (T.arc i 0).2.2 = (T.arc i 1).2.2) (i : Fin a) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) : ∃ τ, T.tent i τ = T.arc i p := by
  rcases eq_zero_or_eq_one_or_mem_Ioo hp with rfl | rfl | h
  · refine ⟨-(1 / 8), ?_⟩
    rw [tent, closeTo, closeParam_neg_eighth,
      closeOffset_eq_zero_of_abs_le (by norm_num : |(-(1 / 8) : ℝ)| ≤ 1 / 8), zero_smul, add_zero]
  · refine ⟨1 / 8, ?_⟩
    rw [tent, closeTo, closeParam_eighth,
      closeOffset_eq_zero_of_abs_le (by norm_num : |(1 / 8 : ℝ)| ≤ 1 / 8), zero_smul, add_zero]
  · obtain ⟨τ, -, -, e, -⟩ := exists_time hT (κ := Sum.inl i)
      (by rwa [show familyDomain (a := a) (c := c) (Sum.inl i) = Icc 0 1 from rfl, interior_Icc])
    exact ⟨τ, e⟩

/-- **Behind or in front of the diagram, or outside the box.** A closed curve which misses the
tent of an arc, has `σ y < 1` and is inside the levels of the box where `σ y > 0` links the tent
as it links the arc closed up by its translate on that side. -/
theorem gaussLinking_closeUp_eq_tent (hT : ∀ i, (T.arc i 0).2.2 = (T.arc i 1).2.2) (i : Fin a)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {β : ℝ → ℝ × ℝ × ℝ} (hβ : ContDiff ℝ 2 β)
    (hper : Periodic β 1) (hy : ∀ s, σ * (β s).2.1 < 1)
    (hside : ∀ s, 0 < σ * (β s).2.1 → (β s).2.2 ∈ Ioo (0 : ℝ) T.height)
    (hne : ∀ τ s, T.tent i τ ≠ β s) :
    gaussLinking 1 (closeUp (3 * σ) (T.arc i)) β = gaussLinking 1 (T.tent i) β := by
  refine gaussLinking_closeUp_eq_closeTo hσ (contDiff_infty.1 (T.arc_contDiff i) 2) hβ hper
    (fun p hp => ?_) (fun e he => by rw [T.arc_end_snd_fst i he, mul_zero])
    (fun e he => by rcases he with rfl | rfl; exacts [rfl, (hT i).symm]) hy (fun s hs => ?_)
    (fun p hp s e => ?_) fun s t => hne t s
  · rcases eq_zero_or_eq_one_or_mem_Ioo hp with rfl | rfl | h
    · simp [T.arc_end_snd_fst i (Or.inl rfl)]
    · simp [T.arc_end_snd_fst i (Or.inr rfl)]
    · have := T.arc_mem_openBox i p h
      exact abs_lt.2 ⟨by linarith [this.2.2.1], by linarith [this.2.2.2.1]⟩
  · have hm := hside s hs
    rcases (T.arc_zero_mem i).2.2.2 with h0 | h0
    · rw [outward, if_pos h0, h0]
      exact ⟨by linarith [hm.1], hm.1.ne'⟩
    · rw [outward, if_neg (by rw [h0]; exact T.height_pos.ne'), h0]
      exact ⟨by linarith [hm.2], hm.2.ne⟩
  · obtain ⟨τ, hτ⟩ := exists_tent_eq hT i hp
    exact hne τ s (hτ.trans e)

end TangleB
