import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.CircleGap
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Regular
import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Other.Proofs.Knot.Diagram.PlaneMoves
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Two times of a moving link that differ over a disc

At both times the closed disc is met in the same windows of the circles, disjoint and shorter than
a turn, and outside them the link is at rest. Then the crossings off the disc are the same at both
times, and a slightly larger open disc has every one of them, and the strands just beyond each
window, off its closure.

## Main definitions

* `Canon.OnWindow`: a parameter lies in a window of a circle.
* `Canon.CurveFamily.IsChangedOver`: the two times differ over the disc in the windows.
* `Canon.CurveFamily.IsOuterList`, `Canon.CurveFamily.IsInnerList`: lists of the crossings off
  and in the windows.

## Main results

* `Canon.CurveFamily.IsChangedOver.exists_outerList`.
* `Canon.CurveFamily.IsChangedOver.isCrossingList_sum`.
* `Canon.CurveFamily.IsChangedOver.exists_disc`.
* `Canon.CurveFamily.IsInnerList.circleGap_lt`, `Canon.CurveFamily.IsInnerList.exists_exit`.
-/

noncomputable section

open Set Function Filter
open scoped Topology

namespace Canon

/-- The parameter `p` lies in the window `A`: on its component and, up to whole turns, between
its ends. -/
def OnWindow {n : ℕ} (A : Fin n × ℝ × ℝ) (p : Fin n × ℝ) : Prop :=
  p.1 = A.1 ∧ ∃ k : ℤ, p.2 + k ∈ Icc A.2.1 A.2.2

variable {n : ℕ} {A : Fin n × ℝ × ℝ}

/-- Being in a window does not depend on whole turns. -/
theorem OnWindow.congr {p q : Fin n × ℝ} (h : OnWindow A p) (hs : SameParam p q) :
    OnWindow A q := by
  obtain ⟨h₁, k, hk⟩ := h
  obtain ⟨hc, l, hl⟩ := hs
  refine ⟨hc ▸ h₁, k - l, ?_⟩
  rw [hl]
  push_cast
  rwa [show p.2 + l + (k - l) = p.2 + k by ring]

/-- A parameter between the ends lies in the window. -/
theorem onWindow_of_mem {t : ℝ} (h : t ∈ Icc A.2.1 A.2.2) : OnWindow A (A.1, t) :=
  ⟨rfl, 0, by simpa using h⟩

/-- The parameters of a component in a window form a closed set. -/
theorem isClosed_setOf_onWindow (A : Fin n × ℝ × ℝ) (i : Fin n) :
    IsClosed {t : ℝ | OnWindow A (i, t)} := by
  by_cases hi : i = A.1
  · have heq : {t : ℝ | OnWindow A (i, t)} =
        ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' (((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc A.2.1 A.2.2) := by
      ext t
      simp only [OnWindow, hi, true_and, mem_ofPred_eq, mem_preimage, mem_image,
        QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨t + k, hk, k, by ring⟩
      · rintro ⟨v, hv, k, hk⟩
        exact ⟨k, by rwa [show t + k = v by linarith]⟩
    rw [heq]
    exact ((isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed).preimage
      (AddCircle.continuous_mk' 1)
  · simp [OnWindow, hi]

/-- Two parameters of a window shorter than a turn that differ by whole turns are equal. -/
theorem eq_of_mem_Icc_of_eq_add_int {a b s t : ℝ} (hab : b < a + 1) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) {k : ℤ} (hk : t = s + k) : s = t := by
  have hlo : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs.2, ht.1]
  have hhi : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
  rw [Int.cast_lt] at hlo hhi
  obtain rfl : k = 0 := by omega
  simpa using hk.symm

namespace CurveFamily

/-- The moving link differs at the times `σ` and `τ` only over the closed disc of centre `c` and
radius `r`, which it meets at both in the windows `A`, disjoint and shorter than a turn. -/
structure IsChangedOver (F : CurveFamily) (σ τ : ℝ) (c : ℝ × ℝ) (r : ℝ) {ι : Type*}
    (A : ι → Fin F.numComponents × ℝ × ℝ) : Prop where
  le : ∀ m, (A m).2.1 ≤ (A m).2.2
  lt_add_one : ∀ m, (A m).2.2 < (A m).2.1 + 1
  eq_of_onWindow : ∀ m m' p, OnWindow (A m) p → OnWindow (A m') p → m = m'
  mem_left : ∀ p, F.plane p.1 (σ, p.2) ∈ roundDisc c r ↔ ∃ m, OnWindow (A m) p
  mem_right : ∀ p, F.plane p.1 (τ, p.2) ∈ roundDisc c r ↔ ∃ m, OnWindow (A m) p
  plane_eq : ∀ p, (∀ m, ¬ OnWindow (A m) p) → F.plane p.1 (τ, p.2) = F.plane p.1 (σ, p.2)
  height_eq : ∀ p, (∀ m, ¬ OnWindow (A m) p) → F.height p.1 (τ, p.2) = F.height p.1 (σ, p.2)

/-- The list `P` is one of the crossings at the time `ρ` that are off the windows. -/
structure IsOuterList (F : CurveFamily) (ρ : ℝ) {ι : Type*}
    (A : ι → Fin F.numComponents × ℝ × ℝ) {C : Type*}
    (P : C × Bool → Fin F.numComponents × ℝ) : Prop where
  meet : ∀ c, F.plane (P (c, true)).1 (ρ, (P (c, true)).2) =
    F.plane (P (c, false)).1 (ρ, (P (c, false)).2)
  height_lt : ∀ c, F.height (P (c, false)).1 (ρ, (P (c, false)).2) <
    F.height (P (c, true)).1 (ρ, (P (c, true)).2)
  off : ∀ x m, ¬ OnWindow (A m) (P x)
  eq_of_sameParam : ∀ x y, SameParam (P x) (P y) → x = y
  exists_of_meet : ∀ p q, (∀ m, ¬ OnWindow (A m) p) → F.IsMeeting ρ p q →
    F.height q.1 (ρ, q.2) < F.height p.1 (ρ, p.2) →
      ∃ c, SameParam (P (c, true)) p ∧ SameParam (P (c, false)) q

/-- The list `R` is one of the crossings at the time `ρ` in the windows, the visit `x` lying in
the window `arc x`. -/
structure IsInnerList (F : CurveFamily) (ρ : ℝ) {ι : Type*}
    (A : ι → Fin F.numComponents × ℝ × ℝ) {N : Type*} (arc : N × Bool → ι)
    (R : N × Bool → Fin F.numComponents × ℝ) : Prop where
  comp : ∀ x, (R x).1 = (A (arc x)).1
  mem : ∀ x, (R x).2 ∈ Icc (A (arc x)).2.1 (A (arc x)).2.2
  meet : ∀ k, F.plane (R (k, true)).1 (ρ, (R (k, true)).2) =
    F.plane (R (k, false)).1 (ρ, (R (k, false)).2)
  height_lt : ∀ k, F.height (R (k, false)).1 (ρ, (R (k, false)).2) <
    F.height (R (k, true)).1 (ρ, (R (k, true)).2)
  eq_of_eq : ∀ x y, arc x = arc y → (R x).2 = (R y).2 → x = y
  exists_of_meet : ∀ p q m, OnWindow (A m) p → F.IsMeeting ρ p q →
    F.height q.1 (ρ, q.2) < F.height p.1 (ρ, p.2) →
      ∃ k, SameParam (R (k, true)) p ∧ SameParam (R (k, false)) q

variable {F : CurveFamily} {σ τ ρ : ℝ} {c : ℝ × ℝ} {r : ℝ} {ι : Type*}
  {A : ι → Fin F.numComponents × ℝ × ℝ} {C N : Type*} {P : C × Bool → Fin F.numComponents × ℝ}
  {arc : N × Bool → ι} {R : N × Bool → Fin F.numComponents × ℝ}

/-- The outer crossings and the inner ones, as one list. -/
def listSum (P : C × Bool → Fin F.numComponents × ℝ) (R : N × Bool → Fin F.numComponents × ℝ)
    (x : (C ⊕ N) × Bool) : Fin F.numComponents × ℝ :=
  x.1.elim (fun c => P (c, x.2)) fun k => R (k, x.2)

/-- An inner visit lies in its window. -/
theorem IsInnerList.onWindow (hR : F.IsInnerList ρ A arc R) (x : N × Bool) :
    OnWindow (A (arc x)) (R x) :=
  (onWindow_of_mem (hR.mem x)).congr ⟨(hR.comp x).symm, 0, by simp⟩

namespace IsChangedOver

variable (h : F.IsChangedOver σ τ c r A)
include h

/-- The two times may be exchanged. -/
theorem symm : F.IsChangedOver τ σ c r A :=
  ⟨h.le, h.lt_add_one, h.eq_of_onWindow, h.mem_right, h.mem_left,
    fun p hp => (h.plane_eq p hp).symm, fun p hp => (h.height_eq p hp).symm⟩

/-- Off the windows the velocities of the projections are the same. -/
theorem partialParam_eq {p : Fin F.numComponents × ℝ} (hp : ∀ m, ¬ OnWindow (A m) p) :
    partialParam (F.plane p.1) (τ, p.2) = partialParam (F.plane p.1) (σ, p.2) := by
  have hopen : IsOpen {t | F.plane p.1 (σ, t) ∉ roundDisc c r} :=
    (isClosed_le (by fun_prop) continuous_const).isOpen_compl.preimage
      ((F.contDiff_plane p.1).continuous.comp (continuous_const.prodMk continuous_id))
  have hmem : p.2 ∈ {t | F.plane p.1 (σ, t) ∉ roundDisc c r} := fun hin =>
    ((h.mem_left p).1 hin).elim hp
  refine (F.hasDerivAt_plane p.1 τ p.2).unique
    ((F.hasDerivAt_plane p.1 σ p.2).congr_of_eventuallyEq ?_)
  filter_upwards [hopen.mem_nhds hmem] with t ht
  exact h.plane_eq (p.1, t) fun m hm => ht ((h.mem_left (p.1, t)).2 ⟨m, hm⟩)

/-- A point over a crossing off the windows is off the disc. -/
theorem plane_notMem {p : Fin F.numComponents × ℝ} (hp : ∀ m, ¬ OnWindow (A m) p) :
    F.plane p.1 (σ, p.2) ∉ roundDisc c r := fun hin =>
  ((h.mem_left p).1 hin).elim hp

/-- The crossings off the windows are the same at both times. -/
theorem outerList_right (hP : F.IsOuterList σ A P) : F.IsOuterList τ A P where
  meet c := by
    rw [h.plane_eq _ (hP.off _), h.plane_eq _ (hP.off _)]
    exact hP.meet c
  height_lt c := by
    rw [h.height_eq _ (hP.off _), h.height_eq _ (hP.off _)]
    exact hP.height_lt c
  off := hP.off
  eq_of_sameParam := hP.eq_of_sameParam
  exists_of_meet p q hp hm hz := by
    have hq : ∀ m, ¬ OnWindow (A m) q := fun m hm' =>
      h.symm.plane_notMem hp (hm.1 ▸ (h.mem_right q).2 ⟨m, hm'⟩)
    rw [h.height_eq p hp, h.height_eq q hq] at hz
    refine hP.exists_of_meet p q hp ⟨?_, hm.2⟩ hz
    rw [← h.plane_eq p hp, ← h.plane_eq q hq]
    exact hm.1

/-- Off the windows the signs of the crossings are the same. -/
theorem cross_eq {p q : Fin F.numComponents × ℝ} (hp : ∀ m, ¬ OnWindow (A m) p)
    (hq : ∀ m, ¬ OnWindow (A m) q) : F.cross τ p q = F.cross σ p q := by
  rw [cross, cross, h.partialParam_eq hp, h.partialParam_eq hq]

/-- A link with a list of crossings has one of those off the windows. -/
theorem exists_outerList {hσ : σ ∈ Icc (0 : ℝ) 1} {C₀ : Type} [Finite C₀]
    {S : C₀ × Bool → Fin F.numComponents × ℝ} (hS : (F.link hσ).IsCrossingList S) :
    ∃ (C : Type) (_ : Fintype C) (P : C × Bool → Fin F.numComponents × ℝ),
      F.IsOuterList σ A P := by
  classical
  have hmeet : ∀ c, F.plane (S (c, true)).1 (σ, (S (c, true)).2) =
      F.plane (S (c, false)).1 (σ, (S (c, false)).2) := fun c =>
    (link_shadow_eq_iff hσ _ _).1 (hS.shadow_eq c)
  refine ⟨{c : C₀ // ∀ m, ¬ OnWindow (A m) (S (c, true))}, Fintype.ofFinite _,
    fun x => S (x.1.1, x.2), fun c => hmeet c.1,
    fun c => (link_height_lt_iff hσ _ _).1 (hS.height_lt c.1), ?_, ?_, ?_⟩
  · rintro ⟨c, _ | _⟩ m hm
    · exact h.plane_notMem c.2 ((hmeet c.1).symm ▸ (h.mem_left _).2 ⟨m, hm⟩)
    · exact c.2 m hm
  · intro x y hxy
    have e := hS.eq_of_sameParam _ _ hxy
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  · intro p q hp hm hz
    obtain ⟨c, hc⟩ := hS.exists_of_meet p q ((link_shadow_eq_iff hσ p q).2 hm.1)
      ((link_height_lt_iff hσ q p).2 hz)
    exact ⟨⟨c, fun m hm' => hp m (hm'.congr hc.1)⟩, hc⟩

/-- The crossings off and in the windows together are all crossings. -/
theorem isCrossingList_sum (hσ : σ ∈ Icc (0 : ℝ) 1) (hP : F.IsOuterList σ A P)
    (hR : F.IsInnerList σ A arc R) : (F.link hσ).IsCrossingList (listSum P R) := by
  refine CurveFamily.isCrossingList hσ ?_ ?_ ?_ fun p q hm hz => ?_
  · rintro (c | k)
    exacts [hP.meet c, hR.meet k]
  · rintro (c | k)
    exacts [hP.height_lt c, hR.height_lt k]
  · rintro ⟨c | k, β⟩ ⟨c' | k', β'⟩ hxy
    · cases hP.eq_of_sameParam (c, β) (c', β') hxy
      rfl
    · exact absurd ((hR.onWindow (k', β')).congr hxy.symm) (hP.off (c, β) _)
    · exact absurd ((hR.onWindow (k, β)).congr hxy) (hP.off (c', β') _)
    · change SameParam (R (k, β)) (R (k', β')) at hxy
      have harc := h.eq_of_onWindow _ _ _ ((hR.onWindow (k, β)).congr hxy) (hR.onWindow (k', β'))
      have hmem := hR.mem (k, β)
      rw [harc] at hmem
      obtain ⟨-, l, hl⟩ := hxy
      cases hR.eq_of_eq (k, β) (k', β') harc
        (eq_of_mem_Icc_of_eq_add_int (h.lt_add_one _) hmem (hR.mem (k', β')) hl)
      rfl
  · by_cases hp : ∃ m, OnWindow (A m) p
    · obtain ⟨m, hm'⟩ := hp
      obtain ⟨k, hk⟩ := hR.exists_of_meet p q m hm' hm hz
      exact ⟨.inr k, hk⟩
    · obtain ⟨c, hc⟩ := hP.exists_of_meet p q (not_exists.1 hp) hm hz
      exact ⟨.inl c, hc⟩

/-- A slightly larger open disc has the crossings off the windows, and the strands just beyond
the windows, off its closure. Outside it the link is at rest, and no component lies over it. -/
theorem exists_disc [Finite ι] [Finite C] (hσ : σ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hP : F.IsOuterList σ A P) :
    ∃ r' ε, 0 < ε ∧ roundDisc c r ⊆ openRoundDisc c r' ∧
      (∀ x, F.plane (P x).1 (σ, (P x).2) ∉ closure (openRoundDisc c r')) ∧
      (∀ m, ∀ t, t = (A m).2.1 - ε ∨ t = (A m).2.2 + ε →
        F.plane (A m).1 (σ, t) ∉ closure (openRoundDisc c r') ∧
          F.plane (A m).1 (τ, t) ∉ closure (openRoundDisc c r')) ∧
      (∀ m, (A m).2.2 + ε < (A m).2.1 + 1 ∧ ∀ δ ∈ Ioc 0 ε, ∀ m',
        ¬ OnWindow (A m') ((A m).1, (A m).2.1 - δ) ∧
          ¬ OnWindow (A m') ((A m).1, (A m).2.2 + δ)) ∧
      (F.link hσ).image \ cylinderOver (openRoundDisc c r') =
        (F.link hτ).image \ cylinderOver (openRoundDisc c r') ∧
      ∀ i, ∃ t, (F.link hσ).shadow i t ∉ closure (openRoundDisc c r') ∧
        (F.link hτ).shadow i t ∉ closure (openRoundDisc c r') ∧
          (F.link hσ).curve i t = (F.link hτ).curve i t := by
  -- the windows leave room on either side
  have hside : ∀ m, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (A m).2.2 + ε < (A m).2.1 + 1 ∧ ∀ m',
      ¬ OnWindow (A m') ((A m).1, (A m).2.1 - ε) ∧
        ¬ OnWindow (A m') ((A m).1, (A m).2.2 + ε) := fun m => by
    have hroom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (A m).2.2 + ε < (A m).2.1 + 1 :=
      (((continuous_const.add continuous_id).tendsto' 0 _ (add_zero _)).eventually
        (eventually_lt_nhds (h.lt_add_one m))).filter_mono nhdsWithin_le_nhds
    refine hroom.and (eventually_all.2 fun m' => ?_)
    by_cases he : m' = m
    · subst he
      filter_upwards [hroom, (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε)] with ε h₁ h₂
      rw [mem_Ioi] at h₂
      constructor <;> rintro ⟨-, k, hk⟩ <;>
      · simp only [mem_Icc] at hk
        have hlo : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hk.1, hk.2, h.le m']
        have hhi : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hk.1, hk.2, h.le m']
        rw [Int.cast_lt] at hlo hhi
        obtain rfl : k = 0 := by omega
        simp at hk
        linarith [hk.1, hk.2]
    · have hoff : ∀ t ∈ Icc (A m).2.1 (A m).2.2, ¬ OnWindow (A m') ((A m).1, t) := fun t ht hm' =>
        he (h.eq_of_onWindow _ _ _ hm' (onWindow_of_mem ht))
      have hev : ∀ t ∈ Icc (A m).2.1 (A m).2.2, ∀ (f : ℝ → ℝ), Continuous f → f 0 = t →
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬ OnWindow (A m') ((A m).1, f ε) := fun t ht f hf hf0 =>
        ((hf.tendsto' 0 t hf0).eventually
          ((isClosed_setOf_onWindow (A m') (A m).1).isOpen_compl.mem_nhds (hoff t ht))).filter_mono
            nhdsWithin_le_nhds
      exact (hev _ (left_mem_Icc.2 (h.le m)) _ (continuous_const.sub continuous_id)
          (sub_zero _)).and
        (hev _ (right_mem_Icc.2 (h.le m)) _ (continuous_const.add continuous_id) (add_zero _))
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.1 (eventually_all.2 hside)
  set ε := ε₀ / 2 with hεdef
  have hε : 0 < ε := half_pos hε₀
  have hfree : ∀ δ ∈ Ioc (0 : ℝ) ε, ∀ m, (A m).2.2 + δ < (A m).2.1 + 1 ∧ ∀ m',
      ¬ OnWindow (A m') ((A m).1, (A m).2.1 - δ) ∧
        ¬ OnWindow (A m') ((A m).1, (A m).2.2 + δ) := fun δ hδ => hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ.1]
    linarith [hδ.2], hδ.1⟩
  -- the radius
  let q : ℝ × ℝ → ℝ := fun y => (y.1 - c.1) ^ 2 + (y.2 - c.2) ^ 2
  let pts : (C × Bool) ⊕ (ι × Bool) ⊕ {i // ∀ m, (A m).1 ≠ i} → ℝ × ℝ := Sum.elim
    (fun x => F.plane (P x).1 (σ, (P x).2)) (Sum.elim
      (fun y => F.plane (A y.1).1 (σ, if y.2 then (A y.1).2.1 - ε else (A y.1).2.2 + ε))
      fun i => F.plane i.1 (σ, 0))
  have hpts : ∀ z, r ^ 2 < q (pts z) := fun z => not_le.1 (show pts z ∉ roundDisc c r by
    rcases z with x | ⟨m, _ | _⟩ | ⟨i, hi⟩
    · exact h.plane_notMem (p := P x) (hP.off x)
    · exact h.plane_notMem (p := ((A m).1, (A m).2.2 + ε)) fun m' =>
        ((hfree ε ⟨hε, le_rfl⟩ m).2 m').2
    · exact h.plane_notMem (p := ((A m).1, (A m).2.1 - ε)) fun m' =>
        ((hfree ε ⟨hε, le_rfl⟩ m).2 m').1
    · exact h.plane_notMem (p := (i, 0)) fun m hm => hi m hm.1.symm)
  obtain ⟨R', hR', hRpts⟩ : ∃ R', r ^ 2 < R' ∧ ∀ z, R' < q (pts z) :=
    ((eventually_nhdsWithin_of_forall (fun x (hx : x ∈ Ioi (r ^ 2)) => hx)).and
      (eventually_all.2 fun z => (eventually_lt_nhds (hpts z)).filter_mono
        nhdsWithin_le_nhds)).exists
  have hR0 : 0 ≤ R' := (sq_nonneg r).trans hR'.le
  refine ⟨Real.sqrt R', ε, hε, fun y hy => ?_, ?_⟩
  · show q y < Real.sqrt R' ^ 2
    rw [Real.sq_sqrt hR0]
    exact lt_of_le_of_lt hy hR'
  set U := openRoundDisc c (Real.sqrt R')
  have hcl : ∀ {y}, R' < q y → y ∉ closure U := fun {y} hy hin => by
    have hin' : q y ≤ Real.sqrt R' ^ 2 := closure_minimal
      (show U ⊆ roundDisc c (Real.sqrt R') from fun z hz => le_of_lt (α := ℝ) hz)
      (isClosed_le (by fun_prop) continuous_const) hin
    rw [Real.sq_sqrt hR0] at hin'
    exact hy.not_ge hin'
  have hend : ∀ m, ∀ t, t = (A m).2.1 - ε ∨ t = (A m).2.2 + ε →
      F.plane (A m).1 (σ, t) ∉ closure U ∧ F.plane (A m).1 (τ, t) ∉ closure U ∧
        ∀ m', ¬ OnWindow (A m') ((A m).1, t) := fun m t ht => by
    have hoff : ∀ m', ¬ OnWindow (A m') ((A m).1, t) := fun m' => by
      rcases ht with rfl | rfl
      exacts [((hfree ε ⟨hε, le_rfl⟩ m).2 m').1, ((hfree ε ⟨hε, le_rfl⟩ m).2 m').2]
    have hσU : F.plane (A m).1 (σ, t) ∉ closure U := hcl (by
      rcases ht with rfl | rfl
      exacts [hRpts (.inr (.inl (m, true))), hRpts (.inr (.inl (m, false)))])
    exact ⟨hσU, by rwa [h.plane_eq ((A m).1, t) hoff], hoff⟩
  refine ⟨fun x => hcl (hRpts (.inl x)), fun m t ht => ⟨(hend m t ht).1, (hend m t ht).2.1⟩,
    fun m => ⟨(hfree ε ⟨hε, le_rfl⟩ m).1, fun δ hδ m' => (hfree δ hδ m).2 m'⟩, ?_, fun i => ?_⟩
  · have hUK : roundDisc c r ⊆ U := fun y hy => by
      show q y < Real.sqrt R' ^ 2
      rw [Real.sq_sqrt hR0]
      exact lt_of_le_of_lt hy hR'
    have key : ∀ {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1),
        F.IsChangedOver α β c r A →
          (F.link hα).image \ cylinderOver U ⊆ (F.link hβ).image \ cylinderOver U := by
      rintro α β hα hβ h' x ⟨hx, hxU⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      refine ⟨mem_iUnion.2 ⟨i, t, ?_⟩, hxU⟩
      have hplane : F.plane i (α, t) ∉ U := fun hin => hxU (by
        show ((F.link hα).curve i t 0, (F.link hα).curve i t 1) ∈ U
        simpa [link] using hin)
      have hoff : ∀ m, ¬ OnWindow (A m) (i, t) := fun m hm =>
        hplane (hUK ((h'.mem_left (i, t)).2 ⟨m, hm⟩))
      simp only [link, h'.plane_eq (i, t) hoff, h'.height_eq (i, t) hoff]
    exact Subset.antisymm (key hσ hτ h) (key hτ hσ h.symm)
  · obtain ⟨t, htU, htoff⟩ : ∃ t, F.plane i (σ, t) ∉ closure U ∧
        ∀ m, ¬ OnWindow (A m) (i, t) := by
      by_cases hi : ∃ m, (A m).1 = i
      · obtain ⟨m, rfl⟩ := hi
        obtain ⟨h₁, -, h₃⟩ := hend m _ (.inl rfl)
        exact ⟨_, h₁, h₃⟩
      · have hi' : ∀ m, (A m).1 ≠ i := fun m hm => hi ⟨m, hm⟩
        exact ⟨0, hcl (hRpts (.inr (.inr ⟨i, hi'⟩))), fun m hm => hi' m hm.1.symm⟩
    refine ⟨t, ?_, ?_, ?_⟩
    · rwa [congrFun (link_shadow hσ i) t]
    · rw [congrFun (link_shadow hτ i) t, h.plane_eq (i, t) htoff]
      exact htU
    · simp only [link, h.plane_eq (i, t) htoff, h.height_eq (i, t) htoff]

end IsChangedOver

namespace IsInnerList

variable (h : F.IsChangedOver σ τ c r A) (hR : F.IsInnerList ρ A arc R)
include h hR

/-- From a visit to the other one of its window no further visit comes between. -/
theorem circleGap_lt (hoff : ∀ x m, ¬ OnWindow (A m) (P x)) {x y : N × Bool}
    (hxy : arc y = arc x) (honly : ∀ z, arc z = arc x → z = x ∨ z = y)
    (hlt : (R x).2 < (R y).2) (z : (C ⊕ N) × Bool) (hz : (listSum P R z).1 = (R x).1)
    (hne : z ≠ (.inr y.1, y.2)) :
    circleGap (R x).2 (R y).2 < circleGap (R x).2 (listSum P R z).2 := by
  have hm := hR.mem x
  have hm' := hR.mem y
  rw [hxy] at hm'
  refine circleGap_lt_of_eq_or_notMem le_rfl hlt le_rfl
    (by linarith [hm.1, hm'.2, h.lt_add_one (arc x)]) ?_
  have hwin : ∀ k : ℤ, (listSum P R z).2 + k ∈ Icc (R x).2 (R y).2 →
      OnWindow (A (arc x)) (listSum P R z) := fun k hk =>
    ⟨hz.trans (hR.comp x), k, hm.1.trans hk.1, hk.2.trans hm'.2⟩
  obtain ⟨d | w, β⟩ := z
  · exact .inr fun k hk => hoff (d, β) _ (hwin k hk)
  · by_cases hwx : (w, β) = x
    · subst hwx
      exact .inl rfl
    refine .inr fun k hk => ?_
    rcases honly (w, β) (h.eq_of_onWindow _ _ _ (hR.onWindow (w, β)) (hwin k hk)) with e | e
    · exact hwx e
    · exact hne (by rw [← e])

/-- Beyond a visit, away from the other one of its window, the strand leaves the larger disc
before any further visit. -/
theorem exists_exit {U : Set (ℝ × ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hend : ∀ m, ∀ t, t = (A m).2.1 - ε ∨ t = (A m).2.2 + ε →
      F.plane (A m).1 (ρ, t) ∉ closure U)
    (hfree : ∀ m, ∀ δ ∈ Ioc 0 ε, ∀ m', ¬ OnWindow (A m') ((A m).1, (A m).2.1 - δ) ∧
      ¬ OnWindow (A m') ((A m).1, (A m).2.2 + δ))
    {x y : N × Bool} (hxy : arc y = arc x) (honly : ∀ z, arc z = arc x → z = x ∨ z = y)
    (hne : x ≠ y) :
    ∃ w, 0 < (w - (R x).2) * ((R x).2 - (R y).2) ∧ F.plane (R x).1 (ρ, w) ∉ closure U ∧
      ∀ z, ∀ u ∈ uIoo (R x).2 w, ¬ SameParam (R z) ((R x).1, u) := by
  have hm := hR.mem x
  have hm' := hR.mem y
  rw [hxy] at hm'
  have hne2 : (R x).2 ≠ (R y).2 := fun e => hne (hR.eq_of_eq x y hxy.symm e)
  rw [hR.comp x]
  have hvisit : ∀ z, ∀ u, SameParam (R z) ((A (arc x)).1, u) →
      u ∈ Icc (A (arc x)).2.1 (A (arc x)).2.2 → u = (R x).2 ∨ u = (R y).2 := fun z u hzu hu => by
    have harc := h.eq_of_onWindow _ _ _ ((hR.onWindow z).congr hzu) (onWindow_of_mem hu)
    have hmz := hR.mem z
    rw [harc] at hmz
    obtain ⟨-, k, hk⟩ := hzu
    have := eq_of_mem_Icc_of_eq_add_int (h.lt_add_one _) hmz hu hk
    rcases honly z harc with rfl | rfl
    exacts [.inl this.symm, .inr this.symm]
  rcases lt_or_gt_of_ne hne2 with hlt | hlt
  · refine ⟨(A (arc x)).2.1 - ε, mul_pos_of_neg_of_neg
      (sub_neg.2 (sub_lt_iff_lt_add.2 (lt_add_of_le_of_pos hm.1 hε))) (sub_neg.2 hlt),
      hend _ _ (.inl rfl), fun z u hu hzu => ?_⟩
    rw [uIoo_of_gt (sub_lt_iff_lt_add.2 (lt_add_of_le_of_pos hm.1 hε))] at hu
    rcases lt_or_ge u (A (arc x)).2.1 with hua | hua
    · refine ((hfree (arc x) ((A (arc x)).2.1 - u) ⟨sub_pos.2 hua, sub_le_comm.1 hu.1.le⟩
        (arc z)).1)
        ?_
      rw [sub_sub_cancel]
      exact (hR.onWindow z).congr hzu
    · rcases hvisit z u hzu ⟨hua, hu.2.le.trans hm.2⟩ with e | e <;> linarith [hu.2]
  · refine ⟨(A (arc x)).2.2 + ε, mul_pos (sub_pos.2 (lt_add_of_le_of_pos hm.2 hε)) (sub_pos.2 hlt),
      hend _ _ (.inr rfl), fun z u hu hzu => ?_⟩
    rw [uIoo_of_lt (lt_add_of_le_of_pos hm.2 hε)] at hu
    rcases lt_or_ge (A (arc x)).2.2 u with hub | hub
    · refine ((hfree (arc x) (u - (A (arc x)).2.2) ⟨sub_pos.2 hub, sub_le_iff_le_add'.2 hu.2.le⟩
        (arc z)).2) ?_
      rw [add_sub_cancel]
      exact (hR.onWindow z).congr hzu
    · rcases hvisit z u hzu ⟨hm.1.trans hu.1.le, hub⟩ with e | e <;> linarith [hu.1]

end IsInnerList

end CurveFamily

end Canon
