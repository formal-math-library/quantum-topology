import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.CutTarget

/-!
# The components of a tangle cut by the levels of a stack

Let regular levels cut a tangle into windows that read the levels of a stack. The successor of a
point of a cut is the next point of a cut along its component, and every component meets a cut. So
the components are those of a diagram with these levels, and the diagram is the picture of the
tangle.

## Main results

* `FiniteTypeFoundations.DrawnTangle.IsCut.exists_next`: the successor is the next point.
* `FiniteTypeFoundations.DrawnTangle.IsCut.eq_of_next`: a function on the points that agrees on
  successors is constant along components.
* `FiniteTypeFoundations.DrawnTangle.IsCut.exists_draws`: the diagram of the tangle.
-/

noncomputable section

namespace FiniteTypeFoundations.DrawnTangle

open Set Filter TangleB
open Kontsevich (Level)
open scoped Topology

variable {a c : ℕ}

theorem isPreconnected_params (κ : Fin a ⊕ Fin c) :
    IsPreconnected (interior (familyDomain (a := a) (c := c) κ)) := by
  refine Set.OrdConnected.isPreconnected ?_
  rcases κ with i | j
  · rw [show familyDomain (a := a) (c := c) (Sum.inl i) = Icc (0 : ℝ) 1 from rfl, interior_Icc]
    exact ordConnected_Ioo
  · rw [show familyDomain (a := a) (c := c) (Sum.inr j) = univ from rfl, interior_univ]
    exact ordConnected_univ

/-- A value that is locally constant on the punctured neighbourhoods in a connected set of
parameters is one value. -/
theorem eq_of_eventually_eq {β : Type*} {S : Set ℝ} (hS : IsPreconnected S) (H : ℝ → β)
    (h : ∀ τ ∈ S, ∃ u, ∀ᶠ σ in 𝓝[≠] τ, H σ = u) {σ σ' : ℝ} (hσ : σ ∈ S) (hσ' : σ' ∈ S)
    {u u' : β} (hu : ∀ᶠ τ in 𝓝[≠] σ, H τ = u) (hu' : ∀ᶠ τ in 𝓝[≠] σ', H τ = u') : u = u' := by
  let _ : TopologicalSpace β := ⊥
  have : DiscreteTopology β := ⟨rfl⟩
  classical
  let G : ℝ → β := fun τ => if hτ : ∃ u, ∀ᶠ σ in 𝓝[≠] τ, H σ = u then hτ.choose else H τ
  have huniq : ∀ {τ u}, (∀ᶠ σ in 𝓝[≠] τ, H σ = u) → G τ = u := fun {τ u} hu => by
    have hex : ∃ u, ∀ᶠ σ in 𝓝[≠] τ, H σ = u := ⟨u, hu⟩
    obtain ⟨σ, h1, h2⟩ := (hex.choose_spec.and hu).exists
    simp only [G, dif_pos hex]
    exact h1.symm.trans h2
  rw [← huniq hu, ← huniq hu']
  refine hS.constant (fun τ hτ => ?_) hσ hσ'
  obtain ⟨v, hv⟩ := h τ hτ
  have hev : ∀ᶠ σ in 𝓝 τ, G σ = G τ := by
    rw [huniq hv]
    refine eventually_nhds_iff.2 ?_
    obtain ⟨U, hU, hUo, hτU⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hv)
    refine ⟨U, fun σ hσU => ?_, hUo, hτU⟩
    rcases eq_or_ne σ τ with rfl | hne
    · exact huniq hv
    · refine huniq (mem_nhdsWithin_of_mem_nhds ?_)
      filter_upwards [hUo.mem_nhds hσU, isOpen_ne.mem_nhds hne] with r hr hr' using hU r hr hr'
  have hev' : G =ᶠ[𝓝 τ] fun _ => G τ := hev
  exact (continuousAt_const.congr hev'.symm).continuousWithinAt

namespace IsCut

variable {T : TangleB a c} {t b : NonAssocWord Bool} {ls : List Level} {z : ℕ → ℝ}
  (hC : IsCut T t b ls z)

include hC

/-- A function on the points that agrees on successors has one value on the points of a cut along
one component. -/
theorem eq_of_next {β : Type*} (F : ℕ × ℕ → β)
    (hF : ∀ s ∈ QTangle.points t ls, ∀ u, QTangle.next? t ls s = some u → F u = F s)
    {κ : Fin a ⊕ Fin c} {σ σ' : ℝ} {j j' : ℕ}
    (hσ : σ ∈ interior (familyDomain (a := a) (c := c) κ)) (hj : j ≤ ls.length)
    (hz : (T.comp κ σ).2.2 = z j)
    (hσ' : σ' ∈ interior (familyDomain (a := a) (c := c) κ)) (hj' : j' ≤ ls.length)
    (hz' : (T.comp κ σ').2.2 = z j') : F (j, place T κ σ) = F (j', place T κ σ') := by
  have cut : ∀ {τ : ℝ} {j : ℕ}, τ ∈ interior (familyDomain (a := a) (c := c) κ) →
      j ≤ ls.length → (T.comp κ τ).2.2 = z j →
      ∀ᶠ r in 𝓝[≠] τ, F (hC.target κ r) = F (j, place T κ τ) := by
    intro τ j hτ hj hz
    obtain ⟨hbef, haft⟩ := hC.eventually_target_cut hj hτ hz
    rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    refine ⟨hbef.mono fun r hr => by rw [hr], haft.mono fun r hr => ?_⟩
    rw [hr]
    cases hn : QTangle.next? t ls (j, place T κ τ) with
    | none => rfl
    | some u => exact hF _ (hC.isUp_cut hj hτ hz).1 u hn
  refine eq_of_eventually_eq (isPreconnected_params κ) (fun r => F (hC.target κ r))
    (fun τ hτ => ?_) hσ hσ' (cut hσ hj hz) (cut hσ' hj' hz')
  by_cases hy : ∀ i ≤ ls.length, (T.comp κ τ).2.2 ≠ z i
  · obtain ⟨u, hu⟩ := hC.eventually_target hτ hy
    exact ⟨F u, hu.mono fun r hr => congrArg F hr⟩
  · push Not at hy
    obtain ⟨i, hi, hi'⟩ := hy
    exact ⟨_, cut hτ hi hi'⟩

omit hC in
/-- The parameters on the cuts in a compact interval are a compact set. -/
theorem isCompact_hits (T : TangleB a c) (κ : Fin a ⊕ Fin c) (n : ℕ) (z : ℕ → ℝ) (p q : ℝ) :
    IsCompact {τ ∈ Icc p q | ∃ i ≤ n, (T.comp κ τ).2.2 = z i} := by
  refine isCompact_Icc.inter_right (t := {τ | ∃ i ≤ n, (T.comp κ τ).2.2 = z i}) ?_
  rw [show {τ | ∃ i ≤ n, (T.comp κ τ).2.2 = z i} =
    ⋃ i ∈ Finset.range (n + 1), (fun τ => (T.comp κ τ).2.2) ⁻¹' {z i} from Set.ext fun τ => by
      simp]
  exact (Finset.range (n + 1)).finite_toSet.isClosed_biUnion fun i _ =>
    isClosed_singleton.preimage (T.contDiff_comp_height κ).continuous

/-- **The successor of a point of a cut is the next point of a cut along its component.** -/
theorem exists_next {κ : Fin a ⊕ Fin c} {σ : ℝ} {j : ℕ}
    (hσ : σ ∈ interior (familyDomain (a := a) (c := c) κ)) (hj : j ≤ ls.length)
    (hz : (T.comp κ σ).2.2 = z j) {u : ℕ × ℕ}
    (hu : QTangle.next? t ls (j, place T κ σ) = some u) :
    ∃ σ' > σ, σ' ∈ interior (familyDomain (a := a) (c := c) κ) ∧ u.1 ≤ ls.length ∧
      (T.comp κ σ').2.2 = z u.1 ∧ place T κ σ' = u.2 := by
  have haft := (hC.eventually_target_cut hj hσ hz).2
  simp only [hu, Option.getD_some] at haft
  obtain ⟨hl, hup⟩ := hC.isUp_cut hj hσ hz
  have hc := (T.contDiff_comp_height κ).continuous
  have hv := (eventually_place (hz.symm ▸ hC.level j hj) hσ).2.2.2
  -- the height leaves the cut
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((continuous_vert T κ).continuousAt.eventually_ne hv)
  have hfree : ∀ τ ∈ Ioo σ (σ + δ), (T.comp κ τ).2.2 ≠ z j := by
    intro τ hτ e
    obtain ⟨r, hr, hr0⟩ := exists_deriv_eq_zero hτ.1 hc.continuousOn (hz.trans e.symm)
    rw [T.deriv_comp_height] at hr0
    exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, hτ.2]) hr0
  obtain ⟨η, hη, hηfree⟩ : ∃ η > 0, ∀ τ ∈ Ioo σ (σ + η), ∀ i ≤ ls.length,
      (T.comp κ τ).2.2 ≠ z i := by
    have hev : ∀ᶠ τ in 𝓝 σ, ∀ i ∈ Finset.range (ls.length + 1), i ≠ j →
        (T.comp κ τ).2.2 ≠ z i := by
      refine (eventually_all_finset _).2 fun i hi => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      · refine (hc.continuousAt.eventually_ne ?_).mono fun _ h _ => h
        rw [hz]
        rcases lt_or_gt_of_ne hij with h | h
        · exact (hC.anti h hj).ne
        · exact (hC.anti h (Nat.le_of_lt_succ (Finset.mem_range.1 hi))).ne'
    obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min δ ε, lt_min hδ hε, fun τ hτ i hi => ?_⟩
    have hd : τ < σ + δ ∧ τ < σ + ε :=
      ⟨by linarith [hτ.2, min_le_left δ ε], by linarith [hτ.2, min_le_right δ ε]⟩
    rcases eq_or_ne i j with rfl | hij
    · exact hfree τ ⟨hτ.1, hd.1⟩
    · exact hεb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1])
        i (Finset.mem_range.2 (by omega)) hij
  -- there is a later parameter on a cut
  obtain ⟨B, hB, hBz⟩ : ∃ B > σ, (∀ τ ∈ Icc σ B,
      τ ∈ interior (familyDomain (a := a) (c := c) κ)) ∧
      ∃ i ≤ ls.length, (T.comp κ B).2.2 = z i := by
    rcases κ with k | k
    · have hI : interior (familyDomain (a := a) (c := c) (Sum.inl k)) = Ioo 0 1 := interior_Icc
      rw [hI] at hσ
      obtain ⟨B, hB, hB'⟩ : ∃ B ∈ Ioo σ 1, ∃ i ≤ ls.length,
          (T.comp (Sum.inl k) B).2.2 = z i := by
        by_contra hno
        push Not at hno
        set g : ℝ → ℝ := fun τ => (T.comp (Sum.inl k) τ).2.2
        have hσ2 : (σ + 1) / 2 ∈ Ioo σ 1 := ⟨by linarith [hσ.2], by linarith [hσ.2]⟩
        have hno' : ∀ τ ∈ Ioo σ 1, ∀ i ≤ ls.length, g τ ≠ z i := fun τ hτ i hi => hno τ hτ i hi
        have hend : g 1 = 0 ∨ g 1 = T.height := (T.arc_one_mem k).2.2.2
        -- the height stays on one side of every cut
        have hside : ∀ i ≤ ls.length, ∀ τ ∈ Ioo σ 1, (g τ < z i ↔ g 1 < z i) := by
          intro i hi τ hτ
          have hi' := hC.mem_Ioo hi
          constructor
          · intro hlt
            by_contra hge
            obtain ⟨r, hr, e⟩ := intermediate_value_Icc hτ.2.le hc.continuousOn
              (show z i ∈ Icc (g τ) (g 1) from ⟨hlt.le, not_lt.1 hge⟩)
            rcases hr.2.lt_or_eq with h | rfl
            · exact hno' r ⟨hτ.1.trans_le hr.1, h⟩ i hi e
            · change g 1 = z i at e
              rw [← e] at hi'
              rcases hend with h | h <;> rw [h] at hi' <;> linarith [hi'.1, hi'.2]
          · intro hlt
            by_contra hge
            obtain ⟨r, hr, e⟩ := intermediate_value_Icc' hτ.2.le hc.continuousOn
              (show z i ∈ Icc (g 1) (g τ) from ⟨hlt.le, not_lt.1 hge⟩)
            rcases hr.2.lt_or_eq with h | rfl
            · exact hno' r ⟨hτ.1.trans_le hr.1, h⟩ i hi e
            · change g 1 = z i at e
              rw [← e] at hi'
              rcases hend with h | h <;> rw [h] at hi' <;> linarith [hi'.1, hi'.2]
        obtain ⟨τ, ⟨hlt, hne⟩, hτ⟩ : ∃ τ, ((g τ < g σ ↔
            (deriv (T.comp (Sum.inl k)) σ).2.2 < 0) ∧ g τ ≠ g σ) ∧ τ ∈ Ioo σ 1 := by
          obtain ⟨τ, h1, h2⟩ := exists_between
            (lt_min (show σ < σ + δ by linarith) hσ.2)
          rw [lt_min_iff] at h2
          have hmid : (σ + τ) / 2 ∈ Ioo σ τ := ⟨by linarith, by linarith⟩
          have hv' : ∀ r ∈ Ioo σ (σ + δ), (deriv (T.comp (Sum.inl k)) r).2.2 ≠ 0 := fun r hr =>
            hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
          refine ⟨τ, ⟨(height_gt_iff h1 (fun r hr => hv' r ⟨hr.1, hr.2.trans h2.1⟩) hmid).trans
            ?_, fun e => hfree τ ⟨h1, h2.1⟩ (e.trans hz)⟩, h1, h2.2⟩
          exact (vert_neg_iff (S := Ico σ (σ + δ)) isPreconnected_Ico (fun r hr => hball
            (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]))
            (left_mem_Ico.2 (by linarith)) ⟨hmid.1.le, hmid.2.trans h2.1⟩).symm
        have hzσ : g σ = z j := hz
        rw [hzσ] at hlt hne
        by_cases hdown : (deriv (T.comp (Sum.inl k)) σ).2.2 < 0
        · have hjn : j < ls.length := by
            simp only [QTangle.next?, hup, decide_eq_true hdown, Bool.not_true,
              Bool.false_eq_true, if_false] at hu
            by_contra hge
            rw [if_neg hge] at hu
            exact Option.some_ne_none _ hu.symm
          rcases hend with h | h
          · -- it would pass the next cut
            have h1 : g τ < z (j + 1) := (hside (j + 1) hjn τ hτ).2
              (h ▸ (hC.mem_Ioo (j := j + 1) hjn).1)
            obtain ⟨r, hr, e⟩ := intermediate_value_Ioo' hτ.1.le hc.continuousOn
              (show z (j + 1) ∈ Ioo (g τ) (g σ) from ⟨h1, hzσ.symm ▸ hC.lt j hjn⟩)
            exact hno' r ⟨hr.1, hr.2.trans hτ.2⟩ _ hjn e
          · exact absurd ((hside j hj τ hτ).1 (hlt.2 hdown))
              (not_lt.2 (h.symm ▸ (hC.mem_Ioo hj).2.le))
        · have hj0 : j ≠ 0 := by
            simp only [QTangle.next?, hup, decide_eq_false hdown, Bool.not_false, if_true] at hu
            intro h0
            rw [if_pos h0] at hu
            exact Option.some_ne_none _ hu.symm
          obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
          have hgt : z (i + 1) < g τ := lt_of_le_of_ne (not_lt.1 fun h => hdown (hlt.1 h)) hne.symm
          rcases hend with h | h
          · exact absurd ((hside (i + 1) hj τ hτ).2 (h ▸ (hC.mem_Ioo hj).1)) (lt_asymm hgt)
          · have h1 : z i < g τ := lt_of_le_of_ne (not_lt.1 fun h' => absurd
              ((hside i (by omega) τ hτ).1 h') (not_lt.2 (h.symm ▸ (hC.mem_Ioo (by omega)).2.le)))
              (hno' τ hτ i (by omega)).symm
            obtain ⟨r, hr, e⟩ := intermediate_value_Ioo hτ.1.le hc.continuousOn
              (show z i ∈ Ioo (g σ) (g τ) from ⟨hzσ.symm ▸ hC.lt i (by omega), h1⟩)
            exact hno' r ⟨hr.1, hr.2.trans hτ.2⟩ i (by omega) e
      refine ⟨B, hB.1, fun τ hτ => ?_, hB'⟩
      rw [hI]
      exact ⟨hσ.1.trans_le hτ.1, hτ.2.trans_lt hB.2⟩
    · refine ⟨σ + 1, by linarith, fun τ _ => ?_, j, hj, ?_⟩
      · rw [show familyDomain (a := a) (c := c) (Sum.inr k) = univ from rfl, interior_univ]
        exact mem_univ _
      · rw [show T.comp (Sum.inr k) (σ + 1) = T.comp (Sum.inr k) σ from T.circle_periodic k σ, hz]
  -- the first of them
  obtain ⟨hint, hBz⟩ := hBz
  obtain ⟨p, hp⟩ : ∃ p, p = σ + η / 2 := ⟨_, rfl⟩
  by_cases hpB : B < p
  · obtain ⟨i, hi, e⟩ := hBz
    exact absurd e (hηfree B ⟨hB, by linarith⟩ i hi)
  obtain ⟨σ', ⟨hσ'I, i, hi, hσ'z⟩, hmin⟩ := (isCompact_hits T κ ls.length z p B).exists_isLeast
    ⟨B, ⟨not_lt.1 hpB, le_rfl⟩, hBz⟩
  have hσσ' : σ < σ' := by linarith [hσ'I.1]
  have hgap : ∀ τ ∈ Ioo σ σ', ∀ i ≤ ls.length, (T.comp κ τ).2.2 ≠ z i := by
    intro τ hτ i hi e
    rcases lt_or_ge τ (σ + η) with h | h
    · exact hηfree τ ⟨hτ.1, h⟩ i hi e
    · exact absurd (hmin ⟨⟨by linarith, hτ.2.le.trans hσ'I.2⟩, i, hi, e⟩) (not_le.2 hτ.2)
  have hσ'int : σ' ∈ interior (familyDomain (a := a) (c := c) κ) :=
    hint σ' ⟨hσσ'.le, hσ'I.2⟩
  obtain ⟨hbef, -⟩ := hC.eventually_target_cut hi hσ'int hσ'z
  have hloc : ∀ r ∈ Ioo σ σ', ∃ u, ∀ᶠ τ in 𝓝[≠] r, hC.target κ τ = u := fun r hr =>
    hC.eventually_target (hint r ⟨hr.1.le, hr.2.le.trans hσ'I.2⟩) (hgap r hr)
  obtain ⟨p₁, hp₁, hp₁'⟩ := (nhdsGT_basis σ).mem_iff.1 haft
  obtain ⟨p₂, hp₂, hp₂'⟩ := (nhdsLT_basis σ').mem_iff.1 hbef
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_between (lt_min hp₁ hσσ')
  obtain ⟨r₂, hr₂, hr₂'⟩ := exists_between (max_lt hp₂ hσσ')
  rw [lt_min_iff] at hr₁'
  rw [max_lt_iff] at hr₂
  have he : u = (i, place T κ σ') := eq_of_eventually_eq isPreconnected_Ioo (hC.target κ) hloc
    (σ := r₁) (σ' := r₂) ⟨hr₁, hr₁'.2⟩ ⟨hr₂.2, hr₂'⟩
    (mem_nhdsWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds hr₁ hr₁'.1)
      fun τ hτ => hp₁' hτ))
    (mem_nhdsWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds hr₂.1 hr₂')
      fun τ hτ => hp₂' hτ))
  subst he
  exact ⟨σ', hσσ', hσ'int, hi, hσ'z, rfl⟩

/-- Every component has a point on a cut. -/
theorem exists_hit (κ : Fin a ⊕ Fin c) : ∃ σ, ∃ j ≤ ls.length,
    σ ∈ interior (familyDomain (a := a) (c := c) κ) ∧ (T.comp κ σ).2.2 = z j := by
  by_contra hno
  push Not at hno
  have hc := (T.contDiff_comp_height κ).continuous
  set S := interior (familyDomain (a := a) (c := c) κ)
  have hS := isPreconnected_params (a := a) (c := c) κ
  have hno' : ∀ τ ∈ S, ∀ i ≤ ls.length, (T.comp κ τ).2.2 ≠ z i := fun τ hτ i hi => hno τ i hi hτ
  -- all points are on one side of every cut
  have hside : ∀ i ≤ ls.length, ∀ τ ∈ S, ∀ r ∈ S,
      (T.comp κ τ).2.2 < z i → (T.comp κ r).2.2 < z i := by
    intro i hi τ hτ r hr hlt
    by_contra hge
    obtain ⟨q, hq, e⟩ := hS.intermediate_value hτ hr hc.continuousOn
      (show z i ∈ Icc (T.comp κ τ).2.2 (T.comp κ r).2.2 from ⟨hlt.le, not_lt.1 hge⟩)
    exact hno' q hq i hi e
  -- a critical point
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ S, (deriv (T.comp κ) r).2.2 = 0 := by
    rcases κ with k | k
    · have hI : S = Ioo 0 1 := interior_Icc
      set g : ℝ → ℝ := fun τ => (T.comp (Sum.inl k) τ).2.2
      have h0 : g 0 = 0 ∨ g 0 = T.height := (T.arc_zero_mem k).2.2.2
      have h1 : g 1 = 0 ∨ g 1 = T.height := (T.arc_one_mem k).2.2.2
      by_cases he : g 0 = g 1
      · obtain ⟨r, hr, hr0⟩ := exists_deriv_eq_zero zero_lt_one hc.continuousOn he
        rw [T.deriv_comp_height] at hr0
        exact ⟨r, hI ▸ hr, hr0⟩
      · exfalso
        have hz0 := hC.mem_Ioo (Nat.zero_le ls.length)
        rcases h0 with e0 | e0 <;> rcases h1 with e1 | e1
        · exact he (e0.trans e1.symm)
        · obtain ⟨q, hq, e⟩ := intermediate_value_Ioo zero_le_one hc.continuousOn
            (show z 0 ∈ Ioo (g 0) (g 1) from ⟨e0.symm ▸ hz0.1, e1.symm ▸ hz0.2⟩)
          exact hno' q (hI ▸ hq) 0 (Nat.zero_le _) e
        · obtain ⟨q, hq, e⟩ := intermediate_value_Ioo' zero_le_one hc.continuousOn
            (show z 0 ∈ Ioo (g 1) (g 0) from ⟨e1.symm ▸ hz0.1, e0.symm ▸ hz0.2⟩)
          exact hno' q (hI ▸ hq) 0 (Nat.zero_le _) e
        · exact he (e0.trans e1.symm)
    · obtain ⟨r, hr, hr0⟩ := exists_deriv_eq_zero zero_lt_one hc.continuousOn
        (show (T.comp (Sum.inr k) 0).2.2 = (T.comp (Sum.inr k) 1).2.2 by
          have h := T.circle_periodic k 0
          rw [zero_add] at h
          exact congrArg (fun p => p.2.2) h.symm)
      rw [T.deriv_comp_height] at hr0
      refine ⟨r, ?_, hr0⟩
      show r ∈ interior (univ : Set ℝ)
      rw [interior_univ]
      exact mem_univ r
  have hbox := height_mem_Ioo (T := T) hr
  rcases exists_region (z := z) (hno' r hr) with h | h | ⟨j, hj, h1, h2⟩
  · obtain ⟨l, hl⟩ := hC.above.forall_isLevelWord_of_nil _ ⟨h.le, hbox.2.le⟩
    exact (eventually_place hl hr).2.2.2 hr0
  · obtain ⟨l, hl⟩ := hC.below.forall_isLevelWord_of_nil _ ⟨hbox.1.le, h.le⟩
    exact (eventually_place hl hr).2.2.2 hr0
  · obtain ⟨-, -, hreg, hnode⟩ := hC.node_spec hj
    by_cases hz : (T.comp κ r).2.2 = hC.node j
    · rcases hnode with ⟨s, hlay, -⟩ | ⟨l, hl, -⟩
      · -- the component leaves the level of the node and has to come back to it or to a cut
        rcases κ with k | k
        · have hI : S = Ioo 0 1 := interior_Icc
          have hr' : r ∈ Ioo (0 : ℝ) 1 := hI ▸ hr
          have hz1 := hC.mem_Ioo (j := j + 1) (by omega)
          have hz0 := hC.mem_Ioo (j := j) hj.le
          rcases (T.arc_one_mem k).2.2.2 with e | e
          · obtain ⟨q, hq, e'⟩ := intermediate_value_Ioo' hr'.2.le hc.continuousOn
              (show z (j + 1) ∈ Ioo (T.comp (Sum.inl k) 1).2.2 (T.comp (Sum.inl k) r).2.2 from
                ⟨by
                  rw [show (T.comp (Sum.inl k) 1).2.2 = 0 from e]
                  exact hz1.1, h1⟩)
            exact hno' q (hI ▸ ⟨hr'.1.trans hq.1, hq.2⟩) _ (by omega) e'
          · obtain ⟨q, hq, e'⟩ := intermediate_value_Ioo hr'.2.le hc.continuousOn
              (show z j ∈ Ioo (T.comp (Sum.inl k) r).2.2 (T.comp (Sum.inl k) 1).2.2 from
                ⟨h2, by
                  rw [show (T.comp (Sum.inl k) 1).2.2 = T.height from e]
                  exact hz0.2⟩)
            exact hno' q (hI ▸ ⟨hr'.1.trans hq.1, hq.2⟩) _ hj.le e'
        · set g : ℝ → ℝ := fun τ => (T.comp (Sum.inr k) τ).2.2
          have huniv : ∀ τ, τ ∈ S := fun τ => by
            show τ ∈ interior (univ : Set ℝ)
            rw [interior_univ]
            exact mem_univ τ
          -- all extreme heights are the height of the node, so the height is constant
          have hext : ∀ q, IsLocalMax g q ∨ IsLocalMin g q → g q = hC.node j := fun q hq => by
            have h0 : (deriv (T.comp (Sum.inr k)) q).2.2 = 0 := by
              rw [← T.deriv_comp_height]
              exact hq.elim IsLocalMax.deriv_eq_zero IsLocalMin.deriv_eq_zero
            have hq1 : g q < z j := hside j hj.le r hr q (huniv q) h2
            have hq2 : z (j + 1) < g q := lt_of_le_of_ne (not_lt.1 fun h =>
              absurd (hside (j + 1) hj q (huniv q) r hr h) (lt_asymm h1))
              (hno' q (huniv q) (j + 1) hj).symm
            by_contra hne
            obtain ⟨l, hl⟩ := hreg _ ⟨hq2.le, hq1.le⟩ hne
            exact (eventually_place hl (huniv q)).2.2.2 h0
          have hper : Function.Periodic g 1 := fun τ =>
            congrArg (fun p => p.2.2) (T.circle_periodic k τ)
          obtain ⟨qM, -, hM⟩ := isCompact_Icc.exists_isMaxOn
            (nonempty_Icc.2 zero_le_one) (hc.continuousOn (s := Icc (0 : ℝ) 1))
          obtain ⟨qm, -, hm⟩ := isCompact_Icc.exists_isMinOn
            (nonempty_Icc.2 zero_le_one) (hc.continuousOn (s := Icc (0 : ℝ) 1))
          have hconst : ∀ τ, g τ = hC.node j := fun τ => by
            obtain ⟨u, hu, e⟩ := hper.exists_mem_Ico₀ zero_lt_one τ
            have e1 := hext qM (Or.inl (Eventually.of_forall fun y => by
              obtain ⟨u', hu', e'⟩ := hper.exists_mem_Ico₀ zero_lt_one y
              exact e' ▸ hM (Ico_subset_Icc_self hu')))
            have e2 := hext qm (Or.inr (Eventually.of_forall fun y => by
              obtain ⟨u', hu', e'⟩ := hper.exists_mem_Ico₀ zero_lt_one y
              exact e' ▸ hm (Ico_subset_Icc_self hu')))
            rw [e]
            exact le_antisymm (e1 ▸ hM (Ico_subset_Icc_self hu))
              (e2 ▸ hm (Ico_subset_Icc_self hu))
          obtain ⟨τ, hne, -⟩ := (eventually_off_node hr hz hlay).exists
          exact hne (hconst τ)
      · exact (eventually_place (hz ▸ hl) hr).2.2.2 hr0
    · obtain ⟨l, hl⟩ := hreg _ ⟨h1.le, h2.le⟩ hz
      exact (eventually_place hl hr).2.2.2 hr0

/-- Every point of a cut is the point of a component at one parameter up to the period. -/
theorem exists_param {s : ℕ × ℕ} (hs : s ∈ QTangle.points t ls) :
    ∃ κ σ, σ ∈ interior (familyDomain (a := a) (c := c) κ) ∧ (T.comp κ σ).2.2 = z s.1 ∧
      place T κ σ = s.2 := by
  obtain ⟨hj, hi⟩ := QTangle.mem_points.1 hs
  have hl := hC.level s.1 hj
  have hcard := hl.2.ncard_levelJets
  rw [List.length_map] at hcard
  have hpar : ∀ p ∈ T.levelJets 0 T.width (z s.1), ∃ κ σ,
      σ ∈ interior (familyDomain (a := a) (c := c) κ) ∧ (T.comp κ σ).2.2 = z s.1 ∧
      p = (T.comp κ σ, deriv (T.comp κ) σ) := by
    intro p hp
    obtain ⟨κ, σ, hσ, rfl⟩ := T.mem_jets_iff_comp.1 hp.1
    refine ⟨κ, σ, T.mem_interior_familyDomain ?_ ?_, hp.2.1, rfl⟩
    · rcases κ with i | i
      · exact hσ
      · exact mem_univ _
    · rw [show (T.comp κ σ).2.2 = z s.1 from hp.2.1]
      exact hC.mem_Ioo hj
  obtain ⟨p, hp, hps⟩ := surj_on_of_inj_on_of_ncard_le
    (fun p _ => (T.levelJets 0 p.1.1 (z s.1)).ncard)
    (t := Iio ((QTangle.dirs t ls).getD s.1 []).length)
    (fun p hp => by
      obtain ⟨κ, σ, hσ, hz, rfl⟩ := hpar p hp
      have h := (eventually_place (hz.symm ▸ hl) hσ).2.1
      rw [List.length_map, place, hz] at h
      exact h)
    (fun p q hp hq e => hl.2.eq_of_place_eq hp hq e)
    (by rw [hcard, ← Finset.coe_range, ncard_coe_finset, Finset.card_range])
    (finite_Iio _) s.2 hi
  obtain ⟨κ, σ, hσ, hz, rfl⟩ := hpar p hp
  exact ⟨κ, σ, hσ, hz, by rw [place, hz]; exact hps.symm⟩

/-- A point of a cut lies on one component, at one parameter up to the period. -/
theorem eq_of_place {κ κ' : Fin a ⊕ Fin c} {σ σ' : ℝ} {j : ℕ} (hj : j ≤ ls.length)
    (hσ : σ ∈ interior (familyDomain (a := a) (c := c) κ)) (hz : (T.comp κ σ).2.2 = z j)
    (hσ' : σ' ∈ interior (familyDomain (a := a) (c := c) κ'))
    (hz' : (T.comp κ' σ').2.2 = z j) (h : place T κ σ = place T κ' σ') :
    κ = κ' ∧ (κ.isLeft = true → σ = σ') := by
  have hl := hC.level j hj
  have hj₁ := jet_mem_levelJets (T := T) (interior_subset hσ)
  have hj₂ := jet_mem_levelJets (T := T) (interior_subset hσ')
  rw [hz] at hj₁
  rw [hz'] at hj₂
  rw [place, place, hz, hz'] at h
  have e := congrArg Prod.fst (hl.2.eq_of_place_eq hj₁ hj₂ h)
  obtain ⟨rfl, -⟩ := T.exists_period_of_comp_eq (interior_subset hσ) (interior_subset hσ') e
  refine ⟨rfl, fun hk => ?_⟩
  rcases κ with i | i
  · exact (T.arc_injective i i σ (interior_subset hσ) σ' (interior_subset hσ') e).2
  · exact absurd hk (by simp)

/-- **The diagram of a tangle.** A tangle cut into the windows of a stack is the picture of a
diagram with these levels, for every naming of its components. -/
theorem exists_draws {X : Type} (e : X ≃ Fin a ⊕ Fin c) :
    ∃ D : QTangleDecomposition X, D.levels = ls ∧ D.top = t ∧ D.bottom = b ∧ D.Draws e T := by
  classical
  obtain ⟨n, D, hls, htop, hbot⟩ := QTangleDecomposition.exists_of_levels t b ls hC.joins
  subst hls
  subst htop
  subst hbot
  -- the component of a walk
  choose κ₀ σ₀ hσ₀ hz₀ hp₀ using fun x => hC.exists_param ((D.walk_nodup x).2 _
    (List.head_mem (D.walk_ne_nil x)))
  have hmem : ∀ {x i} (hi : i < (D.walk x).length), (D.walk x)[i] ∈ QTangle.points D.top D.levels :=
    fun {x i} hi => (D.walk_nodup x).2 _ (List.getElem_mem hi)
  have hlevel : ∀ {s}, s ∈ QTangle.points D.top D.levels → s.1 ≤ D.levels.length := fun hs =>
    (QTangle.mem_points.1 hs).1
  have hon : ∀ x i (hi : i < (D.walk x).length), ∃ σ,
      σ ∈ interior (familyDomain (a := a) (c := c) (κ₀ x)) ∧
      (T.comp (κ₀ x) σ).2.2 = z (D.walk x)[i].1 ∧ place T (κ₀ x) σ = (D.walk x)[i].2 := by
    intro x i
    induction i with
    | zero =>
      intro hi
      refine ⟨σ₀ x, hσ₀ x, ?_⟩
      simpa [List.head_eq_getElem] using And.intro (hz₀ x) (hp₀ x)
    | succ i ih =>
      intro hi
      obtain ⟨σ, hσ, hz, hp⟩ := ih (by omega)
      have hnext := (D.isOrbit_walk x).map_getElem i hi
      obtain ⟨σ', -, hσ', -, hz', hp'⟩ := hC.exists_next hσ (hlevel (hmem (by omega))) hz
        (u := (D.walk x)[i + 1]) (by rw [hp]; exact hnext)
      exact ⟨σ', hσ', hz', hp'⟩
  let F : ℕ × ℕ → Option (Fin n) := fun s =>
    if h : s ∈ QTangle.points D.top D.levels then some (D.componentOf ⟨s, h⟩) else none
  have hF : ∀ s ∈ QTangle.points D.top D.levels, ∀ u,
      QTangle.next? D.top D.levels s = some u → F u = F s := by
    intro s hs u hu
    have hu' := (QTangle.next?_some hC.joins hs hu).1
    simp only [F, dif_pos hs, dif_pos hu', Option.some.injEq]
    set x := D.componentOf ⟨s, hs⟩
    have hx : s ∈ D.walk x := (D.componentOf_eq_iff ⟨s, hs⟩ x).1 rfl
    refine (D.componentOf_eq_iff ⟨u, hu'⟩ x).2 ?_
    obtain ⟨i, hi, e'⟩ := List.mem_iff_getElem.1 hx
    rw [← e'] at hu
    have ho := D.isOrbit_walk x
    by_cases hlast : i + 1 < (D.walk x).length
    · rw [ho.map_getElem i hlast, Option.some.injEq] at hu
      exact hu ▸ List.getElem_mem hlast
    · have hget : (D.walk x)[i] = (D.walk x).getLast ho.ne_nil := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      rw [hget, ho.map_getLast] at hu
      split_ifs at hu
      exact Option.some.inj hu ▸ List.head_mem _
  have hFwalk : ∀ {x s}, s ∈ D.walk x → F s = some x := fun {x s} hs => by
    have hs' := (D.walk_nodup x).2 s hs
    simp only [F, dif_pos hs', Option.some.injEq]
    exact (D.componentOf_eq_iff ⟨s, hs'⟩ x).2 hs
  have hinj : Function.Injective κ₀ := fun x y hxy => by
    have hx := List.head_mem (D.walk_ne_nil x)
    have hy := List.head_mem (D.walk_ne_nil y)
    have h := hC.eq_of_next F hF (hσ₀ x) (hlevel ((D.walk_nodup x).2 _ hx)) (hz₀ x)
      (hxy ▸ hσ₀ y) (hlevel ((D.walk_nodup y).2 _ hy)) (hxy ▸ hz₀ y)
    rw [hp₀ x, show place T (κ₀ x) (σ₀ y) = ((D.walk y).head (D.walk_ne_nil y)).2 by
      rw [hxy]; exact hp₀ y] at h
    rw [show (((D.walk x).head (D.walk_ne_nil x)).1, ((D.walk x).head (D.walk_ne_nil x)).2) =
        (D.walk x).head (D.walk_ne_nil x) from rfl, hFwalk hx,
      show (((D.walk y).head (D.walk_ne_nil y)).1, ((D.walk y).head (D.walk_ne_nil y)).2) =
        (D.walk y).head (D.walk_ne_nil y) from rfl, hFwalk hy] at h
    exact Option.some.inj h
  have hsurj : Function.Surjective κ₀ := fun κ => by
    obtain ⟨σ, j, hj, hσ, hz⟩ := hC.exists_hit κ
    obtain ⟨x, hx, -⟩ := D.covers _ (hC.isUp_cut hj hσ hz).1
    obtain ⟨i, hi, e'⟩ := List.mem_iff_getElem.1 hx
    obtain ⟨σ', hσ', hz', hp'⟩ := hon x i hi
    rw [e'] at hz' hp'
    exact ⟨x, (hC.eq_of_place hj hσ' hz' hσ hz hp').1⟩
  have hclosed : ∀ x, D.closed x = (κ₀ x).isRight := by
    intro x
    have hhead := List.head_mem (D.walk_ne_nil x)
    have hpt := (D.walk_nodup x).2 _ hhead
    cases hk : κ₀ x with
    | inl i =>
      -- an arc is no circle: its first point on a cut is the successor of none
      rw [Sum.isRight_inl]
      by_contra hne
      have hcl : D.closed x = true := by simpa using hne
      have hI : interior (familyDomain (a := a) (c := c) (κ₀ x)) = Ioo 0 1 := by
        rw [hk]; exact interior_Icc
      have hend : ∀ q : ℝ, (q = 0 ∨ q = 1) → ∀ i ≤ D.levels.length,
          (T.comp (κ₀ x) q).2.2 ≠ z i := fun q hq i' hi' e' => by
        have hz := hC.mem_Ioo hi'
        rw [← e', hk] at hz
        rcases hq with rfl | rfl
        · rcases (T.arc_zero_mem i).2.2.2 with h | h <;>
            rw [show (T.comp (Sum.inl i) 0).2.2 = _ from h] at hz <;> linarith [hz.1, hz.2]
        · rcases (T.arc_one_mem i).2.2.2 with h | h <;>
            rw [show (T.comp (Sum.inl i) 1).2.2 = _ from h] at hz <;> linarith [hz.1, hz.2]
      have hint : ∀ τ ∈ Icc (0 : ℝ) 1, (∃ i ≤ D.levels.length, (T.comp (κ₀ x) τ).2.2 = z i) →
          τ ∈ interior (familyDomain (a := a) (c := c) (κ₀ x)) := by
        rintro τ hτ ⟨i', hi', e'⟩
        rw [hI]
        exact ⟨lt_of_le_of_ne hτ.1 fun h => hend τ (Or.inl h.symm) i' hi' e',
          lt_of_le_of_ne hτ.2 fun h => hend τ (Or.inr h) i' hi' e'⟩
      have hσ0I : σ₀ x ∈ Icc (0 : ℝ) 1 := by
        have := hσ₀ x
        rw [hI] at this
        exact Ioo_subset_Icc_self this
      obtain ⟨σ, ⟨hσI, j, hj, hz⟩, hmin⟩ :=
        (isCompact_hits T (κ₀ x) D.levels.length z 0 1).exists_isLeast
        ⟨σ₀ x, hσ0I, _, hlevel hpt, hz₀ x⟩
      have hσ := hint σ hσI ⟨j, hj, hz⟩
      have hFσ : F (j, place T (κ₀ x) σ) = some x := by
        rw [hC.eq_of_next F hF hσ hj hz (hσ₀ x) (hlevel hpt) (hz₀ x), hp₀ x]
        exact hFwalk hhead
      have hp' : (j, place T (κ₀ x) σ) ∈ D.walk x := by
        by_cases hm : (j, place T (κ₀ x) σ) ∈ QTangle.points D.top D.levels
        · simp only [F, dif_pos hm, Option.some.injEq] at hFσ
          exact (D.componentOf_eq_iff ⟨_, hm⟩ x).1 hFσ
        · simp [F, dif_neg hm] at hFσ
      obtain ⟨k, hk', ek⟩ := List.mem_iff_getElem.1 hp'
      -- the point before it on the circle
      have ho : IsOrbit (QTangle.next? D.top D.levels) (QTangle.points D.top D.levels).toFinset
          true (D.walk x) := hcl ▸ D.isOrbit_walk x
      have hlen : 0 < (D.walk x).length := List.length_pos_iff.2 (D.walk_ne_nil x)
      obtain ⟨k', hk'', ek'⟩ : ∃ (k' : ℕ) (h : k' < (D.walk x).length),
          QTangle.next? D.top D.levels (D.walk x)[k'] = some (j, place T (κ₀ x) σ) := by
        refine ⟨(k + ((D.walk x).length - 1)) % (D.walk x).length, Nat.mod_lt _ hlen, ?_⟩
        rw [ho.map_getElem_cycle _ (Nat.mod_lt _ hlen), ← ek]
        congr 1
        simp [Nat.add_assoc, show (D.walk x).length - 1 + 1 = (D.walk x).length by omega,
          Nat.mod_eq_of_lt hk']
      obtain ⟨σb, hσb, hzb, hpb⟩ := hon x k' hk''
      obtain ⟨σa, hlt, hσa, -, hza, hpa⟩ := hC.exists_next hσb (hlevel (hmem hk'')) hzb
        (u := (j, place T (κ₀ x) σ)) (by rw [hpb]; exact ek')
      have he := (hC.eq_of_place hj hσa hza hσ hz hpa).2 (by rw [hk]; rfl)
      have hb : σ ≤ σb := hmin ⟨by rw [hI] at hσb; exact Ioo_subset_Icc_self hσb, _,
        hlevel (hmem hk''), hzb⟩
      linarith
    | inr i =>
      -- a circle is no arc: it does not run beyond the first and the last cut
      rw [Sum.isRight_inr]
      by_contra hne
      have hcl : D.closed x = false := by simpa using hne
      have henters := (D.walk_arc x hcl).1
      rw [List.headD_eq_head?_getD, List.head?_eq_some_head (D.walk_ne_nil x),
        Option.getD_some] at henters
      set s := (D.walk x).head (D.walk_ne_nil x)
      set g : ℝ → ℝ := fun τ => (T.comp (κ₀ x) τ).2.2
      have hgs : g (σ₀ x) = z s.1 := hz₀ x
      simp only [QTangle.enters] at henters
      have huniv : ∀ τ, τ ∈ interior (familyDomain (a := a) (c := c) (κ₀ x)) := fun τ => by
        rw [hk]; show τ ∈ interior (univ : Set ℝ); rw [interior_univ]; exact mem_univ τ
      have hper : Function.Periodic g 1 := fun τ => by
        simp only [g, hk]
        exact congrArg (fun p => p.2.2) (T.circle_periodic i τ)
      have hc := (T.contDiff_comp_height (κ₀ x)).continuous
      have hregular : ∀ q, (IsLocalMax g q ∨ IsLocalMin g q) →
          ¬ (z 0 ≤ g q ∨ g q ≤ z D.levels.length) := by
        intro q hq hout
        have h0 : (deriv (T.comp (κ₀ x)) q).2.2 = 0 := by
          rw [← T.deriv_comp_height]
          exact hq.elim IsLocalMax.deriv_eq_zero IsLocalMin.deriv_eq_zero
        have hbox := height_mem_Ioo (T := T) (huniv q)
        rcases hout with h | h
        · obtain ⟨l, hl⟩ := hC.above.forall_isLevelWord_of_nil _ ⟨h, hbox.2.le⟩
          exact (eventually_place hl (huniv q)).2.2.2 h0
        · obtain ⟨l, hl⟩ := hC.below.forall_isLevelWord_of_nil _ ⟨hbox.1.le, h⟩
          exact (eventually_place hl (huniv q)).2.2.2 h0
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at henters
      rcases henters with ⟨h, -⟩ | ⟨h, -⟩
      · obtain ⟨q, -, hq⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
          (hc.continuousOn (s := Icc (0 : ℝ) 1))
        have hmax : ∀ y, g y ≤ g q := fun y => by
          obtain ⟨u, hu, e'⟩ := hper.exists_mem_Ico₀ zero_lt_one y
          exact e' ▸ hq (Ico_subset_Icc_self hu)
        exact hregular q (Or.inl (Eventually.of_forall hmax))
          (Or.inl ((hgs.trans (congrArg z h)).symm.le.trans (hmax _)))
      · obtain ⟨q, -, hq⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
          (hc.continuousOn (s := Icc (0 : ℝ) 1))
        have hmin : ∀ y, g q ≤ g y := fun y => by
          obtain ⟨u, hu, e'⟩ := hper.exists_mem_Ico₀ zero_lt_one y
          exact e' ▸ hq (Ico_subset_Icc_self hu)
        exact hregular q (Or.inr (Eventually.of_forall hmin))
          (Or.inr ((hmin _).trans (hgs.trans (congrArg z h)).le))
  let f : X ≃ Fin n := e.trans (Equiv.ofBijective κ₀ ⟨hinj, hsurj⟩).symm
  have hf : ∀ x, κ₀ (f x) = e x := fun x => by
    simp only [f, Equiv.trans_apply]
    exact Equiv.ofBijective_apply_symm_apply κ₀ ⟨hinj, hsurj⟩ (e x)
  refine ⟨
    { levels := D.levels, top := D.top, bottom := D.bottom, joins := D.joins
      closed := fun x => D.closed (f x), walk := fun x => D.walk (f x)
      walk_nodup := fun x => D.walk_nodup _
      covers := fun s hs => by
        obtain ⟨y, hy, huniq⟩ := D.covers s hs
        exact ⟨f.symm y, by simpa using hy, fun x hx => f.eq_symm_apply.2 (huniq _ hx)⟩
      walk_ne_nil := fun x => D.walk_ne_nil _
      walk_arc := fun x => D.walk_arc _
      walk_circle := fun x => D.walk_circle _
      walk_start := fun x => D.walk_start _ }, rfl, rfl, rfl,
    fun x => by simpa only [hf] using hclosed (f x),
    z, fun j hj => hC.lt j hj, hC.pos, hC.lt_height, hC.above, hC.below, hC.window,
    fun j => ⟨hC.level j (Nat.le_of_lt_succ j.2), fun x i hi => ?_⟩⟩
  obtain ⟨k, hk, ek⟩ := List.mem_iff_getElem.1 hi
  obtain ⟨σ, hσ, hz, hp⟩ := hon (f x) k hk
  rw [ek] at hz hp
  rw [hf] at hσ hz hp
  simp only at hz hp
  refine ⟨σ, interior_subset hσ, hz, ?_⟩
  rw [← hp, place_eq_ncard_carrier, hz]

end IsCut

end FiniteTypeFoundations.DrawnTangle
