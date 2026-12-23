import Canon.Bridge.Proofs.Knot.Movie.Exist.Generic

/-!
# Stretches with finitely many events

A time of a surface has an event step for a property when an isotopy of any short window about it
makes the surface still at two times of the window, in general position outside them, and such
that the stretch between them holds the property. A stretch in which finitely many times are not
in general position, each of them with an event step, holds every closed property.

## Main definitions

* `Canon.LinkCobordism.HasEventStep`.

## Main results

* `Canon.LinkCobordism.HasEventStep.congr`.
* `Canon.LinkCobordism.HoldsBetween.of_hasEventStep`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.LinkCobordism

open _root_.Knot (IsMovieClosed)

variable {L₀ L₁ : Link} {T T' : LinkCobordism L₀ L₁}
  {P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X) (G : Knot.Frame Y),
    Knot.LinkCobordism F.link G.link → Prop} {deaths : Prop}
  {t : ℝ}

/-- An isotopy of any short window about the time makes the surface still at two times of the
window and in general position outside them, and the stretch between them holds the property. -/
def HasEventStep (P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X)
      (G : Knot.Frame Y), Knot.LinkCobordism F.link G.link → Prop)
    (T : LinkCobordism L₀ L₁) (t : ℝ) : Prop :=
  ∀ ε > 0, ∃ (a' a b b' : ℝ) (H : ℝ → SpaceTime ≃ SpaceTime),
    t - ε < a' ∧ a' < a ∧ a < t ∧ t < b ∧ b < b' ∧ b' < t + ε ∧ IsWindowIsotopy a' b' H ∧
      ∀ T' : LinkCobordism L₀ L₁, T'.carrier = H 1 '' T.carrier →
        (∀ p u v, T.IsPositiveFrame p u v →
          T'.IsPositiveFrame (H 1 p) (fderiv ℝ (H 1) p u) (fderiv ℝ (H 1) p v)) →
        (∀ τ ∈ Icc a' b', τ ∉ Ioo a b → T'.IsGenericOver τ univ) ∧
          (∃ A, T'.IsStillAt a A) ∧ (∃ B, T'.IsStillAt b B) ∧ T'.HoldsBetween P a b

/-- Surfaces that agree near a time are still there alike. -/
theorem IsStillAt.congr {a c d : ℝ} {A : Link} (h : T.IsStillAt a A) (ha : a ∈ Ioo c d)
    (hT : ∀ p u v, p.2 ∈ Icc c d → (T.IsPositiveFrame p u v ↔ T'.IsPositiveFrame p u v)) :
    T'.IsStillAt a A := by
  obtain ⟨δ, hδ, hsl⟩ := h
  refine ⟨min δ (min (a - c) (d - a)), lt_min hδ (lt_min (sub_pos.2 ha.1) (sub_pos.2 ha.2)),
    fun τ hτ hτa => (isSliceAt_congr hT ?_).1 (hsl τ hτ (hτa.trans (min_le_left _ _)))⟩
  obtain ⟨h1, h2⟩ := abs_le.1 (hτa.trans (min_le_right _ _))
  exact ⟨by linarith [min_le_left (a - c) (d - a)], by linarith [min_le_right (a - c) (d - a)]⟩

/-- Event steps depend only on the surface near their time. -/
theorem HasEventStep.congr {c d : ℝ} (h : T.HasEventStep P t) (ht : t ∈ Ioo c d)
    (hcd : Icc c d ⊆ Icc 0 1)
    (hagree : ∀ p u v, p.2 ∈ Icc c d → (T.IsPositiveFrame p u v ↔ T'.IsPositiveFrame p u v)) :
    T'.HasEventStep P t := by
  intro ε hε
  obtain ⟨a', a, b, b', H, hta, haa, hat, htb, hbb, hbt, hH, hstep⟩ :=
    h (min ε (min (t - c) (d - t))) (lt_min hε (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2)))
  have h1 := min_le_left ε (min (t - c) (d - t))
  have h2 := (min_le_right ε _).trans (min_le_left (t - c) (d - t))
  have h3 := (min_le_right ε _).trans (min_le_right (t - c) (d - t))
  refine ⟨a', a, b, b', H, by linarith, haa, hat, htb, hbb, by linarith, hH,
    fun G himg hfr => ?_⟩
  have hc : 0 ≤ c := (hcd (left_mem_Icc.2 (ht.1.trans ht.2).le)).1
  have hd : d ≤ 1 := (hcd (right_mem_Icc.2 (ht.1.trans ht.2).le)).2
  obtain ⟨Φ, hΦ⟩ := hH.exists_map (L₀ := L₀) (L₁ := L₁) (by linarith) (by linarith)
  obtain ⟨hi, hf, -, -, htr⟩ := hΦ T
  obtain ⟨hi', hf', -⟩ := hΦ T'
  rw [eq_of_image_eq ((contDiff_apply_one hH.contDiff).differentiable (by simp))
    ((contDiff_symm_apply_one hH.contDiff_symm).differentiable (by simp)) himg hi' hfr hf']
  have hag := htr T' (Icc a' b') fun p u v hp =>
    hagree p u v ⟨by linarith [hp.1], by linarith [hp.2]⟩
  obtain ⟨hgen, ⟨A, hA⟩, ⟨B, hB⟩, hhold⟩ := hstep (Φ T) hi hf
  refine ⟨fun τ hτ hne => (hgen τ hτ hne).congr_time
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ fun p u v hp => hag p u v (hp ▸ hτ),
    ⟨A, hA.congr ⟨haa, by linarith⟩ hag⟩, ⟨B, hB.congr ⟨by linarith, hbb⟩ hag⟩,
    hhold.congr (hat.trans htb).le fun p u v hp =>
      hag p u v ⟨by linarith [hp.1], by linarith [hp.2]⟩⟩

/-- A stretch from the start in which finitely many times are not in general position, each with
an event step, holds every closed property. -/
theorem HoldsBetween.of_hasEventStep (hP : IsMovieClosed P deaths) {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1)
    (h₀ : T.IsGenericOver 0 univ) (h₁ : T.IsGenericOver c univ)
    (hfin : {τ ∈ Icc (0 : ℝ) c | ¬ T.IsGenericOver τ univ}.Finite)
    (hev : ∀ τ ∈ Icc (0 : ℝ) c, ¬ T.IsGenericOver τ univ → T.HasEventStep P τ) :
    T.HoldsBetween P 0 c := by
  suffices main : ∀ s : Finset ℝ, ∀ T : LinkCobordism L₀ L₁, ∀ c ∈ Ioc (0 : ℝ) 1,
      T.IsGenericOver 0 univ → T.IsGenericOver c univ →
      (∀ τ ∈ Icc 0 c, ¬ T.IsGenericOver τ univ → τ ∈ s ∧ T.HasEventStep P τ) →
      T.HoldsBetween P 0 c from
    main hfin.toFinset T c hc h₀ h₁ fun τ hτ hg => ⟨hfin.mem_toFinset.2 ⟨hτ, hg⟩, hev τ hτ hg⟩
  intro s
  induction s using Finset.induction_on_max with
  | empty =>
    intro T c hc _ _ hs
    exact .of_isGenericOver hP hc.1 (Icc_subset_Icc_right hc.2) fun τ hτ =>
      by_contra fun hg => Finset.notMem_empty τ (hs τ hτ hg).1
  | insert t s hlt ih =>
    intro T c hc h₀ hgc hs
    by_cases ht : t ∈ Icc 0 c ∧ ¬ T.IsGenericOver t univ
    swap
    · exact ih T c hc h₀ hgc fun τ hτ hg =>
        ⟨(Finset.mem_insert.1 (hs τ hτ hg).1).resolve_left fun e => ht (e ▸ ⟨hτ, hg⟩),
          (hs τ hτ hg).2⟩
    obtain ⟨htc, htg⟩ := ht
    have ht0 : 0 < t := lt_of_le_of_ne htc.1 fun e => htg (e ▸ h₀)
    have htlt : t < c := lt_of_le_of_ne htc.2 fun e => htg (e ▸ hgc)
    obtain ⟨ε, hε, hεt, hεc, hεs⟩ : ∃ ε, 0 < ε ∧ ε < t ∧ ε < c - t ∧ ∀ x ∈ s, ε < t - x :=
      ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and
        (((eventually_lt_nhds ht0).and
        ((eventually_lt_nhds (sub_pos.2 htlt)).and ((eventually_all_finset s).2 fun x hx =>
          eventually_lt_nhds (sub_pos.2 (hlt x hx))))).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨a', a, b, b', H, hta, haa, hat, htb, hbb, hbt, hH, hstep⟩ := (hs t htc htg).2 ε hε
    have ha : 0 < a' := by linarith
    have hb : b' < c := by linarith
    obtain ⟨Φ, hΦ⟩ := hH.exists_map (L₀ := L₀) (L₁ := L₁) ha (hb.trans_le hc.2)
    obtain ⟨hcar, hfr, -, hout, -⟩ := hΦ T
    obtain ⟨hwin, ⟨A, hA⟩, ⟨B, hB⟩, hhold⟩ := hstep (Φ T) hcar hfr
    have hsame : ∀ τ ∈ Icc 0 c, τ ∉ Ioo a' b' → T.IsGenericOver τ univ →
        (Φ T).IsGenericOver τ univ := fun τ hτ hne hg =>
      hg.congr_time ⟨hτ.1, hτ.2.trans hc.2⟩ fun p u v hp =>
        (hout p u v (by rwa [hp])).symm
    have hga : (Φ T).IsGenericOver a univ := hwin a ⟨haa.le, by linarith⟩ fun h => h.1.false
    have hgb : (Φ T).IsGenericOver b univ := hwin b ⟨by linarith, hbb.le⟩ fun h => h.2.false
    have hbefore : (Φ T).HoldsBetween P 0 a := by
      refine ih (Φ T) a ⟨by linarith, by linarith [hc.2]⟩
        (hsame 0 ⟨le_rfl, hc.1.le⟩ (fun h => by linarith [h.1]) h₀) hga fun τ hτ hg => ?_
      have hτa : τ < a' := not_le.1 fun h =>
        hg (hwin τ ⟨h, by linarith [hτ.2]⟩ fun h' => hτ.2.not_gt h'.1)
      have hτc : τ ∈ Icc 0 c := ⟨hτ.1, by linarith [hτ.2]⟩
      have hgT : ¬ T.IsGenericOver τ univ := fun h =>
        hg (hsame τ hτc (fun h' => hτa.not_gt h'.1) h)
      obtain ⟨hmem, hst⟩ := hs τ hτc hgT
      exact ⟨(Finset.mem_insert.1 hmem).resolve_left fun e => by linarith,
        hst.congr (c := 0) (d := a') ⟨lt_of_le_of_ne hτ.1 fun e => hgT (e ▸ h₀), hτa⟩
          (Icc_subset_Icc_right (by linarith [hc.2])) fun p u v hp =>
            (hout p u v fun h' => hp.2.not_gt h'.1).symm⟩
    have hafter : (Φ T).HoldsBetween P b c := by
      refine .of_isGenericOver hP (by linarith) (Icc_subset_Icc (by linarith) hc.2) fun τ hτ => ?_
      rcases le_or_gt τ b' with h | h
      · exact hwin τ ⟨by linarith [hτ.1], h⟩ fun h' => hτ.1.not_gt h'.2
      · refine hsame τ ⟨by linarith [hτ.1], hτ.2⟩ (fun h' => h.not_gt h'.2) (by_contra fun hg => ?_)
        have hmem := (hs τ ⟨by linarith [hτ.1], hτ.2⟩ hg).1
        rcases Finset.mem_insert.1 hmem with rfl | hx
        · linarith
        · linarith [hlt τ hx]
    exact ((hbefore.trans hhold hP (by linarith) (hat.trans htb) le_rfl (by linarith [hc.2]) hA
      hga).trans hafter hP (by linarith) (by linarith) le_rfl hc.2 hB hgb).of_window hP hH ha hb
      hc.1 hcar hfr

end Canon.LinkCobordism

end
