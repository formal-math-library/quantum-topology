/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Recognition.Double
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Recognition.FanLoop
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Recognition.Spanning
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Recognition.Translate

/-!
# The lifts of an arc around a fan and of its detour

An arc which is homotopic with fixed ends to a path around a fan and the detour through the
depth of the cusp lift, in the cover by the free group on the edges, to paths from the first to
the last translate of the fan, the last one moved by the word of the crossings of the fan.  The
two runs of the lifted detour are on the translates of the two sides, so, as the word of a fan
with two corners or more is not `1`, the lifted detour is simple and bounds a disc with the
lifted arc even where the two sides are one.

## Main definitions and statements

* `Surface.IdealRealization.fanWord`: the word of the crossings of a fan.
* `Surface.IdealRealization.exists_liftedDisc`: the disc in the cover.
-/

open scoped Manifold Topology unitInterval
open Set Metric Skein Skein.MullerBasisProof

noncomputable section

namespace Surface.IdealRealization

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E}

/-- The element of the free group on the edges of the crossings inside a fan. -/
def fanWord (side : F → Fin 3 → E) (n : ℕ) (a : ℕ → F) (k : ℕ → Fin 3) : FreeGroup E :=
  FreeGroup.mk (crossingWord side (n - 1) a fun j => k j + 2)

variable [Finite F] [Nonempty F] [hs : Fact (SideLeTwo side)] {c r A B : ℝ}
  {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F} {k : ℕ → Fin 3}
  {ψ : EuclideanHalfSpace 2 → IdealRealization side} {γ : ℝ → IdealRealization side}
  (h : IsBoundaryFan hs.out c₀ n a k)

omit [Nonempty F] in
include h in
/-- **The word of a fan with two corners or more is neither `1` nor of order two.** -/
theorem fanWord_ne_one (hn : 2 ≤ n) {γ' : ℝ → IdealRealization side}
    (hγ' : IsFanPath side n a k γ') :
    fanWord side n a k ≠ 1 ∧ fanWord side n a k * fanWord side n a k ≠ 1 := by
  classical
  obtain ⟨t, x, hx, -, -, -⟩ := hγ'
  have hred : FreeGroup.IsReduced (crossingWord side (n - 1) a fun j => k j + 2) :=
    hx.isReduced_crossingWord hs.out fun i hi => by
      rw [h.partner_eq i (by omega)]
      simp
  have hne : fanWord side n a k ≠ 1 := by
    intro e
    have e' : FreeGroup.toWord (fanWord side n a k) = [] := by rw [e, FreeGroup.toWord_one]
    rw [fanWord, FreeGroup.toWord_mk, hred.reduce_eq] at e'
    have hl := congrArg List.length e'
    simp [crossingWord] at hl
    omega
  refine ⟨hne, fun e => hne (pow_left_injective (M := FreeGroup E) two_ne_zero ?_)⟩
  simpa [sq] using e

variable (hψ : IsCuspCorner (a 0) (k 0) c ψ) (hc : 0 < c) (hc' : c ≤ 1 / 16)

include h hψ hc hc' in
/-- **The disc between the lifted arc and the lifted detour.**  The lifts `Γ`, `Q` of the arc
and of the detour start on the first side of the first translate, the detour runs on this side up
to the time `1 / 2` and from the time `3 / 4` on the last side of the translate by the word of the
fan. -/
theorem exists_liftedDisc [Fact (SideLeTwo (crossingSide side))] (hn : 2 ≤ n) (hr : 0 < r)
    (hr' : r ≤ c / 2) (hA : A ∈ Ioo r 1) (hB : B ∈ Ioo 0 (1 - r)) (hγi : InjOn γ (Icc 0 1))
    (hγb : ∀ s ∈ Icc (0 : ℝ) 1,
      (γ s ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ s = 0 ∨ s = 1))
    (hfar : ∀ s ∈ Icc (0 : ℝ) 1, r < cuspRadius side (γ s))
    (h0 : γ 0 = sidePt side (a 0) (k 0) A)
    (h1 : γ 1 = sidePt side (a (n - 1)) (k (n - 1) + 2) B)
    {γ' : ℝ → IdealRealization side} (hγ' : IsFanPath side n a k γ')
    {g₀ g : C(I, IdealRealization side)} (hg₀ : ∀ s : I, g₀ s = γ s) (hg : ∀ s : I, g s = γ' s)
    (hh : g₀.HomotopicRel g {0, 1}) :
    ∃ (Γ Q : C(I, IdealRealization (crossingSide side)))
      (G : ℂ → IdealRealization (crossingSide side)),
      Canon.IsDiscMap G ∧ IsOpen (G '' ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, G z ∉ (𝓡∂ 2).boundary (IdealRealization (crossingSide side))) ∧
      G '' sphere 0 1 = range Γ ∪ range Q ∧
      (∀ s : I, (isTranslateCover_crossingSide (side := side)).proj (Γ s) = γ s) ∧
      (∀ s : I, (isTranslateCover_crossingSide (side := side)).proj (Q s) =
        fanDetour ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B (detourTime s)) ∧
      Γ 0 = sidePt (crossingSide side) (1, a 0) (k 0) A ∧
      Γ 1 = sidePt (crossingSide side) (fanWord side n a k, a (n - 1)) (k (n - 1) + 2) B ∧
      (∀ s : I, (s : ℝ) ≤ 1 / 2 →
        Q s = sidePt (crossingSide side) (1, a 0) (k 0) (A + 2 * s * (r - A))) ∧
      ∀ s : I, 3 / 4 ≤ (s : ℝ) →
        Q s = sidePt (crossingSide side) (fanWord side n a k, a (n - 1)) (k (n - 1) + 2)
          (1 - r + (4 * s - 3) * (B - (1 - r))) := by
  obtain ⟨hW, -⟩ := fanWord_ne_one h hn hγ'
  set W := fanWord side n a k with hWdef
  set π := (isTranslateCover_crossingSide (side := side)).proj with hπ
  have cov : IsCoveringMap π := isCoveringMap_crossingSide hs.out
  obtain ⟨hqc, hqb, -⟩ := fanDetour_spec h hψ hc hc' hr hr' hA hB
  obtain ⟨hq₀, hq₁, hq₂⟩ := fanDetour_eq (A := A) (B := B) h hψ hc hc' hr hr'
  set q := fanDetour ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B
  have hA01 : A ∈ Ioo (0 : ℝ) 1 := ⟨hr.trans hA.1, hA.2⟩
  have hB01 : B ∈ Ioo (0 : ℝ) 1 := ⟨hB.1, by linarith [hB.2]⟩
  have hends := ends_eq_of_homotopicRel hg₀ hg hh
  let g₁ : C(I, IdealRealization side) := ⟨fun s : I => q (detourTime s),
    hqc.comp_continuous (by unfold detourTime; fun_prop) fun s => (detourTime_spec s.2).1⟩
  have hh₁ : g.HomotopicRel g₁ {0, 1} :=
    fanDetour_homotopicRel h hψ hc hc' hr hr' hA hB hγ' (hends.1.trans h0) (hends.2.trans h1)
      hg fun _ => rfl
  -- the start and the end in the cover
  set e₀ := sidePt (crossingSide side) (1, a 0) (k 0) A with he₀
  have hπ₀ : π e₀ = γ 0 := by rw [h0]; exact proj_sidePt 1 (a 0) (k 0) hA01
  have hg₀0 : g₀ 0 = π e₀ := by rw [hπ₀, hg₀]; rfl
  have hg0 : g 0 = π e₀ := by rw [hπ₀, ← hends.1, hg]; rfl
  have hg₁0 : g₁ 0 = π e₀ := by
    rw [hπ₀, h0]
    show q (detourTime ((0 : I) : ℝ)) = _
    rw [Icc.coe_zero, hq₀ _ ((detourTime_spec (s := 0) (by norm_num)).2.1.2 (by norm_num))]
    norm_num [detourTime]
  set Γ := cov.liftPath g₀ e₀ hg₀0
  set Q := cov.liftPath g₁ e₀ hg₁0
  have hΓ1 : Γ 1 = sidePt (crossingSide side) (W, a (n - 1)) (k (n - 1) + 2) B := by
    rw [show Γ 1 = cov.liftPath g e₀ hg0 1 from
      cov.liftPath_apply_one_eq_of_homotopicRel hh e₀ hg₀0 hg0]
    obtain ⟨t, x, hx, -, hfirst, hlast⟩ := hγ'
    have hx0 : x 0 0 = ⟨sideAt (k 0) A, sideAt_mem _ hA01.1 hA01.2⟩ :=
      (eq_of_mk_eq_mk_of_isBoundarySide hs.out (x := ⟨sideAt (k 0) A, sideAt_mem _ hA01.1 hA01.2⟩)
        (sideAt_add_two _ _) h.first (g := a 0) (by
          rw [← sidePt_eq_mk _ _ hA01, ← h0, ← hends.1, hx.eq_mk 0 (Nat.zero_le _) 0
            ⟨hx.start.le, (hx.time_mem (i := 0 + 1) (by omega)).1⟩])).2
    have hx1 : x (n - 1) 1 = ⟨sideAt (k (n - 1) + 2) B, sideAt_mem _ hB01.1 hB01.2⟩ :=
      (eq_of_mk_eq_mk_of_isBoundarySide hs.out
        (x := ⟨sideAt (k (n - 1) + 2) B, sideAt_mem _ hB01.1 hB01.2⟩)
        (sideAt_add_two _ _) h.last (g := a (n - 1)) (by
          rw [← sidePt_eq_mk _ _ hB01, ← h1, ← hends.2, hx.eq_mk (n - 1) le_rfl 1
            ⟨(hx.time_mem (i := n - 1) (by omega)).2, hx.finish.ge⟩])).2
    have he : e₀ = IdealRealization.mk (crossingSide side) (1, a 0) (x 0 0) := by
      rw [hx0, he₀, sidePt_eq_mk _ _ hA01]
    simp only [he]
    rw [hx.liftPath_eq hs.out hg (by rw [hg0, he]), hx1, sidePt_eq_mk _ _ hB01]
    rfl
  have hQ1 : Q 1 = Γ 1 :=
    (cov.liftPath_apply_one_eq_of_homotopicRel (hh.trans hh₁) e₀ hg₀0 hg₁0).symm
  have hΓp : ∀ s, π (Γ s) = γ s := fun s =>
    (congrFun (cov.liftPath_lifts g₀ e₀ hg₀0) s).trans (hg₀ s)
  have hQp : ∀ s, π (Q s) = q (detourTime s) := fun s =>
    congrFun (cov.liftPath_lifts g₁ e₀ hg₁0) s
  set Q' : ℝ → IdealRealization (crossingSide side) := fun s => Q (projIcc 0 1 zero_le_one s)
  have hQ'c : Continuous Q' := Q.continuous.comp continuous_projIcc
  have hQ' : ∀ s : I, Q' s = Q s := fun s => by
    show Q (projIcc 0 1 zero_le_one (s : ℝ)) = Q s
    rw [projIcc_val]
  -- the two runs
  have hlow : EqOn Q' (fun s => sidePt (crossingSide side) (1, a 0) (k 0) (A + 2 * s * (r - A)))
      (Icc 0 (1 / 2)) := by
    have hm : ∀ s ∈ Icc (0 : ℝ) (1 / 2), A + 2 * s * (r - A) ∈ Ioo (0 : ℝ) 1 := fun s hs' =>
      ⟨by nlinarith [hA.1, hA.2, hs'.1, hs'.2], by nlinarith [hA.1, hA.2, hs'.1, hs'.2]⟩
    refine cov.eqOn_of_comp_eqOn isPreconnected_Icc hQ'c.continuousOn
      ((continuousOn_sidePt _ _).comp (by fun_prop) hm) (fun s hs' => ?_)
      (left_mem_Icc.2 (by norm_num)) ?_
    · have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs'.1, hs'.2.trans (by norm_num)⟩
      show π (Q (projIcc 0 1 zero_le_one s)) = π (sidePt _ _ _ _)
      rw [hQp, projIcc_of_mem _ hs1, hπ, proj_sidePt _ _ _ (hm s hs'),
        hq₀ _ ((detourTime_spec hs1).2.1.2 hs'.2), detourTime, max_eq_left (by linarith [hs'.2])]
      congr 1
      ring
    · show Q (projIcc 0 1 zero_le_one 0) = _
      rw [projIcc_left, show Q (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = Q 0 from rfl,
        cov.liftPath_zero]
      simp [he₀]
  have hhigh : EqOn Q' (fun s => sidePt (crossingSide side) (W, a (n - 1)) (k (n - 1) + 2)
      (1 - r + (4 * s - 3) * (B - (1 - r)))) (Icc (3 / 4) 1) := by
    have hm : ∀ s ∈ Icc (3 / 4 : ℝ) 1, 1 - r + (4 * s - 3) * (B - (1 - r)) ∈ Ioo (0 : ℝ) 1 :=
      fun s hs' => ⟨by nlinarith [hB.1, hB.2, hs'.1, hs'.2], by nlinarith [hB.2, hs'.1, hs'.2]⟩
    refine cov.eqOn_of_comp_eqOn isPreconnected_Icc hQ'c.continuousOn
      ((continuousOn_sidePt _ _).comp (by fun_prop) hm) (fun s hs' => ?_)
      (right_mem_Icc.2 (by norm_num)) ?_
    · have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hs'.1, hs'.2⟩
      show π (Q (projIcc 0 1 zero_le_one s)) = π (sidePt _ _ _ _)
      rw [hQp, projIcc_of_mem _ hs1, hπ, proj_sidePt _ _ _ (hm s hs'),
        hq₂ _ ((detourTime_spec hs1).2.2.2 hs'.1), detourTime, max_eq_right (by linarith [hs'.1])]
      congr 1
      ring
    · show Q (projIcc 0 1 zero_le_one 1) = _
      rw [projIcc_right, show Q (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = Q 1 from rfl, hQ1, hΓ1]
      congr 1
      ring
  have hQlow : ∀ s : I, (s : ℝ) ≤ 1 / 2 →
      Q s = sidePt (crossingSide side) (1, a 0) (k 0) (A + 2 * s * (r - A)) := fun s hs' =>
    (hQ' s).symm.trans (hlow ⟨s.2.1, hs'⟩)
  have hQhigh : ∀ s : I, 3 / 4 ≤ (s : ℝ) → Q s = sidePt (crossingSide side) (W, a (n - 1))
      (k (n - 1) + 2) (1 - r + (4 * s - 3) * (B - (1 - r))) := fun s hs' =>
    (hQ' s).symm.trans (hhigh ⟨hs', s.2.2⟩)
  -- they are simple
  have hΓi : Function.Injective Γ := fun s t e => Subtype.ext (hγi s.2 t.2 (by
    rw [← hΓp s, ← hΓp t, e]))
  have hQi : Function.Injective Q := by
    intro s t e
    have e' : q (detourTime s) = q (detourTime t) := by rw [← hQp s, ← hQp t, e]
    obtain ⟨hsm, hs₀, hs₁⟩ := detourTime_spec s.2
    obtain ⟨htm, ht₀, ht₁⟩ := detourTime_spec t.2
    by_cases hb : 1 ≤ |detourTime s|
    swap
    · have hbt : ¬ 1 ≤ |detourTime t| := fun hbt =>
        hb ((hqb _ hsm).1 (e' ▸ (hqb _ htm).2 hbt))
      obtain ⟨s1, s2⟩ := abs_lt.1 (not_le.1 hb)
      obtain ⟨t1, t2⟩ := abs_lt.1 (not_le.1 hbt)
      rw [hq₁ _ ⟨s1.le, s2.le⟩, hq₁ _ ⟨t1.le, t2.le⟩] at e'
      exact Subtype.ext (strictMono_detourTime.injective
        ((cuspArc_spec hψ h.first hc hc' hr hr' ⟨t1.le, t2.le⟩).2.2 _ ⟨s1.le, s2.le⟩ e'))
    have hbt : 1 ≤ |detourTime t| := (hqb _ htm).1 (e' ▸ (hqb _ hsm).2 hb)
    have hlowm : ∀ u : I, (u : ℝ) ≤ 1 / 2 → A + 2 * u * (r - A) ∈ Ioo (0 : ℝ) 1 := fun u hu =>
      ⟨by nlinarith [hA.1, hA.2, u.2.1], by nlinarith [hA.1, hA.2, u.2.1]⟩
    have hhighm : ∀ u : I, 3 / 4 ≤ (u : ℝ) →
        1 - r + (4 * u - 3) * (B - (1 - r)) ∈ Ioo (0 : ℝ) 1 := fun u hu =>
      ⟨by nlinarith [hB.1, hB.2, u.2.2], by nlinarith [hB.2, u.2.2]⟩
    have hbf := isBoundarySide_crossingSide h.first 1
    have hbl := isBoundarySide_crossingSide h.last W
    rcases le_abs.1 hb with a' | a' <;> rcases le_abs.1 hbt with b' | b'
    · have u₁ := hs₁.1 a'
      have u₂ := ht₁.1 b'
      rw [hQhigh s u₁, hQhigh t u₂] at e
      obtain ⟨-, e''⟩ := eq_of_sidePt_eq hbl (hhighm t u₂) (hhighm s u₁) e
      exact Subtype.ext (by nlinarith [hB.2])
    · have u₁ := hs₁.1 a'
      have u₂ := ht₀.1 (by linarith)
      rw [hQhigh s u₁, hQlow t u₂] at e
      exact absurd (congrArg (fun p => p.1.1) (eq_of_sidePt_eq hbf (hlowm t u₂) (hhighm s u₁) e).1)
        hW
    · have u₁ := hs₀.1 (by linarith)
      have u₂ := ht₁.1 b'
      rw [hQlow s u₁, hQhigh t u₂] at e
      exact absurd
        (congrArg (fun p => p.1.1) (eq_of_sidePt_eq hbl (hhighm t u₂) (hlowm s u₁) e).1).symm hW
    · have u₁ := hs₀.1 (by linarith)
      have u₂ := ht₀.1 (by linarith)
      rw [hQlow s u₁, hQlow t u₂] at e
      obtain ⟨-, e''⟩ := eq_of_sidePt_eq hbf (hlowm t u₂) (hlowm s u₁) e
      exact Subtype.ext (by nlinarith [hA.1])
  have hmeet : ∀ s t, Γ s = Q t → s = 0 ∨ s = 1 := by
    intro s t e
    have e' : γ s = q (detourTime t) := by rw [← hΓp s, ← hQp t, e]
    obtain ⟨htm, -, -⟩ := detourTime_spec t.2
    by_cases hbt : 1 ≤ |detourTime t|
    · exact ((hγb s s.2).1 (e' ▸ (hqb _ htm).2 hbt)).imp (fun e => Subtype.ext e)
        fun e => Subtype.ext e
    · obtain ⟨t1, t2⟩ := abs_lt.1 (not_le.1 hbt)
      have h2 := hfar s s.2
      rw [e', hq₁ _ ⟨t1.le, t2.le⟩,
        (cuspArc_spec hψ h.first hc hc' hr hr' ⟨t1.le, t2.le⟩).1] at h2
      exact absurd h2 (lt_irrefl _)
  obtain ⟨Φ, hΦ, hΦi, hΦimg⟩ := exists_spanning_disc
    (cov.homotopicRel_liftPath (hh.trans hh₁) e₀ hg₀0 hg₁0) hΓi hQi hmeet
  obtain ⟨G, hG, hGs, hGo, hGb⟩ := exists_discMap_of_spans hΦ hΦi
  exact ⟨Γ, Q, G, hG, hGo, hGb, hGs.trans hΦimg, hΓp, hQp, cov.liftPath_zero _ _ _, hΓ1, hQlow,
    hQhigh⟩

end Surface.IdealRealization
