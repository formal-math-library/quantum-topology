/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Recognition.Collar
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Recognition.LiftedDisc

/-!
# The order of the ends of an arc around a fan

A boundary side which both leaves and arrives at one cusp carries both ends of a simple arc
around the fan of this cusp.  The end at which the arc leaves is nearer to the first vertex of the
side: otherwise, in the cover by the free group on the edges, the translate of the lifted arc by
the word of the fan would start on the rim of the disc between the lifted arc and the lifted
detour, enter it, and not be able to leave it.

## Main statements

* `Surface.IdealRealization.lt_of_homotopicRel_fanPath`: the order of the ends.
-/

open scoped Manifold Topology unitInterval
open Set Metric Skein Skein.MullerBasisProof

noncomputable section

namespace Surface.IdealRealization

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)] {c A B : ℝ} {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F}
  {k : ℕ → Fin 3} {ψ : EuclideanHalfSpace 2 → IdealRealization side}
  {γ : ℝ → IdealRealization side}

/-- **The ends of an arc around a fan with one boundary side are in their order.** -/
theorem lt_of_homotopicRel_fanPath (h : IsBoundaryFan hs.out c₀ n a k)
    (hψ : IsCuspCorner (a 0) (k 0) c ψ) (hc : 0 < c) (hc' : c ≤ 1 / 16)
    (hsame : (a 0, k 0) = (a (n - 1), k (n - 1) + 2))
    (hγ : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγb : ∀ s ∈ Icc (0 : ℝ) 1,
      (γ s ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ s = 0 ∨ s = 1))
    (hA : A ∈ Ioo (0 : ℝ) 1) (hB : B ∈ Ioo (0 : ℝ) 1) (h0 : γ 0 = sidePt side (a 0) (k 0) A)
    (h1 : γ 1 = sidePt side (a (n - 1)) (k (n - 1) + 2) B)
    {γ' : ℝ → IdealRealization side} (hγ' : IsFanPath side n a k γ')
    {g₀ g : C(I, IdealRealization side)} (hg₀ : ∀ s : I, g₀ s = γ s) (hg : ∀ s : I, g s = γ' s)
    (hh : g₀.HomotopicRel g {0, 1}) : A < B := by
  have hP := (isTranslateCover_crossingSide (side := side)).sideLeTwo hs.out
  have : Fact (SideLeTwo (crossingSide side)) := ⟨hP⟩
  have : T2Space (IdealRealization (crossingSide side)) := t2Space_of_sideLeTwo hP
  obtain ⟨ha, hk⟩ := Prod.mk.inj hsame
  have hn : 2 ≤ n := by
    by_contra hn
    have hn0 : n - 1 = 0 := by omega
    rw [hn0] at hk
    simp at hk
  have hne : A ≠ B := fun e => zero_ne_one (hγi (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) (by rw [h0, h1, ← ha, ← hk, e]))
  refine lt_of_le_of_ne (not_lt.1 fun hBA => ?_) hne
  obtain ⟨s₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (continuous_cuspRadius.comp_continuousOn hγ)
  obtain ⟨r, hr, hr', hrB, hrA, hrm⟩ :
      ∃ r, 0 < r ∧ r ≤ c / 2 ∧ r < B ∧ A < 1 - r ∧ r < cuspRadius side (γ s₀) := by
    set m := min (min (c / 2) (cuspRadius side (γ s₀))) (min B (1 - A))
    have hm : 0 < m :=
      lt_min (lt_min (by linarith) (cuspRadius_pos _)) (lt_min hB.1 (by linarith [hA.2]))
    have l1 : m ≤ c / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have l2 : m ≤ cuspRadius side (γ s₀) := (min_le_left _ _).trans (min_le_right _ _)
    have l3 : m ≤ B := (min_le_right _ _).trans (min_le_left _ _)
    have l4 : m ≤ 1 - A := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨m / 2, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hA₁ : A ∈ Ioo r 1 := ⟨by linarith, hA.2⟩
  have hB₁ : B ∈ Ioo 0 (1 - r) := ⟨hB.1, by linarith⟩
  have hfar : ∀ s ∈ Icc (0 : ℝ) 1, r < cuspRadius side (γ s) := fun s hs' =>
    hrm.trans_le (hmin hs')
  obtain ⟨hW, hW2⟩ := fanWord_ne_one h hn hγ'
  obtain ⟨Γ, Q, G, hG, hGo, hGb, hrim, hΓp, hQp, hΓ0, hΓ1, hQlow, hQhigh⟩ :=
    exists_liftedDisc h hψ hc hc' hn hr hr' hA₁ hB₁ hγi hγb hfar h0 h1 hγ' hg₀ hg hh
  obtain ⟨-, hqb, -⟩ := fanDetour_spec h hψ hc hc' hr hr' hA₁ hB₁
  obtain ⟨-, hq₁, -⟩ := fanDetour_eq (A := A) (B := B) h hψ hc hc' hr hr'
  set q := fanDetour ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B
  set W := fanWord side n a k with hWdef
  set π := (isTranslateCover_crossingSide (side := side)).proj with hπ
  rw [← ha, ← hk] at hΓ1 hQhigh
  have hbW : ∀ v : FreeGroup E, IsBoundarySide (crossingSide side) (v, a 0) (k 0) :=
    fun v => isBoundarySide_crossingSide h.first v
  -- a point of the arc is on the detour at an end only
  have hmid : ∀ u : I, ∀ s ∈ Icc (0 : ℝ) 1, π (Q u) = γ s →
      s = 0 ∨ s = 1 := by
    intro u s hs' e
    rw [hQp] at e
    by_cases hbt : 1 ≤ |detourTime u|
    · exact (hγb s hs').1 (e ▸ (hqb _ (detourTime_spec u.2).1).2 hbt)
    · obtain ⟨t1, t2⟩ := abs_lt.1 (not_le.1 hbt)
      have h2 := hfar s hs'
      rw [← e, hq₁ _ ⟨t1.le, t2.le⟩,
        (cuspArc_spec hψ h.first hc hc' hr hr' ⟨t1.le, t2.le⟩).1] at h2
      exact absurd h2 (lt_irrefl _)
  -- the translate of the lifted arc
  set c' : ℝ → IdealRealization (crossingSide side) := fun s =>
    crossingTranslate W (Γ (projIcc 0 1 zero_le_one s))
  have hc'c : Continuous c' :=
    (continuous_crossingTranslate W).comp (Γ.continuous.comp continuous_projIcc)
  have hc'p : ∀ s ∈ Icc (0 : ℝ) 1, π (c' s) = γ s := fun s hs' => by
    show π (crossingTranslate W (Γ (projIcc 0 1 zero_le_one s))) = _
    rw [hπ, proj_crossingTranslate, ← hπ, hΓp, projIcc_of_mem _ hs']
  have hc'Γ : ∀ s ∈ Icc (0 : ℝ) 1, c' s ∉ range Γ := by
    rintro s hs' ⟨u, e⟩
    have e' : γ u = γ s := by rw [← hΓp u, e]; exact hc'p s hs'
    have hu : u = projIcc 0 1 zero_le_one s := by
      rw [projIcc_of_mem _ hs']
      exact Subtype.ext (hγi u.2 hs' e')
    rw [hu] at e
    exact hW (eq_one_of_crossingTranslate hs.out e.symm)
  have hc'0 : c' 0 = sidePt (crossingSide side) (W, a 0) (k 0) A := by
    show crossingTranslate W (Γ (projIcc 0 1 zero_le_one 0)) = _
    rw [projIcc_left, show Γ (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = Γ 0 from rfl, hΓ0,
      crossingTranslate_sidePt _ _ _ _ hA, mul_one]
  have hc'1 : c' 1 = sidePt (crossingSide side) (W * W, a 0) (k 0) B := by
    show crossingTranslate W (Γ (projIcc 0 1 zero_le_one 1)) = _
    rw [projIcc_right, show Γ (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = Γ 1 from rfl, hΓ1,
      crossingTranslate_sidePt _ _ _ _ hB]
  -- it starts on the rim
  set K := range Γ ∪ Q '' {s : I | 1 / 2 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 3 / 4}
  have hK : IsClosed K := by
    refine (isCompact_range Γ.continuous).isClosed.union
      (IsCompact.image ?_ Q.continuous).isClosed
    exact ((isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)).isCompact
  have hlowm : ∀ u : I, (u : ℝ) ≤ 1 / 2 → A + 2 * u * (r - A) ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨by nlinarith [hA₁.1, hA₁.2, u.2.1], by nlinarith [hA₁.1, hA₁.2, u.2.1]⟩
  have hhighm : ∀ u : I, 3 / 4 ≤ (u : ℝ) →
      1 - r + (4 * u - 3) * (B - (1 - r)) ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨by nlinarith [hB₁.1, hB₁.2, u.2.2], by nlinarith [hB₁.2, u.2.2]⟩
  have hrimK : G '' sphere 0 1 ⊆
      K ∪ (𝓡∂ 2).boundary (IdealRealization (crossingSide side)) := by
    rw [hrim]
    rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact Or.inl (Or.inl ⟨u, rfl⟩)
    rcases le_total (u : ℝ) (1 / 2) with h' | h'
    · rw [hQlow u h']
      exact Or.inr (sidePt_mem_boundary (hbW 1) (hlowm u h'))
    rcases le_total (u : ℝ) (3 / 4) with h'' | h''
    · exact Or.inl (Or.inr (mem_image_of_mem Q ⟨h', h''⟩))
    · rw [hQhigh u h'']
      exact Or.inr (sidePt_mem_boundary (hbW W) (hhighm u h''))
  have h0rim : c' 0 ∈ G '' sphere 0 1 := by
    set δ := (A - B) / (1 - r - B) with hδ
    have hd : 0 < 1 - r - B := by linarith
    have hδ01 : δ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
    have hδe : δ * (1 - r - B) = A - B := div_mul_cancel₀ _ hd.ne'
    rw [hrim, hc'0]
    refine Or.inr ⟨⟨1 - δ / 4, ⟨by linarith [hδ01.2], by linarith [hδ01.1]⟩⟩, ?_⟩
    rw [hQhigh _ (show (3 : ℝ) / 4 ≤ 1 - δ / 4 by linarith [hδ01.2])]
    congr 1
    linarith
  have h0K : c' 0 ∉ K := by
    rintro (h' | ⟨u, ⟨hu, hu'⟩, e⟩)
    · exact hc'Γ 0 (left_mem_Icc.2 zero_le_one) h'
    have e' : π (Q u) = γ 0 := by rw [e, hc'p 0 (left_mem_Icc.2 zero_le_one)]
    rw [hQp] at e'
    obtain ⟨-, hlo, hhi⟩ := detourTime_spec u.2
    have hτ : detourTime u ∈ Icc (-1 : ℝ) 1 :=
      ⟨le_max_of_le_left (by linarith), max_le (by linarith) (by linarith)⟩
    have h2 := hfar 0 (left_mem_Icc.2 zero_le_one)
    rw [← e', hq₁ _ hτ, (cuspArc_spec hψ h.first hc hc' hr hr' hτ).1] at h2
    exact lt_irrefl _ h2
  have hoff : ∀ s ∈ Ioo (0 : ℝ) 1, c' s ∉ G '' sphere 0 1 ∧
      c' s ∉ sidePt (crossingSide side) (W, a 0) (k 0) '' Ioo 0 1 := by
    intro s hs'
    have hs1 : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs'
    refine ⟨fun h' => ?_, ?_⟩
    · rw [hrim] at h'
      rcases h' with h' | ⟨u, e⟩
      · exact hc'Γ s hs1 h'
      · rcases hmid u s hs1 (by rw [e, hc'p s hs1]) with h2 | h2
        · exact hs'.1.ne' h2
        · exact hs'.2.ne h2
    · rintro ⟨v, hv, e⟩
      have e' : γ s = sidePt side (a 0) (k 0) v := by
        rw [← hc'p s hs1, ← e, hπ, proj_sidePt _ _ _ hv]
      rcases (hγb s hs1).1 (e' ▸ sidePt_mem_boundary h.first hv) with h2 | h2
      · exact hs'.1.ne' h2
      · exact hs'.2.ne h2
  -- so it ends in the disc, on a translate on which the disc has no boundary point
  obtain ⟨z, hz, ez⟩ := mem_disc_of_enters hG hGb hGo (hbW W) hA hK hrimK hc'c.continuousOn
    hc'0 h0rim h0K hoff
  have hb1 : c' 1 ∈ (𝓡∂ 2).boundary (IdealRealization (crossingSide side)) :=
    hc'1 ▸ sidePt_mem_boundary (hbW (W * W)) hB
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hz' | hz'
  · exact hGb z (mem_ball_zero_iff.2 hz') (ez ▸ hb1)
  have hmem : c' 1 ∈ range Γ ∪ range Q := hrim ▸ ⟨z, mem_sphere_zero_iff_norm.2 hz', ez⟩
  rcases hmem with h' | ⟨u, e⟩
  · exact hc'Γ 1 (right_mem_Icc.2 zero_le_one) h'
  rcases le_or_gt (u : ℝ) (1 / 2) with h' | h'
  · rw [hQlow u h', hc'1] at e
    exact hW2 (congrArg (fun p => p.1.1)
      (eq_of_sidePt_eq (hbW (W * W)) hB (hlowm u h') e).1).symm
  rcases le_or_gt (3 / 4 : ℝ) u with h'' | h''
  · rw [hQhigh u h'', hc'1] at e
    exact hW (mul_eq_left.1 (congrArg (fun p => p.1.1)
      (eq_of_sidePt_eq (hbW (W * W)) hB (hhighm u h'') e).1).symm)
  · have e' : π (Q u) = γ 1 := by rw [e, hc'p 1 (right_mem_Icc.2 zero_le_one)]
    rw [hQp] at e'
    have hτ : detourTime u ∈ Icc (-1 : ℝ) 1 :=
      ⟨le_max_of_le_left (by linarith), max_le (by linarith) (by linarith)⟩
    have h2 := hfar 1 (right_mem_Icc.2 zero_le_one)
    rw [← e', hq₁ _ hτ, (cuspArc_spec hψ h.first hc hc' hr hr' hτ).1] at h2
    exact lt_irrefl _ h2

end Surface.IdealRealization
