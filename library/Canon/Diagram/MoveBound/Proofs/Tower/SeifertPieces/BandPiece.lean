/-
A level cut along a band is a manifold bounded by tori in which spheres bound balls.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandCutManifold

/-!
# The piece left by a band

Taking the open middle out of a band of a level leaves a manifold: beside the two sides it is an
annulus times an interval.  The two tori at the ends of the band join to one torus and the
others stay.  A ball of the level bounded by a sphere of the piece misses the band, which is
connected and reaches the frontier.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertBand.tori_seifertCut`

This file contains auxiliary lemmas only.
-/

open Set Metric Topology Real

noncomputable section

namespace LowDimensionalTopology.Tower

namespace IsSeifertBand

variable {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}
  {β : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- An angle off the middle sixth meets the band only at the two sides. -/
theorem eq_of_chart_eq (hb : IsSeifertBand X h β) {e : ℝ} (he : e = 0 ∨ e = 1)
    {τ : Circle × Circle → EuclideanSpace ℝ (Fin 3)} (hτi : Function.Injective τ)
    (hτr : range τ = connectedComponentIn (frontier X) (β (1, e, 0)))
    (hτ : ∀ z, ∀ s ∈ Icc (-2 : ℝ) 2, τ (z, Circle.exp (s * (π / 3))) = β (z, e, s))
    {z : Circle} {θ : ℝ} (hθ : θ ∈ Icc (π / 3) (5 * π / 3)) {w : Circle} {u s : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1)
    (heq : τ (z, Circle.exp θ) = β (w, u, s)) :
    s = 1 ∧ θ = π / 3 ∨ s = -1 ∧ θ = 5 * π / 3 := by
  have hs2 : s ∈ Icc (-2 : ℝ) 2 := Icc_subset_Icc (by norm_num) (by norm_num) hs
  have hbox : (w, u, s) ∈ seifertBandBox 2 := ⟨trivial, hu, hs2⟩
  have hin : β (w, u, s) ∈ connectedComponentIn (frontier X) (β (1, e, 0)) :=
    hτr ▸ ⟨_, heq⟩
  have hue : u = e := hb.eq_of_end_mem hbox he hin
  subst hue
  rw [← hτ w s hs2] at heq
  exact eq_of_exp_eq_exp_third hθ hs (congrArg Prod.snd (hτi heq))

/-- **The new torus**: what is left of the two tori at the ends and the two sides. -/
theorem exists_joined_torus (hX : IsSeifertLevel t X h) (hb : IsSeifertBand X h β) :
    ∃ Φ : C(Circle × Circle, EuclideanSpace ℝ (Fin 3)), Function.Injective Φ ∧
      range Φ ⊆ frontier (seifertCut X β) ∧
      frontier (seifertCut X β) ⊆ range Φ ∪ (frontier X \
        (connectedComponentIn (frontier X) (β (1, 0, 0)) ∪
          connectedComponentIn (frontier X) (β (1, 1, 0)))) ∧
      Disjoint (range Φ) (frontier X \
        (connectedComponentIn (frontier X) (β (1, 0, 0)) ∪
          connectedComponentIn (frontier X) (β (1, 1, 0)))) := by
  classical
  have hπ := Real.pi_pos
  obtain ⟨τ₀, hτ₀c, hτ₀i, hτ₀r, hτ₀⟩ := hb.exists_chart 0 (Or.inl rfl)
  obtain ⟨τ₁, hτ₁c, hτ₁i, hτ₁r, hτ₁⟩ := hb.exists_chart 1 (Or.inr rfl)
  set M := β '' (univ ×ˢ Icc 0 1 ×ˢ Ioo (-1) 1) with hM
  set T₀ := connectedComponentIn (frontier X) (β (1, 0, 0)) with hT₀
  set T₁ := connectedComponentIn (frontier X) (β (1, 1, 0)) with hT₁
  have hdisj : Disjoint T₀ T₁ := disjoint_left.2 fun y hy hy' =>
    hb.components_ne ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm)
  -- round the new torus: a side, what is left of a torus, the other side, the rest
  let clamp : ℝ → ℝ := fun v => (projIcc (0 : ℝ) 1 zero_le_one v : ℝ)
  have hclamp : ∀ v ∈ Icc (0 : ℝ) 1, clamp v = v := fun v hv => by
    simp [clamp, projIcc_of_mem _ hv]
  let a₁ : ℝ → ℝ := fun v => π / 3 + (v - 1) * (4 * π / 3)
  let a₀ : ℝ → ℝ := fun v => 5 * π / 3 - (v - 3) * (4 * π / 3)
  let G : Circle × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    if p.2 ≤ 1 then β (p.1, clamp p.2, 1) else
    if p.2 ≤ 2 then τ₁ (p.1, Circle.exp (a₁ p.2)) else
    if p.2 ≤ 3 then β (p.1, clamp (3 - p.2), -1) else τ₀ (p.1, Circle.exp (a₀ p.2))
  have hbox : ∀ (σ : ℝ), σ ∈ Icc (-1 : ℝ) 1 → ∀ (z : Circle) (v : ℝ),
      (z, clamp v, σ) ∈ seifertBandBox 2 := fun σ hσ z v =>
    ⟨trivial, (projIcc (0 : ℝ) 1 zero_le_one v).2,
      Icc_subset_Icc (by norm_num) (by norm_num) hσ⟩
  have hexp : Circle.exp (5 * π / 3) = Circle.exp (-1 * (π / 3)) :=
    Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
  have hGc : Continuous G := by
    refine Continuous.if_le (hb.continuousOn.comp_continuous (by fun_prop) fun p =>
        hbox 1 (by norm_num) p.1 p.2) ?_ continuous_snd continuous_const fun p hp => ?_
    · refine Continuous.if_le (hτ₁c.comp (by fun_prop)) ?_ continuous_snd continuous_const
        fun p hp => ?_
      · refine Continuous.if_le (hb.continuousOn.comp_continuous (by fun_prop) fun p =>
          hbox (-1) (by norm_num) p.1 (3 - p.2)) (hτ₀c.comp (by fun_prop)) continuous_snd
          continuous_const fun p hp => ?_
        rw [hp, sub_self, hclamp 0 (by simp), show a₀ 3 = 5 * π / 3 by simp [a₀], hexp,
          hτ₀ _ _ (by norm_num)]
      · rw [hp, if_pos (by norm_num : (2 : ℝ) ≤ 3), hclamp _ (by norm_num),
          show a₁ 2 = 5 * π / 3 by simp only [a₁]; ring, hexp, hτ₁ _ _ (by norm_num)]
        norm_num
    · rw [hp, if_pos (by norm_num : (1 : ℝ) ≤ 2), hclamp _ (by norm_num),
        show a₁ 1 = 1 * (π / 3) by simp [a₁], hτ₁ _ _ (by norm_num)]
  -- the four parts
  have hA : ∀ z, ∀ v ∈ Icc (0 : ℝ) 1, G (z, v) = β (z, v, 1) := fun z v hv => by
    simp [G, hv.2, hclamp v hv]
  have hB : ∀ z, ∀ v ∈ Ioc (1 : ℝ) 2, G (z, v) = τ₁ (z, Circle.exp (a₁ v)) := fun z v hv => by
    simp [G, not_le.2 hv.1, hv.2]
  have hC : ∀ z, ∀ v ∈ Ioc (2 : ℝ) 3, G (z, v) = β (z, 3 - v, -1) := fun z v hv => by
    simp [G, not_le.2 (lt_trans one_lt_two hv.1), not_le.2 hv.1, hv.2,
      hclamp (3 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩]
  have hD : ∀ z, ∀ v ∈ Ioi (3 : ℝ), G (z, v) = τ₀ (z, Circle.exp (a₀ v)) := fun z v hv => by
    have h3 : 3 < v := hv
    simp [G, not_le.2 (by linarith : (1 : ℝ) < v), not_le.2 (by linarith : (2 : ℝ) < v),
      not_le.2 h3]
  have hG0 : ∀ z, G (z, 4) = G (z, 0) := fun z => by
    rw [hD z 4 (by norm_num), hA z 0 (by norm_num),
      show a₀ 4 = 1 * (π / 3) by simp only [a₀]; ring, hτ₀ _ _ (by norm_num)]
  have ha₁ : ∀ v ∈ Icc (1 : ℝ) 2, a₁ v ∈ Icc (π / 3) (5 * π / 3) := fun v hv => by
    simp only [a₁]; constructor <;> nlinarith [hv.1, hv.2]
  have ha₀ : ∀ v ∈ Icc (3 : ℝ) 4, a₀ v ∈ Icc (π / 3) (5 * π / 3) := fun v hv => by
    simp only [a₀]; constructor <;> nlinarith [hv.1, hv.2]
  -- it is injective on a period
  have hBT : ∀ z v, τ₁ (z, v) ∈ T₁ := fun z v => hτ₁r ▸ mem_range_self _
  have hDT : ∀ z v, τ₀ (z, v) ∈ T₀ := fun z v => hτ₀r ▸ mem_range_self _
  have hBside : ∀ z, ∀ v ∈ Ioo (1 : ℝ) 2, ∀ w, ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (-1 : ℝ) 1,
      τ₁ (z, Circle.exp (a₁ v)) ≠ β (w, u, σ) := fun z v hv w u hu σ hσ heq => by
    rcases hb.eq_of_chart_eq (Or.inr rfl) hτ₁i hτ₁r hτ₁ (ha₁ v (Ioo_subset_Icc_self hv))
      hu hσ heq with ⟨-, e⟩ | ⟨-, e⟩ <;> simp only [a₁] at e <;> nlinarith [hv.1, hv.2]
  have hDside : ∀ z, ∀ v ∈ Ioo (3 : ℝ) 4, ∀ w, ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (-1 : ℝ) 1,
      τ₀ (z, Circle.exp (a₀ v)) ≠ β (w, u, σ) := fun z v hv w u hu σ hσ heq => by
    rcases hb.eq_of_chart_eq (Or.inl rfl) hτ₀i hτ₀r hτ₀ (ha₀ v (Ioo_subset_Icc_self hv))
      hu hσ heq with ⟨-, e⟩ | ⟨-, e⟩ <;> simp only [a₀] at e <;> nlinarith [hv.1, hv.2]
  have hin : ∀ {θ θ' : ℝ}, Circle.exp θ = Circle.exp θ' → θ - θ' ∈ Ioo (-(2 * π)) (2 * π) →
      θ = θ' := fun {θ θ'} e he => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
    have h1 : (m : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [he.2]
    have h2 : (-1 : ℝ) * (2 * π) < (m : ℝ) * (2 * π) := by linarith [he.1]
    have h3 : m < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 (by positivity)
    have h4 : -1 < m := by exact_mod_cast lt_of_mul_lt_mul_right h2 (by positivity)
    rw [show m = 0 by omega] at hm
    simpa using hm
  -- the four cases of a time
  have hcases : ∀ z, ∀ v ∈ Ico (0 : ℝ) 4,
      (v ∈ Icc (0 : ℝ) 1 ∧ G (z, v) = β (z, v, 1)) ∨
      (v ∈ Ioo (1 : ℝ) 2 ∧ G (z, v) = τ₁ (z, Circle.exp (a₁ v))) ∨
      (v ∈ Icc (2 : ℝ) 3 ∧ G (z, v) = β (z, 3 - v, -1)) ∨
      (v ∈ Ioo (3 : ℝ) 4 ∧ G (z, v) = τ₀ (z, Circle.exp (a₀ v))) := fun z v hv => by
    rcases le_or_gt v 1 with h1 | h1
    · exact Or.inl ⟨⟨hv.1, h1⟩, hA z v ⟨hv.1, h1⟩⟩
    rcases lt_trichotomy v 2 with h2 | h2 | h2
    · exact Or.inr (Or.inl ⟨⟨h1, h2⟩, hB z v ⟨h1, h2.le⟩⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨⟨h2.ge, by linarith⟩, ?_⟩))
      rw [hB z v ⟨h1, h2.le⟩, h2, show a₁ 2 = 5 * π / 3 by simp only [a₁]; ring, hexp,
        hτ₁ _ _ (by norm_num)]
      norm_num
    rcases le_or_gt v 3 with h3 | h3
    · exact Or.inr (Or.inr (Or.inl ⟨⟨h2.le, h3⟩, hC z v ⟨h2, h3⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨h3, hv.2⟩, hD z v h3⟩))
  have hGinj : InjOn G (univ ×ˢ Ico (0 : ℝ) 4) := by
    rintro ⟨z, v⟩ ⟨-, hv⟩ ⟨z', v'⟩ ⟨-, hv'⟩ heq
    have hu : ∀ {r : ℝ}, r ∈ Icc (2 : ℝ) 3 → 3 - r ∈ Icc (0 : ℝ) 1 := fun hr =>
      ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have h2 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have hside : ∀ (w : Circle) {u σ : ℝ}, u ∈ Icc (0 : ℝ) 1 → σ ∈ Icc (-1 : ℝ) 1 →
        (w, u, σ) ∈ seifertBandBox 2 := fun w {u σ} hu hσ =>
      ⟨trivial, hu, Icc_subset_Icc (by norm_num) (by norm_num) hσ⟩
    rcases hcases z v hv with ⟨hr, e⟩ | ⟨hr, e⟩ | ⟨hr, e⟩ | ⟨hr, e⟩ <;>
      rcases hcases z' v' hv' with ⟨hr', e'⟩ | ⟨hr', e'⟩ | ⟨hr', e'⟩ | ⟨hr', e'⟩ <;>
      rw [e, e'] at heq
    · simpa using hb.injOn (hside z hr h1) (hside z' hr' h1) heq
    · exact absurd heq.symm (hBside z' v' hr' z v hr 1 h1)
    · have := hb.injOn (hside z hr h1) (hside z' (hu hr') h2) heq
      norm_num at this
    · exact absurd heq.symm (hDside z' v' hr' z v hr 1 h1)
    · exact absurd heq (hBside z v hr z' v' hr' 1 h1)
    · obtain ⟨rfl, e1⟩ := Prod.mk.inj (hτ₁i heq)
      have := hin e1 (by simp only [a₁]; constructor <;> nlinarith [hr.1, hr.2, hr'.1, hr'.2])
      simp only [a₁] at this
      exact Prod.ext rfl (by nlinarith)
    · exact absurd heq (hBside z v hr z' _ (hu hr') (-1) h2)
    · exact absurd (heq ▸ hBT z _) (disjoint_left.1 hdisj (hDT z' _))
    · have := hb.injOn (hside z (hu hr) h2) (hside z' hr' h1) heq
      norm_num at this
    · exact absurd heq.symm (hBside z' v' hr' z _ (hu hr) (-1) h2)
    · simpa using hb.injOn (hside z (hu hr) h2) (hside z' (hu hr') h2) heq
    · exact absurd heq.symm (hDside z' v' hr' z _ (hu hr) (-1) h2)
    · exact absurd heq (hDside z v hr z' v' hr' 1 h1)
    · exact absurd (heq.symm ▸ hBT z' _) (disjoint_left.1 hdisj (hDT z _))
    · exact absurd heq (hDside z v hr z' _ (hu hr') (-1) h2)
    · obtain ⟨rfl, e1⟩ := Prod.mk.inj (hτ₀i heq)
      have := hin e1 (by simp only [a₀]; constructor <;> nlinarith [hr.1, hr.2, hr'.1, hr'.2])
      simp only [a₀] at this
      exact Prod.ext rfl (by nlinarith)
  -- the new torus
  let q : C(Circle × Icc (0 : ℝ) 4, Circle × Circle) :=
    ⟨fun p => (p.1, Circle.exp ((p.2 : ℝ) * (π / 2))), by fun_prop⟩
  have hqs : Function.Surjective q := fun ⟨z, w⟩ => by
    obtain ⟨α, rfl⟩ := Circle.exp_surjective w
    obtain ⟨v, hv, k, hk⟩ : ∃ v ∈ Ico (0 : ℝ) 4, ∃ k : ℤ, v * (π / 2) = α + k * (2 * π) := by
      refine ⟨toIcoMod (by norm_num : (0 : ℝ) < 4) 0 (α / (π / 2)), by
        simpa using toIcoMod_mem_Ico' (by norm_num : (0 : ℝ) < 4) (α / (π / 2)),
        -toIcoDiv (by norm_num : (0 : ℝ) < 4) 0 (α / (π / 2)), ?_⟩
      rw [toIcoMod, zsmul_eq_mul]
      push_cast
      field_simp
      ring
    exact ⟨(z, ⟨v, Ico_subset_Icc_self hv⟩), Prod.ext rfl (Circle.exp_eq_exp.2 ⟨k, hk⟩)⟩
  have hqq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hqs
  let G' : C(Circle × Icc (0 : ℝ) 4, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun p => G (p.1, p.2), hGc.comp (by fun_prop)⟩
  have hrep : ∀ p : Circle × Icc (0 : ℝ) 4, ∃ v ∈ Ico (0 : ℝ) 4, G' p = G (p.1, v) ∧
      Circle.exp ((p.2 : ℝ) * (π / 2)) = Circle.exp (v * (π / 2)) := fun p => by
    rcases p.2.2.2.lt_or_eq with hlt | heq
    · exact ⟨p.2, ⟨p.2.2.1, hlt⟩, rfl, rfl⟩
    · refine ⟨0, by norm_num, ?_, Circle.exp_eq_exp.2 ⟨1, by rw [heq]; push_cast; ring⟩⟩
      show G (p.1, p.2) = _
      rw [heq, hG0]
  have hfac : Function.FactorsThrough G' q := fun p p' e => by
    obtain ⟨v, hv, eG, ev⟩ := hrep p
    obtain ⟨v', hv', eG', ev'⟩ := hrep p'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have := hin (ev.symm.trans (e2.trans ev')) (by
      constructor <;> nlinarith [hv.1, hv.2, hv'.1, hv'.2])
    rw [eG, eG', show v = v' by nlinarith, show p.1 = p'.1 from e1]
  let Φ : C(Circle × Circle, EuclideanSpace ℝ (Fin 3)) := hqq.lift G' hfac
  have hΦ : ∀ p, Φ (q p) = G' p := fun p =>
    congrArg (fun k : C(Circle × Icc (0 : ℝ) 4, EuclideanSpace ℝ (Fin 3)) => k p)
      (hqq.lift_comp G' hfac)
  have hΦi : Function.Injective Φ := by
    intro P P' e
    obtain ⟨p, rfl⟩ := hqs P
    obtain ⟨p', rfl⟩ := hqs P'
    rw [hΦ, hΦ] at e
    obtain ⟨v, hv, eG, ev⟩ := hrep p
    obtain ⟨v', hv', eG', ev'⟩ := hrep p'
    obtain ⟨e1, e2⟩ := Prod.mk.inj (hGinj ⟨trivial, hv⟩ ⟨trivial, hv'⟩
      (eG.symm.trans (e.trans eG')))
    exact Prod.ext e1 (ev.trans ((congrArg (fun r => Circle.exp (r * (π / 2))) e2).trans ev'.symm))
  set N := range Φ with hN
  have hGN : ∀ z, ∀ v ∈ Icc (0 : ℝ) 4, G (z, v) ∈ N := fun z v hv =>
    ⟨q (z, ⟨v, hv⟩), hΦ _⟩
  -- it is the part of the frontier over the two tori
  have hfr : frontier (seifertCut X β) = frontier X \ M ∪
      β '' (univ ×ˢ Icc 0 1 ×ˢ ({-1, 1} : Set ℝ)) := by
    rw [hb.frontier_seifertCut hX.polyhedron.isCompact, seifertCut, ← inter_sdiff_assoc,
      inter_eq_left.2 hX.polyhedron.isClosed.frontier_subset]
  set F := frontier (seifertCut X β) with hF
  have hside : ∀ w, ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ ({-1, 1} : Set ℝ), β (w, u, σ) ∈ F :=
    fun w u hu σ hσ => hfr ▸ Or.inr ⟨(w, u, σ), ⟨trivial, hu, hσ⟩, rfl⟩
  have hNF : N ⊆ F := by
    rintro _ ⟨P, rfl⟩
    obtain ⟨p, rfl⟩ := hqs P
    obtain ⟨v, hv, eG, -⟩ := hrep p
    rw [hΦ, eG]
    rcases hcases p.1 v hv with ⟨hr, e⟩ | ⟨hr, e⟩ | ⟨hr, e⟩ | ⟨hr, e⟩ <;> rw [e]
    · exact hside _ _ hr _ (by simp)
    · rw [hfr]
      refine Or.inl ⟨connectedComponentIn_subset _ _ (hBT _ _), ?_⟩
      rintro ⟨⟨w, u, s⟩, ⟨-, hu, hs⟩, e'⟩
      exact hBside _ v hr w u hu s (Ioo_subset_Icc_self hs) e'.symm
    · exact hside _ _ ⟨by linarith [hr.2], by linarith [hr.1]⟩ _ (by simp)
    · rw [hfr]
      refine Or.inl ⟨connectedComponentIn_subset _ _ (hDT _ _), ?_⟩
      rintro ⟨⟨w, u, s⟩, ⟨-, hu, hs⟩, e'⟩
      exact hDside _ v hr w u hu s (Ioo_subset_Icc_self hs) e'.symm
  -- an angle in the middle sixth or a time of a period
  have hangle : ∀ w : Circle, (∃ θ ∈ Icc (π / 3) (5 * π / 3), w = Circle.exp θ) ∨
      ∃ s ∈ Ioo (-1 : ℝ) 1, w = Circle.exp (s * (π / 3)) := fun w => by
    have hb1 := Complex.neg_pi_lt_arg (w : ℂ)
    have hb2 := Complex.arg_le_pi (w : ℂ)
    have hw : w = Circle.exp (Complex.arg (w : ℂ)) := (Circle.exp_arg w).symm
    rcases lt_or_ge (Complex.arg (w : ℂ)) (π / 3) with h1 | h1
    · rcases le_or_gt (Complex.arg (w : ℂ)) (-(π / 3)) with h2 | h2
      · exact Or.inl ⟨Complex.arg (w : ℂ) + 2 * π, ⟨by linarith, by linarith⟩,
          hw.trans (Circle.exp_add_two_pi _).symm⟩
      · refine Or.inr ⟨Complex.arg (w : ℂ) / (π / 3), ⟨?_, ?_⟩, ?_⟩
        · rw [lt_div_iff₀ (by positivity)]; linarith
        · rw [div_lt_iff₀ (by positivity)]; linarith
        · rwa [div_mul_cancel₀ _ (by positivity : π / 3 ≠ 0)]
    · exact Or.inl ⟨_, ⟨h1, by linarith⟩, hw⟩
  have hcover : F ⊆ N ∪ (frontier X \ (T₀ ∪ T₁)) := by
    intro y hy
    rw [hfr] at hy
    rcases hy with ⟨hyX, hyM⟩ | ⟨⟨w, u, σ⟩, ⟨-, hu, hσ⟩, rfl⟩
    · by_cases hy0 : y ∈ T₀
      · obtain ⟨⟨z, w⟩, rfl⟩ := hτ₀r.superset hy0
        rcases hangle w with ⟨θ, hθ, rfl⟩ | ⟨s, hs, rfl⟩
        · refine Or.inl ?_
          set v := 3 + (5 * π / 3 - θ) / (4 * π / 3) with hv
          have hva : a₀ v = θ := by simp only [a₀, hv]; field_simp; ring
          have hv4 : v ∈ Icc (3 : ℝ) 4 := by
            constructor
            · rw [hv]; have : 0 ≤ (5 * π / 3 - θ) / (4 * π / 3) :=
                div_nonneg (by linarith [hθ.2]) (by positivity)
              linarith
            · rw [hv]; have : (5 * π / 3 - θ) / (4 * π / 3) ≤ 1 := by
                rw [div_le_one (by positivity)]; linarith [hθ.1]
              linarith
          rcases hv4.1.lt_or_eq with h3 | h3
          · have := hGN z v ⟨by linarith [hv4.1], hv4.2⟩
            rwa [hD z v h3, hva] at this
          · have := hGN z 3 (by norm_num)
            rw [hC z 3 (by norm_num), sub_self, ← hτ₀ z (-1) (by norm_num), ← hexp] at this
            rwa [← hva, ← h3, show a₀ 3 = 5 * π / 3 by simp [a₀]]
        · exact absurd ⟨(z, 0, s), ⟨trivial, by simp, hs⟩, (hτ₀ z s (Icc_subset_Icc
            (by norm_num) (by norm_num) (Ioo_subset_Icc_self hs))).symm⟩ hyM
      by_cases hy1 : y ∈ T₁
      · obtain ⟨⟨z, w⟩, rfl⟩ := hτ₁r.superset hy1
        rcases hangle w with ⟨θ, hθ, rfl⟩ | ⟨s, hs, rfl⟩
        · refine Or.inl ?_
          set v := 1 + (θ - π / 3) / (4 * π / 3) with hv
          have hva : a₁ v = θ := by simp only [a₁, hv]; field_simp; ring
          have hv2 : v ∈ Icc (1 : ℝ) 2 := by
            constructor
            · rw [hv]; have : 0 ≤ (θ - π / 3) / (4 * π / 3) :=
                div_nonneg (by linarith [hθ.1]) (by positivity)
              linarith
            · rw [hv]; have : (θ - π / 3) / (4 * π / 3) ≤ 1 := by
                rw [div_le_one (by positivity)]; linarith [hθ.2]
              linarith
          rcases hv2.1.lt_or_eq with h3 | h3
          · have := hGN z v ⟨by linarith [hv2.1], by linarith [hv2.2]⟩
            rwa [hB z v ⟨h3, hv2.2⟩, hva] at this
          · have := hGN z 1 (by norm_num)
            rw [hA z 1 (by norm_num), ← hτ₁ z 1 (by norm_num)] at this
            rwa [← hva, ← h3, show a₁ 1 = 1 * (π / 3) by simp [a₁]]
        · exact absurd ⟨(z, 1, s), ⟨trivial, by simp, hs⟩, (hτ₁ z s (Icc_subset_Icc
            (by norm_num) (by norm_num) (Ioo_subset_Icc_self hs))).symm⟩ hyM
      exact Or.inr ⟨hyX, fun hc => hc.elim hy0 hy1⟩
    · refine Or.inl ?_
      have hu' : u ∈ Icc (0 : ℝ) 1 := hu
      rcases hσ with rfl | rfl
      · rcases hu'.2.lt_or_eq with hlt | heq
        · have := hGN w (3 - u) ⟨by linarith, by linarith [hu'.1]⟩
          rwa [hC w (3 - u) ⟨by linarith, by linarith [hu'.1]⟩, sub_sub_cancel] at this
        · have := hGN w 2 (by norm_num)
          rw [hB w 2 (by norm_num), show a₁ 2 = 5 * π / 3 by simp only [a₁]; ring, hexp,
            hτ₁ _ _ (by norm_num)] at this
          rwa [heq]
      · have := hGN w u ⟨hu'.1, by linarith [hu'.2]⟩
        rwa [hA w u hu'] at this
  refine ⟨Φ, hΦi, hNF, hcover, disjoint_left.2 ?_⟩
  rintro _ ⟨P, rfl⟩ ⟨hPX, hPT⟩
  obtain ⟨p, rfl⟩ := hqs P
  obtain ⟨v, hv, eG, -⟩ := hrep p
  rw [hΦ, eG] at hPX hPT
  have key : ∀ w u σ, u ∈ Icc (0 : ℝ) 1 → σ ∈ Icc (-1 : ℝ) 1 →
      β (w, u, σ) ∈ frontier X → β (w, u, σ) ∈ T₀ ∪ T₁ := fun w u σ hu hσ hw => by
    have hσ' : σ ∈ Icc (-2 : ℝ) 2 := Icc_subset_Icc (by norm_num) (by norm_num) hσ
    rcases (hb.mem_frontier_iff (w, u, σ) ⟨trivial, hu, hσ'⟩).1 hw with h0 | h0 <;>
      simp only at h0 <;> subst h0
    exacts [Or.inl (hb.end_mem_component (Or.inl rfl) w hσ'),
      Or.inr (hb.end_mem_component (Or.inr rfl) w hσ')]
  rcases hcases p.1 v hv with ⟨hr, e⟩ | ⟨hr, e⟩ | ⟨hr, e⟩ | ⟨hr, e⟩ <;> rw [e] at hPX hPT
  · exact hPT (key _ _ _ hr (by norm_num) hPX)
  · exact hPT (Or.inr (hBT _ _))
  · exact hPT (key _ _ _ ⟨by linarith [hr.2], by linarith [hr.1]⟩ (by norm_num) hPX)
  · exact hPT (Or.inl (hDT _ _))

/-- **The piece left by a band is bounded by tori**: the two tori at the ends of the band join to
one and the others stay. -/
theorem tori_seifertCut (hX : IsSeifertLevel t X h) (hb : IsSeifertBand X h β) :
    ∀ x ∈ frontier (seifertCut X β),
      Nonempty (connectedComponentIn (frontier (seifertCut X β)) x ≃ₜ Circle × Circle) := by
  obtain ⟨Φ, hΦi, hNF, hcover, hNrest⟩ := hb.exists_joined_torus hX
  set T₀ := connectedComponentIn (frontier X) (β (1, 0, 0)) with hT₀
  set T₁ := connectedComponentIn (frontier X) (β (1, 1, 0)) with hT₁
  set N := range Φ with hN
  set F := frontier (seifertCut X β) with hF
  -- components of the frontier are open in it
  have hXcl := hX.polyhedron.isClosed
  choose e he using hasPlaneCharts_frontier hXcl hX.isManifold
  let : ChartedSpace ℂ (frontier X) :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  have : LocallyConnectedSpace (frontier X) := ChartedSpace.locallyConnectedSpace ℂ _
  have hrest : ∀ y ∈ frontier X, IsClosed (frontier X \ connectedComponentIn (frontier X) y) := by
    intro y hy
    rw [connectedComponentIn_eq_image hy,
      show frontier X \ Subtype.val '' connectedComponent (⟨y, hy⟩ : frontier X) =
        Subtype.val '' (connectedComponent (⟨y, hy⟩ : frontier X))ᶜ by
        rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]]
    exact isClosed_frontier.isClosedEmbedding_subtypeVal.isClosedMap _
      isOpen_connectedComponent.isClosed_compl
  have hends : ∀ e : ℝ, e = 0 ∨ e = 1 → β (1, e, 0) ∈ frontier X := fun e he' =>
    (hb.mem_frontier_iff (1, e, 0) ⟨trivial, by rcases he' with rfl | rfl <;> simp,
      by norm_num⟩).2 he'
  have hNc : IsClosed N := (isCompact_range Φ.continuous).isClosed
  have hrest01 : IsClosed (frontier X \ (T₀ ∪ T₁)) := by
    rw [← sdiff_inter_sdiff]
    exact (hrest _ (hends 0 (Or.inl rfl))).inter (hrest _ (hends 1 (Or.inr rfl)))
  intro x hx
  have hxF := mem_connectedComponentIn hx
  have hpre := isPreconnected_connectedComponentIn (F := F) (x := x)
  rcases hcover hx with hxN | ⟨hxX, hxT⟩
  · have hcomp : connectedComponentIn F x = N := by
      refine Subset.antisymm ?_ ((isPreconnected_range Φ.continuous).subset_connectedComponentIn
        hxN hNF)
      refine (isPreconnected_iff_subset_of_disjoint_closed.1 hpre N _ hNc hrest01
        ((connectedComponentIn_subset _ _).trans hcover)
        (by rw [hNrest.inter_eq, inter_empty])).resolve_right fun hsub => ?_
      exact disjoint_left.1 hNrest hxN (hsub hxF)
    exact ⟨(Homeomorph.setCongr hcomp).trans
      (Φ.continuous.isClosedEmbedding hΦi).isEmbedding.toHomeomorph.symm⟩
  · set T := connectedComponentIn (frontier X) x with hT
    have hTsub : T ⊆ frontier X \ (T₀ ∪ T₁) := fun y hy => by
      refine ⟨connectedComponentIn_subset _ _ hy, ?_⟩
      rintro (hy0 | hy0) <;>
        · have e1 := connectedComponentIn_eq hy
          have e2 := connectedComponentIn_eq hy0
          first
          | exact hxT (Or.inl (by rw [hT₀, e2, ← e1]; exact mem_connectedComponentIn hxX))
          | exact hxT (Or.inr (by rw [hT₁, e2, ← e1]; exact mem_connectedComponentIn hxX))
    have hTF : T ⊆ F := fun y hy => by
      rw [hF, hb.frontier_seifertCut hX.polyhedron.isCompact]
      exact Or.inl ⟨(hTsub hy).1, hX.polyhedron.isClosed.frontier_subset (hTsub hy).1,
        fun hm => (hTsub hy).2 (hb.middle_inter_frontier_subset ⟨hm, (hTsub hy).1⟩)⟩
    have hTc : IsClosed T := by
      rw [hT, connectedComponentIn_eq_image hxX]
      exact isClosed_frontier.isClosedEmbedding_subtypeVal.isClosedMap _
        isClosed_connectedComponent
    have hxTmem : x ∈ T := mem_connectedComponentIn hxX
    have hcomp : connectedComponentIn F x = T := by
      refine Subset.antisymm ?_ (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        hxTmem hTF)
      have hd : Disjoint T (N ∪ (frontier X \ T)) := disjoint_left.2 fun y hy hy' =>
        hy'.elim (fun hyN => disjoint_left.1 hNrest hyN (hTsub hy)) fun hy'' => hy''.2 hy
      refine (isPreconnected_iff_subset_of_disjoint_closed.1 hpre T _ hTc
        (hNc.union (hrest x hxX)) (fun y hy => ?_)
        (by rw [hd.inter_eq, inter_empty])).resolve_right fun hsub => ?_
      · rcases hcover (connectedComponentIn_subset _ _ hy) with hyN | ⟨hyX, -⟩
        · exact Or.inr (Or.inl hyN)
        · exact (em (y ∈ T)).imp_right fun hyT => Or.inr ⟨hyX, hyT⟩
      · exact disjoint_left.1 hd hxTmem (hsub hxF)
    obtain ⟨φ⟩ := hX.tori x hxX
    exact ⟨(Homeomorph.setCongr hcomp).trans φ⟩

end IsSeifertBand

end LowDimensionalTopology.Tower

end
