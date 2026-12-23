import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.LevelPosition.Bicollar
import Canon.Other.Proofs.Lemmas.Topology.BandIsotopy
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Straightening a band along a crossing circle

Two sets cross along a circle as the coordinate planes of a chart `(S¹ × ℝ) × ℝ`, and the second
has a bicollar. A homeomorphism supported in the chart that fixes the second set carries the
segments of the bicollar over the first set into it, and keeps the others off it.

## Main results

* `Manifold3.SeifertIsotopy.exists_homeomorph_straighten_crossing`
-/

noncomputable section

open Set Function Topology

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- Near a crossing circle the segments of a bicollar of the second set meet the first set as
their middles do, after a homeomorphism supported in the chart that fixes the second set. -/
theorem exists_homeomorph_straighten_crossing {F G : Set M} {ξ e : (Circle × ℝ) × ℝ → M}
    (hξ : IsOpenEmbedding ξ) (he : IsOpenEmbedding e) (hξG : ∀ q, ξ q ∈ G ↔ q.2 = 0)
    (hξF : ∀ q, ξ q ∈ F ↔ q.1.2 = 0) (heG : ∀ q, e q ∈ G ↔ q.2 = 0)
    (hmem : ∀ u, e ((u, 0), 0) ∈ range ξ) :
    ∃ ω : M ≃ₜ M, (∀ y ∉ range ξ, ω y = y) ∧ (∀ y ∈ G, ω y = y) ∧
      ∃ η > 0, ∀ u a r, |a| < η → |r| < η → e ((u, a), r) ∈ range ξ ∧
        (ω (e ((u, a), r)) ∈ F ↔ e ((u, a), 0) ∈ F) := by
  obtain ⟨A, B, -, hB, hA, hB0, hAB⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := ((0 : ℝ), (0 : ℝ))))
    (n := (fun p : Circle × ℝ × ℝ => e ((p.1, p.2.1), p.2.2)) ⁻¹' range ξ)
    (hξ.isOpen_range.preimage (he.continuous.comp (by fun_prop)))
    (fun p hp => by
      obtain ⟨-, h⟩ := hp
      show e ((p.1, p.2.1), p.2.2) ∈ range ξ
      rw [show p.2 = (0, 0) from h]
      exact hmem p.1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hB 0 (hB0 rfl)
  let σ : ℝ → ℝ := fun a => ε / 3 * Canon.squashInterval a
  have hσ : IsOpenEmbedding σ :=
    (Homeomorph.mulLeft₀ (ε / 3) (by positivity)).isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp Canon.squashInterval.isOpenEmbedding)
  have hσlt : ∀ a, |σ a| < ε := fun a => by
    have := abs_lt.2 (Canon.squashInterval a).2
    simp only [σ, abs_mul, abs_of_pos (by positivity : 0 < ε / 3)]
    nlinarith
  have hσeq : ∀ a, |a| ≤ 2 → σ a = ε / 3 * a := fun a ha => by
    simp only [σ, Canon.squashInterval_of_abs_le ha]
  have hσ0 : σ 0 = 0 := by rw [hσeq 0 (by norm_num), mul_zero]
  let u : (Circle × ℝ) × ℝ → M := fun x => e ((x.1.1, σ x.1.2), σ x.2)
  have hu : IsOpenEmbedding u := he.comp ((IsOpenEmbedding.id.prodMap hσ).prodMap hσ)
  have hr : ∀ x, ∃ y, ξ y = u x := fun x =>
    hAB (a := (x.1.1, σ x.1.2, σ x.2)) ⟨hA (mem_univ _), hball (by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt (hσlt _) (hσlt _))⟩
  choose w hw using hr
  have hwo : IsOpenEmbedding w := IsOpenEmbedding.of_comp w hξ ((funext hw : ξ ∘ w = u) ▸ hu)
  let q : Circle × ℝ → Circle × ℝ := fun x => (w (x, 0)).1
  have hwG : ∀ x t, (w (x, t)).2 = 0 ↔ t = 0 := fun x t => by
    rw [← hξG, hw, heG]
    show σ t = 0 ↔ t = 0
    exact ⟨fun h => hσ.injective (h.trans hσ0.symm), fun h => h ▸ hσ0⟩
  have hq : ∀ x, w (x, 0) = (q x, 0) := fun x => Prod.ext rfl ((hwG x 0).2 rfl)
  have hqo : IsOpenEmbedding q := by
    refine .of_continuous_injective_isOpenMap (by fun_prop) (fun x y h => ?_) fun U hU => ?_
    · exact congrArg Prod.fst (hwo.injective (a₁ := (x, (0 : ℝ))) (a₂ := (y, 0))
        (by rw [hq, hq, h]))
    · have : q '' U = (fun y => (y, (0 : ℝ))) ⁻¹' (w '' (U ×ˢ univ)) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨(x, 0), ⟨hx, trivial⟩, hq x⟩
        · rintro ⟨⟨x, t⟩, ⟨hx, -⟩, hxt⟩
          obtain rfl := (hwG x t).1 (congrArg Prod.snd hxt)
          exact ⟨x, hx, congrArg Prod.fst hxt⟩
      rw [this]
      exact (hwo.isOpenMap _ (hU.prod isOpen_univ)).preimage (by fun_prop)
  have : ConnectedSpace Circle :=
    Circle.exp_surjective.connectedSpace Circle.exp.continuous
  obtain ⟨J, ⟨K, hK, hJK⟩, hJ0, hJw⟩ := exists_homeomorph_straighten_middle hqo hwo hq
    (fun x t => (hwG x t).1) (χ := fun x => max 0 (min 1 (2 - |x.2|))) (by fun_prop)
    (fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
    (C := univ ×ˢ Icc (-2) 2) (isCompact_univ.prod isCompact_Icc) fun x hx => max_eq_left
      ((min_le_right _ _).trans (sub_nonpos.2
        (le_of_not_ge fun h => hx ⟨trivial, abs_le.1 h⟩)))
  obtain ⟨ω, hω, hωfix⟩ := Canon.exists_homeomorph_extend hξ J hK hJK
  have hout : ∀ y ∉ range ξ, ω y = y := fun y hy =>
    hωfix y fun h => hy (image_subset_range _ _ h)
  refine ⟨ω, hout, fun y hy => ?_, ε / 9, by positivity, fun z a r ha hr => ?_⟩
  · by_cases h : y ∈ range ξ
    · obtain ⟨p, rfl⟩ := h
      have h2 : p = (p.1, 0) := Prod.ext rfl ((hξG p).1 hy)
      rw [hω, h2, hJ0]
    · exact hout y h
  · set x : Circle × ℝ := (z, 3 * a / ε) with hx
    have ha' : |3 * a / ε| ≤ 1 / 3 := by
      rw [abs_div, abs_mul, abs_of_pos hε, div_le_iff₀ hε, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hr' : |3 * r / ε| ≤ 1 / 3 := by
      rw [abs_div, abs_mul, abs_of_pos hε, div_le_iff₀ hε, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hu' : u (x, 3 * r / ε) = e ((z, a), r) := by
      simp only [u, hx, hσeq _ (ha'.trans (by norm_num)), hσeq _ (hr'.trans (by norm_num))]
      congr 3 <;> field_simp
    have hu0 : u (x, 0) = e ((z, a), 0) := by
      simp only [u, hx, hσeq _ (ha'.trans (by norm_num)), hσ0]
      congr 3
      field_simp
    obtain ⟨t', ht'⟩ := hJw x (3 * r / ε) (by
      rw [min_eq_left (by simp only [hx]; linarith), max_eq_right zero_le_one]) hr'
    refine ⟨⟨_, (hw (x, 3 * r / ε)).trans hu'⟩, ?_⟩
    rw [← hu', ← hw, hω, ht', hξF, ← hu0, ← hw, hξF, hq]

end Manifold3.SeifertIsotopy
