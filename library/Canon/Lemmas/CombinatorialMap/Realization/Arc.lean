/-
Arcs along the sides of the triangles of a glued surface.
-/
import Canon.Lemmas.CombinatorialMap.Realization.Basic
import Canon.Lemmas.Surface.ArcRetract

/-!
# Arcs along the sides of triangles

In a surface glued from triangles a path along a side of a triangle and on along the same side of a
neighbour is pulled back into a neighbourhood of a closed set that has only its first point.

## Main results

* `FlagSpace.exists_homeomorph_image_union_subset`: sides are pulled back.
-/

open Set Topology

namespace FlagSpace

variable {Φ : Type*} {σ : Fin 3 → Equiv.Perm Φ}

/-- The points of the side `{i, j}` of a triangle, from the corner `i` on. -/
private theorem exists_sidePoint {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ p : ℝ → stdSimplex ℝ (Fin 3), Continuous p ∧
      ∀ a ∈ Icc (0 : ℝ) 1, (p a).1 i = 1 - a ∧ (p a).1 j = a ∧ (p a).1 k = 0 := by
  have h (a : ℝ) : Pi.single i (1 - (projIcc (0 : ℝ) 1 zero_le_one a : ℝ)) +
      Pi.single j (projIcc (0 : ℝ) 1 zero_le_one a : ℝ) ∈ stdSimplex ℝ (Fin 3) := by
    obtain ⟨h₀, h₁⟩ := (projIcc (0 : ℝ) 1 zero_le_one a).2
    refine ⟨fun l => add_nonneg ?_ ?_, ?_⟩
    · rw [Pi.single_apply]
      split_ifs <;> linarith
    · rw [Pi.single_apply]
      split_ifs <;> linarith
    · simp [Finset.sum_add_distrib]
  refine ⟨fun a => ⟨_, h a⟩, Continuous.subtype_mk ?_ _, fun a ha => ?_⟩
  · have := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
    exact ((continuous_single (A := fun _ : Fin 3 => ℝ) i).comp (by fun_prop)).add
      ((continuous_single (A := fun _ : Fin 3 => ℝ) j).comp (by fun_prop))
  · simp [projIcc_of_mem _ ha, hij, hij.symm, hik.symm, hjk.symm]

/-- **Sides are pulled back**: a path along the side `{i, j}` of a triangle and on along this side
of a neighbour is moved into a neighbourhood of a closed set that has only its first point. -/
theorem exists_homeomorph_image_union_subset
    (hX : ∀ p : FlagSpace σ, ∃ e : OpenPartialHomeomorph (FlagSpace σ) ℂ, p ∈ e.source)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Φ} {C U : Set (FlagSpace σ)}
    (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (h0 : ∀ t : stdSimplex ℝ (Fin 3), t.1 i = 1 → mk σ x t ∈ C)
    (h1 : ∀ t : stdSimplex ℝ (Fin 3), t.1 k = 0 → t.1 j ≠ 0 → mk σ x t ∉ C)
    (h2 : ∀ t : stdSimplex ℝ (Fin 3), t.1 k = 0 → mk σ (σ i x) t ∉ C) :
    ∃ ψ : FlagSpace σ ≃ₜ FlagSpace σ, ψ '' (C ∪ {p | ∃ t : stdSimplex ℝ (Fin 3), t.1 k = 0 ∧
      (mk σ x t = p ∨ mk σ (σ i x) t = p)}) ⊆ U := by
  obtain ⟨p, hp, hpa⟩ := exists_sidePoint hij hik hjk
  -- the two triangles have only their common side and their common corner `j`
  have hx {t : stdSimplex ℝ (Fin 3)} (hk : t.1 k = 0) (h : mk σ x t = mk σ (σ i x) t) :
      t.1 i = 0 := by
    by_contra hi
    obtain ⟨-, g, hg, hgx⟩ := mk_eq_mk.1 h
    have h₀ := hpa 0 ⟨le_rfl, zero_le_one⟩
    refine h2 (p 0) h₀.2.2 ?_
    rw [← show mk σ x (p 0) = mk σ (σ i x) (p 0) from mk_eq_mk.2 ⟨rfl, g, ?_, hgx⟩]
    · exact h0 _ (by rw [h₀.1, sub_zero])
    · refine Subgroup.closure_mono (image_mono fun l hl => ?_) hg
      rw [mem_ofPred_eq] at hl ⊢
      have : l = j ∨ l = k := by
        have : l ≠ i := fun e => hi (e ▸ hl)
        omega
      rcases this with rfl | rfl
      · exact h₀.2.1
      · exact h₀.2.2
  let γ : ℝ → FlagSpace σ := fun s =>
    if s ≤ 1 / 2 then mk σ x (p (2 * s)) else mk σ (σ i x) (p (2 - 2 * s))
  have hγ : Continuous γ := by
    refine Continuous.if_le ((continuous_mk x).comp (hp.comp (by fun_prop)))
      ((continuous_mk (σ i x)).comp (hp.comp (by fun_prop))) (by fun_prop) (by fun_prop) ?_
    rintro s rfl
    rw [show (2 : ℝ) - 2 * (1 / 2) = 2 * (1 / 2) by norm_num, mk_apply]
    rw [(hpa _ ⟨by norm_num, by norm_num⟩).1]
    norm_num
  have hγ₁ {s : ℝ} (hs : s ≤ 1 / 2) : γ s = mk σ x (p (2 * s)) := if_pos hs
  have hγ₂ {s : ℝ} (hs : 1 / 2 < s) : γ s = mk σ (σ i x) (p (2 - 2 * s)) := if_neg hs.not_ge
  have hi : InjOn γ (Icc 0 1) := by
    have hlt {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hs' : s ≤ 1 / 2)
        (ht' : 1 / 2 < t) : γ s ≠ γ t := fun h => by
      rw [hγ₁ hs', hγ₂ ht'] at h
      have e := (mk_eq_mk.1 h).1
      obtain ⟨h₁, -, h₂⟩ := hpa (2 * s) ⟨by linarith [hs.1], by linarith⟩
      have h₃ := (hpa (2 - 2 * t) ⟨by linarith [ht.2], by linarith⟩).1
      rw [← e, h₁] at h₃
      rw [← e] at h
      have := hx h₂ h
      linarith
    intro s hs t ht h
    rcases le_or_gt s (1 / 2) with hs' | hs' <;> rcases le_or_gt t (1 / 2) with ht' | ht'
    · rw [hγ₁ hs', hγ₁ ht'] at h
      have h₁ := (hpa (2 * s) ⟨by linarith [hs.1], by linarith⟩).1
      have h₂ := (hpa (2 * t) ⟨by linarith [ht.1], by linarith⟩).1
      rw [(mk_eq_mk.1 h).1] at h₁
      linarith
    · exact (hlt hs ht hs' ht' h).elim
    · exact (hlt ht hs ht' hs' h.symm).elim
    · rw [hγ₂ hs', hγ₂ ht'] at h
      have h₁ := (hpa (2 - 2 * s) ⟨by linarith [hs.2], by linarith⟩).1
      have h₂ := (hpa (2 - 2 * t) ⟨by linarith [ht.2], by linarith⟩).1
      rw [(mk_eq_mk.1 h).1] at h₁
      linarith
  obtain ⟨s, hs, hs1, hsU⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ t ∈ Icc 0 s, γ t ∈ U := by
    have h₀ : γ 0 ∈ U := by
      rw [hγ₁ (by norm_num)]
      refine hCU (h0 _ ?_)
      rw [mul_zero, (hpa 0 ⟨le_rfl, zero_le_one⟩).1, sub_zero]
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (hU.preimage hγ) 0 h₀
    refine ⟨min (ε / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
      fun t ht => h ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_left _ _)]
  have hγC : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∉ C := fun t ht => by
    rcases le_or_gt t (1 / 2) with ht' | ht'
    · obtain ⟨-, h₁, h₂⟩ := hpa (2 * t) ⟨by linarith [ht.1], by linarith⟩
      rw [hγ₁ ht']
      exact h1 _ h₂ (by rw [h₁]; linarith [ht.1])
    · rw [hγ₂ ht']
      exact h2 _ (hpa (2 - 2 * t) ⟨by linarith [ht.2], by linarith⟩).2.2
  obtain ⟨ψ, hψC, hψ⟩ := Surface.exists_homeomorph_retract_arc hX hγ.continuousOn hi hC hγC hs hs1
  refine ⟨ψ, ?_⟩
  rintro _ ⟨q, hq | ⟨t, ht, hq⟩, rfl⟩
  · rw [hψC q hq]
    exact hCU hq
  · suffices h : q ∈ γ '' Icc 0 1 by
      obtain ⟨r, hr, h⟩ := hψ (mem_image_of_mem ψ h)
      exact h ▸ hsU r hr
    have hu : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → Finset.univ = {i, j, k} := by decide
    have hs : t.1 i + t.1 j = 1 := by
      have := t.2.2
      rwa [hu i j k hij hik hjk, Finset.sum_insert (by simp [hij, hik]),
        Finset.sum_insert (by simp [hjk]), Finset.sum_singleton, ht, add_zero] at this
    have hj₀ := t.2.1 j
    have hj₁ : t.1 j ≤ 1 := by linarith [t.2.1 i]
    have hpt : p (t.1 j) = t := by
      obtain ⟨e₁, e₂, e₃⟩ := hpa _ ⟨hj₀, hj₁⟩
      refine Subtype.ext (funext fun l => ?_)
      have : l ∈ ({i, j, k} : Finset (Fin 3)) := hu i j k hij hik hjk ▸ Finset.mem_univ l
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · linarith
      · exact e₂
      · exact e₃.trans ht.symm
    have hx₁ : mk σ x t ∈ γ '' Icc 0 1 :=
      ⟨t.1 j / 2, ⟨by linarith, by linarith⟩, by
        rw [hγ₁ (by linarith), mul_div_cancel₀ _ two_ne_zero, hpt]⟩
    rcases hq with rfl | rfl
    · exact hx₁
    · rcases hj₁.eq_or_lt with h | h
      · rwa [mk_apply x (show t.1 i = 0 by linarith)]
      · exact ⟨1 - t.1 j / 2, ⟨by linarith, by linarith⟩, by
          rw [hγ₂ (by linarith), show 2 - 2 * (1 - t.1 j / 2) = t.1 j by ring, hpt]⟩

end FlagSpace
