/-
Lemmas only: curves near a curve with a node that are made of discs.
-/
import Canon.Lemmas.BareCurves.CleanCurves
import Canon.Lemmas.BareCurves.Node.OuterPart

/-!
# Curves that keep their node

If a curve near a curve with a node consists of discs near the node, then it is parametrised by the
surface of that curve.

## Main results

* `BareCurves.IsOuterPart.exists_diffeomorph`: the parametrisation.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.IsOuterPart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type} {i : M → X}
  {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S}
  {J' : ℝ → EndoField E X} {t₀ t r : ℝ} {u : S → X} {v : BareMap (range i)} {e : S → v.carrier}
  {w : S → X}

/-- **A curve that consists of discs near the node** is parametrised by the surface. -/
theorem exists_diffeomorph [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S]
    (ho : IsOuterPart E φ U Ω κ r t v e w) (h : HasSheets J' i t₀ u φ U Ω κ)
    (hv : v.IsHolomorphic (fun _ => J' t)) (hr : 0 < r) (hr1 : 2 * r < 15 / 8) {ε : Fin n → ℂ}
    {s : Fin n → ℂ → v.carrier} {A B : Fin 3 → ℂ → ℂ}
    (hd : HasDiscs (fun y => φ t (v.toFun y)) (innerPart Ω κ e) (15 / 8) Ω ε s A B)
    (hs : ∀ k, ∀ a ∈ Ω, 2 * r < ‖a‖ → ‖a‖ < 15 / 8 → s k a = e (κ k a))
    (hw : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) w p)) {w' : S → X}
    (hws : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w')
    (hw' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) w' p))
    (h1 : ∀ k, ∀ a ∈ Ω, ‖a‖ < 15 / 8 → v.toFun (s k a) = w' (κ k a))
    (h2 : ∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ < 15 / 8 → κ k a ≠ p) → w p = w' p) :
    ∃ e' : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, v.toFun ∘ e' = w' := by
  have hrr : r < 15 / 8 := by linarith
  have hp := ho.isSheetedPart h hv hr hr1
  have h3 (p : S) : ∃ y, (∀ k, ∀ a ∈ Ω, ‖a‖ < 15 / 8 → κ k a = p → y = s k a) ∧
      (p ∈ offNode Ω κ (2 * r) → y = e p) := by
    by_cases h4 : ∃ k, ∃ a ∈ Ω, ‖a‖ < 15 / 8 ∧ κ k a = p
    · obtain ⟨k, a, ha, ha1, rfl⟩ := h4
      refine ⟨s k a, fun l b hb _ he => ?_, fun h5 => hs k a ha ?_ ha1⟩
      · obtain ⟨rfl, rfl⟩ := h.eq_and_eq hb ha he
        rfl
      · exact not_le.1 fun h6 => h5 k a ha h6 rfl
    · exact ⟨e p, fun k a ha ha1 he => absurd ⟨k, a, ha, ha1, he⟩ h4, fun _ => rfl⟩
  choose e' he1 he2 using h3
  have hes (k : Fin n) (a : ℂ) (ha : a ∈ Ω) (ha1 : ‖a‖ < 15 / 8) : e' (κ k a) = s k a :=
    he1 _ k a ha ha1 rfl
  have hout {p : S} (hp : ¬∃ k, ∃ a ∈ Ω, ‖a‖ < 15 / 8 ∧ κ k a = p) : p ∈ offNode Ω κ (2 * r) :=
    compl_subset_offNode hr1 hp
  have hec : Continuous e' := continuous_iff_continuousAt.2 fun p => by
    by_cases h4 : ∃ k, ∃ a ∈ Ω, ‖a‖ < 15 / 8 ∧ κ k a = p
    · obtain ⟨k, a, ha, ha1, rfl⟩ := h4
      rw [ContinuousAt, ← h.map_nhdsWithin k ha, tendsto_map'_iff, hes k a ha ha1]
      have h5 : {b : ℂ | ‖b‖ < 15 / 8} ∈ 𝓝 a :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds ha1
      refine Tendsto.congr' ?_ ((continuousWithinAt_inter h5).1 (hd.continuousOn k a ⟨ha, ha1⟩))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h5] with b hb hb1
        using (hes k b hb hb1).symm
    · have h5 := (h.isOpen_off (R := 2 * r) (by linarith)).mem_nhds (hout h4)
      refine ((ho.contMDiffOn.continuousOn.mono (offNode_subset (by linarith))).continuousAt
        h5).congr ?_
      filter_upwards [h5] with q hq using (he2 q hq).symm
  have hei : Function.Injective e' := by
    have h4 {p q : S} (hpq : e' p = e' q) (hp' : ∃ k, ∃ a ∈ Ω, ‖a‖ < 15 / 8 ∧ κ k a = p) :
        p = q := by
      obtain ⟨k, a, ha, ha1, rfl⟩ := hp'
      have h5 := hd.apply_disc k a ha ha1
      rw [hes k a ha ha1] at hpq
      by_cases hq : ∃ k, ∃ a ∈ Ω, ‖a‖ < 15 / 8 ∧ κ k a = q
      · obtain ⟨l, b, hb, hb1, rfl⟩ := hq
        rw [hes l b hb hb1] at hpq
        have h6 := (hd.apply_disc l b hb hb1).2.1
        rw [← hpq, h5.2.1] at h6
        subst h6
        rw [hd.eq_of_eq k l a ha ha1 hpq]
      · rw [he2 q (hout hq)] at hpq
        exact absurd ⟨q, hq, hpq.symm⟩ h5.1
    intro p q hpq
    by_cases hp' : ∃ k, ∃ a ∈ Ω, ‖a‖ < 15 / 8 ∧ κ k a = p
    · exact h4 hpq hp'
    by_cases hq : ∃ k, ∃ a ∈ Ω, ‖a‖ < 15 / 8 ∧ κ k a = q
    · exact (h4 hpq.symm hq).symm
    · rw [he2 p (hout hp'), he2 q (hout hq)] at hpq
      exact ho.injOn (compl_subset_offNode hrr hp') (compl_subset_offNode hrr hq) hpq
  have hsu : Function.Surjective e' := fun y => by
    by_cases hy : y ∈ innerPart Ω κ e
    · obtain ⟨h4, k, h5⟩ := hd.exists_eq y hy
      exact ⟨_, (hes k _ h4 (hp.norm_lt y hy)).trans h5.symm⟩
    · obtain ⟨p, hp', rfl⟩ := not_not.1 hy
      exact ⟨p, he2 p (hout hp')⟩
  have hve (p : S) : v.toFun (e' p) = w' p := by
    by_cases h4 : ∃ k, ∃ a ∈ Ω, ‖a‖ < 15 / 8 ∧ κ k a = p
    · obtain ⟨k, a, ha, ha1, rfl⟩ := h4
      rw [hes k a ha ha1, h1 k a ha ha1]
    · rw [he2 p (hout h4), ho.apply_eq p (compl_subset_offNode hrr h4)]
      exact h2 p fun k a ha ha1 he => h4 ⟨k, a, ha, ha1, he⟩
  have hvi (y : v.carrier) : Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v.toFun y) := by
    by_cases hy : y ∈ innerPart Ω κ e
    · exact injective_mfderiv_of_flat h (hv.1.mdifferentiable (by simp))
        (ho.mem_and_norm_lt_or_exists hrr hy).1 (hd.mvfderiv_eq_zero y hy)
    · obtain ⟨p, hp', rfl⟩ := not_not.1 hy
      exact ho.injective_mfderiv_toFun (h.isOpen_off (by linarith))
        (hv.1.mdifferentiable (by simp)) (compl_subset_offNode hrr hp') (hw p)
  let Θ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e' ⟨hei, hsu⟩) hec
  refine ⟨⟨Θ.toEquiv, contMDiff_of_comp hws hv.1 hvi hec hve,
    contMDiff_of_comp hv.1 hws hw' Θ.symm.continuous fun y => ?_⟩, funext hve⟩
  rw [← hve]
  exact congrArg v.toFun (Θ.apply_symm_apply y)

end BareCurves.IsOuterPart
