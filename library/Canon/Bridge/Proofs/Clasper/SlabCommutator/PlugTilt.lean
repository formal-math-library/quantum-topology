/-
Plugged tangles that may be translated, towards Habiro's Theorem 5.12 on pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.BraidTangle
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Plug
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Translate

/-!
# Plugging keeps a tangle translatable

In a box whose chart keeps the second axis and takes heights to heights, a tangle that never runs
level is plugged into a translatable tangle to give a translatable tangle.

## Main results

* `Canon.SlabTangle.Crosses.isTranslatable_plug`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {m n : ℕ}

/-- Plugging a tangle that never runs level keeps translatability. -/
theorem Crosses.isTranslatable_plug {e : V → V} {Γ : SlabTangle n 0}
    (hc : Crosses e (∅ : Finset (Fin m)) Γ) {c r : ℝ} (hr : r ≠ 0)
    (he₁ : ∀ x, e x 1 = x 1) (he₂ : ∀ x, e x 2 = c + r * x 2) (hΓ : Γ.IsTranslatable)
    {X : SlabTangle m 0}
    (hX : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun u => X.toFun p u 2) t ≠ 0) :
    (hc.plug X).IsTranslatable := by
  intro i t ht
  by_cases hb : Γ.toFun i t ∈ e '' slotBox m
  · obtain ⟨p, -, z₀, hz₀, hp⟩ := hc.exists_slot ht hb
    obtain ⟨Y, hY, hY₀, hev'⟩ := exists_chart (e := fun _ => e) (Ψ := fun _ => Γ) (s₀ := 0)
      (hc.contDiff.comp contDiff_snd) (fun j => (Γ.smooth j).comp contDiff_snd) (fun _ => hc) hp
    set y : ℝ → V := fun u => Y (0, u)
    have hyd : HasDerivAt y (deriv y t) t :=
      ((hY.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
    have hev : ∀ᶠ u in 𝓝 t, Γ.toFun i u = e (y u) ∧
        (y u 2 ∈ Icc (-1 : ℝ) 2 → y u = slotLine p (y u 2)) :=
      (Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually hev'
    have hz : y t 2 = z₀ := by simp [y, hY₀, slotLine_two]
    have hA := ((isSlotArcs_plugArcs X).contDiff p).differentiable (by simp) (y t 2)
    have h2 := hasDerivAt_coord hyd 2
    -- the coordinates of the plugged arc near the time
    have hval : ∀ j : Fin 3, j ≠ 0 → (fun u => (hc.plug X).toFun i u j) =ᶠ[𝓝 t] fun u =>
        if j = 1 then plugArcs X p (y u 2) 1 + y u 1 else c + r * plugArcs X p (y u 2) 2 :=
      fun j hj => hev.mono fun u hu => by
        beta_reduce
        rw [plug_toFun, hc.replaceSlots_eq (isSlotArcs_plugArcs X) hu.1 hu.2]
        fin_cases j
        · exact absurd rfl hj
        · simp [he₁, slotLine_eq]
        · simp [he₂, slotLine_two]
    by_cases h0 : deriv y t 2 = 0
    · left
      rw [(hval 1 (by decide)).deriv_eq]
      simp only [if_true]
      have hd := ((hasDerivAt_coord hA.hasDerivAt 1).comp t h2).add (hasDerivAt_coord hyd 1)
      rw [h0, mul_zero, zero_add] at hd
      refine ne_of_eq_of_ne hd.deriv ?_
      have hΓ1 : deriv (fun u => Γ.toFun i u 1) t = deriv y t 1 := by
        refine ((hasDerivAt_coord hyd 1).congr_of_eventuallyEq (hev.mono fun u hu => ?_)).deriv
        simp only [hu.1, he₁]
      have hΓ2 : deriv (fun u => Γ.toFun i u 2) t = 0 := by
        refine HasDerivAt.deriv ?_
        have h := (h2.const_mul r).const_add c
        rw [h0, mul_zero] at h
        exact h.congr_of_eventuallyEq (hev.mono fun u hu => by simp only [hu.1, he₂])
      exact hΓ1 ▸ (hΓ i t ht).resolve_right (not_not.2 hΓ2)
    · right
      rw [(hval 2 (by decide)).deriv_eq]
      simp only [show (2 : Fin 3) ≠ 1 by decide, if_false]
      have hd := (((hasDerivAt_coord hA.hasDerivAt 2).comp t h2).const_mul r).const_add c
      refine ne_of_eq_of_ne hd.deriv ?_
      refine mul_ne_zero hr (mul_ne_zero ?_ h0)
      set s := (y t 2 + 1) / 3
      have hXd := hasDerivAt_coord ((X.smooth p).differentiable (by simp) s).hasDerivAt 2
      have hh : HasDerivAt (fun z => plugArcs X p z 2)
          (3 * (deriv (fun u => X.toFun p u 2) s * (1 / 3))) (y t 2) := by
        simpa [plugArcs, columnMap_two, hXd.deriv, s, Function.comp_def] using
          (((hXd.comp (y t 2) (((hasDerivAt_id' (y t 2)).add_const 1).div_const 3)).const_mul
            3).sub_const 1)
      rw [(hasDerivAt_coord hA.hasDerivAt 2).unique hh]
      exact mul_ne_zero (by norm_num)
        (mul_ne_zero (hX p s (div_three_mem_Icc.2 (hz ▸ hz₀))) (by norm_num))
  · have hev : (hc.plug X).toFun i =ᶠ[𝓝 t] Γ.toFun i := by
      filter_upwards [(Γ.smooth i).continuous.continuousAt
        (hc.isClosed_box.isOpen_compl.mem_nhds hb)] with u hu
      exact replaceSlots_of_notMem _ hu
    have h1 : (fun u => (hc.plug X).toFun i u 1) =ᶠ[𝓝 t] fun u => Γ.toFun i u 1 :=
      hev.fun_comp fun x : V => x 1
    have h2 : (fun u => (hc.plug X).toFun i u 2) =ᶠ[𝓝 t] fun u => Γ.toFun i u 2 :=
      hev.fun_comp fun x : V => x 2
    rw [h1.deriv_eq, h2.deriv_eq]
    exact hΓ i t ht

end Canon.SlabTangle

end
