import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.Stable
import Mathlib.Analysis.Convex.Basic

/-!
# Nearby regular fibres are bordant

For a family over a convex set of parameters the invariant members over regular points near a
given one and parameters near a given one are bordant to the given one, continuously in the
parameter.  So the class of the fibre is locally constant in the point and the parameter.

## Main results

* `CobordismProgram.Emptying.IsSliced.exists_isBordant_flatten_near`
-/

open Set Filter Metric
open CobordismProgram.Submanifolds
open scoped Topology

noncomputable section

namespace CobordismProgram.Emptying

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : FieldKind E} {d : ℕ} {Y : Submodule ℝ E} {η : E} {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {C : Set F} {v : C → Member D}

/-- Near a regular point and a parameter the fibres are regular, and those at a point near it of a
family of parameters near the given one are bordant to the given fibre. -/
theorem IsSliced.exists_isBordant_flatten_near (hv : IsSliced D d Y v) (hC : Convex ℝ C)
    (hηY : η ∈ Y) (hη : ‖η‖ = 1) (s₀ : C) {z₀ : E} (hz₀ : z₀ ∈ Y)
    (hreg : IsRegular Y z₀ (v s₀)) :
    ∃ ε > 0, ∀ z ∈ Y, dist z z₀ < ε → (∀ s, dist s s₀ < ε → IsRegular Y z (v s)) ∧
      ∀ {P' : Type} [TopologicalSpace P'] (φ : C(P', C)), (∀ x, dist (φ x) s₀ < ε) →
        IsBordant D d Y η (fun x ↦ Emptying.flatten Y z (v (φ x))) fun _ ↦ Emptying.flatten Y
          z₀ (v s₀) := by
  let Q := {q : Y × C // IsRegular Y (q.1 : E) (v q.2)}
  let w : Q → Member D := fun q ↦ Emptying.flatten Y (q.1.1 : E) (v q.1.2)
  let q₀ : Q := ⟨(⟨z₀, hz₀⟩, s₀), hreg⟩
  have hw : IsSliced D d Y w :=
    (hv.comp (⟨fun q : Q ↦ q.1.2, continuous_snd.comp continuous_subtype_val⟩ : C(Q, C))).flatten
      (z := fun q : Q ↦ (q.1.1 : E))
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
      (fun q ↦ q.1.1.2) fun q ↦ q.2
  obtain ⟨U, hU, hbord⟩ :=
    hw.exists_nhds_isBordant (fun q ↦ isInvariant_flatten _ _) hηY hη q₀
  obtain ⟨U₀, hU₀, hU₀U⟩ := mem_nhds_subtype _ q₀ U |>.1 hU
  have hopen : ∀ᶠ q : Y × C in 𝓝 (⟨z₀, hz₀⟩, s₀), IsRegular Y (q.1 : E) (v q.2) :=
    (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).tendsto
      ((⟨z₀, hz₀⟩ : Y), s₀)).eventually (hv.eventually_isRegular hreg)
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU₀ hopen)
  have hball : ∀ (z : Y) s, dist (z : E) z₀ < ε → dist s s₀ < ε →
      (z, s) ∈ U₀ ∧ IsRegular Y (z : E) (v s) :=
    fun z s hz hs ↦ hεball (show max (dist z (⟨z₀, hz₀⟩ : Y)) (dist s s₀) < ε from max_lt hz hs)
  refine ⟨ε, hε, fun z hzY hz ↦ ⟨fun s hs ↦ (hball ⟨z, hzY⟩ s hz hs).2, fun {P'} _ φ hφ ↦ ?_⟩⟩
  -- the segment to the given point and parameter
  have hmem : ∀ (t : unitInterval) (a : C),
      (1 - t.1) • (a : F) + t.1 • (s₀ : F) ∈ C ∧
        dist ((1 - t.1) • (a : F) + t.1 • (s₀ : F)) s₀ ≤ dist a s₀ := fun t a ↦ by
    refine ⟨hC a.2 s₀.2 (by linarith [t.2.2]) t.2.1 (by ring), ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      show (1 - t.1) • (a : F) + t.1 • (s₀ : F) - s₀ = (1 - t.1) • ((a : F) - s₀) by
        rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel,
      norm_smul, Real.norm_of_nonneg (by linarith [t.2.2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.2.1])
  let zt : unitInterval → Y := fun t ↦
    (1 - t.1) • (⟨z, hzY⟩ : Y) + t.1 • (⟨z₀, hz₀⟩ : Y)
  have hzt : ∀ t, dist (zt t : E) z₀ < ε := fun t ↦ by
    refine lt_of_le_of_lt ?_ hz
    show dist ((1 - t.1) • z + t.1 • z₀) z₀ ≤ _
    rw [dist_eq_norm, dist_eq_norm, show (1 - t.1) • z + t.1 • z₀ - z₀ = (1 - t.1) • (z - z₀) by
      rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel,
      norm_smul, Real.norm_of_nonneg (by linarith [t.2.2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.2.1])
  let st : P' × unitInterval → C := fun x ↦ ⟨_, (hmem x.2 (φ x.1)).1⟩
  have hst : ∀ x, dist (st x) s₀ < ε := fun x ↦ (hmem x.2 (φ x.1)).2.trans_lt (hφ x.1)
  have hcont : Continuous fun x : P' × unitInterval ↦ (zt x.2, st x) := by
    refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _)
    fun_prop
  let h : C(P' × unitInterval, Q) :=
    ⟨fun x ↦ ⟨(zt x.2, st x), (hball _ _ (hzt _) (hst x)).2⟩, hcont.subtype_mk _⟩
  have key := hbord h (fun x ↦ hU₀U (hball _ _ (hzt _) (hst x)).1) fun x ↦ by
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;> simp [h, zt, st, q₀]
  simpa [w, h, zt, st, q₀] using key

end CobordismProgram.Emptying
