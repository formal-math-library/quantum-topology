/-
Homotopies of maps of the square.
-/
import Canon.Lemmas.EilenbergMacLane.Filling

/-!
# Homotopies of maps of the square

In a space in which the maps of the two-sphere are null-homotopic, two maps of the square that agree
on its frontier are homotopic relative to it.

## Main results

* `KirbySiebenmann.homotopicRel_frontier`
-/

open Set Topology Metric unitInterval

noncomputable section

namespace KirbySiebenmann

variable {E : Type*} [TopologicalSpace E]

/-- The square is a ball of the maximum norm. -/
theorem mem_frontier_Icc_iff_norm {x : Fin 2 → ℝ} :
    x ∈ frontier (Icc (0 : Fin 2 → ℝ) 1) ↔ ‖(2 : ℝ) • x - 1‖ = 1 := by
  have h : Icc (0 : Fin 2 → ℝ) 1 = closedBall (fun _ => 1 / 2) (1 / 2) := by
    rw [closedBall_pi _ (by norm_num), ← pi_univ_Icc]
    simp only [Real.closedBall_eq_Icc, Pi.zero_apply, Pi.one_apply]
    norm_num
  rw [h, frontier_closedBall _ (by norm_num), mem_sphere_iff_norm]
  have : (2 : ℝ) • x - 1 = (2 : ℝ) • (x - fun _ => 1 / 2) := by
    ext i
    simp [mul_sub]
  rw [this, norm_smul, Real.norm_ofNat]
  constructor <;> intro h <;> linarith

/-- If all maps of the round sphere are null-homotopic, then so are those of the unit sphere of any
other norm. -/
theorem nullhomotopic_of_finrank_eq {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V = n)
    (h : ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, E), f.Nullhomotopic)
    (f : C(sphere (0 : V) 1, E)) : f.Nullhomotopic := by
  let L : V ≃L[ℝ] EuclideanSpace ℝ (Fin n) := .ofFinrankEq (by simp [hV])
  have hL (x : sphere (0 : V) 1) : L x ≠ 0 := by
    simpa using ne_zero_of_mem_unit_sphere x
  have hL' (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : L.symm x ≠ 0 := by
    simpa using ne_zero_of_mem_unit_sphere x
  have hc : Continuous fun x : sphere (0 : V) 1 => ‖L x‖⁻¹ • L x :=
    (Continuous.inv₀ (by fun_prop) fun x => norm_ne_zero_iff.2 (hL x)).smul (by fun_prop)
  have hc' : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      ‖L.symm x‖⁻¹ • L.symm x :=
    (Continuous.inv₀ (by fun_prop) fun x => norm_ne_zero_iff.2 (hL' x)).smul (by fun_prop)
  have ha (x : sphere (0 : V) 1) :
      ‖L x‖⁻¹ • L x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp [norm_smul, hL x]
  have hb (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      ‖L.symm x‖⁻¹ • L.symm x ∈ sphere (0 : V) 1 := by simp [norm_smul, hL' x]
  let a : C(sphere (0 : V) 1, sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨_, hc.subtype_mk ha⟩
  let b : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, sphere (0 : V) 1) := ⟨_, hc'.subtype_mk hb⟩
  have hba : (f.comp b).comp a = f := by
    ext x
    refine congrArg f (Subtype.ext ?_)
    have h1 : ‖(x : V)‖ = 1 := norm_eq_of_mem_sphere x
    simp [a, b, norm_smul, h1, smul_smul, hL x]
  exact hba ▸ (h (f.comp b)).comp_left a

/-- In a space in which the maps of the two-sphere are null-homotopic, two maps of the square that
agree on its frontier are homotopic relative to it. -/
theorem homotopicRel_frontier {E : Type*} [TopologicalSpace E]
    (h : ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, E), f.Nullhomotopic)
    {g g' : C(Icc (0 : Fin 2 → ℝ) 1, E)}
    (hg : ∀ x, x.1 ∈ frontier (Icc (0 : Fin 2 → ℝ) 1) → g x = g' x) :
    g.HomotopicRel g' {x | x.1 ∈ frontier (Icc (0 : Fin 2 → ℝ) 1)} := by
  let c : C(closedBall (0 : ℝ × (Fin 2 → ℝ)) 1, Icc (0 : Fin 2 → ℝ) 1) :=
    ⟨fun z => ⟨(2 : ℝ)⁻¹ • (z.1.2 + 1), by
      have h1 := (norm_snd_le z.1).trans (mem_closedBall_zero_iff.1 z.2)
      constructor <;> intro i <;> have := abs_le.1 ((norm_le_pi_norm z.1.2 i).trans h1) <;>
        simp <;> linarith⟩, by fun_prop⟩
  let i : C(sphere (0 : ℝ × (Fin 2 → ℝ)) 1, closedBall (0 : ℝ × (Fin 2 → ℝ)) 1) :=
    ⟨inclusion sphere_subset_closedBall, continuous_inclusion _⟩
  have hc (z : closedBall (0 : ℝ × (Fin 2 → ℝ)) 1) (hz : ‖z.1.2‖ = 1) : g (c z) = g' (c z) :=
    hg _ (mem_frontier_Icc_iff_norm.2 (by simpa [c, smul_smul] using hz))
  let f : C(sphere (0 : ℝ × (Fin 2 → ℝ)) 1, E) :=
    ⟨fun z => if z.1.1 ≤ 0 then g (c (i z)) else g' (c (i z)),
      Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) fun z hz => by
        have h1 := mem_sphere_zero_iff_norm.1 z.2
        rw [Prod.norm_def, hz, norm_zero, max_eq_right (norm_nonneg _)] at h1
        exact hc _ h1⟩
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extend_closedBall_of_nullhomotopic
    (nullhomotopic_of_finrank_eq (n := 3) (by simp) h f)
  have hd (t : unitInterval) (x : Icc (0 : Fin 2 → ℝ) 1) :
      |2 * (t : ℝ) - 1| ≤ 1 ∧ ‖(2 : ℝ) • x.1 - 1‖ ≤ 1 :=
    ⟨abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, (pi_norm_le_iff_of_nonneg zero_le_one).2
      fun i => abs_le.2 ⟨by have := x.2.1 i; simp at this ⊢; linarith, by
        have := x.2.2 i; simp at this ⊢; linarith⟩⟩
  let d : C(unitInterval × Icc (0 : Fin 2 → ℝ) 1, closedBall (0 : ℝ × (Fin 2 → ℝ)) 1) :=
    ⟨fun z => ⟨(2 * z.1 - 1, (2 : ℝ) • z.2.1 - 1),
      mem_closedBall_zero_iff.2 (max_le (hd z.1 z.2).1 (hd z.1 z.2).2)⟩, by fun_prop⟩
  have hcd (t x) : c (d (t, x)) = x := by
    ext j
    simp only [c, d, ContinuousMap.coe_mk, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply,
      smul_eq_mul]
    ring
  have hFd (t : unitInterval) (x) (h1 : |2 * (t : ℝ) - 1| = 1 ∨ ‖(2 : ℝ) • x.1 - 1‖ = 1) :
      F (d (t, x)) = if 2 * (t : ℝ) - 1 ≤ 0 then g x else g' x := by
    refine (hF ⟨_, mem_sphere_zero_iff_norm.2 (le_antisymm (max_le (hd t x).1 (hd t x).2)
      (le_max_iff.2 (h1.imp Eq.ge Eq.ge)))⟩).trans ?_
    change (if 2 * (t : ℝ) - 1 ≤ 0 then g (c (d (t, x))) else g' (c (d (t, x)))) = _
    rw [hcd]
  refine ⟨⟨⟨F.comp d, fun x => ?_, fun x => ?_⟩, fun t x hx => ?_⟩⟩
  · exact (hFd 0 x (.inl (by norm_num))).trans (if_pos (by norm_num))
  · exact (hFd 1 x (.inl (by norm_num))).trans (if_neg (by norm_num))
  · exact (hFd t x (.inr (mem_frontier_Icc_iff_norm.1 hx))).trans
      ((congrArg (ite _ _) (hg x hx).symm).trans (ite_self _))

end KirbySiebenmann
