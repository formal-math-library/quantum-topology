/-
Independent maps to the circle on a handlebody and on its boundary surface.
-/
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# The holes of a handlebody seen on its boundary

The directions from the `g` holes of the standard handlebody are `g` maps to the circle, and the
circles about the holes in the bottom face are `g` closed curves of the boundary surface on which
they have the identity as matrix of degrees.  So the restriction of the classes of maps to the
circle of a handlebody to its boundary has rank at least `g`.

## Main results

* `FloerAnalysis.Diag.exists_handlebody_circleMaps`.
* `FloerAnalysis.Diag.exists_restricted_circleMaps`: the same on a piece of a Heegaard splitting.
-/

open Set Topology Manifold3

noncomputable section

namespace FloerAnalysis.Diag

/-- The maps to the circle about the holes, with dual circles in the boundary surface. -/
theorem exists_handlebody_circleMaps (g : ℕ) :
    ∃ (u : Fin g → C(↥(handlebody g), Circle)) (γ : Fin g → C(Circle, ↥(handlebody g))),
      (∀ j z, (γ j z : ℂ × ℝ) ∈ frontier (handlebody g)) ∧
      ∀ i j, Circle.degree ((u i).comp (γ j)) = if i = j then 1 else 0 := by
  have hmem : ∀ (j : Fin g) (z : Circle), ((j : ℕ) : ℂ) + (1 / 2 : ℝ) * z ∈ discWithHoles g := by
    intro j z
    have hn : ‖((1 / 2 : ℝ) : ℂ) * z‖ = 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe]
      norm_num
    have hj : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.2
    refine ⟨?_, fun k _ => ?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [hn, Complex.norm_natCast]
      linarith
    · rcases eq_or_ne k j with rfl | hk
      · rw [add_sub_cancel_left, hn]
        norm_num
      · have h1 : 1 ≤ ‖((j : ℕ) : ℂ) - (k : ℂ)‖ := by
          have h : ((j : ℕ) : ℂ) - (k : ℂ) = ((((j : ℕ) : ℤ) - (k : ℤ) : ℤ) : ℂ) := by push_cast; ring
          rw [h, Complex.norm_intCast]
          exact_mod_cast Int.one_le_abs (z := ((j : ℕ) : ℤ) - (k : ℤ)) (by omega)
        have h2 : ‖((j : ℕ) : ℂ) - (k : ℂ)‖ - ‖((1 / 2 : ℝ) : ℂ) * z‖ ≤
            ‖((j : ℕ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * z - k‖ := by
          rw [add_sub_right_comm]
          exact norm_sub_le_norm_add _ _
        rw [hn] at h2
        linarith
  have hfr : ∀ j z, ((((j : Fin g) : ℕ) : ℂ) + (1 / 2 : ℝ) * (z : Circle), (0 : ℝ)) ∈
      frontier (handlebody g) := fun j z => by
    rw [frontier_handlebody]
    exact Or.inl ⟨hmem j z, Or.inl rfl⟩
  choose u hu using fun i : Fin g => Circle.exists_direction
    (⟨fun x : ↥(handlebody g) => (x : ℂ × ℝ).1 - (i : ℕ), by fun_prop⟩ : C(↥(handlebody g), ℂ))
    fun x h => by
      have h1 := x.2.1.2 i i.2
      rw [show (x : ℂ × ℝ).1 - ((i : ℕ) : ℂ) = 0 from h, norm_zero] at h1
      norm_num at h1
  let γ : Fin g → C(Circle, ↥(handlebody g)) := fun j =>
    ⟨fun z => ⟨((j : ℕ) + (1 / 2 : ℝ) * z, 0),
      ⟨hmem j z, left_mem_Icc.2 zero_le_one⟩⟩, Continuous.subtype_mk (by fun_prop) _⟩
  refine ⟨u, γ, hfr, fun i j => ?_⟩
  have hcomp : ∀ z : Circle, ((u i).comp (γ j) z : ℂ) =
      ((((j : ℕ) : ℂ) - (i : ℕ)) + (1 / 2 : ℝ) * z) /
        ‖(((j : ℕ) : ℂ) - (i : ℕ)) + (1 / 2 : ℝ) * z‖ := fun z => by
    rw [ContinuousMap.comp_apply, hu]
    simp only [γ, ContinuousMap.coe_mk, add_sub_right_comm]
  split_ifs with h
  · subst h
    exact Circle.degree_eq_one_of_norm_lt _ _ _ (by simp) hcomp
  · refine Circle.degree_eq_zero_of_lt_norm _ _ _ (by norm_num) ?_ hcomp
    have h' : ((j : ℕ) : ℂ) - (i : ℕ) = ((((j : ℕ) : ℤ) - (i : ℕ) : ℤ) : ℂ) := by push_cast; ring
    rw [h', Complex.norm_intCast]
    have hne : ((j : ℕ) : ℤ) - (i : ℕ) ≠ 0 := fun e => h (Fin.ext (by omega))
    have : (1 : ℝ) ≤ |((((j : ℕ) : ℤ) - (i : ℕ) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hne
    linarith

/-- A piece of a Heegaard splitting of genus `g` carries `g` maps to the circle whose degrees on
`g` closed curves of its boundary surface `S` form the identity matrix. -/
theorem exists_restricted_circleMaps {M : Type*} [TopologicalSpace M] {g : ℕ} {H S : Set M}
    (hSH : S ⊆ H) (e : H ≃ₜ handlebody g)
    (he : ∀ x : H, (x : M) ∈ S ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g)) :
    ∃ (u : Fin g → C(↥H, Circle)) (γ : Fin g → C(Circle, ↥S)),
      ∀ i j, Circle.degree (((u i).comp ⟨inclusion hSH, continuous_inclusion hSH⟩).comp (γ j)) =
        if i = j then 1 else 0 := by
  obtain ⟨u, γ, hγ, hd⟩ := exists_handlebody_circleMaps g
  refine ⟨fun i => (u i).comp (e : C(↥H, ↥(handlebody g))), fun j =>
    ⟨fun z => ⟨(e.symm (γ j z) : M), (he _).2 (by rw [e.apply_symm_apply]; exact hγ j z)⟩,
      by fun_prop⟩, fun i j => ?_⟩
  rw [← hd i j]
  refine congrArg _ (ContinuousMap.ext fun z => ?_)
  show u i (e ⟨(e.symm (γ j z) : M), _⟩) = u i (γ j z)
  rw [Subtype.coe_eta, e.apply_symm_apply]

end FloerAnalysis.Diag
