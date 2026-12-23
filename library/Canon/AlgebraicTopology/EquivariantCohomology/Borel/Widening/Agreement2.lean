import Canon.AlgebraicTopology.EquivariantCohomology.Borel
import Mathlib.NumberTheory.Real.Irrational

namespace BorelOrbitRegime

open CategoryTheory

/-- The category `Action TopCat G` of the module
`Canon.AlgebraicTopology.EquivariantCohomology.Borel` does not record joint continuity: the
multiplicative real line acting by translation on its own discrete copy is an object of it whose
action map `G × X → X` is not continuous.
Catalogue: ht-def-finite-g-cw-complex. -/
theorem exists_action_not_jointly_continuous :
    ∃ X : Action TopCat.{0} (Multiplicative ℝ),
      ¬ Continuous fun p : Multiplicative ℝ × X.V => TopCat.Hom.hom (X.ρ p.1) p.2 := by
  let X := (TopCat.discrete.mapAction (Multiplicative ℝ)).obj
    (Action.ofMulAction (Multiplicative ℝ) (Multiplicative ℝ))
  refine ⟨X, fun h => ?_⟩
  let x₀ : X.V := (1 : Multiplicative ℝ)
  have hf : Continuous fun g : Multiplicative ℝ => TopCat.Hom.hom (X.ρ g) x₀ :=
    h.comp (continuous_id.prodMk continuous_const)
  have hd : DiscreteTopology X.V := ⟨rfl⟩
  have ho := (isOpen_discrete ({x₀} : Set X.V)).preimage hf
  have he : (fun g : Multiplicative ℝ => TopCat.Hom.hom (X.ρ g) x₀) ⁻¹' {x₀} = {1} := by
    ext g
    change g * 1 = 1 ↔ g = 1
    simp
  rw [he] at ho
  exact not_isOpen_singleton (0 : ℝ) ho

/-- The orbit `G/H` of the module `Canon.AlgebraicTopology.EquivariantCohomology.Borel` does not
require `H` closed nor `G` compact: for the non-compact multiplicative real line and its subgroup
of rationals, which is not closed, the orbit is defined and is not a `T₁` space. A closed isotropy
is a regime that the finite `G`-CW complex carries (its field `isClosed_isotropy`).
Catalogue: ht-def-finite-g-cw-complex. -/
theorem exists_orbit_not_closed_not_t1 :
    ∃ H : Subgroup (Multiplicative ℝ),
      ¬ IsClosed (H : Set (Multiplicative ℝ)) ∧
        ¬ T1Space (Action.orbit (Multiplicative ℝ) H).V := by
  let H : Subgroup (Multiplicative ℝ) :=
    AddSubgroup.toSubgroup (Rat.castHom ℝ).toAddMonoidHom.range
  have hH : ¬ IsClosed (H : Set (Multiplicative ℝ)) := by
    intro hc
    have hc' : IsClosed (Set.range ((↑) : ℚ → ℝ)) := by
      have e : (H : Set (Multiplicative ℝ)) = Set.range ((↑) : ℚ → ℝ) := by
        ext x
        simp [H]
        exact Iff.rfl
      rw [e] at hc
      exact hc
    have hu := (Rat.denseRange_cast (𝕜 := ℝ)).closure_eq
    rw [hc'.closure_eq] at hu
    exact irrational_sqrt_two (hu ▸ Set.mem_univ _)
  exact ⟨H, hH, fun ht => hH (QuotientGroup.t1Space_iff.mp ht)⟩

end BorelOrbitRegime
