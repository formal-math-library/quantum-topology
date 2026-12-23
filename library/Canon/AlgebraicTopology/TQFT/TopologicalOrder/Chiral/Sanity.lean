import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Chiral
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Complex Matrix HoneycombLattice Filter Topology CategoryTheory MonoidalCategory
open scoped Kronecker

noncomputable section

namespace ChiralSanity

open ManyBodyQuantumSystem

/-- Normalisation check (not Eq. 58): the current `I(T) = (π/12)(ν/2)T²`, given directly, has
`c₋ = ν/2`. This checks the factor `π/12` and the sign only; it is not the honeycomb model, whose
edge energy current no model in the library produces. Catches the normalisation `12/π` for `π/12`
and the opposite sign.
Catalogue: qt-def-thermal-hall-conductance-coefficient. -/
theorem hasThermalHallCoefficient_honeycomb (ν : ℤ) :
    HasThermalHallCoefficient (fun T => Real.pi / 12 * ((ν : ℝ) / 2) * T ^ 2) ((ν : ℝ) / 2) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  rw [eq_div_iff (mul_ne_zero Real.pi_pos.ne' (pow_ne_zero 2 hT.ne'))]
  ring

/-- Characterisation (low temperature): a correction of order `T³` does not change `c₋`. Catches a
coefficient read off at high temperature (`T → ∞`) instead of `T → 0⁺`.
Catalogue: qt-def-thermal-hall-conductance-coefficient. -/
theorem hasThermalHallCoefficient_add_cube (c : ℝ) :
    HasThermalHallCoefficient (fun T => Real.pi / 12 * c * T ^ 2 + T ^ 3) c := by
  have h : Tendsto (fun T : ℝ => c + 12 / Real.pi * T) (𝓝[>] 0) (𝓝 c) := by
    have : Tendsto (fun T : ℝ => c + 12 / Real.pi * T) (𝓝 0) (𝓝 (c + 12 / Real.pi * 0)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, add_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  have hπ := Real.pi_pos.ne'
  have hT0 := hT.ne'
  field_simp

/-- Non-instance: a current linear in `T` has no thermal Hall coefficient (`12 I/(πT²) → ∞`).
Catches a coefficient read off at `T → ∞`, where this current gives `c₋ = 0`.
Catalogue: qt-def-thermal-hall-conductance-coefficient. -/
theorem not_hasThermalHallCoefficient_linear : ¬ ∃ c, HasThermalHallCoefficient (fun T => T) c := by
  rintro ⟨c, hc⟩
  have h1 : Tendsto (fun T : ℝ => 12 * T / (Real.pi * T ^ 2) * T) (𝓝[>] 0) (𝓝 (c * 0)) :=
    hc.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have h2 : Tendsto (fun T : ℝ => 12 * T / (Real.pi * T ^ 2) * T) (𝓝[>] 0)
      (𝓝 (12 / Real.pi)) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    have hπ := Real.pi_pos.ne'
    have hT0 := hT.ne'
    field_simp
  have h := tendsto_nhds_unique h1 h2
  rw [mul_zero] at h
  exact (div_pos (by norm_num : (0 : ℝ) < 12) Real.pi_pos).ne h

/-- The height `y(j) = j₂` on the square lattice `ℤ²`. -/
def height : ℤ × ℤ → ℝ := fun j => j.2

lemma neBot_height_atBot : (comap height atBot).NeBot :=
  comap_neBot fun t ht => by
    obtain ⟨a, ha⟩ := mem_atBot_sets.1 ht
    exact ⟨(0, ⌊a⌋), ha _ (Int.floor_le a)⟩

lemma neBot_height_atTop : (comap height atTop).NeBot :=
  comap_neBot fun t ht => by
    obtain ⟨a, ha⟩ := mem_atTop_sets.1 ht
    exact ⟨(0, ⌈a⌉), ha _ (Int.le_ceil a)⟩

/-- The ramp `β_j = max(-y(j), 0)`: bulk below `y = 0`, empty space above. -/
def rampProfile : EdgeProfile height where
  β j := max (-height j) 0
  nonneg _ := le_max_right _ _
  neBot_bulk := neBot_height_atBot
  neBot_vacuum := neBot_height_atTop
  tendsto_bulk :=
    (tendsto_atTop_mono (fun t => le_max_left (-t) 0) tendsto_neg_atBot_atTop).comp tendsto_comap
  tendsto_vacuum := by
    have h : Tendsto (fun t : ℝ => max (-t) 0) atTop (𝓝 0) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (max_eq_right (by linarith)).symm
    exact h.comp tendsto_comap

/-- Non-instance (orientation): the ramp with the bulk above (`β_j = max(y(j), 0)`) is not an edge
profile, since the bulk sits at `y → -∞`. Catches exchanging the bulk and vacuum sides, which
reverses the sign of the edge current.
Catalogue: qt-con-edge-simulating-hamiltonian. -/
theorem edgeProfile_ne_upper_ramp (P : EdgeProfile height) :
    P.β ≠ fun j => max (height j) 0 := by
  intro hP
  have := P.neBot_bulk
  have h1 := P.tendsto_bulk.eventually_gt_atTop 0
  have h2 : ∀ᶠ j in comap height atBot, height j ≤ 0 := (eventually_le_atBot (0 : ℝ)).comap _
  obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
  rw [hP] at hj1
  exact (lt_irrefl (0 : ℝ)) (hj1.trans_le (max_le hj2 le_rfl))

/-- Non-instance (degenerate case): a finite lattice carries no edge profile. Catches a profile
whose limits `y(j) → ±∞` are allowed to be vacuous.
Catalogue: qt-con-edge-simulating-hamiltonian. -/
theorem isEmpty_edgeProfile_of_finite {Λ : Type*} [Finite Λ] (y : Λ → ℝ) :
    IsEmpty (EdgeProfile y) := by
  refine ⟨fun P => ?_⟩
  obtain ⟨b, hb⟩ := (Set.finite_range y).bddBelow
  obtain ⟨j, hj⟩ := comap_neBot_iff.1 P.neBot_bulk (Set.Iio b) (Iio_mem_atBot b)
  exact (lt_irrefl _) ((hb ⟨j, rfl⟩).trans_lt hj)

/-- With the ramp, the term two rows inside the bulk is `2 H_j^(∞)` and a term in empty
space vanishes. Catches rescaling by `β⁻¹` or by `1 - β` instead of `β`.
Catalogue: qt-con-edge-simulating-hamiltonian. -/
theorem edgeSimulatingHamiltonian_ramp {A : Type*} [AddCommGroup A] [Module ℂ A]
    (h : ℤ × ℤ → A) :
    edgeSimulatingHamiltonian h rampProfile (0, -2) = (2 : ℂ) • h (0, -2) ∧
      edgeSimulatingHamiltonian h rampProfile (0, 1) = 0 := by
  constructor
  · simp only [edgeSimulatingHamiltonian, rampProfile, height]
    norm_num
  · simp only [edgeSimulatingHamiltonian, rampProfile, height]
    norm_num

end ChiralSanity

namespace ChiralSanity

open scoped Obj TensorProduct
open MonObj

/-- Value of the condensate action (identity condensation, `X = ℂ²`): for `F = 𝟭 (ModuleCat ℂ)`
the functor `F.mapModUnit` makes `ℂ²` a module over `A = F(𝟙) = ℂ` by scalar multiplication, so
`2 ⊗ (1, 0) ↦ (2, 0)`. Rules out the zero action (value `0`) and a constant module (a different
carrier).
Catalogue: qt-con-condensation-relating-two-stacked-1-layers-to-the-2-a-phase. -/
theorem mapModUnit_id_smul_apply :
    (((Functor.mapModUnit (𝟭 (ModuleCat.{0} ℂ))).obj (ModuleCat.of ℂ (Fin 2 → ℂ))).mod.smul :
        tensorObj ((𝟭 (ModuleCat.{0} ℂ)).obj (𝟙_ _)) (ModuleCat.of ℂ (Fin 2 → ℂ)) ⟶
          ModuleCat.of ℂ (Fin 2 → ℂ))
      ((2 : ℂ) ⊗ₜ[ℂ] (![1, 0] : Fin 2 → ℂ)) = (![2, 0] : Fin 2 → ℂ) := by
  show ((λ_ (ModuleCat.of ℂ (Fin 2 → ℂ))).hom :
    tensorObj (𝟙_ (ModuleCat ℂ)) (ModuleCat.of ℂ (Fin 2 → ℂ)) ⟶ ModuleCat.of ℂ (Fin 2 → ℂ))
      ((2 : ℂ) ⊗ₜ[ℂ] (![1, 0] : Fin 2 → ℂ)) = _
  rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  ext i
  fin_cases i <;> simp

end ChiralSanity
