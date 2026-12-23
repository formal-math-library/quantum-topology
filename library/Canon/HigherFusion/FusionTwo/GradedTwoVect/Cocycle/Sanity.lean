import Canon.HigherFusion.FusionTwo.GradedTwoVect.Cocycle
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.ZMod.Basic

/-!
# Tests for normalised cocycles

The trivial cochain, the sign cocycle of degree 4 of the group of order 2, cocycles that are not
normalised (one of them trivial at every first entry `1`, one at every first or last entry `1`), a
normalised cochain that is not a cocycle, the equations in degrees 1 and 2, the sign cocycle of
degree 2 and closure under products.
-/

namespace HigherFusion.CocycleSanity

/-- The group of order 2. -/
abbrev C₂ := Multiplicative (ZMod 2)

/-- The group of order 3. -/
abbrev C₃ := Multiplicative (ZMod 3)

/-- The sign cochain: `-1` exactly when no argument is the identity. -/
def sign (g : Fin 4 → C₂) : ℤˣ := if ∀ i, g i ≠ 1 then -1 else 1

/-- The indicator of the quadruple `(t, t, t, t)` for the generator `t` of the group of order 3. -/
def spike (g : Fin 4 → C₃) : ℤˣ := if ∀ i, g i = Multiplicative.ofAdd 1 then -1 else 1

/-- The trivial cochain is a normalised cocycle. -/
theorem isNormalizedCocycle_one {G M : Type*} [Group G] [CommGroup M] {n : ℕ} :
    IsNormalizedCocycle (fun _ : Fin n → G => (1 : M)) := by
  refine ⟨fun g => ?_, fun _ _ => rfl⟩
  simp [groupCohomology.mulCoboundaryOf]

/-- The sign cochain is a normalised cocycle. -/
theorem isNormalizedCocycle_sign : IsNormalizedCocycle sign := by
  refine ⟨fun g => ?_, fun g ⟨i, hi⟩ => if_neg fun h => h i hi⟩
  revert g
  unfold sign groupCohomology.mulCoboundaryOf
  decide +kernel

/-- The sign cocycle is not trivial. -/
theorem sign_ne_one : sign (fun _ => Multiplicative.ofAdd 1) = -1 := by
  unfold sign
  decide

/-- A normalised cochain need not be a cocycle. -/
theorem not_isNormalizedCocycle_spike :
    (∀ g : Fin 4 → C₃, (∃ i, g i = 1) → spike g = 1) ∧ ¬ IsNormalizedCocycle spike := by
  refine ⟨fun g ⟨i, hi⟩ => if_neg fun h => absurd (hi.symm.trans (h i)) (by decide), fun h => ?_⟩
  have := h.cocycle_eq (.ofAdd 1) (.ofAdd 1) (.ofAdd 1) (.ofAdd 1) (.ofAdd 2)
  revert this
  unfold spike
  decide +kernel

/-- A constant cochain `-1` of degree 4 satisfies the cocycle equation and is not normalised. -/
theorem not_isNormalizedCocycle_const :
    groupCohomology.IsMulCocycleOf (1 : C₂ →* MulAut ℤˣ) (fun _ : Fin 4 → C₂ => (-1 : ℤˣ)) ∧
      ¬ IsNormalizedCocycle (fun _ : Fin 4 → C₂ => (-1 : ℤˣ)) := by
  refine ⟨?_, fun h => absurd (h.apply_eq_one 1 ⟨0, rfl⟩) (by decide)⟩
  unfold groupCohomology.IsMulCocycleOf groupCohomology.mulCoboundaryOf
  decide +kernel

/-- The coboundary of the 2-cochain that is `-1` at `(1, t)` alone, for the generator `t` of the
group of order 2. -/
def edge : (Fin 3 → C₂) → ℤˣ :=
  groupCohomology.mulCoboundaryOf (1 : C₂ →* MulAut ℤˣ)
    fun g => if g 0 = 1 ∧ g 1 ≠ 1 then -1 else 1

/-- A cocycle may be trivial at the tuple of identities and still not be normalised: one entry
equal to the identity is enough. -/
theorem not_isNormalizedCocycle_edge :
    groupCohomology.IsMulCocycleOf (1 : C₂ →* MulAut ℤˣ) edge ∧ edge (fun _ => 1) = 1 ∧
      ¬ IsNormalizedCocycle edge := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · unfold groupCohomology.IsMulCocycleOf edge groupCohomology.mulCoboundaryOf
    decide +kernel
  · unfold edge groupCohomology.mulCoboundaryOf
    decide +kernel
  · have := h.apply_eq_one ![1, 1, .ofAdd 1] ⟨0, rfl⟩
    revert this
    unfold edge groupCohomology.mulCoboundaryOf
    decide +kernel

/-- The coboundary of the 2-cochain that is `-1` at `(t, 1)` alone, for the generator `t` of the
group of order 2. -/
def middle : (Fin 3 → C₂) → ℤˣ :=
  groupCohomology.mulCoboundaryOf (1 : C₂ →* MulAut ℤˣ)
    fun g => if g 0 ≠ 1 ∧ g 1 = 1 then -1 else 1

/-- A cocycle may be trivial wherever the first entry is the identity and still not be normalised:
the identity counts at every place. -/
theorem not_isNormalizedCocycle_middle :
    groupCohomology.IsMulCocycleOf (1 : C₂ →* MulAut ℤˣ) middle ∧
      (∀ g : Fin 3 → C₂, g 0 = 1 → middle g = 1) ∧ ¬ IsNormalizedCocycle middle := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · unfold groupCohomology.IsMulCocycleOf middle groupCohomology.mulCoboundaryOf
    decide +kernel
  · unfold middle groupCohomology.mulCoboundaryOf
    decide +kernel
  · have := h.apply_eq_one ![.ofAdd 1, 1, 1] ⟨1, rfl⟩
    revert this
    unfold middle groupCohomology.mulCoboundaryOf
    decide +kernel

/-- The coboundary of the 3-cochain that is `-1` at `(t, 1, t)` alone, for the generator `t` of the
group of order 2. -/
def inner : (Fin 4 → C₂) → ℤˣ :=
  groupCohomology.mulCoboundaryOf (1 : C₂ →* MulAut ℤˣ)
    fun g => if g 0 ≠ 1 ∧ g 1 = 1 ∧ g 2 ≠ 1 then -1 else 1

/-- A cocycle of degree 4 may be trivial wherever the first or the last entry is the identity and
still not be normalised: the inner entries count too. -/
theorem not_isNormalizedCocycle_inner :
    groupCohomology.IsMulCocycleOf (1 : C₂ →* MulAut ℤˣ) inner ∧
      (∀ g : Fin 4 → C₂, g 0 = 1 ∨ g 3 = 1 → inner g = 1) ∧ ¬ IsNormalizedCocycle inner := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · unfold groupCohomology.IsMulCocycleOf inner groupCohomology.mulCoboundaryOf
    decide +kernel
  · unfold inner groupCohomology.mulCoboundaryOf
    decide +kernel
  · have := h.apply_eq_one ![.ofAdd 1, 1, .ofAdd 1, .ofAdd 1] ⟨1, rfl⟩
    revert this
    unfold inner groupCohomology.mulCoboundaryOf
    decide +kernel

section Elementary

variable {G M : Type*} [Group G] [CommGroup M]

/-- In degree 1 the normalised cocycles are the homomorphisms. -/
theorem isNormalizedCocycle_degree_one (f : G → M) :
    IsNormalizedCocycle (fun g : Fin 1 → G => f (g 0)) ↔ ∀ a b, f (a * b) = f a * f b := by
  refine ⟨fun h a b => ?_, fun h => ⟨fun g => ?_, fun g ⟨i, hi⟩ => ?_⟩⟩
  · have := h.isMulCocycleOf ![a, b]
    simp [groupCohomology.mulCoboundaryOf, Fin.prod_univ_two, Fin.contractNth] at this
    rw [mul_comm (f a), eq_comm, ← div_eq_one, ← this]
    simp [div_eq_mul_inv]
    ac_rfl
  · simp [groupCohomology.mulCoboundaryOf, Fin.prod_univ_two, Fin.contractNth, h]
  · rw [Fin.fin_one_eq_zero i] at hi
    rw [hi]
    exact mul_left_cancel (a := f 1) (by rw [← h, mul_one, mul_one])

/-- In degree 2 a normalised cocycle satisfies the identity of factor sets and is trivial beside
the identity. -/
theorem isNormalizedCocycle_degree_two (f : G → G → M)
    (h : IsNormalizedCocycle fun g : Fin 2 → G => f (g 0) (g 1)) :
    (∀ a b c, f b c * f a (b * c) = f (a * b) c * f a b) ∧ ∀ a, f 1 a = 1 ∧ f a 1 = 1 := by
  refine ⟨fun a b c => ?_, fun a => ⟨h.apply_eq_one ![1, a] ⟨0, rfl⟩,
    h.apply_eq_one ![a, 1] ⟨1, rfl⟩⟩⟩
  have := h.isMulCocycleOf ![a, b, c]
  simp [groupCohomology.mulCoboundaryOf, Fin.prod_univ_three, Fin.contractNth] at this
  rw [← div_eq_one, ← this]
  simp [div_eq_mul_inv]
  ac_rfl

/-- Normalised cocycles are closed under products. -/
theorem isNormalizedCocycle_mul {n : ℕ} {ω θ : (Fin n → G) → M} (hω : IsNormalizedCocycle ω)
    (hθ : IsNormalizedCocycle θ) : IsNormalizedCocycle fun g => ω g * θ g := by
  refine ⟨fun g => ?_, fun g hg => by rw [hω.apply_eq_one g hg, hθ.apply_eq_one g hg, mul_one]⟩
  have e : groupCohomology.mulCoboundaryOf (1 : G →* MulAut M) (fun g => ω g * θ g) g =
      groupCohomology.mulCoboundaryOf 1 ω g * groupCohomology.mulCoboundaryOf 1 θ g := by
    simp only [groupCohomology.mulCoboundaryOf, mul_zpow, Finset.prod_mul_distrib, map_mul]
    ac_rfl
  rw [e, hω.isMulCocycleOf g, hθ.isMulCocycleOf g, mul_one]

end Elementary

/-- The factor set of the extension of the group of order 2 to that of order 4. -/
theorem isNormalizedCocycle_sign_two :
    IsNormalizedCocycle (fun g : Fin 2 → C₂ => if ∀ i, g i ≠ 1 then (-1 : ℤˣ) else 1) := by
  refine ⟨fun g => ?_, fun g ⟨i, hi⟩ => if_neg fun h => h i hi⟩
  revert g
  unfold groupCohomology.mulCoboundaryOf
  decide +kernel

end HigherFusion.CocycleSanity
