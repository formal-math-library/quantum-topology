/-
The BV pairing of the residual fields of abelian BF theory.
-/
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing

/-!
# The BV pairing of residual fields

The BV pairing of the residual fields of a polarised manifold exists, is unique and is odd
symplectic.

## Main results

* `BVBFV.residual_ext`: linear maps out of residual fields are determined on classes.
* `BVBFV.exists_unique_isResidualPairing`: the pairing exists and is unique.
* `BVBFV.IsResidualPairing.isOddSymplectic`: it is odd symplectic.
-/

open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} (P : PolarisedManifold n)

instance subsingleton_natCast_eq (a : ℤ) : Subsingleton {k : ℕ // (k : ℤ) = a} :=
  ⟨fun k k' => Subtype.ext (by have := k.2; have := k'.2; omega)⟩

/-- Every class of `H(M, ∂₁M)` is the class of a closed form. -/
theorem classA_surjective (p : ℕ) : Function.Surjective (P.classA p) :=
  Submodule.mkQ_surjective _

/-- Every class of `H(M, ∂₂M)` is the class of a closed form. -/
theorem classB_surjective (q : ℕ) : Function.Surjective (P.classB q) :=
  Submodule.mkQ_surjective _

/-- The component in `H^p(M, ∂₁M)` of a residual field of any degree. -/
def compA (g : ℤ) (p : ℕ) : ResidualFields P g →ₗ[ℝ] P.cohomologyA p :=
  if h : (p : ℤ) = 1 - g then
    { toFun := fun v => v.1 ⟨p, h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else 0

/-- The component in `H^q(M, ∂₂M)` of a residual field of any degree. -/
def compB (g : ℤ) (q : ℕ) : ResidualFields P g →ₗ[ℝ] P.cohomologyB q :=
  if h : (q : ℤ) = (n : ℤ) - 1 - g then
    { toFun := fun v => v.2 ⟨q, h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else 0

@[simp] theorem compA_residualA_self (p : ℕ) (x : P.cohomologyA p) :
    compA P (1 - p) p (residualA P p x) = x := by
  rw [compA, dif_pos (by ring)]
  exact Pi.single_eq_same _ _

theorem compA_residualA_of_ne {p p' : ℕ} (h : p' ≠ p) (x : P.cohomologyA p) :
    compA P (1 - p) p' (residualA P p x) = 0 := by
  rw [compA, dif_neg (by omega), LinearMap.zero_apply]

theorem compA_residualB (q p : ℕ) (y : P.cohomologyB q) :
    compA P ((n : ℤ) - 1 - q) p (residualB P q y) = 0 := by
  rw [compA]; split <;> rfl

theorem compB_residualA (p q : ℕ) (x : P.cohomologyA p) :
    compB P (1 - p) q (residualA P p x) = 0 := by
  rw [compB]; split <;> rfl

@[simp] theorem compB_residualB_self (q : ℕ) (y : P.cohomologyB q) :
    compB P ((n : ℤ) - 1 - q) q (residualB P q y) = y := by
  rw [compB, dif_pos (by ring)]
  exact Pi.single_eq_same _ _

theorem compB_residualB_of_ne {q q' : ℕ} (h : q' ≠ q) (y : P.cohomologyB q) :
    compB P ((n : ℤ) - 1 - q) q' (residualB P q y) = 0 := by
  rw [compB, dif_neg (by omega), LinearMap.zero_apply]

/-- A residual field with vanishing components is zero. -/
theorem eq_zero_of_comp {g : ℤ} {v : ResidualFields P g} (hA : ∀ p, compA P g p v = 0)
    (hB : ∀ q, compB P g q v = 0) : v = 0 := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · have h := hA k.1
    rwa [compA, dif_pos k.2] at h
  · have h := hB k.1
    rwa [compB, dif_pos k.2] at h

/-- Linear maps out of the residual fields agree when they agree on classes. -/
theorem residual_ext {X : ℤ → Type*} [∀ g, AddCommGroup (X g)] [∀ g, Module ℝ (X g)]
    {f f' : ∀ g, ResidualFields P g →ₗ[ℝ] X g}
    (hA : ∀ (p : ℕ) x, f (1 - p) (residualA P p x) = f' (1 - p) (residualA P p x))
    (hB : ∀ (q : ℕ) y, f ((n : ℤ) - 1 - q) (residualB P q y) = f' ((n : ℤ) - 1 - q) (residualB P q y)) :
    f = f' := by
  funext g
  refine LinearMap.prod_ext (LinearMap.ext fun u => ?_) (LinearMap.ext fun u => ?_)
  · by_cases h : ∃ p : ℕ, (p : ℤ) = 1 - g
    · obtain ⟨p, hp⟩ := h
      obtain rfl : g = 1 - (p : ℤ) := by omega
      have e : u = Pi.single (M := fun k : {k : ℕ // (k : ℤ) = 1 - (1 - (p : ℤ))} =>
          P.cohomologyA k.1) ⟨p, by ring⟩ (u ⟨p, by ring⟩) := by
        funext k
        obtain rfl : k = ⟨p, by ring⟩ := Subsingleton.elim _ _
        rw [Pi.single_eq_same]
      rw [e]
      exact hA p _
    · obtain rfl : u = 0 := funext fun k => absurd ⟨k.1, k.2⟩ h
      simp only [map_zero]
  · by_cases h : ∃ q : ℕ, (q : ℤ) = (n : ℤ) - 1 - g
    · obtain ⟨q, hq⟩ := h
      obtain rfl : g = (n : ℤ) - 1 - q := by omega
      have e : u = Pi.single (M := fun k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - q)} =>
          P.cohomologyB k.1) ⟨q, by ring⟩ (u ⟨q, by ring⟩) := by
        funext k
        obtain rfl : k = ⟨q, by ring⟩ := Subsingleton.elim _ _
        rw [Pi.single_eq_same]
      rw [e]
      exact hB q _
    · obtain rfl : u = 0 := funext fun k => absurd ⟨k.1, k.2⟩ h
      simp only [map_zero]

/-- The pairing `∫_M β ∧ α` of classes. -/
def classPairing (p q : ℕ) : P.cohomologyB q →ₗ[ℝ] P.cohomologyA p →ₗ[ℝ] ℝ :=
  (P.exists_cohomologyPairing p q).choose

theorem classPairing_apply {p q : ℕ} (β : P.closedB q) (α : P.closedA p) :
    classPairing P p q (P.classB q β) (P.classA p α) = P.wedgeIntegral β.1.1 α.1.1 :=
  (P.exists_cohomologyPairing p q).choose_spec β α

theorem classPairing_eq_zero {p q : ℕ} (h : p + q ≠ n + 1) : classPairing P p q = 0 := by
  refine LinearMap.ext fun y => LinearMap.ext fun x => ?_
  obtain ⟨β, rfl⟩ := classB_surjective P _ y
  obtain ⟨α, rfl⟩ := classA_surjective P _ x
  rw [classPairing_apply, P.wedgeIntegral_eq_zero_of_ne h, LinearMap.zero_apply,
    LinearMap.zero_apply]

theorem eq_zero_of_classPairing_left {p q : ℕ} (h : q + p = n + 1) (x : P.cohomologyA p)
    (hx : ∀ y, classPairing P p q y x = 0) : x = 0 := by
  obtain ⟨α, rfl⟩ := classA_surjective P _ x
  exact P.eq_zero_of_wedgeIntegral_left h α fun β =>
    (classPairing_apply P β α).symm.trans (hx _)

theorem eq_zero_of_classPairing_right {p q : ℕ} (h : q + p = n + 1) (y : P.cohomologyB q)
    (hy : ∀ x, classPairing P p q y x = 0) : y = 0 := by
  obtain ⟨β, rfl⟩ := classB_surjective P _ y
  exact P.eq_zero_of_wedgeIntegral_right h β fun α =>
    (classPairing_apply P β α).symm.trans (hy _)

/-- One order of the BV pairing: the `b` of the first argument with the `a` of the second. -/
def orderedPairing (g h : ℤ) : ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ :=
  ∑ p ∈ Finset.range (n + 2), (-1 : ℝ) ^ (1 + n * (1 + p)) •
    (classPairing P p (n + 1 - p)).compl₁₂ (compB P g (n + 1 - p)) (compA P h p)

/-- The BV pairing of residual fields. -/
def residualPairing (g h : ℤ) : ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ :=
  orderedPairing P g h + (orderedPairing P h g).flip

theorem orderedPairing_apply (g h : ℤ) (v : ResidualFields P g) (w : ResidualFields P h) :
    orderedPairing P g h v w = ∑ p ∈ Finset.range (n + 2), (-1 : ℝ) ^ (1 + n * (1 + p)) *
      classPairing P p (n + 1 - p) (compB P g (n + 1 - p) v) (compA P h p w) := by
  simp [orderedPairing]

theorem residualPairing_apply (g h : ℤ) (v : ResidualFields P g) (w : ResidualFields P h) :
    residualPairing P g h v w = orderedPairing P g h v w + orderedPairing P h g w v := rfl

/-- The value on a residual field and a class of `H(M, ∂₁M)`. -/
theorem residualPairing_residualA {g : ℤ} (v : ResidualFields P g) {p : ℕ} (hp : p ≤ n + 1)
    (x : P.cohomologyA p) :
    residualPairing P g (1 - p) v (residualA P p x) = (-1) ^ (1 + n * (1 + p)) *
      classPairing P p (n + 1 - p) (compB P g (n + 1 - p) v) x := by
  rw [residualPairing_apply, orderedPairing_apply, orderedPairing_apply,
    Finset.sum_eq_single p, compA_residualA_self, Finset.sum_eq_zero, add_zero]
  · intro p' _; simp [compB_residualA]
  · intro p' _ hne; simp [compA_residualA_of_ne P hne]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- The value on a residual field and a class of `H(M, ∂₂M)`. -/
theorem residualPairing_residualB {g : ℤ} (v : ResidualFields P g) {q : ℕ} (hq : q ≤ n + 1)
    (y : P.cohomologyB q) :
    residualPairing P g ((n : ℤ) - 1 - q) v (residualB P q y) =
      (-1) ^ (1 + n * (1 + (n + 1 - q))) *
        classPairing P (n + 1 - q) q y (compA P g (n + 1 - q) v) := by
  obtain ⟨p, hp, rfl⟩ : ∃ p, p ≤ n + 1 ∧ q = n + 1 - p := ⟨n + 1 - q, by omega, by omega⟩
  rw [show n + 1 - (n + 1 - p) = p by omega]
  rw [residualPairing_apply, orderedPairing_apply, orderedPairing_apply, add_comm,
    Finset.sum_eq_single p, compB_residualB_self, Finset.sum_eq_zero, add_zero]
  · intro p' _; simp [compA_residualB]
  · intro p' hp' hne
    rw [Finset.mem_range] at hp'
    simp [compB_residualB_of_ne P (show n + 1 - p' ≠ n + 1 - p by omega)]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem residualPairing_classes {p q : ℕ} (α : P.closedA p) (β : P.closedB q) :
    residualPairing P ((n : ℤ) - 1 - q) (1 - p) (residualB P q (P.classB q β))
      (residualA P p (P.classA p α)) = (-1) ^ (1 + n * (1 + p)) * P.wedgeIntegral β.1.1 α.1.1 := by
  by_cases hp : p ≤ n + 1
  · rw [residualPairing_residualA P _ hp]
    by_cases hq : n + 1 - p = q
    · subst hq
      rw [compB_residualB_self, classPairing_apply]
    · rw [compB_residualB_of_ne P hq, map_zero, LinearMap.zero_apply,
        P.wedgeIntegral_eq_zero_of_ne (by omega)]
  · rw [P.cohomologyA_eq_zero (by omega) (P.classA p α), map_zero, map_zero,
      P.wedgeIntegral_eq_zero_of_ne (by omega), mul_zero]

theorem residualPairing_eq_zero_of_add_ne {g h : ℤ} (hgh : g + h ≠ -1) :
    residualPairing P g h = 0 := by
  have key : ∀ g h : ℤ, g + h ≠ -1 → orderedPairing P g h = 0 := by
    intro g h hgh
    refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
    rw [orderedPairing_apply, LinearMap.zero_apply, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_range] at hp
    by_cases h1 : ((n + 1 - p : ℕ) : ℤ) = (n : ℤ) - 1 - g
    · rw [compA, dif_neg (by omega), LinearMap.zero_apply, map_zero, mul_zero]
    · rw [compB, dif_neg h1, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, mul_zero]
  rw [residualPairing, key g h hgh, key h g (by omega), zero_add]
  rfl

theorem isResidualPairing_residualPairing : IsResidualPairing P (residualPairing P) := by
  refine ⟨fun g h v w => ?_, fun g h => residualPairing_eq_zero_of_add_ne P, fun p p' x y => ?_,
    fun q q' x y => ?_, fun p q α β => residualPairing_classes P α β⟩
  · rw [residualPairing_apply, residualPairing_apply, add_comm]
  · simp [residualPairing_apply, orderedPairing_apply, compB_residualA]
  · simp [residualPairing_apply, orderedPairing_apply, compA_residualB]

/-- The BV pairing of residual fields is unique. -/
theorem IsResidualPairing.eq_residualPairing
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb : IsResidualPairing P b) : b = residualPairing P := by
  obtain ⟨hsymm, -, hAA, hBB, hBA⟩ := hb
  obtain ⟨hsymm', -, hAA', hBB', hBA'⟩ := isResidualPairing_residualPairing P
  have hv : ∀ (g : ℤ) (v : ResidualFields P g),
      (∀ (p : ℕ) x, b g (1 - p) v (residualA P p x) =
        residualPairing P g (1 - p) v (residualA P p x)) →
      (∀ (q : ℕ) y, b g ((n : ℤ) - 1 - q) v (residualB P q y) =
        residualPairing P g ((n : ℤ) - 1 - q) v (residualB P q y)) →
      ∀ h, b g h v = residualPairing P g h v := fun g v hA hB h =>
    congrFun (residual_ext P (X := fun _ => ℝ) (f := fun h => b g h v)
      (f' := fun h => residualPairing P g h v) hA hB) h
  have hA : ∀ (p : ℕ) x h, b (1 - p) h (residualA P p x) =
      residualPairing P (1 - p) h (residualA P p x) := by
    intro p x
    refine hv _ _ (fun p' x' => by rw [hAA, hAA']) fun q y => ?_
    obtain ⟨α, rfl⟩ := classA_surjective P _ x
    obtain ⟨β, rfl⟩ := classB_surjective P _ y
    rw [hsymm, hsymm']
    exact (hBA p q α β).trans (hBA' p q α β).symm
  have hB : ∀ (q : ℕ) y h, b ((n : ℤ) - 1 - q) h (residualB P q y) =
      residualPairing P ((n : ℤ) - 1 - q) h (residualB P q y) := by
    intro q y
    refine hv _ _ (fun p x => ?_) fun q' y' => by rw [hBB, hBB']
    obtain ⟨α, rfl⟩ := classA_surjective P _ x
    obtain ⟨β, rfl⟩ := classB_surjective P _ y
    exact (hBA p q α β).trans (hBA' p q α β).symm
  funext g h
  exact congrFun (residual_ext P (X := fun _ => ResidualFields P h →ₗ[ℝ] ℝ)
    (f := fun g => b g h) (f' := fun g => residualPairing P g h)
    (fun p x => hA p x h) fun q y => hB q y h) g

/-- The BV pairing of residual fields exists and is unique. -/
theorem exists_unique_isResidualPairing : ∃! b, IsResidualPairing P b :=
  ⟨_, isResidualPairing_residualPairing P, fun _ hb => hb.eq_residualPairing P⟩

/-- The residual fields of every degree are finite-dimensional. -/
theorem finiteDimensional_residualFields (g : ℤ) : FiniteDimensional ℝ (ResidualFields P g) :=
  have := fun p => P.finiteDimensional_cohomologyA p
  have := fun q => P.finiteDimensional_cohomologyB q
  inferInstanceAs (Module.Finite ℝ (((k : {k : ℕ // (k : ℤ) = 1 - g}) → P.cohomologyA k.1) ×
    ((k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - g}) → P.cohomologyB k.1)))

/-- The residual fields vanish outside a finite range of degrees. -/
theorem finite_setOf_nontrivial_residualFields :
    {g | Nontrivial (ResidualFields P g)}.Finite := by
  refine (Set.finite_Icc (-(n : ℤ) - 2) ((n : ℤ) + 1)).subset fun g hg => ?_
  by_contra hout
  rw [Set.mem_Icc] at hout
  obtain ⟨v, hv⟩ := @exists_ne _ hg (0 : ResidualFields P g)
  refine hv (eq_zero_of_comp P (fun p => ?_) fun q => ?_)
  · by_cases h : (p : ℤ) = 1 - g
    · exact P.cohomologyA_eq_zero (by omega) _
    · rw [compA, dif_neg h, LinearMap.zero_apply]
  · by_cases h : (q : ℤ) = (n : ℤ) - 1 - g
    · exact P.cohomologyB_eq_zero (by omega) _
    · rw [compB, dif_neg h, LinearMap.zero_apply]

/-- The BV pairing of residual fields is odd symplectic. -/
theorem IsResidualPairing.isOddSymplectic
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb : IsResidualPairing P b) : IsOddSymplectic b := by
  obtain rfl := hb.eq_residualPairing P
  refine ⟨finiteDimensional_residualFields P, finite_setOf_nontrivial_residualFields P,
    hb.2.1, hb.1, fun g v hv => eq_zero_of_comp P (fun p => ?_) fun q => ?_⟩
  · by_cases hp : p ≤ n + 1
    · refine eq_zero_of_classPairing_left P (q := n + 1 - p) (by omega) _ fun y => ?_
      have h := hv _ (residualB P (n + 1 - p) y)
      rw [residualPairing_residualB P v (Nat.sub_le _ _), show n + 1 - (n + 1 - p) = p by omega] at h
      simpa using h
    · exact P.cohomologyA_eq_zero (by omega) _
  · by_cases hq : q ≤ n + 1
    · obtain ⟨p, hp, rfl⟩ : ∃ p, p ≤ n + 1 ∧ q = n + 1 - p := ⟨n + 1 - q, by omega, by omega⟩
      refine eq_zero_of_classPairing_right P (p := p) (by omega) _ fun x => ?_
      have h := hv _ (residualA P p x)
      rw [residualPairing_residualA P v hp] at h
      simpa using h
    · exact P.cohomologyB_eq_zero (by omega) _

end BVBFV
