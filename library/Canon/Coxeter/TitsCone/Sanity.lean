import Canon.Coxeter.TitsCone
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests for the canonical representation and the Tits cone

The values of the generators, the invariance of the pairing of `V*` with `V`, the contragredient
on basis vectors, the invariance of the cone, and three examples: one generator (where the cone
is the whole line), type `A₂` and the infinite dihedral group (where the cone lies on one side of
a line).
-/

namespace CoxeterMatrix.TitsConeSanity

open Finsupp

variable {B : Type*} (M : CoxeterMatrix B)

/-- The infinite dihedral Coxeter matrix. -/
def infiniteDihedral : CoxeterMatrix (Fin 2) where
  M := !![1, 0; 0, 1]
  isSymm := by decide
  diagonal := by decide
  off_diagonal i i' h := by fin_cases i <;> fin_cases i' <;> simp_all

/-- One generator. -/
def single : CoxeterMatrix (Fin 1) where
  M := !![1]
  isSymm := by decide
  diagonal := by decide
  off_diagonal i i' h := by fin_cases i; fin_cases i'; simp_all

/-- The Coxeter matrix of type `A₂`. -/
def typeA₂ : CoxeterMatrix (Fin 2) where
  M := !![1, 3; 3, 1]
  isSymm := by decide
  diagonal := by decide
  off_diagonal i i' h := by fin_cases i <;> fin_cases i' <;> simp_all

/-- The generator `s` changes the coordinate at `s` alone, by `2⟨e_s, v⟩`. -/
theorem titsRepresentation_simple_apply [Fintype B] [DecidableEq B] (s t : B) (v : B → ℝ) :
    M.titsRepresentation (M.simple s) v t =
      v t - if t = s then ∑ r, v r * M.geometricCartanMatrix r s else 0 := by
  have h : M.titsRepresentation (M.simple s) v =
      Finsupp.linearEquivFunOnFinite ℝ ℝ B
        (M.geometricReflection s ((Finsupp.linearEquivFunOnFinite ℝ ℝ B).symm v)) := by
    rw [← CoxeterSystem.lift_apply_simple M.toCoxeterSystem M.isLiftable_geometricReflection s,
      M.toCoxeterSystem_simple]
    rfl
  rw [h]
  simp [geometricReflection, Module.preReflection_apply, geometricRoot, Finsupp.single_apply,
    linearCombination_apply, Finsupp.sum_fintype, eq_comm]

/-- The generator `s` sends a form `f` to `f` minus `f e_s` times the row of `s`. -/
theorem dualTitsRepresentation_simple_apply (s t : B) (f : B → ℝ) :
    M.dualTitsRepresentation (M.simple s) f t = f t - M.geometricCartanMatrix t s * f s := by
  have hinv : (M.simple s)⁻¹ = M.simple s := by
    simpa using M.toCoxeterSystem.inv_simple s
  have h : M.dualTitsRepresentation (M.simple s) f t =
      Finsupp.llift ℝ ℝ ℝ B f (M.geometricReflection s (Finsupp.single t 1)) := by
    rw [← CoxeterSystem.lift_apply_simple M.toCoxeterSystem M.isLiftable_geometricReflection s,
      M.toCoxeterSystem_simple]
    change Finsupp.llift ℝ ℝ ℝ B f (M.geometricRepresentation M.toCoxeterSystem
      M.isLiftable_geometricReflection (M.simple s)⁻¹ (Finsupp.single t 1)) = _
    rw [hinv]
    rfl
  rw [h]
  have hv : M.geometricReflection s (Finsupp.single t 1) =
      Finsupp.single t 1 - M.geometricCartanMatrix t s • Finsupp.single s 1 := by
    simp [geometricReflection, Module.preReflection_apply, geometricRoot]
  rw [hv, map_sub, map_smul]
  simp [Finsupp.llift_apply, Finsupp.lift_apply]

/-- The generator `s` negates `e_s`. -/
theorem titsRepresentation_simple_self [Fintype B] [DecidableEq B] (s : B) :
    M.titsRepresentation (M.simple s) (Pi.single s 1) = -Pi.single s 1 := by
  funext t
  have hG : M.geometricCartanMatrix s s = 2 := by simp [geometricCartanMatrix]
  rw [titsRepresentation_simple_apply]
  by_cases h : t = s
  · subst h
    simp [Pi.single_apply, hG]
    norm_num
  · simp [h]

/-- In type `A₂`, `s₀ e₁ = e₀ + e₁`. -/
theorem titsRepresentation_typeA₂ :
    typeA₂.titsRepresentation (typeA₂.simple 0) ![0, 1] = ![1, 1] := by
  funext t
  rw [titsRepresentation_simple_apply]
  fin_cases t <;> norm_num [Fin.sum_univ_two, geometricCartanMatrix, typeA₂,
    Real.cos_pi_div_three]

/-- For an infinite entry, `s₀ e₁ = 2 e₀ + e₁`. -/
theorem titsRepresentation_infiniteDihedral :
    infiniteDihedral.titsRepresentation (infiniteDihedral.simple 0) ![0, 1] = ![2, 1] := by
  funext t
  rw [titsRepresentation_simple_apply]
  fin_cases t <;> norm_num [Fin.sum_univ_two, geometricCartanMatrix, infiniteDihedral]

/-- For an infinite entry, the form with values `(1, 0)` goes to the one with values `(-1, 2)`. -/
theorem dualTitsRepresentation_infiniteDihedral :
    infiniteDihedral.dualTitsRepresentation (infiniteDihedral.simple 0) ![1, 0] = ![-1, 2] := by
  funext t
  rw [dualTitsRepresentation_simple_apply]
  fin_cases t <;> norm_num [geometricCartanMatrix, infiniteDihedral]

/-- The pairing of `V*` with `V` is invariant: the action on `V*` is the contragredient. -/
theorem sum_dualTitsRepresentation_mul [Fintype B] (w : M.Group) (f v : B → ℝ) :
    ∑ s, M.dualTitsRepresentation w f s * M.titsRepresentation w v s = ∑ s, f s * v s := by
  let ρ := M.geometricRepresentation M.toCoxeterSystem M.isLiftable_geometricReflection
  let e := Finsupp.linearEquivFunOnFinite ℝ ℝ B
  let l := Finsupp.llift ℝ ℝ ℝ B
  have hl : ∀ (g : B → ℝ) (u : B →₀ ℝ), l g u = ∑ s, g s * e u s := fun g u => by
    simp only [l, e, Finsupp.llift_apply, Finsupp.lift_apply]
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [mul_comm]
  have hd : M.dualTitsRepresentation w f = l.symm ((ρ.dual w) (l f)) := rfl
  have ht : M.titsRepresentation w v = e (ρ w (e.symm v)) := rfl
  calc ∑ s, M.dualTitsRepresentation w f s * M.titsRepresentation w v s
      = l (M.dualTitsRepresentation w f) (ρ w (e.symm v)) := by rw [hl, ht]
    _ = l f (ρ w⁻¹ (ρ w (e.symm v))) := by
        rw [hd, LinearEquiv.apply_symm_apply, Representation.dual_apply]
        rfl
    _ = l f (e.symm v) := by simp
    _ = ∑ s, f s * v s := by rw [hl]; simp

/-- On a small index type, the generator `s` negates `e_s`. -/
theorem titsRepresentation_negates_root :
    ∀ {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (s : B),
      M.titsRepresentation (M.simple s) (Pi.single s 1) = -Pi.single s 1 :=
  fun M s => titsRepresentation_simple_self M s

/-- On a small index type, the action on `V*` keeps its pairing with `V`. -/
theorem dualTitsRepresentation_pairing :
    ∀ {B : Type} [Fintype B] (M : CoxeterMatrix B) (w : M.Group) (f v : B → ℝ),
      ∑ s, M.dualTitsRepresentation w f s * M.titsRepresentation w v s = ∑ s, f s * v s :=
  fun M w f v => sum_dualTitsRepresentation_mul M w f v

/-- The group preserves the symmetric bilinear form with values `⟨e_s, e_t⟩ = -cos (π / m_st)`, half
of the Cartan matrix. -/
theorem titsRepresentation_invariant_form [Fintype B] (w : M.Group) (u v : B → ℝ) :
    ∑ r, ∑ t, M.titsRepresentation w u r * M.titsRepresentation w v t *
        M.geometricCartanMatrix r t = ∑ r, ∑ t, u r * v t * M.geometricCartanMatrix r t := by
  classical
  induction w using M.toCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left w s ih =>
    rw [map_mul, ← ih]
    simp only [Module.End.mul_apply, M.toCoxeterSystem_simple, titsRepresentation_simple_apply]
    generalize M.titsRepresentation w u = a, M.titsRepresentation w v = b
    have hsymm : ∀ i j, M.geometricCartanMatrix i j = M.geometricCartanMatrix j i := fun i j => by
      simp [geometricCartanMatrix, M.symmetric i j]
    have hs : M.geometricCartanMatrix s s = 2 := by simp [geometricCartanMatrix]
    generalize hG : M.geometricCartanMatrix = G at hsymm hs ⊢
    have hb : ∑ x, b x * G s x = ∑ x, b x * G x s :=
      Finset.sum_congr rfl fun x _ => by rw [hsymm s x]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e1 : ∀ c : ℝ, ∑ r, a r * c * G r s = c * ∑ r, a r * G r s := fun c => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
    have e2 : ∀ c : ℝ, ∑ t, c * b t * G s t = c * ∑ t, b t * G t s := fun c => by
      rw [← hb, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, e1, e2, hs]
    ring

/-- The closed chamber is the set of forms non-negative on every `e_s`. -/
theorem closure_chamber :
    closure {f : B → ℝ | ∀ s, 0 < f s} = {f | ∀ s, 0 ≤ f s} := by
  have h := closure_pi_set (Set.univ : Set B) fun _ => Set.Ioi (0 : ℝ)
  simpa [Set.pi, closure_Ioi] using h

/-- A form non-negative on every `e_s` lies in the Tits cone. -/
theorem mem_titsCone_of_nonneg (f : B → ℝ) (hf : ∀ s, 0 ≤ f s) : f ∈ M.titsCone :=
  Set.mem_iUnion.2 ⟨1, f, by rw [closure_chamber]; exact hf, by simp⟩

/-- For every Coxeter matrix on a small type the Tits cone contains the closed chamber. -/
theorem closedChamber_subset_titsCone : ∀ {B : Type} (M : CoxeterMatrix B) (f : B → ℝ),
    (∀ s, 0 ≤ f s) → f ∈ M.titsCone :=
  fun M f hf => mem_titsCone_of_nonneg M f hf

/-- The group maps the Tits cone to itself. -/
theorem mapsTo_titsCone (w : M.Group) (f : B → ℝ) (hf : f ∈ M.titsCone) :
    M.dualTitsRepresentation w f ∈ M.titsCone := by
  obtain ⟨v, hv⟩ := Set.mem_iUnion.1 hf
  obtain ⟨g, hg, rfl⟩ := hv
  exact Set.mem_iUnion.2 ⟨w * v, g, hg, by simp⟩

/-- With one generator the Tits cone is the whole line. -/
theorem titsCone_single : single.titsCone = Set.univ := by
  refine Set.eq_univ_of_forall fun f => ?_
  rcases le_total 0 (f 0) with h | h
  · exact mem_titsCone_of_nonneg _ f fun s => by fin_cases s; exact h
  · have hf : f = single.dualTitsRepresentation (single.simple 0) (-f) := by
      funext t
      rw [dualTitsRepresentation_simple_apply]
      fin_cases t
      norm_num [geometricCartanMatrix, single]
      ring
    rw [hf]
    exact mapsTo_titsCone _ _ _ (mem_titsCone_of_nonneg _ _ fun s => by fin_cases s; simpa using h)

/-- For the infinite dihedral group the sum of the two values is invariant. -/
theorem sum_infiniteDihedral (w : infiniteDihedral.Group) (f : Fin 2 → ℝ) :
    infiniteDihedral.dualTitsRepresentation w f 0 +
      infiniteDihedral.dualTitsRepresentation w f 1 = f 0 + f 1 := by
  induction w using infiniteDihedral.toCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left w i ih =>
    rw [map_mul, Module.End.mul_apply, infiniteDihedral.toCoxeterSystem_simple]
    simp only [dualTitsRepresentation_simple_apply]
    rw [← ih]
    fin_cases i <;> norm_num [geometricCartanMatrix, infiniteDihedral]

/-- For the infinite dihedral group the Tits cone lies in the half-plane `f₀ + f₁ ≥ 0`. -/
theorem titsCone_infiniteDihedral_subset {f : Fin 2 → ℝ} (hf : f ∈ infiniteDihedral.titsCone) :
    0 ≤ f 0 + f 1 := by
  obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hf
  obtain ⟨g, hg, rfl⟩ := hw
  rw [closure_chamber] at hg
  rw [sum_infiniteDihedral]
  exact add_nonneg (hg 0) (hg 1)

/-- The Tits cone of the infinite dihedral group is not the whole plane. -/
theorem not_mem_titsCone_infiniteDihedral : ![-1, 0] ∉ infiniteDihedral.titsCone := fun h => by
  have := titsCone_infiniteDihedral_subset h
  norm_num at this

/-- The Tits cone of the infinite dihedral group is bigger than the closed chamber. -/
theorem mem_titsCone_infiniteDihedral : ![-1, 2] ∈ infiniteDihedral.titsCone := by
  rw [← dualTitsRepresentation_infiniteDihedral]
  exact mapsTo_titsCone _ _ _ (mem_titsCone_of_nonneg _ _ fun s => by fin_cases s <;> simp)

/-- The chamber lies in the interior of the Tits cone. -/
theorem chamber_subset_interior_titsCone [Finite B] :
    {f : B → ℝ | ∀ s, 0 < f s} ⊆ interior M.titsCone := by
  refine interior_maximal (fun f hf => mem_titsCone_of_nonneg M f fun s => (hf s).le) ?_
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun s => isOpen_lt continuous_const (continuous_apply s)

/-- The Tits cone of the infinite dihedral group is not closed: a point of the boundary line
other than the origin is outside it. -/
theorem not_mem_boundary_titsCone_infiniteDihedral :
    ![1, -1] ∉ infiniteDihedral.titsCone := fun h => by
  obtain ⟨w, hw⟩ := Set.mem_iUnion.1 h
  obtain ⟨g, hg, he⟩ := hw
  rw [closure_chamber] at hg
  have hs := sum_infiniteDihedral w g
  rw [he] at hs
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hs
  have hg0 : g = 0 := funext fun s => by
    have h0 := hg 0; have h1 := hg 1
    fin_cases s <;> simp <;> linarith
  rw [hg0, map_zero] at he
  simpa using congrFun he 0

end CoxeterMatrix.TitsConeSanity
