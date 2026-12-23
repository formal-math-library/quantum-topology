/-
Two-dimensional Yang-Mills theory as an interaction.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.MasterEquation
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Two-dimensional Yang–Mills theory

On a surface the BF theory of a Lie algebra can be perturbed by half the square of the field `B`
times a volume form.  This interaction has a coefficient of positive degree, and its master
equation says that the pairing of the dual of the Lie algebra is invariant.

* `Checks.YangMills.interaction`: Yang–Mills theory on a surface.
* `Checks.YangMills.satisfiesCME_iff`: it satisfies the classical master equation exactly when the
  pairing is invariant.
* `Checks.YangMills.isUnimodular_iff`: it is unimodular exactly when BF theory is.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks.YangMills

open BVBFV

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (1 + 1)) M]
  {ι : Type} [Fintype ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- A form of degree three on the plane is zero. -/
theorem eq_zero_of_three (f : EuclideanSpace ℝ (Fin (1 + 1)) [⋀^Fin (2 + 1)]→L[ℝ] ℝ) : f = 0 := by
  ext v
  refine f.toAlternatingMap.map_linearDependent v fun hv => ?_
  have := hv.fintype_card_le_finrank
  simp at this

/-- The value of a form of degree two. -/
theorem wedgeValue_two {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 2 → V) : wedgeValue [(⟨2, f⟩ : HomForm V)] v = f v := by
  have h : ∀ σ : Equiv.Perm (Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℝ) * f (v ∘ σ) = f v := fun σ => by
    have h' : f (v ∘ σ) = Equiv.Perm.sign σ • f v := f.toAlternatingMap.map_perm v σ
    rw [h']
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [wedgeValue_cons _ [] (d := 0) (N := 2) rfl rfl]
  have e : ∑ σ : Equiv.Perm (Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℝ) * f (v ∘ σ) = 2 * f v := by
    rw [Finset.sum_congr rfl fun σ _ => h σ]
    simp [Fintype.card_perm]
  simp only [wedgeValue_nil, if_pos, mul_one]
  refine (congrArg _ e).trans ?_
  simp [Nat.factorial]

/-- The product of a constant with a form of degree two. -/
theorem wedgeValue_constant_two {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : ℝ)
    (f : V [⋀^Fin 2]→L[ℝ] ℝ) {q : ℕ} (v : Fin q → V) :
    wedgeValue [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c⟩ : HomForm V),
      ⟨2, f⟩] v = c * wedgeValue [(⟨2, f⟩ : HomForm V)] v := by
  by_cases hq : q = 2
  · subst hq
    have h : ∀ σ : Equiv.Perm (Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℝ) * (c * f (v ∘ σ)) =
        c * f v := fun σ => by
      have h' : f (v ∘ σ) = Equiv.Perm.sign σ • f v := f.toAlternatingMap.map_perm v σ
      rw [h']
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [wedgeValue_cons _ [⟨2, f⟩] (d := 2) (N := 2) rfl rfl]
    simp only [wedgeValue_two]
    have e : ∑ σ : Equiv.Perm (Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℝ) * (c * f (v ∘ σ)) =
        2 * (c * f v) := by
      rw [Finset.sum_congr rfl fun σ _ => h σ]
      simp [Fintype.card_perm]
    refine (congrArg _ (Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) e)).trans ?_
    · refine congrArg (fun u => ((Equiv.Perm.sign σ : ℤ) : ℝ) * (c * f u)) (funext fun i => ?_)
      fin_cases i <;> rfl
    · simp [Nat.factorial]
  · rw [wedgeValue_of_degree_ne _ (by simp [degreeSum]; omega),
      wedgeValue_of_degree_ne _ (by simp [degreeSum]; omega), mul_zero]

/-- **Yang–Mills theory on a surface**: the interaction `½ ⟨B, [A, A]⟩ + ½ θ Q(B, B)` with the
form `θ` of degree two and the pairing `Q` on the dual of the Lie algebra. -/
def interaction (b : Module.Basis ι ℝ 𝔤) (Q : LinearMap.BilinForm ℝ (Module.Dual ℝ 𝔤))
    (θ : (x : M) → TangentSpace (𝓡∂ (1 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hθ : ∀ [IsManifold (𝓡∂ (1 + 1)) ∞ M], Manifold.IsSmoothForm (𝓡∂ (1 + 1)) θ) :
    Interaction 1 M ι where
  Monomial := (ι × ι × ι) ⊕ (ι × ι)
  fintypeMonomial := inferInstance
  arity
    | Sum.inl _ => 3
    | Sum.inr _ => 2
  field
    | Sum.inl t => ![Sum.inr t.1, Sum.inl t.2.1, Sum.inl t.2.2]
    | Sum.inr t => ![Sum.inr t.1, Sum.inr t.2]
  coeffDegree
    | Sum.inl _ => 0
    | Sum.inr _ => 2
  coeff
    | Sum.inl t => constantForm (2⁻¹ * b.repr ⁅b t.2.1, b t.2.2⁆ t.1)
    | Sum.inr t => fun x => (2⁻¹ * Q (b.coord t.1) (b.coord t.2)) • θ x
  degree_eq
    | Sum.inl t => by simp [Fin.sum_univ_three, fieldDegree]
    | Sum.inr t => by simp [fieldDegree]
  isSmooth
    | Sum.inl _ => isSmoothForm_constantForm _
    | Sum.inr _ => hθ.const_smul _
  closed
    | Sum.inl _ => extDeriv_constantForm _
    | Sum.inr _ => funext fun _ => eq_zero_of_three _

/-- The contraction `∂V/∂A · ∂V/∂B` of the two parts of Yang–Mills theory at three letters: it
is `Σᵢ f^m_{ir} Q^{id}` at `B_m`, `A^r`, `B_d`. -/
def contraction (b : Module.Basis ι ℝ 𝔤) (Q : LinearMap.BilinForm ℝ (Module.Dual ℝ 𝔤)) :
    ι ⊕ ι → ι ⊕ ι → ι ⊕ ι → ℝ
  | Sum.inr m, Sum.inl r, Sum.inr d => ∑ i, b.repr ⁅b i, b r⁆ m * Q (b.coord i) (b.coord d)
  | _, _, _ => 0

/-- The fields of the cubic monomials. -/
abbrev cubicField (t : ι × ι × ι) : Fin 3 → ι ⊕ ι :=
  ![Sum.inr t.1, Sum.inl t.2.1, Sum.inl t.2.2]

/-- The fields of the quadratic monomials. -/
abbrev squareField (t : ι × ι) : Fin 2 → ι ⊕ ι :=
  ![Sum.inr t.1, Sum.inr t.2]

omit [Fintype ι] in
/-- The field `B` and the form of degree two are even, so the order of the factors gives no
sign. -/
theorem sortingSign_product {L : ℕ} (s : ι × ι × ι) (t : ι × ι) {a : Fin 3} (ha : a ≠ 0)
    (c : Fin 2) (σ : ({p : Fin 3 // p ≠ a} ⊕ {p : Fin 2 // p ≠ c}) → Fin L) :
    sortingSign (α := WithBot (Fin L))
      ((((0 : ℕ) : ℤ), ⊥) ::
        (List.finRange 3).filterMap (fun p => if h : p ≠ a then
          some (fieldDegree 1 (cubicField s p),
            ((σ (Sum.inl ⟨p, h⟩) : Fin L) : WithBot (Fin L))) else none) ++
        (((2 : ℕ) : ℤ), ⊥) ::
        (List.finRange 2).filterMap (fun p => if h : p ≠ c then
          some (fieldDegree 1 (squareField t p),
            ((σ (Sum.inr ⟨p, h⟩) : Fin L) : WithBot (Fin L))) else none)) = 1 := by
  fin_cases a
  · exact absurd rfl ha
  all_goals
    fin_cases c <;>
      simp [sortingSign, sortingParity, List.finRange, fieldDegree, List.filter_cons]
  all_goals
    refine Int.negOnePow_even _ ?_
    split_ifs <;> simp

/-- The derivative of the square of `B` by `B_i`, at the remaining letter. -/
theorem sum_squareField [DecidableEq ι] (b : Module.Basis ι ℝ 𝔤)
    (Q : LinearMap.BilinForm ℝ (Module.Dual ℝ 𝔤)) (hQ : ∀ φ ψ, Q φ ψ = Q ψ φ) (i : ι)
    (z : ι ⊕ ι) :
    (∑ c : Fin 2, ∑ t : ι × ι, if squareField t c = Sum.inr i ∧
        squareField t (c.succAbove 0) = z then 2⁻¹ * Q (b.coord t.1) (b.coord t.2) else 0) =
      match z with
      | Sum.inr d => Q (b.coord i) (b.coord d)
      | Sum.inl _ => 0 := by
  rcases z with d | d <;>
    simp [Fin.sum_univ_two, Fintype.sum_prod_type, ite_and, Fin.succAbove]
  rw [hQ (b.coord d)]
  ring

/-- Moving a sum over the ways to spread letters to the front. -/
theorem sum_reorder {I S T U : Type*} [Fintype I] [Fintype S] [Fintype T] [Fintype U]
    (f : I → S → T → Fin 3 → Fin 2 → U → ℝ) :
    ∑ i, ∑ s, ∑ t, ∑ a, ∑ c, ∑ τ, f i s t a c τ =
      ∑ τ, ∑ i, ∑ a, ∑ s, ∑ c, ∑ t, f i s t a c τ := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun z => (z.2.2.2.2.2, z.1, z.2.2.2.1, z.2.1, z.2.2.2.2.1, z.2.2.1),
      fun z => (z.2.1, z.2.2.2.1, z.2.2.2.2.2, z.2.2.1, z.2.2.2.2.1, z.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

/-- The part of the bracket of Yang–Mills theory that pairs the cubic with the quadratic
monomials. -/
theorem sum_mixed_bracket [DecidableEq ι] (b : Module.Basis ι ℝ 𝔤)
    (Q : LinearMap.BilinForm ℝ (Module.Dual ℝ 𝔤)) (hQ : ∀ φ ψ, Q φ ψ = Q ψ φ)
    (w : List (ι ⊕ ι)) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V [⋀^Fin 2]→L[ℝ] ℝ) {q : ℕ} (v : Fin q → V) :
    (∑ i : ι, ∑ s : ι × ι × ι, ∑ t : ι × ι, ∑ a : Fin 3, ∑ c : Fin 2,
      ∑ σ : ({p : Fin 3 // p ≠ a} ⊕ {p : Fin 2 // p ≠ c}) → Fin w.length,
        if cubicField s a = Sum.inl i ∧ squareField t c = Sum.inr i ∧ Function.Bijective σ ∧
            (∀ p, w.get (σ (Sum.inl p)) = cubicField s p.1) ∧
            (∀ p, w.get (σ (Sum.inr p)) = squareField t p.1) then
          ((leadSign 1 (cubicField s) a *
              sortingSign ((((2 : ℕ) : ℤ), 1) :: (List.finRange 2).map fun p =>
                (fieldDegree 1 (squareField t p), if p = c then (0 : ℕ) else 1)) *
              sortingSign (α := WithBot (Fin w.length))
                ((((0 : ℕ) : ℤ), ⊥) ::
                  (List.finRange 3).filterMap (fun p => if h : p ≠ a then
                    some (fieldDegree 1 (cubicField s p),
                      ((σ (Sum.inl ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length))) else none) ++
                  (((2 : ℕ) : ℤ), ⊥) ::
                  (List.finRange 2).filterMap (fun p => if h : p ≠ c then
                    some (fieldDegree 1 (squareField t p),
                      ((σ (Sum.inr ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length))) else none)) :
              ℤˣ) : ℤ) *
            wedgeValue [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0)
                (2⁻¹ * b.repr ⁅b s.2.1, b s.2.2⁆ s.1)⟩ : HomForm V),
              ⟨2, (2⁻¹ * Q (b.coord t.1) (b.coord t.2)) • f⟩] v
        else 0) =
      wedgeValue [(⟨2, f⟩ : HomForm V)] v * ∑ τ : Fin 3 → Fin w.length,
        if Function.Bijective τ then
          contraction b Q (w.get (τ 0)) (w.get (τ 1)) (w.get (τ 2)) else 0 := by
  let e : ∀ (a : Fin 3) (c : Fin 2), Fin 3 ≃ {p : Fin 3 // p ≠ a} ⊕ {p : Fin 2 // p ≠ c} :=
    fun a c => (finSumFinEquiv (m := 2) (n := 1)).symm.trans
      ((finSuccAboveEquiv a).sumCongr (finSuccAboveEquiv c))
  have he : ∀ a c, e a c 0 = Sum.inl (finSuccAboveEquiv a 0) ∧
      e a c 1 = Sum.inl (finSuccAboveEquiv a 1) ∧ e a c 2 = Sum.inr (finSuccAboveEquiv c 0) :=
    fun a c => ⟨rfl, rfl, rfl⟩
  have hf : ∀ r : ℝ, wedgeValue [(⟨2, r • f⟩ : HomForm V)] v =
      r * wedgeValue [(⟨2, f⟩ : HomForm V)] v := fun r => by
    by_cases hq : q = 2
    · subst hq
      simp [wedgeValue_two]
    · rw [wedgeValue_of_degree_ne _ (by simp [degreeSum]; omega),
        wedgeValue_of_degree_ne _ (by simp [degreeSum]; omega), mul_zero]
  have hlead : ∀ (t : ι × ι) (c : Fin 2), sortingSign ((((2 : ℕ) : ℤ), 1) ::
      (List.finRange 2).map fun p =>
        (fieldDegree 1 (squareField t p), if p = c then (0 : ℕ) else 1)) = 1 := fun t c => by
    fin_cases c <;> simp [sortingSign, sortingParity, List.finRange, fieldDegree]
  calc _ = ∑ i : ι, ∑ s : ι × ι × ι, ∑ t : ι × ι, ∑ a : Fin 3, ∑ c : Fin 2,
        ∑ τ : Fin 3 → Fin w.length,
        (if cubicField s a = Sum.inl i ∧ cubicField s (a.succAbove 0) = w.get (τ 0) ∧
            cubicField s (a.succAbove 1) = w.get (τ 1) then
          ((leadSign 1 (cubicField s) a : ℤ) : ℝ) * (2⁻¹ * b.repr ⁅b s.2.1, b s.2.2⁆ s.1) else 0) *
        (if squareField t c = Sum.inr i ∧ squareField t (c.succAbove 0) = w.get (τ 2) then
          2⁻¹ * Q (b.coord t.1) (b.coord t.2) else 0) *
        (if Function.Bijective τ then wedgeValue [(⟨2, f⟩ : HomForm V)] v else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun c _ => ?_
        refine Fintype.sum_equiv ((e a c).symm.arrowCongr (Equiv.refl _)) _ _ fun σ => ?_
        obtain ⟨h0, h1, h2⟩ := he a c
        have hτ : (e a c).symm.arrowCongr (Equiv.refl _) σ = σ ∘ e a c := rfl
        have hb : Function.Bijective (σ ∘ e a c) ↔ Function.Bijective σ :=
          Function.Bijective.of_comp_iff _ (e a c).bijective
        simp only [hτ, hb, Function.comp_apply, h0, h1, h2]
        rw [wedgeValue_constant_two, hf, hlead]
        by_cases hc : cubicField s a = Sum.inl i ∧ squareField t c = Sum.inr i ∧
            Function.Bijective σ ∧ (∀ p : {p // p ≠ a}, w.get (σ (Sum.inl p)) = cubicField s p.1) ∧
            ∀ p : {p // p ≠ c}, w.get (σ (Sum.inr p)) = squareField t p.1
        · obtain ⟨ha, hb', hσ, hA, hB⟩ := hc
          have ha0 : a ≠ 0 := by
            rintro rfl
            simp at ha
          have e0 : w.get (σ (Sum.inl (finSuccAboveEquiv a 0))) = cubicField s (a.succAbove 0) :=
            hA (finSuccAboveEquiv a 0)
          have e1 : w.get (σ (Sum.inl (finSuccAboveEquiv a 1))) = cubicField s (a.succAbove 1) :=
            hA (finSuccAboveEquiv a 1)
          have e2 : w.get (σ (Sum.inr (finSuccAboveEquiv c 0))) = squareField t (c.succAbove 0) :=
            hB (finSuccAboveEquiv c 0)
          rw [if_pos (And.intro ha (And.intro hb' (And.intro hσ (And.intro hA hB)))),
            if_pos ⟨ha, e0.symm, e1.symm⟩, if_pos ⟨hb', e2.symm⟩, if_pos hσ,
            sortingSign_product s t ha0 c σ, mul_one, mul_one]
          ring
        · rw [if_neg hc]
          split_ifs with A B D
          all_goals first
            | (simp; done)
            | (exfalso
               refine hc ⟨A.1, B.1, D, fun p => ?_, fun p => ?_⟩
               · obtain ⟨k, rfl⟩ := (finSuccAboveEquiv a).surjective p
                 fin_cases k
                 exacts [A.2.1.symm, A.2.2.symm]
               · obtain ⟨k, rfl⟩ := (finSuccAboveEquiv c).surjective p
                 fin_cases k
                 exact B.2.symm)
    _ = _ := by
        rw [sum_reorder, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases hτ : Function.Bijective τ
        · simp only [if_pos hτ]
          have key : ∀ i : ι, (∑ a : Fin 3, ∑ s : ι × ι × ι, ∑ c : Fin 2, ∑ t : ι × ι,
              (if cubicField s a = Sum.inl i ∧ cubicField s (a.succAbove 0) = w.get (τ 0) ∧
                  cubicField s (a.succAbove 1) = w.get (τ 1) then
                ((leadSign 1 (cubicField s) a : ℤ) : ℝ) *
                  (2⁻¹ * b.repr ⁅b s.2.1, b s.2.2⁆ s.1) else 0) *
              (if squareField t c = Sum.inr i ∧ squareField t (c.succAbove 0) = w.get (τ 2) then
                2⁻¹ * Q (b.coord t.1) (b.coord t.2) else 0) *
              wedgeValue [(⟨2, f⟩ : HomForm V)] v) =
              wedgeValue [(⟨2, f⟩ : HomForm V)] v *
                (derivativeHalf 1 cubicField (fun t => 2⁻¹ * b.repr ⁅b t.2.1, b t.2.2⁆ t.1)
                  (Sum.inl i) (w.get (τ 0)) (w.get (τ 1)) *
                match w.get (τ 2) with
                | Sum.inr d => Q (b.coord i) (b.coord d)
                | Sum.inl _ => 0) := fun i => by
            rw [← sum_squareField b Q hQ, derivativeHalf]
            simp only [Finset.sum_mul]
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring
          rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum]
          refine congrArg _ ?_
          simp only [derivativeHalf_bf_inl]
          generalize w.get (τ 0) = x, w.get (τ 1) = y, w.get (τ 2) = z
          rcases x with m | m <;> rcases y with r | r <;> rcases z with d | d <;>
            simp [contraction]
        · simp only [if_neg hτ, mul_zero, Finset.sum_const_zero]

/-- A sum over pairs of monomials of two kinds, when the second kind does not come first. -/
theorem sum_blocks {I S T : Type*} [Fintype I] [Fintype S] [Fintype T]
    (f : I → S ⊕ T → S ⊕ T → ℝ) (h : ∀ i t z, f i (Sum.inr t) z = 0) :
    ∑ i, ∑ s, ∑ t, f i s t = (∑ i, ∑ s, ∑ t, f i (Sum.inl s) (Sum.inl t)) +
      ∑ i, ∑ s, ∑ t, f i (Sum.inl s) (Sum.inr t) := by
  simp [Fintype.sum_sum_type, h, Finset.sum_add_distrib]

variable {b : Module.Basis ι ℝ 𝔤} {Q : LinearMap.BilinForm ℝ (Module.Dual ℝ 𝔤)}
  {θ : (x : M) → TangentSpace (𝓡∂ (1 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ}
  {hθ : ∀ [IsManifold (𝓡∂ (1 + 1)) ∞ M], Manifold.IsSmoothForm (𝓡∂ (1 + 1)) θ} [DecidableEq ι]

/-- The bracket of Yang–Mills theory. -/
theorem bracketCoefficient_eq (hQ : ∀ φ ψ, Q φ ψ = Q ψ φ) (w : List (ι ⊕ ι)) (x : M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (1 + 1))) :
    (interaction b Q θ hθ).bracketCoefficient w x v =
      wedgeValue [(⟨2, θ x⟩ : HomForm (EuclideanSpace ℝ (Fin (1 + 1))))] v *
        ∑ τ : Fin 3 → Fin w.length, if Function.Bijective τ then
          contraction b Q (w.get (τ 0)) (w.get (τ 1)) (w.get (τ 2)) else 0 := by
  have key : ∀ (i : ι) (t : ι × ι) (a : Fin 2), squareField t a ≠ Sum.inl i := fun i t a => by
    fin_cases a <;> simp
  unfold Interaction.bracketCoefficient
  refine (sum_blocks _ fun i t z => ?_).trans ?_
  · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ =>
      Finset.sum_eq_zero fun σ _ => if_neg fun h => key i t a h.1
  refine (congrArg₂ (· + ·) (x' := 0) ?_ ?_).trans (zero_add _)
  · have := satisfiesCME_bf (n := 1) (M := M) b w x q v
    unfold Interaction.bracketCoefficient at this
    exact this
  · refine Eq.trans ?_ (sum_mixed_bracket (V := EuclideanSpace ℝ (Fin (1 + 1))) b Q hQ w (θ x) v)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun σ _ => ?_
    rfl

/-- In terms of the coadjoint action the contraction is a value of the pairing. -/
theorem contraction_eq (b : Module.Basis ι ℝ 𝔤) (Q : LinearMap.BilinForm ℝ (Module.Dual ℝ 𝔤))
    (m r d : ι) : contraction b Q (Sum.inr m) (Sum.inl r) (Sum.inr d) =
      -Q (b.coord m ∘ₗ LieAlgebra.ad ℝ 𝔤 (b r)) (b.coord d) := by
  have h : b.coord m ∘ₗ LieAlgebra.ad ℝ 𝔤 (b r) = -∑ i, b.repr ⁅b i, b r⁆ m • b.coord i := by
    refine b.ext fun j => ?_
    have hj : b.repr ⁅b r, b j⁆ m = -b.repr ⁅b j, b r⁆ m := by
      rw [← lie_skew, map_neg]
      rfl
    simp [hj, Finsupp.single_apply]
  rw [h, map_neg, LinearMap.neg_apply, neg_neg, map_sum, LinearMap.sum_apply]
  simp [contraction]

omit [Fintype ι] [DecidableEq ι] in
/-- The spreadings of three letters over the word `B_m A^r B_d`. -/
theorem sum_spreading (Φ : ι ⊕ ι → ι ⊕ ι → ι ⊕ ι → ℝ) (hΦ : ∀ x y z, Φ x (Sum.inr y) z = 0)
    (m r d : ι) :
    (∑ τ : Fin 3 → Fin 3, if Function.Bijective τ then
      Φ (![Sum.inr m, Sum.inl r, Sum.inr d] (τ 0)) (![Sum.inr m, Sum.inl r, Sum.inr d] (τ 1))
        (![Sum.inr m, Sum.inl r, Sum.inr d] (τ 2)) else 0) =
      Φ (Sum.inr m) (Sum.inl r) (Sum.inr d) + Φ (Sum.inr d) (Sum.inl r) (Sum.inr m) := by
  have hτ : ∀ τ : Fin 3 → Fin 3, Function.Bijective τ → τ 1 = 1 →
      τ = ![0, 1, 2] ∨ τ = ![2, 1, 0] := by decide
  have h1 : Function.Bijective (![0, 1, 2] : Fin 3 → Fin 3) := by decide
  have h2 : Function.Bijective (![2, 1, 0] : Fin 3 → Fin 3) := by decide
  rw [← Finset.sum_subset (Finset.subset_univ {![0, 1, 2], ![2, 1, 0]}) fun τ _ h => ?_,
    Finset.sum_pair (by decide), if_pos h1, if_pos h2]
  · rfl
  · split_ifs with hb
    · have h' : τ 1 ≠ 1 := fun h' => h (by simpa using hτ τ hb h')
      generalize τ 1 = k at h'
      fin_cases k
      exacts [hΦ _ _ _, absurd rfl h', hΦ _ _ _]
    · rfl

/-- **Yang–Mills theory on a surface satisfies the classical master equation exactly when the
pairing is invariant** under the coadjoint action. -/
theorem satisfiesCME_iff (hQ : ∀ φ ψ, Q φ ψ = Q ψ φ) {x : M} (hx : θ x ≠ 0) :
    (interaction b Q θ hθ).SatisfiesCME ↔ ∀ (u : 𝔤) (φ ψ : Module.Dual ℝ 𝔤),
      Q (φ ∘ₗ LieAlgebra.ad ℝ 𝔤 u) ψ + Q φ (ψ ∘ₗ LieAlgebra.ad ℝ 𝔤 u) = 0 := by
  have hC : ∀ m r d, contraction b Q (Sum.inr m) (Sum.inl r) (Sum.inr d) +
      contraction b Q (Sum.inr d) (Sum.inl r) (Sum.inr m) =
      -(Q (b.coord m ∘ₗ LieAlgebra.ad ℝ 𝔤 (b r)) (b.coord d) +
        Q (b.coord m) (b.coord d ∘ₗ LieAlgebra.ad ℝ 𝔤 (b r))) := fun m r d => by
    rw [contraction_eq, contraction_eq, hQ (b.coord m)]
    ring
  refine ⟨fun h => ?_, fun h w x q v => ?_⟩
  · have hx' : ∃ v, θ x v ≠ 0 := by
      by_contra hv
      push Not at hv
      exact hx (ContinuousAlternatingMap.ext hv)
    obtain ⟨v, hv⟩ := hx'
    have key : ∀ m r d, Q (b.coord m ∘ₗ LieAlgebra.ad ℝ 𝔤 (b r)) (b.coord d) +
        Q (b.coord m) (b.coord d ∘ₗ LieAlgebra.ad ℝ 𝔤 (b r)) = 0 := fun m r d => by
      have h' := (bracketCoefficient_eq (hθ := hθ) hQ [Sum.inr m, Sum.inl r, Sum.inr d] x (q := 2)
        v).symm.trans (h _ x 2 v)
      have h'' := (mul_eq_zero.1 h').resolve_left fun e => hv ((wedgeValue_two _ _).symm.trans e)
      have e := (sum_spreading (contraction b Q) (fun x y z => by
        rcases x with x | x <;> rfl) m r d).symm.trans h''
      rw [hC] at e
      exact neg_eq_zero.1 e
    have hr : ∀ r, Q ∘ₗ LinearMap.lcomp ℝ ℝ (LieAlgebra.ad ℝ 𝔤 (b r)) +
        Q.compl₂ (LinearMap.lcomp ℝ ℝ (LieAlgebra.ad ℝ 𝔤 (b r))) = 0 := fun r =>
      LinearMap.BilinForm.ext_basis b.dualBasis fun m d => by
        rw [b.coe_dualBasis]
        exact key m r d
    intro u φ ψ
    refine Submodule.span_induction (p := fun u _ => Q (φ ∘ₗ LieAlgebra.ad ℝ 𝔤 u) ψ +
      Q φ (ψ ∘ₗ LieAlgebra.ad ℝ 𝔤 u) = 0) ?_ ?_ ?_ ?_ (b.mem_span u)
    · rintro _ ⟨r, rfl⟩
      exact DFunLike.congr_fun (DFunLike.congr_fun (hr r) φ) ψ
    · simp
    · intro u v _ _ hu hv
      simp only [map_add, LinearMap.comp_add, LinearMap.add_apply]
      linear_combination hu + hv
    · intro a u _ hu
      simp only [map_smul, LinearMap.comp_smul, LinearMap.smul_apply, smul_eq_mul]
      linear_combination a * hu
  · rw [bracketCoefficient_eq hQ]
    refine mul_eq_zero_of_right _ ?_
    have hS : ∀ x y z, contraction b Q x y z + contraction b Q z y x = 0 := fun x y z => by
      rcases x with m | m <;> rcases y with r | r <;> rcases z with d | d <;>
        first
          | exact add_zero _
          | rw [hC, h, neg_zero]
    let c : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
    let E : (Fin 3 → Fin w.length) ≃ (Fin 3 → Fin w.length) := c.symm.arrowCongr (Equiv.refl _)
    set f : (Fin 3 → Fin w.length) → ℝ := fun τ => if Function.Bijective τ then
      contraction b Q (w.get (τ 0)) (w.get (τ 1)) (w.get (τ 2)) else 0 with hf
    have hE : ∀ τ, f τ + f (E τ) = 0 := fun τ => by
      have hb : Function.Bijective (τ ∘ c) ↔ Function.Bijective τ :=
        Function.Bijective.of_comp_iff _ c.bijective
      show f τ + f (τ ∘ c) = 0
      simp only [hf, hb]
      split_ifs
      · exact hS _ _ _
      · exact add_zero _
    have h0 := Finset.sum_eq_zero fun τ (_ : τ ∈ Finset.univ) => hE τ
    rw [Finset.sum_add_distrib, Equiv.sum_comp E f] at h0
    linarith

/-- The square of `B` has no short loop. -/
theorem loopCoefficient_eq (w : List (ι ⊕ ι)) (x : M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (1 + 1))) :
    (interaction b Q θ hθ).loopCoefficient w x v =
      (Interaction.bf 1 M b).loopCoefficient w x v := by
  have key : ∀ (i : ι) (t : ι × ι) (a : Fin 2), squareField t a ≠ Sum.inl i := fun i t a => by
    fin_cases a <;> simp
  unfold Interaction.loopCoefficient
  refine Finset.sum_congr rfl fun i _ => (Fintype.sum_sum_type _).trans ?_
  refine (congrArg₂ (· + ·) rfl (Finset.sum_eq_zero fun t _ => ?_)).trans (add_zero _)
  exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ =>
    Finset.sum_eq_zero fun σ _ => if_neg fun h => key i t a h.1

/-- **Yang–Mills theory on a surface is unimodular exactly when the BF theory of the Lie algebra
is.** -/
theorem isUnimodular_iff :
    (interaction b Q θ hθ).IsUnimodular ↔ (Interaction.bf 1 M b).IsUnimodular :=
  forall₄_congr fun w x q v => by rw [loopCoefficient_eq]

end Checks.YangMills
