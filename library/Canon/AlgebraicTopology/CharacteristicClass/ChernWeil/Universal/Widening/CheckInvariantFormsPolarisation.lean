import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal.Widening.CheckInvariantFormsDiag
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace LieGroup.invariantForms

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The value of `diag` at `x` is `P(x, …, x)`. -/
theorem diag_apply [LieGroup I ∞ G] {k : ℕ} (P : invariantForms I G k)
    (x : GroupLieAlgebra I G) :
    diag I G k P x = (P : MultilinearMap ℝ (fun _ : Fin k => GroupLieAlgebra I G) ℝ) fun _ => x :=
  rfl

/-- The polynomial `x ↦ P(x, …, x)` of an invariant form is invariant under the adjoint action:
its value at `Ad g x` is its value at `x`, for every `g ∈ G`. -/
theorem diag_adjoint [LieGroup I ∞ G] {k : ℕ} (P : invariantForms I G k) (g : G)
    (x : GroupLieAlgebra I G) :
    diag I G k P (adjoint I G g x) = diag I G k P x :=
  P.2.2 g fun _ => x

/-- Polarisation in every degree, for any symmetric `k`-linear form `f` on `Lie(G)` (invariant or
not): for `x₁, …, xₖ ∈ Lie(G)`, `∑ₛ (-1)^|s| f(yₛ, …, yₛ) = (-1)^k k! f(x₁, …, xₖ)`, where `s`
runs over all subsets of the indices and `yₛ = ∑_{i ∈ s} xᵢ`. `Lie(G)` may have any
dimension. -/
theorem polarisation_of_symmetric [LieGroup I ∞ G] {k : ℕ}
    (f : MultilinearMap ℝ (fun _ : Fin k => GroupLieAlgebra I G) ℝ)
    (hf : ∀ (σ : Equiv.Perm (Fin k)) (x : Fin k → GroupLieAlgebra I G), f (x ∘ σ) = f x)
    (x : Fin k → GroupLieAlgebra I G) :
    ∑ s : Finset (Fin k), (-1 : ℝ) ^ s.card * f (fun _ => ∑ i ∈ s, x i) =
      (-1) ^ k * k.factorial * f x := by
  classical
  have h1 : ∀ s : Finset (Fin k), f (fun _ => ∑ i ∈ s, x i) =
      ∑ r : Fin k → Fin k, (if ∀ j, r j ∈ s then (1 : ℝ) else 0) * f (fun j => x (r j)) := by
    intro s
    rw [f.map_sum_finset (fun _ i => x i) (fun _ => s)]
    simp only [boole_mul]
    rw [← Finset.sum_filter]
    congr 1
    ext r
    simp [Fintype.mem_piFinset]
  have h3 : ∀ (r : Fin k → Fin k) (t : Finset (Fin k)),
      (∏ i ∈ Finset.univ \ t, (if i ∈ Set.range r then (0 : ℝ) else 1)) =
        if ∀ j, r j ∈ t then 1 else 0 := by
    intro r t
    have hi : ∀ i, (if i ∈ Set.range r then (0 : ℝ) else 1) = if i ∉ Set.range r then 1 else 0 :=
      fun i => by by_cases h : i ∈ Set.range r <;> simp [h]
    simp only [hi, Finset.prod_boole]
    congr 1
    apply propext
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Set.mem_range, not_exists]
    exact ⟨fun h j => by_contra fun hj => h _ hj j rfl, fun h i hi j hj => hi (hj ▸ h j)⟩
  have h2 : ∀ r : Fin k → Fin k,
      ∑ s : Finset (Fin k), (-1 : ℝ) ^ s.card * (if ∀ j, r j ∈ s then 1 else 0) =
        if Function.Surjective r then (-1) ^ k else 0 := by
    intro r
    have hp := Finset.prod_add (fun _ : Fin k => (-1 : ℝ))
      (fun i => if i ∈ Set.range r then 0 else 1) Finset.univ
    rw [Finset.powerset_univ] at hp
    simp only [Finset.prod_const, h3] at hp
    rw [← hp]
    have hi : ∀ i, ((-1 : ℝ) + if i ∈ Set.range r then 0 else 1) =
        if i ∈ Set.range r then -1 else 0 :=
      fun i => by by_cases h : i ∈ Set.range r <;> simp [h]
    simp only [hi, Finset.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.mem_univ, true_implies]
    exact if_congr ⟨fun h i => h i, fun h i => h i⟩ rfl rfl
  have h4 : ∑ r : Fin k → Fin k, (if Function.Surjective r then f (fun j => x (r j)) else 0) =
      ∑ σ : Equiv.Perm (Fin k), f (fun j => x (σ j)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun r hr => Equiv.ofBijective r
        ⟨Finite.injective_iff_surjective.mpr (Finset.mem_filter.mp hr).2,
          (Finset.mem_filter.mp hr).2⟩) (fun σ _ => ⇑σ) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_univ _
    · intro σ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩
    · intro r hr
      rfl
    · intro σ _
      ext
      rfl
    · intro r hr
      rfl
  have h5 : ∀ σ : Equiv.Perm (Fin k), f (fun j => x (σ j)) = f x := fun σ => hf σ x
  calc ∑ s : Finset (Fin k), (-1 : ℝ) ^ s.card * f (fun _ => ∑ i ∈ s, x i)
      = ∑ r : Fin k → Fin k, (∑ s : Finset (Fin k),
          (-1 : ℝ) ^ s.card * (if ∀ j, r j ∈ s then 1 else 0)) * f (fun j => x (r j)) := by
        simp only [h1, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ r : Fin k → Fin k, (-1) ^ k *
          (if Function.Surjective r then f (fun j => x (r j)) else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [h2]
        split_ifs <;> simp
    _ = (-1) ^ k * k.factorial * f x := by
        rw [← Finset.mul_sum, h4]
        simp only [h5, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-- Polarisation in every degree: for a degree-`k` invariant form `P` and `x₁, …, xₖ ∈ Lie(G)`,
`∑ₛ (-1)^|s| P(yₛ, …, yₛ) = (-1)^k k! P(x₁, …, xₖ)`, where `s` runs over all subsets of the
indices and `yₛ = ∑_{i ∈ s} xᵢ`. So `P` is recovered from its polynomial `x ↦ P(x, …, x)`;
only the symmetry of `P` is used, and `Lie(G)` may have any dimension. -/
theorem polarisation [LieGroup I ∞ G] {k : ℕ} (P : invariantForms I G k)
    (x : Fin k → GroupLieAlgebra I G) :
    ∑ s : Finset (Fin k), (-1 : ℝ) ^ s.card * diag I G k P (∑ i ∈ s, x i) =
      (-1) ^ k * k.factorial *
        (P : MultilinearMap ℝ (fun _ : Fin k => GroupLieAlgebra I G) ℝ) x :=
  polarisation_of_symmetric _ P.2.1 x

/-- The dictionary is injective in every degree: a degree-`k` invariant form is determined by its
polynomial `x ↦ P(x, …, x)`. No finite dimension of `Lie(G)` is asked; the proof is
`polarisation`, dividing by `(-1)^k k!`. -/
theorem diag_injective [LieGroup I ∞ G] (k : ℕ) : Function.Injective (diag I G k) := by
  intro P Q h
  apply Subtype.ext
  apply MultilinearMap.ext
  intro x
  have hP := polarisation P x
  have hQ := polarisation Q x
  rw [h, hQ] at hP
  have hne : ((-1 : ℝ) ^ k * k.factorial) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  exact (mul_left_cancel₀ hne hP).symm

open MvPolynomial in
/-- The range of the dictionary, for finite-dimensional `Lie(G)`: in coordinates for a basis `b`
of `Lie(G)`, the functions `x ↦ P(x, …, x)` with `P` a degree-`k` invariant form are exactly
the functions on `Lie(G)` that are invariant under every `Ad g` and are given by a homogeneous
polynomial of degree `k` in the coordinates of `x`. With `diag_injective`, `diag` is a real-linear
bijection from `invariantForms I G k` onto the `Ad`-invariant homogeneous polynomials of
degree `k` on `Lie(G)`. -/
theorem range_diag [LieGroup I ∞ G] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (k : ℕ) :
    Set.range (diag I G k) =
      {φ | (∃ p : MvPolynomial ι ℝ, p.IsHomogeneous k ∧
          ∀ x, φ x = MvPolynomial.eval (b.equivFun x) p) ∧
        ∀ (g : G) (x : GroupLieAlgebra I G), φ (adjoint I G g x) = φ x} := by
  classical
  apply Set.Subset.antisymm
  · rintro φ ⟨⟨f, hfs, hfa⟩, rfl⟩
    refine ⟨⟨∑ r : Fin k → ι, C (f fun j => b (r j)) * ∏ j, X (r j), ?_, fun x => ?_⟩,
      diag_adjoint ⟨f, hfs, hfa⟩⟩
    · apply IsHomogeneous.sum
      intro r _
      have h := (isHomogeneous_C (σ := ι) (f fun j => b (r j))).mul
        (IsHomogeneous.prod Finset.univ (fun j => (X (r j) : MvPolynomial ι ℝ)) (fun _ => 1)
          (fun j _ => isHomogeneous_X ℝ (r j)))
      simpa using h
    · calc diag I G k ⟨f, hfs, hfa⟩ x = f (fun _ => ∑ j, b.equivFun x j • b j) := by
            rw [b.sum_equivFun]
            rfl
        _ = ∑ r : Fin k → ι, f (fun i => b.equivFun x (r i) • b (r i)) :=
            f.map_sum fun _ j => b.equivFun x j • b j
        _ = _ := by
            simp only [MultilinearMap.map_smul_univ, map_sum, map_mul, eval_C, map_prod, eval_X,
              smul_eq_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            ring
  · rintro φ ⟨⟨p, hp, hφ⟩, hinv⟩
    have hA : ∀ (n : ℕ) (m : ι →₀ ℕ), m.degree = n →
        ∃ f : MultilinearMap ℝ (fun _ : Fin n => GroupLieAlgebra I G) ℝ,
          ∀ x, f (fun _ => x) = eval (b.equivFun x) (monomial m 1) := by
      intro n
      induction n with
      | zero =>
        intro m hm
        have hm0 : m = 0 := (Finsupp.degree_eq_zero_iff m).mp hm
        subst hm0
        exact ⟨MultilinearMap.constOfIsEmpty ℝ _ 1, fun x => by simp⟩
      | succ n ih =>
        intro m hm
        obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
          by_contra h
          have hm0 : m = 0 := Finsupp.ext fun j => by
            by_contra hj
            exact h ⟨j, hj⟩
          subst hm0
          simp at hm
        have hle : Finsupp.single i 1 ≤ m :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
        have hm' : m = (m - Finsupp.single i 1) + Finsupp.single i 1 :=
          (tsub_add_cancel_of_le hle).symm
        have hdeg : (m - Finsupp.single i 1).degree = n := by
          have h := congrArg Finsupp.degree hm'
          rw [map_add, Finsupp.degree_single] at h
          omega
        obtain ⟨f, hf⟩ := ih _ hdeg
        refine ⟨LinearMap.uncurryLeft (M := fun _ : Fin (n + 1) => GroupLieAlgebra I G)
          ((b.coord i).smulRight f), fun x => ?_⟩
        show b.coord i x • f (fun _ => x) = _
        rw [hf, hm', monomial_add_single, pow_one, map_mul, eval_X, smul_eq_mul, mul_comm]
        simp [Module.Basis.equivFun_apply, Module.Basis.coord_apply]
    have hA' : ∀ m : ι →₀ ℕ, ∃ f : MultilinearMap ℝ (fun _ : Fin k => GroupLieAlgebra I G) ℝ,
        m.degree = k → ∀ x, f (fun _ => x) = eval (b.equivFun x) (monomial m 1) := fun m => by
      by_cases hm : m.degree = k
      · obtain ⟨f, hf⟩ := hA k m hm
        exact ⟨f, fun _ => hf⟩
      · exact ⟨0, fun h => absurd h hm⟩
    choose F hF using hA'
    have hB : ∃ f : MultilinearMap ℝ (fun _ : Fin k => GroupLieAlgebra I G) ℝ,
        ∀ x, f (fun _ => x) = φ x := by
      refine ⟨∑ m ∈ p.support, coeff m p • F m, fun x => ?_⟩
      rw [hφ x]
      conv_rhs => rw [p.as_sum]
      simp only [_root_.sum_apply, smul_apply, map_sum, smul_eq_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hdeg : m.degree = k := by
        by_contra h
        exact (mem_support_iff.mp hm) (hp.coeff_eq_zero h)
      rw [hF m hdeg x]
      simp only [eval_monomial, one_mul]
    obtain ⟨f, hf⟩ := hB
    have hne : ((k.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    let S : MultilinearMap ℝ (fun _ : Fin k => GroupLieAlgebra I G) ℝ :=
      ((k.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin k), f.domDomCongr σ
    have hSx : ∀ x : Fin k → GroupLieAlgebra I G,
        S x = (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), f (fun i => x (σ i)) := fun x => by
      simp only [S, smul_apply, _root_.sum_apply,
        MultilinearMap.domDomCongr_apply, smul_eq_mul]
    have hsym : ∀ (τ : Equiv.Perm (Fin k)) (x : Fin k → GroupLieAlgebra I G),
        S (x ∘ τ) = S x := by
      intro τ x
      rw [hSx, hSx]
      congr 1
      exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => f (fun i => x (σ i)))
    have hdiag : ∀ y, S (fun _ => y) = φ y := by
      intro y
      rw [hSx]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      rw [hf, inv_mul_cancel_left₀ hne]
    have hAd : ∀ (g : G) (x : Fin k → GroupLieAlgebra I G),
        S (fun i => adjoint I G g (x i)) = S x := by
      intro g x
      have h1 := polarisation_of_symmetric
        (S.compLinearMap fun _ => (adjoint I G g : GroupLieAlgebra I G →ₗ[ℝ] _))
        (fun σ x => hsym σ (fun i => adjoint I G g (x i))) x
      have h2 := polarisation_of_symmetric S hsym x
      have h3 : ∀ y, (S.compLinearMap fun _ => (adjoint I G g : GroupLieAlgebra I G →ₗ[ℝ] _))
          (fun _ => y) = S (fun _ => y) := fun y => by
        show S (fun _ => adjoint I G g y) = _
        rw [hdiag, hdiag, hinv]
      simp only [h3] at h1
      rw [h1] at h2
      have hc : ((-1 : ℝ) ^ k * k.factorial) ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hne
      exact mul_left_cancel₀ hc h2
    exact ⟨⟨S, hsym, hAd⟩, funext hdiag⟩

end LieGroup.invariantForms
