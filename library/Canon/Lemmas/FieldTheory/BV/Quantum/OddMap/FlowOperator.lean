/-
Derivations of odd degree and the operator of the linearised flow along an interaction.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Commute
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.OddDerivation

/-!
# Derivations of odd degree and the linearised flow

A derivation of odd degree that commutes with the contraction with a kernel passes the operator of
the linearised flow along an interaction up to the cross terms with its value on the interaction.

## Main results

* `BVTheory.IsOddDerivation.map_flowOperator_of_isInteraction`: the commutator.
-/

open scoped Manifold ContDiff
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {a b p : ℤ} {K : Kernel E 2}
  {D : Jet E →ₗ[ℝ] Jet E} {A O q : Series E}

/-- The series `q` is the value of `D` on the interaction `A`: on the test kernels over a compact
set it is the value on every cut-off of `A` near a large compact set. -/
def IsValueOnInteraction (D : Jet E →ₗ[ℝ] Jet E) (A q : Series E) : Prop :=
  ∀ j l, 0 < l → ∀ C : Set M, IsCompact C → ∃ B : Set M, IsCompact B ∧
    ∀ χ, IsCutoffFamily (n := n) B χ → ∀ v : Kernel E l, IsTestKernel v →
      tsupport v ⊆ univ.pi (fun _ => C) → D (fun k => mulFunctional (χ k) (A j k)) l v = q j l v

/-- **The derivation passes the operator of the linearised flow** up to the cross terms with its
value on the interaction. -/
theorem IsOddDerivation.map_flowOperator_of_isInteraction (hD : IsOddDerivation a D)
    (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    (hKe : ∀ x α, E.wordDegree α ≠ b → K x α = 0) (hKD : IsInvariantContraction K D)
    (hA : IsInteraction A) (hO : ∀ j l, O j l ∈ observableTerms E l univ p)
    (hq : IsValueOnInteraction D A q) (i : ℕ) {m : ℕ} {w : Kernel E m} (hw : IsTestKernel w) :
    D (flowOperator K A O i) m w =
      flowOperator K A (fun j => D (O j)) i m w + seriesCross K q O i m w := by
  have hOc : ∀ j, IsClassicalObservable univ p (O j) := fun j =>
    isClassicalObservable_of_coeff (hO j)
  have hOd : ∀ j l, IsDistribution (O j l) ∧ IsCompact (distSupport (O j l)) :=
    fun j l => ⟨(hO j l).1, (hO j l).2.1.isCompact_distSupport⟩
  have hDd : ∀ j l, IsDistribution (D (O j) l) ∧ IsCompact (distSupport (D (O j) l)) :=
    fun j l => ⟨(hD.mem p _ (hOc j)).isDistribution l,
      ((hD.mem p _ (hOc j)).hasCompactSupportIn l).isCompact_distSupport⟩
  obtain ⟨B₁, hB₁, h₁⟩ := exists_box_flowOperator hK hKp hA hOd i (1 + m)
  obtain ⟨B₂, hB₂, h₂⟩ := exists_box_flowOperator hK hKp hA hOd i m
  obtain ⟨B₃, hB₃, h₃⟩ := exists_box_flowOperator hK hKp hA hDd i m
  obtain ⟨B₄, hB₄, h₄⟩ := exists_box_seriesCross_left hK hKp hOd
    (X := fun χ j => D fun k => mulFunctional (χ k) (A j k)) (X₀ := q) (fun j l hl v hv =>
      let ⟨B, hB, h⟩ := hq j l hl _ (isCompact_iUnion_image hv.2)
      ⟨B, hB, fun χ hχ => h χ hχ v hv (subset_pi_iUnion_image _)⟩) i hw
  choose χ hχ hχc hχs hχ1 using fun l => exists_symmetric_cutoff (n := n) l
    (((hB₁.union hB₂).union hB₃).union hB₄)
  have hfam : IsCutoffFamily (n := n) (B₁ ∪ B₂ ∪ B₃ ∪ B₄) χ := ⟨hχ, hχc, hχ1⟩
  have hA' : ∀ j, IsClassicalObservable univ 0 (fun l => mulFunctional (χ l) (A j l)) := fun j =>
    isClassicalObservable_of_coeff fun l => hA.mulFunctional_mem j (hχ l) (hχc l) (hχs l)
  have key := congrFun (congrFun (hD.map_flowOperator hK hKe hKD hA' hOc i) m) w
  rw [hD.congr m _ _ (h₁ χ (hfam.mono fun x hx => .inl (.inl (.inl hx))))
    (h₂ χ (hfam.mono fun x hx => .inl (.inl (.inr hx)))), Pi.add_apply, Pi.add_apply,
    h₃ χ (hfam.mono fun x hx => .inl (.inr hx)), ← seriesCross_eq_jets K
      (fun j => D fun k => mulFunctional (χ k) (A j k)) O i hw.1,
    h₄ χ (hfam.mono fun x hx => .inr hx)] at key
  exact key

end BVTheory
