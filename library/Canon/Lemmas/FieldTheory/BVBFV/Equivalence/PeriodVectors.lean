/-
Actions with period vectors have the same periods of their kernels.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.KernelExact
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Periods

/-!
# Periods of kernels from period vectors

Let two actions of the shape `linear in residual and boundary fields` plus the term of a kernel on
pairs of boundary points both have period vectors for a closed form `Φ` on the manifold.  On a
closed field which pairs to zero with the forms of their linear terms the two kernels then have the
same periods, both being the term of `Φ`.

## Main results

* `BVBFV.IsPeriodVector.pairIntegral_eq`
-/

open scoped Manifold ContDiff
open Module Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {ħ : ℝ}
  {S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
  {ι : Type*} {g : ι → ℤ} {x : ∀ i, V (g i)} {y : ∀ i, V (-1 - g i)}
  {p q : ι → ℕ} {α : ∀ i, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin (p i)]→L[ℝ] ℝ}
  {β : ∀ i, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin (q i)]→L[ℝ] ℝ}

/-- A residual field in the span of the coordinates does not meet a `𝔹`-field which pairs to zero
with the forms of the linear terms. -/
theorem apply_residual_bField_eq_zero
    (hS : S ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ)
    (hspan : ∀ d, Submodule.span ℝ
      ({v : V d | ∃ i, (⟨g i, x i⟩ : Σ e, V e) = ⟨d, v⟩} ∪
        {v : V d | ∃ i, (⟨-1 - g i, y i⟩ : Σ e, V e) = ⟨d, v⟩}) = ⊤)
    (hSx : ∀ i, insertion (leftPoint (boundaryFields P) (x i)) S =
      (Complex.I / ħ) • linearB V (α i))
    (hSy : ∀ i, insertion (leftPoint (boundaryFields P) (y i)) S =
      (Complex.I / ħ) • linearA V (β i))
    {r : ℕ} (ψ : formsOn P P.bPart r) (hψ : ∀ i, boundaryWedgeIntegral ψ.1 (α i) = 0)
    {d : ℤ} (v : V d) :
    S [leftPoint (boundaryFields P) v, ⟨Sum.inr (Sum.inr r), ψ⟩] = 0 := by
  have hv : v ∈ Submodule.span ℝ ({v : V d | ∃ i, (⟨g i, x i⟩ : Σ e, V e) = ⟨d, v⟩} ∪
      {v : V d | ∃ i, (⟨-1 - g i, y i⟩ : Σ e, V e) = ⟨d, v⟩}) := (hspan d).symm ▸ trivial
  refine Submodule.span_induction (p := fun v _ =>
    S [leftPoint (boundaryFields P) v, ⟨Sum.inr (Sum.inr r), ψ⟩] = 0) ?_ ?_ ?_ ?_ hv
  · rintro w (⟨i, hi⟩ | ⟨i, hi⟩) <;> cases hi
    · refine (congrFun (hSx i) [⟨Sum.inr (Sum.inr r), ψ⟩]).trans ?_
      simp [linearB, hψ i]
    · refine (congrFun (hSy i) [⟨Sum.inr (Sum.inr r), ψ⟩]).trans ?_
      simp [linearA]
  · have h := hS.2.1 [] [⟨Sum.inr (Sum.inr r), ψ⟩] (Sum.inl ⟨d⟩) (0 : ℝ) (0 : V d)
    exact (congrArg (fun v => S [⟨Sum.inl ⟨d⟩, v⟩, ⟨Sum.inr (Sum.inr r), ψ⟩])
      (zero_smul ℝ (0 : V d)).symm).trans (h.trans (zero_smul ℝ _))
  · intro v w _ _ hv hw
    have h := hS.1 [] [⟨Sum.inr (Sum.inr r), ψ⟩] (Sum.inl ⟨d⟩) v w
    exact h.trans (by rw [show S ([] ++ ⟨Sum.inl ⟨d⟩, v⟩ :: [⟨Sum.inr (Sum.inr r), ψ⟩]) = 0 from hv,
      show S ([] ++ ⟨Sum.inl ⟨d⟩, w⟩ :: [⟨Sum.inr (Sum.inr r), ψ⟩]) = 0 from hw, add_zero])
  · intro c v _ hv
    have h := hS.2.1 [] [⟨Sum.inr (Sum.inr r), ψ⟩] (Sum.inl ⟨d⟩) c v
    exact h.trans (by
      rw [show S ([] ++ ⟨Sum.inl ⟨d⟩, v⟩ :: [⟨Sum.inr (Sum.inr r), ψ⟩]) = 0 from hv, smul_zero])

/-- **The kernel of an action with a period vector of `Φ`** has, on a closed field which pairs to
zero with the forms of its linear terms, the period given by `Φ`. -/
theorem IsPeriodVector.pairIntegral_eq (hħ : ħ ≠ 0)
    (hS : S ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ)
    (hspan : ∀ d, Submodule.span ℝ
      ({v : V d | ∃ i, (⟨g i, x i⟩ : Σ e, V e) = ⟨d, v⟩} ∪
        {v : V d | ∃ i, (⟨-1 - g i, y i⟩ : Σ e, V e) = ⟨d, v⟩}) = ⊤)
    (hSx : ∀ i, insertion (leftPoint (boundaryFields P) (x i)) S =
      (Complex.I / ħ) • linearB V (α i))
    (hSy : ∀ i, insertion (leftPoint (boundaryFields P) (y i)) S =
      (Complex.I / ħ) • linearA V (β i))
    {k : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ}
    (hSk : ∀ (j j' : (boundaryFields P).Index) (v : (boundaryFields P).space j)
      (w : (boundaryFields P).space j'), S [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] =
        Complex.I / ħ * kernelTermFunctional V k [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩])
    {r' : ℕ} {φ : formsOn P P.aPart r'}
    {Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin r']→L[ℝ] ℝ} {w : V (1 - (r' : ℤ))}
    (hw : IsPeriodVector ħ S φ Φ w) {r : ℕ} (hr : r + r' = n) (ψ : formsOn P P.bPart r)
    (hψd : Manifold.extDeriv (𝓡 n) ψ.1 = 0) (hψ : ∀ i, boundaryWedgeIntegral ψ.1 (α i) = 0) :
    (-1 : ℝ) ^ (n + 1) * (-1) ^ ((r + n) * (1 + r') + (n + n) * r') *
        pairIntegral k ψ.1 φ.1 =
      (-1 : ℝ) ^ (n + r * (1 + r')) * boundaryWedgeIntegral ψ.1
        (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ) := by
  have h2 := hw.2 r hr ψ hψd
  have hz : S [⟨Sum.inr (Sum.inr r), ψ⟩, leftPoint (boundaryFields P) w] = 0 := by
    refine (hS.2.2 [] [] _ _).trans ?_
    show _ * S [leftPoint (boundaryFields P) w, _] = 0
    rw [apply_residual_bField_eq_zero hS hspan hSx hSy ψ hψ w, mul_zero]
  rw [hz, add_zero] at h2
  replace h2 := (hSk (Sum.inr r) (Sum.inl r') ψ φ).symm.trans h2
  have hc : Complex.I / (ħ : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero (by exact_mod_cast hħ)
  have h3 := Complex.ofReal_injective (mul_left_cancel₀ hc h2)
  simpa [orderedKernelTerm] using h3

end BVBFV
