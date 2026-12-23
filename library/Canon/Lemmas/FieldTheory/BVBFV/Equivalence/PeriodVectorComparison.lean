/-
Two actions with period vectors for the same forms give cohomologous states.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Comparison
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.PeriodVectors

/-!
# Comparison by period vectors

Two solutions of the master equation of the shape of the comparison theorem, whose linear terms
have the same periods, give cohomologous states once both have period vectors for the closed forms
on the manifold and every closed `𝔸`-field orthogonal to the linear terms extends to such a form.

## Main results

* `BVBFV.areCohomologous_exp_of_periodVectors`
-/

open scoped Manifold ContDiff
open Module Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- A supported cocycle is a closed field on that part of the boundary. -/
theorem mem_formsOn_of_mem_supportedCocycles {s : Set P.N} {r : ℕ}
    {θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin r]→L[ℝ] ℝ}
    (hθ : θ ∈ supportedCocycles (a := n) s r) :
    θ ∈ formsOn P s r ∧ Manifold.extDeriv (𝓡 n) θ = 0 :=
  ⟨⟨Manifold.isSmoothForm_of_forall_contDiffWithinAt fun y => (hθ.1.1 y (Set.mem_univ y)).1, hθ.2⟩,
    funext fun y => hθ.1.2 y (Set.mem_univ y)⟩

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {ħ : ℝ}
  {S₀ S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- **Two solutions with period vectors of the same forms give cohomologous states**, if their
linear terms have the same periods and the closed `𝔸`-fields orthogonal to those terms extend. -/
theorem areCohomologous_exp_of_periodVectors (hb : IsOddSymplectic b) (hħ : ħ ≠ 0)
    {T : GradedBasis V → ℂ} (hT : IsHalfDensity T)
    (h₀ : IsSolution b ħ S₀) (h : IsSolution b ħ S)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ι → ℤ} (x : ∀ i, V (g i))
    (y : ∀ i, V (-1 - g i))
    (hxx : ∀ i j, b (g i) (g j) (x i) (x j) = 0)
    (hyy : ∀ i j, b (-1 - g i) (-1 - g j) (y i) (y j) = 0)
    (hxy : ∀ i j, b (g i) (-1 - g j) (x i) (y j) = if i = j then 1 else 0)
    (hspan : ∀ d, Submodule.span ℝ
      ({v : V d | ∃ i, (⟨g i, x i⟩ : Σ e, V e) = ⟨d, v⟩} ∪
        {v : V d | ∃ i, (⟨-1 - g i, y i⟩ : Σ e, V e) = ⟨d, v⟩}) = ⊤)
    {p q : ι → ℕ} (hp : ∀ i, (p i : ℤ) = 1 - g i) (hq : ∀ i, (q i : ℤ) = (n : ℤ) + g i)
    {α₀ α : ∀ i, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin (p i)]→L[ℝ] ℝ}
    {β₀ β : ∀ i, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin (q i)]→L[ℝ] ℝ}
    (hα₀ : ∀ i, α₀ i ∈ supportedCocycles (a := n) P.bPart (p i))
    (hα : ∀ i, α i ∈ supportedCocycles (a := n) P.bPart (p i))
    (hβ₀ : ∀ i, β₀ i ∈ supportedCocycles (a := n) P.aPart (q i))
    (hβ : ∀ i, β i ∈ supportedCocycles (a := n) P.aPart (q i))
    (hS₀x : ∀ i, insertion (leftPoint (boundaryFields P) (x i)) S₀ =
      (Complex.I / ħ) • linearB V (α₀ i))
    (hSx : ∀ i, insertion (leftPoint (boundaryFields P) (x i)) S =
      (Complex.I / ħ) • linearB V (α i))
    (hS₀y : ∀ i, insertion (leftPoint (boundaryFields P) (y i)) S₀ =
      (Complex.I / ħ) • linearA V (β₀ i))
    (hSy : ∀ i, insertion (leftPoint (boundaryFields P) (y i)) S =
      (Complex.I / ħ) • linearA V (β i))
    (hαper : ∀ i, ∀ r, p i + r = n → ∀ θ ∈ supportedCocycles (a := n) P.bPart r,
      boundaryWedgeIntegral θ (α i) = boundaryWedgeIntegral θ (α₀ i))
    (hβper : ∀ i, ∀ r, q i + r = n → ∀ φ ∈ supportedCocycles (a := n) P.aPart r,
      boundaryWedgeIntegral (β i) φ = boundaryWedgeIntegral (β₀ i) φ)
    {k₀ k : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ}
    (hk₀ : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k₀)
    (hk : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k)
    (hk₀0 : ∀ z ∉ P.bPart ×ˢ P.aPart, k₀ z = 0) (hk0 : ∀ z ∉ P.bPart ×ˢ P.aPart, k z = 0)
    (hS₀k : ∀ (j j' : (boundaryFields P).Index) (v : (boundaryFields P).space j)
      (w : (boundaryFields P).space j'), S₀ [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] =
        Complex.I / ħ * kernelTermFunctional V k₀ [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩])
    (hSk : ∀ (j j' : (boundaryFields P).Index) (v : (boundaryFields P).space j)
      (w : (boundaryFields P).space j'), S [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] =
        Complex.I / ħ * kernelTermFunctional V k [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩])
    (hext : ∀ (r : ℕ) (φ : formsOn P P.aPart r), Manifold.extDeriv (𝓡 n) φ.1 = 0 →
      (∀ i, boundaryWedgeIntegral (β₀ i) φ.1 = 0) →
      ∃ Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin r]→L[ℝ] ℝ,
        (∃ w, IsPeriodVector ħ S₀ φ Φ w) ∧ ∃ w, IsPeriodVector ħ S φ Φ w) :
    AreCohomologous b ħ (fun e => T e • exp S₀) (fun e => T e • exp S) := by
  refine areCohomologous_exp_of_periods hb hħ hT h₀ h x y hxx hyy hxy hspan hp hq hα₀ hα hβ₀ hβ
    hS₀x hSx hS₀y hSy hαper hβper hk₀ hk hk₀0 hk0 hS₀k hSk fun r r' hr θ hθ hθα φ hφ hφβ => ?_
  obtain ⟨hθm, hθd⟩ := mem_formsOn_of_mem_supportedCocycles hθ
  obtain ⟨hφm, hφd⟩ := mem_formsOn_of_mem_supportedCocycles hφ
  obtain ⟨Φ, ⟨w₀, hw₀⟩, w, hw⟩ := hext r' ⟨φ, hφm⟩ hφd hφβ
  have hθα' : ∀ i, boundaryWedgeIntegral θ (α i) = 0 := fun i => by
    by_cases hi : p i + r = n
    · rw [hαper i r hi θ hθ, hθα i]
    · exact boundaryWedgeIntegral_eq_zero_of_degree _ _ (by omega)
  have e := (hw.pairIntegral_eq hħ h.mem hspan hSx hSy hSk hr ⟨θ, hθm⟩ hθd hθα').trans
    (hw₀.pairIntegral_eq hħ h₀.mem hspan hS₀x hS₀y hS₀k hr ⟨θ, hθm⟩ hθd hθα).symm
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))) e

end BVBFV
