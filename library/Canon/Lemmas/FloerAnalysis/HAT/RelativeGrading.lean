/-
The relative grading of the hat complex of a pointed diagram.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.ALG.RelativeGradingLaws
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HAT.Differential

/-!
# The hat complex is a relatively graded complex

Index and multiplicities of classes add under juxtaposition and change sign for the inverse
class, so the relative Maslov grading is zero from a generator to itself, antisymmetric and
additive; a term of the differential comes from a class of index one that avoids the basepoints.

## Main results

* `FloerAnalysis.PointedDiagram.hasDegreeDifference_self`, `HasDegreeDifference.symm`,
  `HasDegreeDifference.trans`: the laws of the relative grading.
* `FloerAnalysis.PointedDiagram.hasDegreeDifference_of_mem_support`: the differential has degree
  minus one.
* `FloerAnalysis.PointedDiagram.isRelativelyGradedComplex_hat`: the complex.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.PointedDiagram

variable {D : PointedDiagram}

/-- The multiplicity at a basepoint of the class of the constant disc is zero. -/
theorem isClassMultiplicity_refl (x : D.Generator) (i : Fin D.k) :
    IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i)
      ((WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)) 0 := by
  set ι : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) x :=
    (WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _) with hι
  obtain ⟨f, hf⟩ := exists_isDomain ι
  have hp : D.w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := D.w_notMem i
  have h1 := (hf _ hp _).2 rfl
  have h2 := isClassMultiplicity_juxtapose hp x.2 x.2 x.2 h1 h1
  rw [(juxtapose_refl x.2 x.2 ι).1] at h2
  have h3 := (hf _ hp _).1 h2
  rwa [show (0 : ℤ) = f (D.w i) by omega]

/-- A generator has degree zero over itself. -/
theorem hasDegreeDifference_self (x : D.Generator) : D.HasDegreeDifference x x 0 :=
  ⟨_, 0, fun _ => 0, MaslovSplice.maslovIndex_refl D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses x.2, isClassMultiplicity_refl x, by simp [maslovDifference]⟩

/-- Exchanging two generators changes the sign of their relative degree. -/
theorem HasDegreeDifference.symm {x y : D.Generator} {m : ℤ} (h : D.HasDegreeDifference x y m) :
    D.HasDegreeDifference y x (-m) := by
  obtain ⟨φ, μ, nw, hμ, hn, rfl⟩ := h
  obtain ⟨ψ, -, -, hdom, hind⟩ := exists_inverse_class D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses x.2 y.2 φ
  obtain ⟨f, hf⟩ := exists_isDomain φ
  refine ⟨ψ, -μ, fun i => -nw i, hind μ hμ, fun i => ?_, ?_⟩
  · have hp : D.w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := D.w_notMem i
    simp only [(hf _ hp _).1 (hn i)]
    exact (hdom f hf _ hp _).2 rfl
  · simp [maslovDifference, Finset.sum_neg_distrib]
    ring

/-- Relative degrees add. -/
theorem HasDegreeDifference.trans {x y z : D.Generator} {m n : ℤ}
    (h : D.HasDegreeDifference x y m) (h' : D.HasDegreeDifference y z n) :
    D.HasDegreeDifference x z (m + n) := by
  obtain ⟨φ, μ, nw, hμ, hn, rfl⟩ := h
  obtain ⟨ψ, ν, nw', hν, hn', rfl⟩ := h'
  refine ⟨juxtapose φ ψ, μ + ν, fun i => nw i + nw' i,
    (isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 y.2 z.2
      hμ hν _).2 rfl,
    fun i => isClassMultiplicity_juxtapose (D.w_notMem i) x.2 y.2 z.2 (hn i) (hn' i), ?_⟩
  simp [maslovDifference, Finset.sum_add_distrib]
  ring

/-- A class that avoids the basepoints shows that the degree between its ends is its index. -/
theorem hasDegreeDifference_of_isWFree {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hw : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ) :
    D.HasDegreeDifference x y μ :=
  ⟨φ, μ, fun _ => 0, hμ, fun i => (hw i 0).2 rfl, by simp [maslovDifference]⟩

variable {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
  TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- The hat differential lowers the relative degree by one. -/
theorem hasDegreeDifference_of_mem_support {x y : D.Generator}
    (hy : y ∈ (D.hatDifferential J (Finsupp.single x 1)).support) :
    D.HasDegreeDifference x y 1 := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  rw [Finsupp.mem_support_iff] at hy
  obtain ⟨φ, h1, ⟨-, hw⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero
    ((HatDifferential.single_apply x y).symm.trans_ne hy)
  exact hasDegreeDifference_of_isWFree h1 fun i n => hw i n

/-- With square zero and levels that are not raised, the hat complex is a relatively graded
filtered complex. -/
theorem isRelativelyGradedComplex_hat {Γ : Type*} [Preorder Γ] [IsDirectedOrder Γ] [Nonempty Γ]
    {L : D.Generator → Γ}
    (hsq : D.hatDifferential J ∘ₗ D.hatDifferential J = 0)
    (hL : ∀ x, ∀ y ∈ (D.hatDifferential J (Finsupp.single x 1)).support, L y ≤ L x) :
    IsRelativelyGradedComplex (D.hatDifferential J) D.HasDegreeDifference L where
  d_comp_d := hsq
  exists_grading := exists_grading_of_laws hasDegreeDifference_self (fun _ _ _ h => h.symm)
    fun _ _ _ _ _ h h' => h.trans h'
  deg_of_mem_support _ _ := hasDegreeDifference_of_mem_support
  level_le_of_mem_support := hL
  exists_level_le := by
    have := D.finite_generator
    exact (Set.finite_range L).bddAbove.imp fun _ hs x => hs ⟨x, rfl⟩

end FloerAnalysis.PointedDiagram
