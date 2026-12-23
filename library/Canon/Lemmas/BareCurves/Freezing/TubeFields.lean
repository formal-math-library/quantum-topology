/-
Almost complex structures near a holomorphic curve, moved by fields of endomorphisms.
-/
import Canon.Lemmas.BareCurves.Chain.Basic
import Canon.Lemmas.BareCurves.Linear.TubeStructure

/-!
# Fields of endomorphisms in a thin tube

The changes of an almost complex structure in a thin tube round a holomorphic curve are conjugations
with fields of endomorphisms, so terms of order zero in the linearised equation come from such
fields.

## Main results

* `BareCurves.conjugateStructure_eq_changedStructure`: small changes are conjugations.
* `BareCurves.exists_tubeFields`: the fields for given terms.
-/

open Manifold SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The change of a complex structure by an antilinear map is a conjugation. -/
theorem conjugateStructure_eq_changedStructure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A K : E →L[ℝ] E} (hA : A * A = -1) (hK : K * A = -(A * K)) :
    conjugateStructure A ((1 / 2 : ℝ) • (A * K)) = changedStructure A K := by
  have h : (1 + (1 / 2 : ℝ) • (A * K)) * A = A + (1 / 2 : ℝ) • K := by
    rw [add_mul, one_mul, smul_mul_assoc, mul_assoc, hK, mul_neg, ← mul_assoc, hA, neg_one_mul,
      neg_neg]
  rw [conjugateStructure, h, changedStructure]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  [CompactSpace S] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J J₀ : EndoField E X} {i : M → X} {u : S → X} {I : S → E →L[ℝ] E}

/-- **Fields of endomorphisms for terms of order zero**: they vanish on the holomorphic curve and
off a thin tube round it, and their combinations move the structure so that the linearised equation
of the curve changes by the combinations of the given terms. -/
theorem exists_tubeFields {N : ℕ} (hJ₀ : IsAlmostComplexStructure J₀) (hσ₀ : σ.IsTamed J₀)
    (hσ : σ.IsTamed J) (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    {R : Fin N → S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hR : ∀ k, R k ∈ bundlePotentials J u fun p => -(I p).comp (I p)) {U : Set X} (hU : IsOpen U)
    (hRU : ∀ k, ∀ p ∈ tsupport (R k), p ∈ (𝓡∂ 2).interior S ∧ u p ∈ U ∧ ∀ q, u q = u p → q = p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Fin N → EndoField E X, (∀ k x, IsSmoothEndoAt (T k) x) ∧
      (∃ C ⊆ U, IsCompact C ∧ ∀ k, ∀ x ∉ C, T k x = 0) ∧ (∀ k p, T k (u p) = 0) ∧
      ∀ c : Fin N → ℝ, (∀ k, |c k| ≤ 1) → IsAlmostComplexStructure (movedField T J c) ∧
        σ.IsTamed (movedField T J c) ∧ (∀ x, IsWithin σ J₀ ε x (movedField T J c x) (J x)) ∧
        ∀ w p, linearisedEquation (movedField T J c) u w p =
          linearisedEquation J u w p - ∑ k, c k • R k p (I p (I p (w p))) := by
  have hJ := hu.isAlmostComplexStructure
  obtain ⟨K, hK, hKJ, hKu, ⟨C, hCU, hC, hKC⟩, h⟩ :=
    exists_changedStructure_of_potential hJ₀ hσ₀ hσ hu hI hR hU hRU hε
  let T (k : Fin N) : EndoField E X := fun x => (1 / 2 : ℝ) • (J x).comp (K k x)
  have hT (c : Fin N → ℝ) : movedField T J c = fun x =>
      changedStructure (E := E) (structureAt J x) (∑ k, c k • structureAt (K k) x) := by
    funext x
    have h1 (k : Fin N) : structureAt (K k) x * structureAt J x =
      -(structureAt J x * structureAt (K k) x) := ContinuousLinearMap.ext (hKJ k x)
    have h2 : structureAt J x * structureAt J x = -1 := hJ.comp_self x
    refine Eq.trans (congrArg (conjugateStructure (structureAt J x)) ?_)
      (conjugateStructure_eq_changedStructure h2 (by
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, h1, smul_neg,
          Finset.sum_neg_distrib]))
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, smul_comm]
    rfl
  have h0 {k : Fin N} {x : X} (hx : K k x = 0) : T k x = 0 := by
    simp only [T, hx, ContinuousLinearMap.comp_zero, smul_zero]
  refine ⟨T, fun k x => ?_, ⟨C, hCU, hC, fun k x hx => h0 (hKC k x hx)⟩, fun k p => h0 (hKu k p),
    fun c hc => hT c ▸ h c hc⟩
  refine StatementNotions.OpenModuli.contMDiffAt_of_conj (Φ := fun A B => (1 / 2 : ℝ) • A.comp B)
    (fun T a b => ?_) (fun T => by fun_prop) (hJ.contMDiff x) (hK k x)
  ext v
  simp

end BareCurves
