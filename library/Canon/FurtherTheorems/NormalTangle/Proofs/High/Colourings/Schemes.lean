/-
Every framed tangle has a scheme of arcs and circles.
-/
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Formula

/-!
# Schemes of framed tangles

## Main results

* `FieldTheoryResults.FramedCurves.exists_isScheme`
-/

open Matrix hiding row
open Set Topology Function InnerProductSpace FurtherNotions.SpinReduction HigherFusion.Ribbon
open FurtherTheorems FurtherTheorems.FramedCurves

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b : List Bool} {m n : ℕ} {M : FramedCurves k a b} {p : Fin a.length → ℝ}
  {q : Fin b.length → ℝ} {T : Set (EuclideanSpace ℝ (Fin (k + 2)))}
  {arc : Fin m → ℝ → EuclideanSpace ℝ (Fin (k + 2))}
  {circle : Fin n → ℝ → EuclideanSpace ℝ (Fin (k + 2))}
  {e : Fin m × Bool ≃ Fin a.length ⊕ Fin b.length}

/-- Two matrices with given lifts and a curve between them. -/
theorem exists_hasTurning_spinSign {γ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hγ : Continuous γ)
    (hp : ∀ t, γ t ∈ DetPos (Fin n)) {g g' : spin (EuclideanSpace ℝ (Fin n))}
    (hg : (rotation n g).1 = polar (γ 0)) (hg' : (rotation n g').1 = polar (γ 1)) :
    ∃ ε, HasTurning γ (spinSign n ε * g' * g⁻¹) := by
  obtain ⟨δ, h0, hδ⟩ := exists_lift hγ hp hg
  obtain ⟨ε, hε⟩ := exists_eq_spinSign_mul (g := g') (h := δ 1)
    (Subtype.ext (hg'.trans (hδ 1).symm))
  exact ⟨ε, δ, δ.continuous, hδ, by rw [hε, h0, inv_mul_cancel_right]⟩

theorem exists_isScheme_of_isParam (h : HasPositions M p q) (hT : T ⊆ M.carrier)
    (hT' : M.carrier ∩ heightCLM ⁻¹' Icc (0 : ℝ) 1 ⊆ T)
    (hP : IsSlabParam T heightCLM 0 1 (fun x => cross (M.frameAt x)) arc circle)
    (he : ∀ i ε, arc i (beyond ε 0) = endPoint p q (e (i, ε))) :
    ∃ ω, IsScheme M p q T arc circle e ω := by
  have hm : ∀ i t, Sum.elim arc circle i t ∈ M.carrier := by
    rintro (i | j) t
    · exact hT (hP.arc_mem i t)
    · exact hT ((Set.ext_iff.1 hP.union_eq _).1 (.inr (mem_iUnion.2 ⟨j, mem_range_self t⟩))).1
  have hc : ∀ i, Continuous (Sum.elim arc circle i) := by
    rintro (i | j)
    · exact (hP.arc_contDiff i).continuous
    · exact (hP.circle_contDiff j).continuous
  have hp : ∀ i t, completion (M.frameAt (Sum.elim arc circle i t)) ∈ DetPos (Fin (k + 2)) :=
    fun i t => completion_mem (linearIndependent_frameAt (hm i t))
  have hγ : ∀ i, Continuous fun t => completion (M.frameAt (Sum.elim arc circle i t)) := fun i =>
    continuousOn_completion.comp_continuous (continuousOn_frameAt.comp_continuous (hc i) (hm i))
      fun t => linearIndependent_frameAt (hm i t)
  have hend : ∀ i ε, (rotation (k + 2) (endLift (endSign (e (i, ε))))).1 =
      polar (completion (M.frameAt (arc i (beyond ε 0)))) := fun i ε => by
    rw [rotation_endLift, he, (h.endPoint_mem _).2]
    rfl
  have h1 : ∀ i, ∃ ε, HasTurning (fun t => completion (M.frameAt (arc i t)))
      (spinSign (k + 2) ε * endLift (endSign (e (i, true))) *
        (endLift (endSign (e (i, false))))⁻¹) := fun i =>
    exists_hasTurning_spinSign (hγ (.inl i)) (hp (.inl i)) (by simpa using hend i false)
      (by simpa using hend i true)
  have h2 : ∀ j, ∃ ε, HasTurning (fun t => completion (M.frameAt (circle j t)))
      (spinSign (k + 2) ε) := fun j => by
    obtain ⟨g, hg⟩ := rotation_surjective (k + 2) ⟨_, polar_mem (hp (.inr j) 0)⟩
    have hg' := congrArg Subtype.val hg
    have hper : circle j 1 = circle j 0 := by
      have := hP.circle_periodic j 0
      rwa [zero_add] at this
    obtain ⟨ε, hε⟩ := exists_hasTurning_spinSign (hγ (.inr j)) (hp (.inr j)) hg' (by
      simp only [Sum.elim_inr, hper]
      exact hg')
    exact ⟨ε, by rwa [mul_inv_cancel_right] at hε⟩
  choose ω hω using h1
  choose ω' hω' using h2
  exact ⟨Sum.elim ω ω', h, hT, hT', hP, he, hω, hω'⟩

/-- **Every framed tangle has a scheme.** -/
theorem exists_isScheme (M : FramedCurves k a b) : ∃ (P : Curves M) (p : Fin a.length → ℝ)
    (q : Fin b.length → ℝ) (e : Fin P.numArcs × Bool ≃ Fin a.length ⊕ Fin b.length)
    (ω : Fin P.numArcs ⊕ Fin P.numCircles → ℤˣ), P.IsSteady ∧
      IsScheme M p q M.carrier P.arc P.circle e ω := by
  obtain ⟨P, hP⟩ := exists_isSteady M
  obtain ⟨p, q, h⟩ := exists_hasPositions M
  obtain ⟨e, he⟩ := exists_ends h Subset.rfl inter_subset_left P.isParam
  obtain ⟨ω, hω⟩ := exists_isScheme_of_isParam h Subset.rfl inter_subset_left P.isParam he
  exact ⟨P, p, q, e, ω, hP, hω⟩

/-- There are finitely many colourings with finitely many colours. -/
instance finite_colouring (M : FramedCurves k a b) {S : Type*} [MulAction ℤˣ S] [Finite S] :
    Finite (Colouring M S) := by
  obtain ⟨P, p, q, e, ω, -, h⟩ := exists_isScheme M
  obtain ⟨E, -⟩ := h.exists_equiv (S := S)
  exact Finite.of_equiv _ E.symm

end FieldTheoryResults.FramedCurves
