/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Normal.Family
import Canon.Bridge.Proofs.MullerBasisProof.Normal.Spanning
import Canon.Bridge.Proofs.MullerBasisProof.Normal.StraightSimple

/-!
# The class of a positively ordered simple diagram with the states `+`

A stated tangle with all states `+` which stands vertically, positively ordered, over a simple
diagram of a glued space of ideal triangles has the class of a plus normal tangle with the
states `+`, and this class depends on the totals alone.  In particular the members of the
closures without minus part are sent to this one family.

## Main statements

* `Surface.ClosurePattern.exists_forall_simpleDiagram_mk_eq`: the family of classes.
-/

universe u t

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} [Finite F]
  [hs₀ : Fact (SideLeTwo side₀)]

/-- **The family of classes.**  There is a function `f` of the totals such that every tangle
without the state `-` which stands vertically, positively ordered, over a simple diagram has
the class `f tot` of a plus normal tangle of a type `(tot, 0)`; if it is itself plus normal of
a type `ν` without minus part, this class is `f` of the totals of `ν`. -/
theorem exists_forall_simpleDiagram_mk_eq (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {χ : F → ModelTriangle.{u} → IdealRealization side₀}
    (hχ : (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ f : (E → ℕ) → StatedSkein (orientation (side := side₀)) R r,
      ∀ T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀),
        IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1) →
        (∀ z, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) →
        T.IsPositivelyOrdered (orientation (side := side₀)) → T.1.2 (-1) = ∅ →
        (∃ (X : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)) (tot : E → ℕ),
          IsPlusNormal (IdealTriangulation.ofSide side₀ hsurj hs₀.out) χ X
            (fun l => (tot l, 0)) ∧ X.1.2 (-1) = ∅ ∧
          StatedSkein.mk orientation R r T = StatedSkein.mk orientation R r X ∧
          StatedSkein.mk orientation R r T = f tot) ∧
        ∀ ν : E → ℕ × ℕ, IsPlusNormal (IdealTriangulation.ofSide side₀ hsurj hs₀.out) χ T ν →
          (∀ e, (ν e).2 = 0) → StatedSkein.mk orientation R r T = f fun e => (ν e).1 := by
  obtain ⟨f, hf⟩ := exists_forall_exists_isPlusNormal_mk_eq hsurj hχ R r
  refine ⟨f, fun T hD hT hpos hneg => ?_⟩
  obtain ⟨n, m, c, γ₀, γ, ζ, η, ρ, σ, num, hev, e, h⟩ :=
    MullerSmoothing.exists_isStraightDiagram hsurj T hD hT hpos
  obtain ⟨X, tot, hX, hXneg, hTX, hXf⟩ := hf h.isFanInput (h.isSimpleDiagram hD) h.pos
    h.contDiff h.periodic h.contDiffOn h.isTangleParam h.lt_of_num_lt
  -- all states are `+`
  have hσ : σ = fun _ _ => 1 := h.state_eq_one hneg
  have hmk : StatedSkein.mk orientation R r T = StatedSkein.mk orientation R r X := by
    refine Eq.trans ?_ hTX
    subst hσ
    unfold StatedSkein.mk
    rw [h.mk_eq]
  refine ⟨⟨X, tot, hX, hXneg, hmk, hmk.trans hXf⟩, fun ν hν hν0 => ?_⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R (StatedSkein (orientation (side := side₀)) R r)
    exact Subsingleton.elim _ _
  · have e := Skein.eq_of_ofStatedSkein_mk_eq_of_isPlusNormal hsurj r hχ hν hX hν0
      (fun _ => rfl) (congrArg _ hmk)
    subst e
    exact hmk.trans hXf

end Surface.ClosurePattern
