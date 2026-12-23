/-
Chains of simple moves of knot types and chains of simple moves of knots of the 3-sphere.
-/
import Canon.Bridge.Proofs.Clasper.KnotSimpleMove
import Canon.Manifold3.Oriented
import Canon.Other.Proofs.FiniteType.Clasper.KnotMove.Proofs

/-!
# Chains of simple moves of knots of the 3-sphere

Once a simple move of knot types is realised by simple tree surgery on knots of space, the
`V_k`-equivalent knots of the 3-sphere are joined by simple `C_{k+1}`-moves and isotopies.  In the
other direction such a chain is a `C_{k+1}`-equivalence.

## Main results

* `Clasper.Link.cEquivalent_of_reflTransGen`: chains of simple moves give `C_k`-equivalence.
* `Clasper.Link.reflTransGen_isSimpleCMove_of_vEquivalent`: `V_k`-equivalent knots are joined by
  chains of simple moves, given the realisation of moves of knot types.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Clasper

namespace Link

/-- A chain of simple `C_k`-moves and isotopies is a `C_k`-equivalence. -/
theorem cEquivalent_of_reflTransGen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M}
    {o : Manifold.Orientation I M} {k : ℕ} {γ γ' : Link I M P c}
    (h : Relation.ReflTransGen
      (fun γ₁ γ₂ : Link I M P c => γ₁.IsSimpleCMove o k γ₂ ∨ γ₁.Equivalent γ₂) γ γ') :
    γ.CEquivalent o k γ' := by
  refine Relation.ReflTransGen.rec (motive := fun δ _ => γ.CEquivalent o k δ) (.refl _) ?_ h
  rintro δ δ' - (⟨T, γ₁, h1, h2, -, h4, h5, h6⟩ | hstep) ih
  · exact .trans _ _ _ ih (.rel _ _ (Or.inl ⟨T, γ₁, h1, h2, h4, h5, h6⟩))
  · exact .trans _ _ _ ih (.rel _ _ (Or.inr hstep))

variable {P : Fin 0 × Bool → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {P₀ : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}

/-- If every simple `C_{k+1}`-move of knot types is one of knots of space, then `V_k`-equivalent
knots of the 3-sphere are joined by simple `C_{k+1}`-moves and isotopies. -/
theorem reflTransGen_isSimpleCMove_of_vEquivalent {k : ℕ}
    (hmodel : ∀ κ κ' : Canon.KnotType, Canon.IsSimpleCkMove (k + 1) κ κ' →
      ∃ L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        L.toPeriodOneKnot.type = κ ∧ L'.toPeriodOneKnot.type = κ' ∧
          (ofLink L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P₀ 1).IsSimpleCMove
            (Manifold.Orientation.euclidean 3) (k + 1) (ofLink L'))
    {γ γ' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1}
    (h : γ.VEquivalent (Manifold.sphereOrientation 3) k γ') :
    Relation.ReflTransGen
      (fun γ₁ γ₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1 =>
        γ₁.IsSimpleCMove (Manifold.sphereOrientation 3) (k + 1) γ₂ ∨ γ₁.Equivalent γ₂) γ γ' := by
  obtain ⟨K, hK⟩ : ∃ K : Canon.Knot, γ.sphereKnotType = K.type :=
    ⟨_, (Quotient.out_eq _).symm⟩
  obtain ⟨K', hK'⟩ : ∃ K : Canon.Knot, γ'.sphereKnotType = K.type :=
    ⟨_, (Quotient.out_eq _).symm⟩
  have hn := (vEquivalent_iff_isNEquivalent hK hK').1 h
  have hc := (Canon.reflTransGen_isSimpleCkMove_of_eqvGen
    ((Canon.isNEquivalent_iff_brunnianMove_proved k K K').1 hn)).1
  suffices H : ∀ κ κ', Relation.ReflTransGen (Canon.IsSimpleCkMove (k + 1)) κ κ' →
      ∀ δ δ' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1,
        δ.sphereKnotType = κ → δ'.sphereKnotType = κ' → Relation.ReflTransGen
          (fun γ₁ γ₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) P 1 =>
            γ₁.IsSimpleCMove (Manifold.sphereOrientation 3) (k + 1) γ₂ ∨ γ₁.Equivalent γ₂)
          δ δ' from H _ _ hc γ γ' hK hK'
  intro κ κ' hchain
  induction hchain with
  | refl =>
    exact fun δ δ' h1 h2 => .single (Or.inr (sphereKnotType_eq_iff.1 (h1.trans h2.symm)))
  | @tail μ ν _ hstep ih =>
    intro δ δ' h1 h2
    obtain ⟨L, L', hL, hL', hm⟩ := hmodel μ ν hstep
    have hlast : (ofLink (P := P) L'.toSphere).Equivalent δ' :=
      sphereKnotType_eq_iff.1 ((sphereKnotType_ofLink L').trans (hL'.trans h2.symm))
    exact ((ih δ (ofLink L.toSphere) h1 ((sphereKnotType_ofLink L).trans hL)).tail
      (Or.inl hm.toSphere)).tail (Or.inr hlast)

end Link

end Clasper
