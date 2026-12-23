/-
Invariance of Ng's framed knot DGA: proof.
-/
import Canon.KnotContact.Invariance.Statements
import Canon.KnotContact.Invariance.Proofs.FramedDGA

/-!
# Invariance of the framed knot DGA: proof

Braids with the same closure have stable tame isomorphic framed knot DGAs once `λ` is multiplied by
the power of `μ` that makes up for their exponent sums, and the homology is the same in each degree.

## Main result

* `KnotContact.isStableTameIsomorphic_of_isClosure_proved`
-/

noncomputable section

namespace KnotContact

open FramedInvariance FurtherTheorems.FramedKnotDGA
open scoped Manifold

/-- **Invariance of Ng's framed knot DGA under change of braid representative.**

Route: the framed knot DGA is stably equivalent to the algebra with more generators and the
variables `U`, `V` at `U = V = 1`, with `-μ⁻¹` for `μ` and the framing moved into `λ`
(`Checks.FramedKnot.stableEquiv_framedKnotGen`): the added generators cancel in pairs and the signs
of the strands are absorbed in `λ`. That algebra only depends on the closure of the braid
(`KnotContact.stableEquiv_differentialGen`), as in Ng's proof: by Markov's theorem
(`Braid.markovEquiv_of_equivalent_closures`) it is enough to compare the algebras under each move
(`NgDGA.stableEquiv_knotGen_of_markovEquiv`), a conjugation (`NgDGA.stableEquiv_knotGen_conj`) or a
stabilisation (`NgDGA.stableEquiv_knotGen_pos`, `NgDGA.stableEquiv_knotGen_neg`), and the place of
`λ` on the diagonal does not matter, as the closure is a knot (`NgDGA.chainEquiv_braidGen_prod`).
The homologies agree, as those of stably equivalent algebras do
(`NgDGA.StableEquiv.homologyEquiv`). Departures: Ng lists identifications generator by generator,
modelled on his earlier theorem for `λ = μ = 1`, and leaves their verification to the reader. Here
chain maps given by closed formulas stand in their place, along which the generators of a new strand
cancel in pairs, and a negative stabilisation is first carried to the other end of the braid by half
twists. The earlier theorem is not used. -/
theorem isStableTameIsomorphic_of_isClosure_proved {n n' : ℕ} (w : List (Fin (n - 1) × Bool))
    (w' : List (Fin (n' - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hw' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K) :
    let R := AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ)
    let t : Fin 2 → Rˣ := fun i => Units.map (AddMonoidAlgebra.of ℤ (Fin 2 →₀ ℤ))
      (toUnits (Multiplicative.ofAdd (Finsupp.single i 1)))
    let f : ℤ := Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))
    let f' : ℤ := Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n' (Braid.BraidGroup.mk n' (FreeGroup.mk w')))
    let d : ℤ → FramedGenerator (Fin n) → FreeAlgebra R (FramedGenerator (Fin n)) := fun k g =>
      framedDifferential n (t 0 * t 1 ^ k) (t 1) w (FreeAlgebra.ι R g)
    let d' : ℤ → FramedGenerator (Fin n') → FreeAlgebra R (FramedGenerator (Fin n')) := fun k g =>
      framedDifferential n' (t 0 * t 1 ^ k) (t 1) w' (FreeAlgebra.ι R g)
    IsStableTameIsomorphic FramedGenerator.degree (d' 0) FramedGenerator.degree (d (f' - f)) ∧
      IsStableTameIsomorphic FramedGenerator.degree (d (-f)) FramedGenerator.degree (d' (-f')) ∧
      ∃ φ : Homology FramedGenerator.degree (d (-f)) ≃ₐ[R]
          Homology FramedGenerator.degree (d' (-f')),
        ∀ k, (homologyDegree FramedGenerator.degree (d (-f)) k).map φ.toLinearMap =
          homologyDegree FramedGenerator.degree (d' (-f')) k := by
  intro R t f f' d d'
  have hd : ∀ k, d k = framedDifferentialGen n (t 0 * t 1 ^ k) (t 1) w := fun k =>
    funext fun g => NgDGA.signedDer_ι _ _ g
  have hd' : ∀ k, d' k = framedDifferentialGen n' (t 0 * t 1 ^ k) (t 1) w' := fun k =>
    funext fun g => NgDGA.signedDer_ι _ _ g
  have h := fun k : ℤ => stableEquiv_and_homologyEquiv_of_isClosure (t 0 * t 1 ^ k) (t 1) hw hw'
    (f := f) (f' := f') rfl rfl
  have h0 := h 0
  have h1 := h (-f')
  rw [mul_assoc, ← zpow_add, zero_add] at h0
  rw [mul_assoc, ← zpow_add, neg_add_eq_sub, sub_sub_cancel_left] at h1
  rw [hd, hd, hd', hd']
  exact ⟨h0.1.isStableTameIsomorphic, h1.1.symm.isStableTameIsomorphic, h1.2.symm⟩

end KnotContact
