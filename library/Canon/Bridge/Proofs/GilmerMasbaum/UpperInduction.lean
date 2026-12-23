/-
The rescaled graph-like vectors from mirrored probes and juxtaposed petal vectors.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.GraphAppend
import Canon.Bridge.Proofs.GilmerMasbaum.LongitudeProduct
import Canon.Bridge.Proofs.GilmerMasbaum.LoopLadder
import Canon.Bridge.Proofs.GilmerMasbaum.MirrorProbe
import Canon.Bridge.Proofs.GilmerMasbaum.UpperBound

/-!
# The induction of the upper bound on petal vectors

The probe polynomial and the mirrored petals give the integral pairing of the upper bound, and
the loops give its triangularity.  What is left is a juxtaposition that takes petal vectors to
that of the tensor product, and the top vectors.

## Main results

* `Canon.BHMVPlanar.exists_graphBasis_of_petalVectors`.
-/

noncomputable section

open Finset Module Polynomial CategoryTheory
open Canon.PlanarMatching (petalSize)
open WRT (integralRing)
open scoped Manifold

namespace Canon.BHMVPlanar

variable {m : ℕ} [Fact (2 * m + 1).Prime] {A : ℂˣ} {δ : ℂ}

/-- **The rescaled graph-like vectors are a basis of the lattice**, given an integral
juxtaposition on petal vectors and the top vectors. -/
theorem exists_graphBasis_of_petalVectors (hm : 1 ≤ m)
    (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0)
    (hJ : ∀ g : ℕ, 0 < g → ∃ J : bhmvStateSpace ℂ A [g] →ₗ[ℂ] bhmvStateSpace ℂ A [g] →ₗ[ℂ]
        bhmvStateSpace ℂ A [g + g],
      (∀ (a b : Fin g → ℕ) (f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a))
          (f' : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize b)) (h0 : 0 + 0 = 0)
          (hn : petalSize a + petalSize b = petalSize (Fin.append a b)),
        J (Submodule.mkQ _ (petalVector A δ a f)) (Submodule.mkQ _ (petalVector A δ b f')) =
          Submodule.mkQ _ (petalVector A δ (Fin.append a b)
            (TL.castHom h0 hn (TL.tensorHom δ f f')))) ∧
      ∀ x ∈ vLattice (integralRing (2 * m + 1) A) A g,
        ∀ y ∈ vLattice (integralRing (2 * m + 1) A) A g,
          J x y ∈ vLattice (integralRing (2 * m + 1) A) A (g + g))
    (hT : ∀ (g : ℕ) (x : LollipopPath (2 * m - 1) m g),
      ∃ T ∈ vLattice (integralRing (2 * m + 1) A) A g,
        T - ((1 - (A : ℂ) ^ 2) ^ x.exponent)⁻¹ • graphVector A hδ0 x ∈ Submodule.span ℂ
          (lollipopVector A hδ0 ''
            {y : LollipopPath (2 * m - 1) m g | y.stickLevel < x.stickLevel}))
    (g : ℕ) :
    ∃ b : Basis (LollipopPath (2 * m - 1) m g) ℂ (bhmvStateSpace ℂ A [g]),
      (∀ x, b x = ((1 - (A : ℂ) ^ 2) ^ x.exponent)⁻¹ • graphVector A hδ0 x) ∧
      Submodule.span (integralRing (2 * m + 1) A) (Set.range b) =
        vLattice (integralRing (2 * m + 1) A) A g := by
  have hΦ := fun g => exists_probePairing (A := A) hm hord hδ g
  refine exists_graphBasis_of_pairing hm hord hδ hδ0
    (R := fun n k => (TL.basis δ n k).constr ℂ fun D => TL.diagram δ D.reflect)
    (fun n k D => by rw [← TL.basis_apply, Basis.constr_basis]) hΦ (fun g hg => ?_)
    (fun g x => ?_) hT g
  swap
  · refine Submodule.span_mono (Set.image_mono ?_)
      (graphVector_sub_lollipopVector_mem_span hm hord hδ hδ0 x)
    intro y hy
    refine ⟨?_, hy.2.2⟩
    exact congrArg (fun s : (Fin g → Fin (2 * m - 1 + 1)) × (Fin (g + 1) → Fin (2 * m - 1 + 1)) =>
      ∑ j, (s.1 j : ℕ) / 2) hy.1
  obtain ⟨J, hJv, hJL⟩ := hJ g hg
  have hA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := by rw [hδ]; ring
  exact ⟨J, apply_lollipopVector_of_juxtapose hδ0 J hJv hm hord hδ,
    fun x => apply_graphVector_of_juxtapose hδ0 J hJv hm hord hδ
      (fun _ j a y => stateMul_loopVector_rowVector hA hδ0 j a y) x x, hJL⟩

end Canon.BHMVPlanar

end
