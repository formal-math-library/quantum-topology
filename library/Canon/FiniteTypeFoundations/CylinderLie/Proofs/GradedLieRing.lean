/-
The graded Lie ring of homology cylinders and the connected symplectic Jacobi diagrams.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs

/-!
# The graded Lie ring of homology cylinders

The commutators of the groups `C/Y_l` make the sum `Gr^Y C` of the abelian groups `C[k]/Y_{k+1}` a
graded Lie ring, over the integers.  Its extension of scalars to `ℚ` is the Lie algebra of connected
symplectic Jacobi diagrams.

## Main results

* `Supplements.CylinderLie.lie_gradedClass`: the bracket of two classes is the class of the
  commutator.
* `Supplements.CylinderLie.exists_lieEquiv_connected`: the isomorphism of Lie algebras.
-/

open FurtherTheorems StrandChord FiniteTypeFoundations FiniteTypeFoundations.CylinderLie
open FurtherTheory.HomologyCylinders
open scoped TensorProduct

namespace Supplements.CylinderLie

variable {g : ℕ} {T : CongruenceFiltration (Cylinder g)}

/-- The bracket of the graded Lie ring `Gr^Y C` takes the classes of `x` in `C[i]` and of `y` in
`C[j]` to the class of their commutator `c` in the group `C/Y_{i+j+1}`. -/
theorem lie_gradedClass (hT : IsYFiltration T) {i j : ℕ+} {x y c : Cylinder g}
    (hx : x ∈ yTerm g i) (hy : y ∈ yTerm g j) (hc : c ∈ yTerm g (i + j : ℕ+))
    (h : YEquivalent ((i + j : ℕ+) + 1) (c * (y * x)) (x * y)) :
    ⁅gradedClass hT i x hx, gradedClass hT j y hy⁆ = gradedClass hT (i + j) c hc :=
  lie_of_of ((hT.2 i x 1).2 hx) ((hT.2 j y 1).2 hy) ((hT.2 (i + j) c 1).2 hc)
    ((hT.2 (i + j + 1) _ _).2 h)

/-- **The graded Lie ring of homology cylinders over the rationals is the Lie algebra of connected
symplectic Jacobi diagrams.**  The bracket of the diagrams restricts to a Lie bracket on the
connected ones, and the terms of degree `k` of the LMO values of the cylinders in `C[k]` give an
isomorphism of Lie algebras from the graded Lie ring `Gr^Y C`, tensored with `ℚ`. -/
theorem exists_lieEquiv_connected (Φ : CompletedChordAlgebra ℚ (Fin 3)) (hΦ : IsAssociator ℚ Φ)
    (hgrp : IsGroupLike Φ) (g : ℕ) :
    ∃ (L : Type 1) (_ : LieRing L) (cl : ∀ k : ℕ+, yTerm g k → L)
      (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ),
      IsCylinderLieRing cl ∧ IsIntersectionForm ω ∧
      (∀ a ∈ SymplecticJacobi.Space.connected (RationalHomology g),
        SymplecticJacobi.Space.bracket ω a a = 0 ∧
        ∀ b ∈ SymplecticJacobi.Space.connected (RationalHomology g),
          SymplecticJacobi.Space.bracket ω a b ∈
            SymplecticJacobi.Space.connected (RationalHomology g) ∧
          ∀ c ∈ SymplecticJacobi.Space.connected (RationalHomology g),
            SymplecticJacobi.Space.bracket ω a (SymplecticJacobi.Space.bracket ω b c) =
              SymplecticJacobi.Space.bracket ω (SymplecticJacobi.Space.bracket ω a b) c +
                SymplecticJacobi.Space.bracket ω b (SymplecticJacobi.Space.bracket ω a c)) ∧
      ∃ e : ℚ ⊗[ℤ] L ≃ₗ[ℚ] SymplecticJacobi.Space.connected (RationalHomology g),
        (∀ (k : ℕ+) (x : yTerm g k) (s : SymplecticJacobi.Series (RationalHomology g)),
          IsYValueImage (SymplecticJacobi.Series.chiInverseSPhi ω rationalMeridian
            rationalParallel) Φ x s →
          (e (1 ⊗ₜ cl k x) : SymplecticJacobi.Space (RationalHomology g)) = s.component k) ∧
        ∀ a b : ℚ ⊗[ℤ] L, (e ⁅a, b⁆ : SymplecticJacobi.Space (RationalHomology g)) =
          SymplecticJacobi.Space.bracket ω (e a : SymplecticJacobi.Space (RationalHomology g))
            (e b : SymplecticJacobi.Space (RationalHomology g)) := by
  obtain ⟨-, -, L, _, cl, ω, Z, -, hcl, hω, -, hZ, -, -, -, e, he, hE⟩ :=
    exists_rationalGr_equiv_connected_proved Φ hΦ hgrp g
  refine ⟨L, _, cl, ω, hcl, hω, fun a ha => ⟨?_, fun b hb' => ⟨?_, fun c hc => ?_⟩⟩, e,
    fun k x s hs => (he k x).trans (by rw [(hZ x s).1 hs]), hE⟩
  · obtain ⟨a', ha'⟩ := e.surjective ⟨a, ha⟩
    have h := hE a' a'
    rw [lie_self, map_zero, ha'] at h
    exact h.symm
  · obtain ⟨a', ha'⟩ := e.surjective ⟨a, ha⟩
    obtain ⟨b', hb''⟩ := e.surjective ⟨b, hb'⟩
    have h := hE a' b'
    rw [ha', hb''] at h
    exact h ▸ (e ⁅a', b'⁆).2
  · obtain ⟨a', ha'⟩ := e.surjective ⟨a, ha⟩
    obtain ⟨b', hb''⟩ := e.surjective ⟨b, hb'⟩
    obtain ⟨c', hc'⟩ := e.surjective ⟨c, hc⟩
    have h := congrArg (fun u => (e u : SymplecticJacobi.Space (RationalHomology g)))
      (leibniz_lie a' b' c')
    simpa only [map_add, Submodule.coe_add, hE, ha', hb'', hc'] using h

end Supplements.CylinderLie
