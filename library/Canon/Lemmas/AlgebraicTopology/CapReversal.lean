/-
The cap products by front faces and by back faces.
-/
import Canon.Lemmas.AlgebraicTopology.CapChain
import Canon.Lemmas.AlgebraicTopology.CapLeibniz
import Canon.Lemmas.AlgebraicTopology.CochainCupComm
import Canon.Lemmas.AlgebraicTopology.Prism

/-!
# Front and back cap products

Capping can weigh the front face of a simplex with the value of the cochain on the back face, or
the back face with the value on the front face.  Reversing the vertices exchanges the two, and a
cycle with reversed vertices is homologous to the cycle, so on cocycles and cycles the two
products agree up to sign, reversal of the cocycle and boundaries.

## Main results

* `AlgebraicTopology.exists_boundary_eq_reversalChain_sub`: a cycle is homologous to its reversal.
* `AlgebraicTopology.exists_boundary_eq_capChain_sub_frontCap`: the comparison of the two caps.
-/

open CategoryTheory Simplicial Opposite SingularSimplex

universe u

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The cap product by front faces: a simplex goes to its back `p`-face, with the value of `α` on
its front `q`-face as a coefficient. -/
noncomputable def frontCapChain (q p n : ℕ) (α : singularCochain X ℤ q) :
    singularChain X n →ₗ[ℤ] singularChain X p :=
  Finsupp.linearCombination ℤ fun s =>
    Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).map (backFace p n).op s)
      (α ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace q n).op s))

/-- The reversal of singular chains: a simplex goes to the simplex with reversed vertices, with
the sign of the reversal. -/
noncomputable def reversalChain (n : ℕ) : singularChain X n →ₗ[ℤ] singularChain X n :=
  Finsupp.linearCombination ℤ (reversal n fun s => Finsupp.single s (1 : ℤ))

/-- A cycle of positive degree is homologous to its reversal. -/
theorem exists_boundary_eq_reversalChain_sub (n : ℕ) (z : singularChain X (n + 1))
    (hz : singularChainBoundary X (n + 1) z = 0) :
    ∃ w, singularChainBoundary X (n + 2) w = reversalChain (n + 1) z - z := by
  have e : reversalChain (n + 1) z - z = Finsupp.linearCombination ℤ
      (reversal (n + 1) (fun s => Finsupp.single s (1 : ℤ)) - fun s => Finsupp.single s 1) z := by
    rw [reversalChain, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    simp only [Pi.sub_apply, smul_sub, Finsupp.sum_sub, Finsupp.smul_single_one,
      Finsupp.sum_single]
  rw [e, reversal_sub_eq ℤ]
  simp only [Finsupp.linearCombination_apply, Pi.add_apply, smul_add, Finsupp.sum_add]
  simp only [← Finsupp.linearCombination_apply]
  rw [linearCombination_singularCoboundary_eq, hz, map_zero, zero_add,
    ← LinearMap.mem_range, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨Finsupp.single
    (pull (n + 1 + 1) (fold (n + 1) i) s) 1, ?_⟩
  rw [singularChainBoundary_single_succ, singularCoboundary_apply_eq_sum]

/-- **Reversal exchanges the two cap products**: capping a reversed simplex by back faces is the
reversal of capping the simplex by front faces, up to the sign `(-1) ^ (p q)`. -/
theorem capChain_reversalChain (p q n : ℕ) (hn : n = p + q) (α : singularCochain X ℤ q)
    (μ : singularChain X n) :
    capChain p q n α (reversalChain n μ) =
      (-1 : ℤ) ^ (p * q) • reversalChain p (frontCapChain q p n (reversal q α) μ) := by
  subst hn
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, smul_add, hf, hg]
  | single s k =>
    simp only [reversalChain, frontCapChain, capChain, reversal, Finsupp.linearCombination_single,
      Finsupp.smul_single, map_frontFace_pull_rev, map_backFace_pull_rev,
      smul_eq_mul, mul_one]
    rw [revSign_add]
    congr 1
    ring

/-- **The two cap products agree up to a boundary**: on a cocycle and a cycle, capping by back
faces is capping by front faces with the reversed cocycle, with the sign `(-1) ^ (p q)`, once the
latter is a cycle. -/
theorem exists_boundary_eq_capChain_sub_frontCap (p q n : ℕ) (hn : n + 1 = p + 1 + q)
    {α : singularCochain X ℤ q} (hα : singularCoboundary ℤ X ℤ q α = 0)
    {μ : singularChain X (n + 1)} (hμ : singularChainBoundary X (n + 1) μ = 0)
    (hf : singularChainBoundary X (p + 1) (frontCapChain q (p + 1) (n + 1) (reversal q α) μ) = 0) :
    ∃ w, singularChainBoundary X (p + 2) w = capChain (p + 1) q (n + 1) α μ -
      (-1 : ℤ) ^ ((p + 1) * q) • frontCapChain q (p + 1) (n + 1) (reversal q α) μ := by
  obtain ⟨v, hv⟩ := exists_boundary_eq_reversalChain_sub n μ hμ
  obtain ⟨a, ha⟩ := exists_singularChainBoundary_eq_capChain_sub_right (p + 1) q (n + 1) hn α hα
    ⟨v, hv⟩
  obtain ⟨b, hb⟩ := exists_boundary_eq_reversalChain_sub p _ hf
  refine ⟨(-1 : ℤ) ^ ((p + 1) * q) • b - a, ?_⟩
  rw [capChain_reversalChain (p + 1) q (n + 1) hn α μ] at ha
  rw [map_sub, map_zsmul, hb, ha, smul_sub, sub_sub_sub_cancel_left]

end AlgebraicTopology
