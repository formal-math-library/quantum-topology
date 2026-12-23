import Canon.Braid.Pure
import Canon.ChordDiagram.DrinfeldKohno
import Canon.GroupTheory.LowerCentralGraded

/-!
# Kohno's theorem on the lower central series of the pure braid group

The rational graded Lie algebra of the lower central series of the pure braid group is the
Drinfeld–Kohno Lie algebra.
-/

namespace Braid.PureBraidGroup

open ChordDiagram Group

/-- **Kohno's theorem on the rational associated graded Lie algebra of the pure braid group.**
The braids `A_ij`, `i < j`, generate the pure braid group `P_n`, and there is an isomorphism of
Lie algebras over `ℚ` from the Drinfeld–Kohno Lie algebra `t_n` to
`gr(P_n) ⊗ ℚ = ⊕_{k ≥ 1} (Γ_k / Γ_{k+1}) ⊗ ℚ` that carries the part of degree `k` onto the part
of degree `k` and sends every `t_ij`, `i < j`, to the class of `A_ij` in degree one.

Catalogue: qt-thm-w-kohno-s-theorem-on-the-rational-associated-grade
First proved or stated (we believe): Kohno (1985), Série de Poincaré–Koszul associée aux groupes de tresses pures [isomorphism]; Artin (1947), Theory of braids [generation of P_n by the A_ij].
See more: cdm-vassiliev-book p.361 -/
theorem exists_lieEquiv_lowerCentralGraded (n : ℕ) :
    Subgroup.closure {g : BraidGroup n | ∃ i j : Fin n, i < j ∧ g = A i j} = PureBraidGroup n ∧
    ∃ e : DrinfeldKohnoLieAlgebra ℚ n ≃ₗ⁅ℚ⁆ LowerCentralGraded ℚ (PureBraidGroup n),
      (∀ k : ℕ+, (DrinfeldKohnoLieAlgebra.gradedPart ℚ n k).map e.toLieHom.toLinearMap =
        LowerCentralGraded.degreePart ℚ (PureBraidGroup n) k) ∧
      ∀ (i j : Fin n) (hij : i < j), ∃ hA : A i j ∈ PureBraidGroup n,
        e (DrinfeldKohnoLieAlgebra.gen ℚ i j hij.ne) =
          LowerCentralGraded.classOf ℚ 1 (⟨A i j, hA⟩ : PureBraidGroup n)
            (Subgroup.mem_top (⟨A i j, hA⟩ : PureBraidGroup n)) :=
  sorry

end Braid.PureBraidGroup
