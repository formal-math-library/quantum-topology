/-
Plamenevskaya's cycle in the Khovanov complex of a closed braid: statements.
-/
import Canon.Braid.Basic
import Canon.Diagram.Presents
import Canon.Khovanov.CycleClass
import Canon.Khovanov.LinkCohomology
import Canon.Khovanov.Plamenevskaya
import Canon.Knot.Transverse
import Canon.Knot.Transverse.BraidAxis

/-!
# Plamenevskaya's element of a closed braid

* The oriented resolution of a closed braid with `x` on every circle is a cycle of the Khovanov
  complex over `ℤ`.
* Its bidegree is `(0, sl)` for the self-linking number `sl` of the transverse link of the braid.
-/

open scoped Manifold

namespace KhovanovB

/-- **Plamenevskaya's element is a Khovanov cycle.**  Let `n ≥ 1` and let `w` be a word in the
Artin generators of the braid group on `n` strands and their inverses.  In the diagram of the
closure of `w`, oriented along the braid, the oriented resolution consists of `n` circles, and
the element `ψ̃` that labels all of them by `x` satisfies `d ψ̃ = 0`.  It is homogeneous, so it
has a class in a group `H^{i,j}` of the diagram; and for every oriented link `L` of which the
diagram is a diagram, these groups are the Khovanov groups of `L`, up to isomorphism.

Catalogue: qt-thm-w-the-plamenevskaya-element-of-a-closed-braid-is-a
First proved or stated (we believe): Plamenevskaya (2006), Transverse knots and Khovanov homology; Khovanov (2000), A categorification of the Jones polynomial (invariance of Khovanov homology). -/
theorem differential_plamenevskayaChain_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) :
    differential ℤ (Braid.closureDiagram w) (plamenevskayaChain ℤ w) = 0 ∧
      (Braid.closureDiagram w).numCircles
        ((Braid.closureDiagram w).seifertResolution (Braid.closureOrientation w)) = n ∧
      (∃ i j : ℤ, plamenevskayaChain ℤ w ∈
        shiftedCycles ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) i j) ∧
      ∀ (k : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
        (Braid.closureDiagram w).IsDiagramOf (Braid.closureOrientation w) L →
          ∀ i j : ℤ, Nonempty
            (homology ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) i j ≃+
              L.khovanovCohomology i j) :=
  sorry

/-- **The bidegree of Plamenevskaya's class.**  Let `n ≥ 1`, let `w` be a braid word on `n`
strands and `w(β) = n₊ - n₋` the writhe of its closure diagram.  The element `ψ̃` is a cycle of
homological degree `0` and quantum degree `w(β) - n`.  If a transverse link `L` is transversely
isotopic to a transverse closed braid representing the braid of `w`, then the self-linking number
of `L` is `w(β) - n`, the diagram is a diagram of `L`, and the class of `ψ̃` lies in the group
`H^{0, sl(L)}`, which is that Khovanov group of `L` up to isomorphism.

Catalogue: qt-thm-w-bigrading-of-plamenevskaya-s-transverse-class
Convention: transverse links are read in `ℝ³` with `ker (dz + x dy - y dx)`, which is `(S³, ξ_std)` without a point; `n₊`, `n₋` are counted with the orientation of the braid.
First proved or stated (we believe): Plamenevskaya (2006), Transverse knots and Khovanov homology; Bennequin (1983), Entrelacements et équations de Pfaff (self-linking formula). -/
theorem plamenevskayaChain_mem_shiftedCycles_selfLinking {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) :
    plamenevskayaChain ℤ w ∈ shiftedCycles ℤ (Braid.closureDiagram w) (Braid.closureOrientation w)
        0 ((Braid.closureDiagram w).writhe (Braid.closureOrientation w) - n) ∧
      ∀ (k : ℕ) (L X : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k), L.IsTransverse → X.IsTransverse →
        X.RepresentsBraid (Braid.BraidGroup.mk n (FreeGroup.mk w)) → L.TransverselyIsotopic X →
          L.IsTransverseSelfLinkingNumber
              ((Braid.closureDiagram w).writhe (Braid.closureOrientation w) - n) ∧
            (Braid.closureDiagram w).IsDiagramOf (Braid.closureOrientation w) L ∧
            ∀ z : ℤ, L.IsTransverseSelfLinkingNumber z →
              plamenevskayaChain ℤ w ∈
                  shiftedCycles ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 z ∧
                Nonempty (homology ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 z ≃+
                  L.khovanovCohomology 0 z) :=
  sorry

end KhovanovB
