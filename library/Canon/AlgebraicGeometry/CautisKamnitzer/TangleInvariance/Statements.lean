/-
Invariance of the Cautis–Kamnitzer kernel of a tangle: the statement.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.TangleKernel
import Canon.StatementNotions.KernelProduct

/-!
# The kernel of a tangle is an invariant and respects composition

Isotopic oriented tangle diagrams have isomorphic kernels, and the kernel of a diagram placed
below another is the convolution of their kernels.
-/

open CategoryTheory FurtherTheory EquivariantSheaf

namespace CautisKamnitzer

/-- **Theorem (Cautis–Kamnitzer).** In the bounded derived category of equivariant coherent sheaves
on `Y_m × Y_n`, isotopic oriented tangle diagrams have isomorphic kernels, so the class of the
kernel is an invariant of the oriented tangle; and if `T` is placed below `T'` along equal
directions, the kernel of the composite is the convolution of the kernel of `T` with that of `T'`,
the latter applied first.  The torus acts by `t ^ (-2 i)` on the `i`-th vectors of both blocks.

Catalogue: qt-thm-w-tangle-invariance-and-functoriality-of-the-cauti
Convention: all `Y_k` sit in one space with blocks of length `N`, at least the widths.
First proved or stated (we believe): Cautis–Kamnitzer (2007), Knot homology via derived categories of coherent sheaves I. -/
theorem tangleKernel_isotopyInvariant_stack (N : ℕ) :
    (∀ (u v : List Bool) (D D' : TangleDiagram u v) (hD : D.width ≤ N) (hD' : D'.width ≤ N),
      D.Isotopic D' →
        Nonempty (TangleKernel.tangleKernel 1 ![-2, -2] D hD ≅
          TangleKernel.tangleKernel 1 ![-2, -2] D' hD')) ∧
    ∀ (u m v : List Bool) (T : TangleDiagram u m) (T' : TangleDiagram m v)
      (hT : T.width ≤ N) (hT' : T'.width ≤ N) (h : (T.stack T').width ≤ N),
      Nonempty (TangleKernel.tangleKernel 1 ![-2, -2] (T.stack T') h ≅
        TangleKernel.tangleKernel 1 ![-2, -2] T hT * TangleKernel.tangleKernel 1 ![-2, -2] T' hT') :=
  sorry

end CautisKamnitzer
