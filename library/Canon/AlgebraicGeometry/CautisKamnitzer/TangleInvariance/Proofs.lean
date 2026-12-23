/-
Invariance of the Cautis–Kamnitzer kernel of a tangle: the proof.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.TangleInvariance.Statements
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.TangleKernelModules

/-!
# The kernel of a tangle is an invariant and respects composition: the proof

The relations between elementary tangles hold for the classes of elementary kernels in large
ambient spaces, so isotopic diagrams have isomorphic kernels there, and these isomorphisms pass to
every space that holds all lines of the diagrams.  A stack of diagrams goes to the convolution
because convolution is associative and unital.

## Main results

* `CautisKamnitzer.tangleKernel_isotopyInvariant_stack_proved`
-/

open KernelCalculus

open CategoryTheory FurtherTheory EquivariantSheaf

namespace CautisKamnitzer

/-- **Theorem (Cautis–Kamnitzer).** The kernel of a tangle diagram is an invariant of isotopy and
takes stacking to convolution.

Route: the list of relations of tangles is `Evaluation.evaluate_eq_of_isotopic`, and
`eventualKernelRelations` checks each one on kernels.  Zigzag:
`nonempty_cupKernel_conv_capKernel`.  Heights: `nonempty_capKernel_capKernel` and its three
companions for cups, `nonempty_crossingKernel_capKernel_right`, its three companions, and
`nonempty_crossingKernel_crossingKernel_right`.  Pitchforks: `nonempty_crossingKernel_pitchfork`.
First move: the kink `nonempty_crossingKernel_conv_capKernel_iso`, whence the curls
`nonempty_crossingKernel_curl` by a pitchfork and a zigzag.  Second move:
`nonempty_crossingKernel_reidemeisterTwo`; third move: `nonempty_crossingKernel_reidemeisterThree`.
Departures: the first move needs no triangle for a cup after its cap; the other two use extensions
by the diagonal and no spherical twists, adjoints or duals; a composite of crossings side by side
follows from conjugation, not from its locus; the relations are shown in large ambient spaces and
carried down by `CautisKamnitzer.nonempty_transport_tangleKernel`; they are shown for one sign of
the torus action and carried to the other by the inversion of the torus,
`nonempty_transport_toModules_tangleKernel_iso`; and they are shown for complexes of modules, among
which the kernels lie fully faithfully, `nonempty_toModules_tangleKernel_iso`.  Composition:
`convolveAssocIso` and `StatementNotions.CautisKamnitzer.nonempty_convolve_diagonalKernel_iso`. -/
theorem tangleKernel_isotopyInvariant_stack_proved (N : ℕ) :
    (∀ (u v : List Bool) (D D' : TangleDiagram u v) (hD : D.width ≤ N) (hD' : D'.width ≤ N),
      D.Isotopic D' →
        Nonempty (TangleKernel.tangleKernel 1 ![-2, -2] D hD ≅
          TangleKernel.tangleKernel 1 ![-2, -2] D' hD')) ∧
    ∀ (u m v : List Bool) (T : TangleDiagram u m) (T' : TangleDiagram m v)
      (hT : T.width ≤ N) (hT' : T'.width ≤ N) (h : (T.stack T').width ≤ N),
      Nonempty (TangleKernel.tangleKernel 1 ![-2, -2] (T.stack T') h ≅
        TangleKernel.tangleKernel 1 ![-2, -2] T hT * TangleKernel.tangleKernel 1
          ![-2, -2] T' hT') :=
  ⟨fun _ _ _ _ hD hD' h => StatementNotions.CautisKamnitzer.nonempty_tangleKernel_iso_of_isotopic
      (.inr rfl) ![-2, -2] h hD hD',
    fun _ _ _ => StatementNotions.CautisKamnitzer.nonempty_tangleKernel_stack_iso⟩

end CautisKamnitzer
