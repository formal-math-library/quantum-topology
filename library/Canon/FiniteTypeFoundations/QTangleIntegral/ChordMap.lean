import Canon.Lemmas.FiniteTypeFoundations.QTangle.FourTerm
import Canon.Lemmas.StrandChord.TurnLine
import Canon.StrandChord.Algebra

/-!
# From chord diagrams to Jacobi diagrams on a skeleton

The four-term relation follows from STU and antisymmetry, so reading a chord diagram as a Jacobi
diagram without trivalent vertices gives a linear map from chord diagrams on strands to the space
of Jacobi diagrams on a skeleton with the same components, some of them closed into circles.

## Main definitions

* `FiniteTypeFoundations.chordsToJacobi`: this linear map.
* `FiniteTypeFoundations.completedChordsToJacobi`: its extension to formal series.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi

variable (R : Type*) [CommRing R] {X : Type} [DecidableEq X] (closed : X → Bool)

omit [DecidableEq X] in
theorem skeletonKinds_interval_or_circle (x : X) :
    skeletonKinds closed x = SiteKind.interval ∨ skeletonKinds closed x = SiteKind.circle := by
  cases h : closed x <;> simp [skeletonKinds, h]

/-- The map from chord diagrams on the strands `X` to Jacobi diagrams on the skeleton whose
component `x` is a circle for `closed x` and an interval otherwise: a chord diagram is read as
a Jacobi diagram without trivalent vertices, the strands running towards increasing height, and
those of the closed components joined end to end. -/
def chordsToJacobi : ChordAlgebra R X →ₗ[R] TangleSpace R (skeletonKinds closed) :=
  ChordAlgebra.liftLinear R (fun D => TangleSpace.of R (skeletonKinds closed) (chordTangle D))
    fun _ hT => of_chordTangle_fourTerm R _ (skeletonKinds_interval_or_circle closed) hT

theorem chordsToJacobi_of (D : StrandChord.Diagram X) :
    chordsToJacobi R closed (ChordAlgebra.of R X D) =
      TangleSpace.of R (skeletonKinds closed) (chordTangle D) :=
  ChordAlgebra.liftLinear_of R _ _ D

theorem degree_chordTangle (D : StrandChord.Diagram X) : (chordTangle D).degree = D.degree := by
  change (Fintype.card (Fin 0) + Fintype.card {z // z ∈ Raw.points D.chords}) / 2 = D.degree
  rw [Fintype.card_coe, Fintype.card_fin, D.card_points_eq_two_mul_degree]
  omega

theorem chordsToJacobi_mem_degreePart (d : ℕ) {a : ChordAlgebra R X}
    (ha : a ∈ ChordAlgebra.degreePart R X d) :
    chordsToJacobi R closed a ∈ TangleSpace.degreePart R (skeletonKinds closed) d := by
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨D, hD, rfl⟩ := h
    rw [chordsToJacobi_of]
    exact Submodule.subset_span ⟨_, (degree_chordTangle D).trans hD, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- The map from formal series of chord diagrams on the strands `X` to formal series of Jacobi
diagrams on the skeleton whose component `x` is a circle for `closed x` and an interval otherwise:
in every degree a chord diagram is read as the Jacobi diagram without trivalent vertices whose
legs follow each other along a component in the direction of increasing height, the strands of
the closed components being joined end to end.  The four-term relations hold in the target.

See more: cdm-vassiliev-book p.155
Convention: the source calls such diagrams tangle chord diagrams; a strand is an interval, so a circle is one cut open at the bottom of its strand; any commutative ring of coefficients. -/
def completedChordsToJacobi :
    CompletedChordAlgebra R X →ₗ[R]
      GradedCompletion.space (TangleSpace.degreePart R (skeletonKinds closed)) :=
  LinearMap.codRestrict _
    (LinearMap.pi fun d =>
      (chordsToJacobi R closed).comp (GradedCompletion.component (ChordAlgebra.degreePart R X) d))
    fun x d => chordsToJacobi_mem_degreePart R closed d (GradedCompletion.component_mem d x)

theorem completedChordsToJacobi_apply (x : CompletedChordAlgebra R X) (d : ℕ) :
    (completedChordsToJacobi R closed x).1 d =
      chordsToJacobi R closed (GradedCompletion.component (ChordAlgebra.degreePart R X) d x) :=
  rfl

end FiniteTypeFoundations

end
