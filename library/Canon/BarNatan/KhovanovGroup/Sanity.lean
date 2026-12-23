/-
Tests for the Khovanov homology groups of a link diagram.
-/
import Canon.BarNatan.KhovanovGroup
import Canon.BarNatan.GradedHomology.Sanity
import Canon.BarNatan.MovieHomology.Sanity

/-!
# Tests for the Khovanov homology groups

The groups do not depend on the orders of the crossings and of the states and are the sums of
their parts `H^{i,j}`.  A diagram of `n` disjoint closed curves has the `n`-th tensor power of
`V` in degree `0` and nothing else: the empty diagram has the integers, the circle a free group
of rank two, as for the planar codes.  The groups live in the degrees from `-n₋` to `n₊`: for
the positive Hopf diagram there is homology in the degrees `0` and `2` and none beyond, for the
negative one in the degrees `-2` and `0` and none beyond.  The first Reidemeister move that
removes the curl closed up to a circle keeps the groups.
-/

namespace BarNatan

namespace KhovanovGroupSanity

open CategoryTheory KhovanovHomologySanity MovieHomologySanity

/-- **The parts are the groups `H^{i,j}`** inside the homology of the complex. -/
theorem part_khovanovHomology (D : OrientedTangleDiagram []) (lo : LinearOrder D.Crossing)
    (so : LinearOrder D.State) (i j : ℤ) :
    (khovanovHomology D lo so i).part j = khovanovHomologyPart D lo so i j ∧
      DirectSum.IsInternal (khovanovHomology D lo so i).part :=
  ⟨rfl, (khovanovHomology D lo so i).isInternal⟩

/-- **The orders of the crossings and of the states are harmless.** -/
theorem nonempty_khovanovHomology_linearEquiv (D : OrientedTangleDiagram [])
    (lo lo' : LinearOrder D.Crossing) (so so' : LinearOrder D.State) (i : ℤ) :
    ∃ e : (khovanovHomology D lo so i).carrier ≃ₗ[ℤ]
        (khovanovHomology D lo' so' i).carrier,
      ∀ j : ℤ, ((khovanovHomology D lo so i).part j).map (e : _ →ₗ[ℤ] _) =
        (khovanovHomology D lo' so' i).part j :=
  GradedHomologySanity.exists_linearEquiv_map_khovanovHomologyPart D lo lo' so so' i

/-- **Diagrams without crossings.**  For `n` closed curves there is the free group on the sets
of curves in degree `0` and nothing in the other degrees. -/
theorem khovanovHomology_of_crossingless (T : OrientedTangleDiagram [])
    (hT : T.numCrossings = 0) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    Nonempty ((khovanovHomology T lo so 0).carrier ≃ₗ[ℤ] (Finset (Fin T.arcs.loops) → ℤ)) ∧
      ∀ i : ℤ, i ≠ 0 → Limits.IsZero ((khovanovHomology T lo so i).carrier) := by
  obtain ⟨e, -⟩ :=
    GradedHomologySanity.exists_linearEquiv_khovanovHomologyPart_of_crossingless T hT lo so
  exact ⟨⟨e⟩, fun i hi => isZero_homology_of_crossingless _ hT lo so i hi⟩

/-- **The empty diagram and the circle**, against the Khovanov homology of the planar codes:
the integers, and the sum of the groups in the second degrees `1` and `-1`. -/
theorem khovanovHomology_empty_circle :
    (∀ (lo : LinearOrder (unlink 0).Crossing) (so : LinearOrder (unlink 0).State)
        (o : (Diagram.Example.unlink 0).Orientation),
      Nonempty ((khovanovHomology (unlink 0) lo so 0).carrier ≃ₗ[ℤ] ℤ) ∧
        Nonempty ((khovanovHomology (unlink 0) lo so 0).carrier ≃ₗ[ℤ]
          KhovanovB.homology ℤ (Diagram.Example.unlink 0) o 0 0)) ∧
    ∀ (lo : LinearOrder (unlink 1).Crossing) (so : LinearOrder (unlink 1).State)
        (o : Diagram.Example.unknot.Orientation),
      Nonempty ((khovanovHomology (unlink 1) lo so 0).carrier ≃ₗ[ℤ]
        (KhovanovB.homology ℤ Diagram.Example.unknot o 0 1 ×
          KhovanovB.homology ℤ Diagram.Example.unknot o 0 (-1))) := by
  refine ⟨fun lo so o => ?_, fun lo so o => ?_⟩
  · obtain ⟨⟨e⟩, -⟩ := khovanovHomology_of_crossingless (unlink 0) rfl lo so
    obtain ⟨⟨e'⟩, -⟩ := KhovanovB.HomologySanity.homology_empty ℤ o
    exact ⟨⟨e.trans (LinearEquiv.funUnique (Finset (Fin 0)) ℤ ℤ)⟩,
      ⟨e.trans ((LinearEquiv.funUnique (Finset (Fin 0)) ℤ ℤ).trans e'.symm)⟩⟩
  · obtain ⟨⟨e⟩, -⟩ := khovanovHomology_of_crossingless (unlink 1) rfl lo so
    obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := KhovanovB.HomologySanity.homology_unknot ℤ o
    exact ⟨e.trans (((LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFinOfCardEq
      (show Fintype.card (Finset (Fin 1)) = 2 from rfl)).symm)).trans
        ((LinearEquiv.piFinTwo ℤ fun _ : Fin 2 => ℤ).trans (e₁.symm.prodCongr e₂.symm)))⟩

/-- **The range of the homological degree**: from minus the number of negative crossings to the
number of positive crossings. -/
theorem isZero_khovanovHomology (D : OrientedTangleDiagram []) (lo : LinearOrder D.Crossing)
    (so : LinearOrder D.State) (i : ℤ)
    (hi : i < -(D.numNegative : ℤ) ∨ (D.numPositive : ℤ) < i) :
    Limits.IsZero ((khovanovHomology D lo so i).carrier) := by
  have hr : i < -(D.numNegative : ℤ) ∨
      (Fintype.card D.Crossing : ℤ) - D.numNegative < i := by
    rw [D.card_crossing_eq]
    push_cast
    omega
  have := isEmpty_toKob_khovanovBracket_X D lo so i hr
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    ((Mat_.lift (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier)).map_isZero
      (@isZero_of_isEmpty _ _ _ _ this))

/-- **The Hopf link**: homology in the degrees `0` and `2` for positive crossings, in the
degrees `-2` and `0` for negative ones, and none above and below these. -/
theorem khovanovHomology_hopfLink :
    (∀ (lo : LinearOrder (hopfLink true).Crossing) (so : LinearOrder (hopfLink true).State),
      ¬ Limits.IsZero ((khovanovHomology (hopfLink true) lo so 2).carrier) ∧
        ¬ Limits.IsZero ((khovanovHomology (hopfLink true) lo so 0).carrier) ∧
        ∀ i : ℤ, i < 0 ∨ 2 < i →
          Limits.IsZero (khovanovHomology (hopfLink true) lo so i).carrier) ∧
    ∀ (lo : LinearOrder (hopfLink false).Crossing) (so : LinearOrder (hopfLink false).State),
      ¬ Limits.IsZero ((khovanovHomology (hopfLink false) lo so (-2)).carrier) ∧
        ¬ Limits.IsZero ((khovanovHomology (hopfLink false) lo so 0).carrier) ∧
        ∀ i : ℤ, i < -2 ∨ 0 < i →
          Limits.IsZero (khovanovHomology (hopfLink false) lo so i).carrier := by
  have key : ∀ (D : OrientedTangleDiagram []) (lo : LinearOrder D.Crossing)
      (so : LinearOrder D.State) (i j : ℤ), khovanovHomologyPart D lo so i j ≠ ⊥ →
        ¬ Limits.IsZero ((khovanovHomology D lo so i).carrier) := by
    intro D lo so i j h h0
    have : Subsingleton (khovanovHomology D lo so i).carrier :=
      ModuleCat.subsingleton_of_isZero h0
    exact h (Subsingleton.elim (α := Submodule ℤ ((khovanovHomology D lo so i).carrier)) _ _)
  refine ⟨fun lo so => ⟨key _ lo so 2 6
      (GradedHomologySanity.khovanovHomologyPart_hopfLink_true_top lo so).1,
      key _ lo so 0 0 (GradedHomologySanity.khovanovHomologyPart_hopfLink_true_bottom lo so).1,
      fun i hi => isZero_khovanovHomology _ lo so i ?_⟩,
    fun lo so => ⟨key _ lo so (-2) (-6)
      (GradedHomologySanity.khovanovHomologyPart_hopfLink_false_bottom lo so).1,
      key _ lo so 0 0 (GradedHomologySanity.khovanovHomologyPart_hopfLink_false_top lo so).1,
      fun i hi => isZero_khovanovHomology _ lo so i ?_⟩⟩
  · rw [hopfLink_numPositive.1, hopfLink_numPositive.2.1]
    omega
  · rw [hopfLink_numPositive.2.2.1, hopfLink_numPositive.2.2.2]
    omega

/-- **The second grading of the Hopf links**: the top degree `6` in homological degree `2` for
positive crossings, the bottom degree `-6` in degree `-2` for negative ones. -/
theorem part_khovanovHomology_hopfLink :
    (∀ (lo : LinearOrder (hopfLink true).Crossing) (so : LinearOrder (hopfLink true).State),
      (khovanovHomology (hopfLink true) lo so 2).part 6 ≠ ⊥ ∧
        ∀ j : ℤ, 6 < j → (khovanovHomology (hopfLink true) lo so 2).part j = ⊥) ∧
    ∀ (lo : LinearOrder (hopfLink false).Crossing) (so : LinearOrder (hopfLink false).State),
      (khovanovHomology (hopfLink false) lo so (-2)).part (-6) ≠ ⊥ ∧
        ∀ j : ℤ, j < -6 → (khovanovHomology (hopfLink false) lo so (-2)).part j = ⊥ :=
  ⟨GradedHomologySanity.khovanovHomologyPart_hopfLink_true_top,
    GradedHomologySanity.khovanovHomologyPart_hopfLink_false_bottom⟩

/-- **The second grading of the Hopf links in the homological degree `0`**: the degree `0` is
the bottom one for positive crossings and the top one for negative ones.  With the values in
homological degree `2` and `-2` this fixes the shift of the second grading. -/
theorem part_zero_khovanovHomology_hopfLink :
    (∀ (lo : LinearOrder (hopfLink true).Crossing) (so : LinearOrder (hopfLink true).State),
      (khovanovHomology (hopfLink true) lo so 0).part 0 ≠ ⊥ ∧
        ∀ j : ℤ, j < 0 → (khovanovHomology (hopfLink true) lo so 0).part j = ⊥) ∧
    ∀ (lo : LinearOrder (hopfLink false).Crossing) (so : LinearOrder (hopfLink false).State),
      (khovanovHomology (hopfLink false) lo so 0).part 0 ≠ ⊥ ∧
        ∀ j : ℤ, 0 < j → (khovanovHomology (hopfLink false) lo so 0).part j = ⊥ :=
  ⟨GradedHomologySanity.khovanovHomologyPart_hopfLink_true_bottom,
    GradedHomologySanity.khovanovHomologyPart_hopfLink_false_top⟩

/-- **The bigraded groups of the empty diagram and the circle** are those of the planar
codes. -/
theorem nonempty_part_khovanovHomology_linearEquiv_khovanov (i j : ℤ) :
    (∀ (lo : LinearOrder (unlink 0).Crossing) (so : LinearOrder (unlink 0).State)
        (o : (Diagram.Example.unlink 0).Orientation),
        Nonempty ((khovanovHomology (unlink 0) lo so i).part j ≃ₗ[ℤ]
          KhovanovB.homology ℤ (Diagram.Example.unlink 0) o i j)) ∧
      ∀ (lo : LinearOrder (unlink 1).Crossing) (so : LinearOrder (unlink 1).State)
        (o : Diagram.Example.unknot.Orientation),
        Nonempty ((khovanovHomology (unlink 1) lo so i).part j ≃ₗ[ℤ]
          KhovanovB.homology ℤ Diagram.Example.unknot o i j) :=
  GradedHomologySanity.nonempty_khovanovHomologyPart_linearEquiv_khovanov i j

/-- **The first Reidemeister move keeps the groups**, and the map of the movie is a map of
these groups: the curl closed up to a circle. -/
theorem khovanovHomology_uncurl
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (b a : Bool) (r : ℤ) :
    Nonempty
      ((khovanovHomology (MovieSanity.loopKink b a).frame Fin.instLinearOrder (so _) r).carrier ≅
        (khovanovHomology (MovieSanity.loopStrand a).frame Fin.instLinearOrder (so _) r).carrier) :=
  have := (homologyMap_uncurl (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so b a).1 r
  ⟨@asIso _ _ _ _ _ this⟩

end KhovanovGroupSanity

end BarNatan
