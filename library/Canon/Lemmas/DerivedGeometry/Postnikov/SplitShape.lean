import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasMembers
import Canon.Lemmas.DerivedGeometry.Postnikov.LocalPathFibreProduct
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitAugmentation
import Canon.Lemmas.InfinityCat.RigidCospan

/-!
# Rigidified squares of split extensions

The square of `T ⊕ N[j]` with `T` as terminal vertex is a rigidified cospan: its legs are the
discrete corners, both equivalent to `T`, with the base and `T`; its parts are `T ⊕ N[j]` and the
base, each with `T`. A left fibration local along the square is local along these legs, and its
relative fibres on the legs are contractible.

## Main definitions and results

* `DerivedGeometry.splitShape`: the rigidified cospan.
* `DerivedGeometry.isLocal_splitShape`: locality along its legs.
* `DerivedGeometry.isWeakEquivalence_evalTo_splitShape_left`,
  `DerivedGeometry.isWeakEquivalence_evalTo_splitShape_right`: the legs are contractible.
-/

universe u

open CategoryTheory Limits Opposite Simplicial InfinityCat
open SSet (leftFibrations)

noncomputable section

namespace DerivedGeometry

/-- A square with a terminal vertex added. -/
abbrev SquareOverShape : Type := WithTerminal (WithInitial WalkingCospan)

/-- The square with a terminal vertex is thin. -/
theorem isThin_squareOverShape : Quiver.IsThin SquareOverShape := fun a b => ⟨fun f g => by
  have h : ∀ x y : WithInitial WalkingCospan, ∀ p q : x ⟶ y, p = q := fun x y p q => by
    cases x <;> cases y
    · exact Subsingleton.elim (α := (_ : WalkingCospan) ⟶ _) p q
    · exact p.elim
    · rfl
    · rfl
  cases a <;> cases b
  · exact h _ _ f g
  · rfl
  · exact f.elim
  · rfl⟩

/-- The legs of the square with a terminal vertex. -/
def squareOverLegs : CospanLegs SquareOverShape where
  P := {WithTerminal.of (WithInitial.of WalkingCospan.left),
    WithTerminal.of (WithInitial.of WalkingCospan.one), WithTerminal.star}
  Q := {WithTerminal.of (WithInitial.of WalkingCospan.right),
    WithTerminal.of (WithInitial.of WalkingCospan.one), WithTerminal.star}
  left := WithTerminal.of (WithInitial.of WalkingCospan.left)
  right := WithTerminal.of (WithInitial.of WalkingCospan.right)
  mid := WithTerminal.of (WithInitial.of WalkingCospan.one)
  left_mem := Or.inl rfl
  right_mem := Or.inl rfl
  mid_mem := ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
  left_le := by
    rintro i (rfl | rfl | rfl)
    exacts [⟨𝟙 _⟩, ⟨WithTerminal.incl.map (WithInitial.incl.map WalkingCospan.Hom.inl)⟩,
      ⟨WithTerminal.starTerminal.from _⟩]
  right_le := by
    rintro i (rfl | rfl | rfl)
    exacts [⟨𝟙 _⟩, ⟨WithTerminal.incl.map (WithInitial.incl.map WalkingCospan.Hom.inr)⟩,
      ⟨WithTerminal.starTerminal.from _⟩]
  mid_le := by
    rintro i ⟨rfl | rfl | rfl, h⟩
    · rcases h with h | h | h <;> cases h
    · exact ⟨𝟙 _⟩
    · exact ⟨WithTerminal.starTerminal.from _⟩
  hom_to := by
    rintro i (rfl | rfl | rfl) j hj ⟨f⟩
    · rcases hj with rfl | rfl | rfl
      · exact nomatch (show WalkingCospan.left ⟶ WalkingCospan.right from f)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
  hom_from := by
    rintro i (rfl | rfl | rfl) j hj ⟨f⟩
    · rcases hj with rfl | rfl | rfl
      · exact nomatch (show WalkingCospan.right ⟶ WalkingCospan.left from f)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))

/-- The rigidified cospan of the square with a terminal vertex. -/
def splitShape : CospanShape SquareOverShape where
  toCospanLegs := squareOverLegs
  apex := WithTerminal.of WithInitial.star
  star := WithTerminal.star
  A := {WithTerminal.of WithInitial.star, WithTerminal.star}
  E := {WithTerminal.of (WithInitial.of WalkingCospan.one), WithTerminal.star}
  apex_le := by
    rintro (i | _)
    · exact ⟨WithTerminal.incl.map (WithInitial.starInitial.to i)⟩
    · exact ⟨WithTerminal.starTerminal.from _⟩
  star_mem := ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
  apex_mem_A := Or.inl rfl
  star_mem_A := Or.inr rfl
  mid_mem_E := Or.inl rfl
  star_mem_E := Or.inr rfl
  E_subset := by
    rintro i (rfl | rfl)
    exacts [⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩, ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩]

/-- The shape of the cospan, in that of its square. -/
def squareLegs : CospanLegs (WithInitial WalkingCospan) where
  P := {WithInitial.of WalkingCospan.left, WithInitial.of WalkingCospan.one}
  Q := {WithInitial.of WalkingCospan.right, WithInitial.of WalkingCospan.one}
  left := WithInitial.of WalkingCospan.left
  right := WithInitial.of WalkingCospan.right
  mid := WithInitial.of WalkingCospan.one
  left_mem := Or.inl rfl
  right_mem := Or.inl rfl
  mid_mem := ⟨Or.inr rfl, Or.inr rfl⟩
  left_le := by
    rintro i (rfl | rfl)
    exacts [⟨𝟙 _⟩, ⟨WithInitial.incl.map WalkingCospan.Hom.inl⟩]
  right_le := by
    rintro i (rfl | rfl)
    exacts [⟨𝟙 _⟩, ⟨WithInitial.incl.map WalkingCospan.Hom.inr⟩]
  mid_le := by
    rintro i ⟨rfl | rfl, h⟩
    · rcases h with h | h <;> cases h
    · exact ⟨𝟙 _⟩
  hom_to := by
    rintro i (rfl | rfl) j hj ⟨f⟩
    · rcases hj with rfl | rfl
      · exact nomatch (show WalkingCospan.left ⟶ WalkingCospan.right from f)
      · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Or.inr rfl)
  hom_from := by
    rintro i (rfl | rfl) j hj ⟨f⟩
    · rcases hj with rfl | rfl
      · exact nomatch (show WalkingCospan.right ⟶ WalkingCospan.left from f)
      · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Or.inr rfl)

variable {k : Type u} [CommRing k] [Algebra ℚ k] (T : Type u) [CommRing T] [Algebra k T]
  (N : Type u) [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
  [IsScalarTower k T N] (j : ℤ) {F : Over (animatedAlgebras k : SSet.{u + 1})}

/-- The terminal vertex lies over `T`. -/
theorem resolvedDiagram_splitSquareOver_star :
    (resolvedDiagram (splitSquareOver k T N j)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (AsSmall.up.obj splitShape.star)) =
        resolvedPoint (CommDGAlgCat.ofAlgebra k T) :=
  resolvedDiagram_app _ _

/-- **Locality along the square is locality along the legs.** -/
theorem isLocal_splitShape (hF : leftFibrations F.hom)
    (h : SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N j).squareCone) F) :
    splitShape.toCospanLegs.IsLocal (resolvedDiagram (splitSquareOver k T N j)) F := by
  have := isThin_squareOverShape
  have : Quiver.IsThin (WithInitial WalkingCospan) := fun a b => ⟨fun f g =>
    WithTerminal.incl.map_injective (Subsingleton.elim _ _)⟩
  have hd : smallMap (WithTerminal.incl (C := WithInitial WalkingCospan)) ≫
      resolvedDiagram (splitSquareOver k T N j) =
        resolvedDiagram (coneFunctor (splitSquareZero k T N j).squareCone) :=
    rfl
  refine CospanLegs.isLocal_of_functor squareLegs squareOverLegs WithTerminal.incl ?_ ?_ rfl rfl rfl
    (a := WithInitial.star) (fun i => ⟨WithInitial.starInitial.to i⟩)
    (fun i => splitShape.apex_le i) _ hF ?_
  · rintro i (rfl | rfl)
    exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
  · rintro i (rfl | rfl)
    exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
  · rw [hd]
    exact squareLegs.isLocal_of_isLocalAlong WithInitial.incl rfl rfl rfl _ hF h

/-- An arrow of a diagram of connective algebras bijective on homology gives an invertible edge. -/
theorem isInvertibleEdge_map_resolvedDiagram {J : Type} [SmallCategory J]
    (D : J ⥤ CommDGAlgCat.{u} k) {i i' : J} (g : i ⟶ i') (hi : ∀ n < 0, (D.obj i).obj.deg n = ⊥)
    (hi' : ∀ n < 0, (D.obj i').obj.deg n = ⊥) (hg : IsHomologyBijective (D.map g)) :
    InfinityCat.IsInvertibleEdge
      ((nerve.edgeMk ((AsSmall.up : J ⥤ AsSmall.{u + 1} J).map g)).map (resolvedDiagram D)) :=
  InfinityCat.isInvertibleEdge_of_edge_eq (f := resolutionEdge (D.map g))
    (resolvedDiagram_edge D g).symm (isInvertibleEdge_resolutionEdge hi hi' hg)

/-- A corner equivalent to `T` has an invertible edge to the terminal vertex. -/
theorem isInvertibleEdge_cornerAugment (l : WithInitial WalkingCospan)
    (hl : ∀ i < 0, ((coneFunctor (splitSquareZero k T N j).squareCone).obj l).obj.deg i = ⊥)
    (hq : IsHomologyBijective (cornerAugment k T N j l)) :
    InfinityCat.IsInvertibleEdge ((nerve.edgeMk ((AsSmall.up : SquareOverShape ⥤
      AsSmall.{u + 1} SquareOverShape).map (WithTerminal.starTerminal.from
        (WithTerminal.of l)))).map (resolvedDiagram (splitSquareOver k T N j))) := by
  have hT : ∀ i < 0, (CommDGAlgCat.ofAlgebra k T).obj.deg i = ⊥ := fun i hi =>
    (Submodule.eq_bot_iff _).2 fun a ha => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi.ne ha
  exact isInvertibleEdge_map_resolvedDiagram (splitSquareOver k T N j)
    (WithTerminal.starTerminal.from (WithTerminal.of l)) hl hT hq

/-- **The left leg has contractible relative fibres**: its corner is `T` up to equivalence. -/
theorem isWeakEquivalence_evalTo_splitShape_left (hF : leftFibrations F.hom) {j : ℤ}
    (hj : 0 ≤ j) :
    HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom
        (p := (objectSubcomplex.{u + 1} splitShape.P).ι ≫ resolvedDiagram (splitSquareOver k T N j))
        (v := objectVertex splitShape.star_mem.1)
        (resolvedDiagram_splitSquareOver_star T N j)) := by
  have := animatedAlgebras.quasicategory k
  have := isThin_squareOverShape
  exact splitShape.isWeakEquivalence_evalTo_of_hom
    (resolvedDiagram_splitSquareOver_star T N j) hF splitShape.star_mem.1
    squareOverLegs.left_mem squareOverLegs.left_le _
    (isInvertibleEdge_cornerAugment T N j (WithInitial.of WalkingCospan.left)
      ((splitSquareZero k T N j).cover_connective (squareZeroShift_connective k T N hj))
      (isHomologyBijective_cornerAugment k T N j).1)

/-- **The right leg has contractible relative fibres**: its corner is `T` up to equivalence. -/
theorem isWeakEquivalence_evalTo_splitShape_right (hF : leftFibrations F.hom) (j : ℤ) :
    HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom
        (p := (objectSubcomplex.{u + 1} splitShape.Q).ι ≫ resolvedDiagram (splitSquareOver k T N j))
        (v := objectVertex splitShape.star_mem.2)
        (resolvedDiagram_splitSquareOver_star T N j)) := by
  have := animatedAlgebras.quasicategory k
  have := isThin_squareOverShape
  exact splitShape.isWeakEquivalence_evalTo_of_hom
    (resolvedDiagram_splitSquareOver_star T N j) hF splitShape.star_mem.2
    squareOverLegs.right_mem squareOverLegs.right_le _
    (isInvertibleEdge_cornerAugment T N j (WithInitial.of WalkingCospan.right)
      (fun i hi => splitSquareZero_quotient_discrete k T N j i hi.ne)
      (isHomologyBijective_cornerAugment k T N j).2)

end DerivedGeometry

end
