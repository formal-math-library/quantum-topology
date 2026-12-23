/-
Tests for disjoint unions of open-closed cobordisms.
-/
import Canon.Bordism.OpenClosed.Cylinder
import Canon.Bordism.OpenClosed.DisjointUnion
import Canon.Bordism.OpenClosed.Generators.Sanity
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.OpenClosedBordism.DisjointUnion
import Canon.Lemmas.OpenClosedBordism.TensorLaws
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.OpenClosedBordism.GlueEuler

/-!
# Tests for disjoint unions

The ends of a disjoint union are those of the summands, no component meets both summands, the
cylinder over a disjoint union is the disjoint union of the cylinders, and equivalences add.
Both inclusions preserve orientation, the free boundaries add, and the union is associative,
symmetric and has the empty cobordism as unit.  Two discs, and a disc with a half disc, are
examples.
-/

noncomputable section

namespace OpenClosedBordism.DisjointUnionSanity

open scoped Manifold ContDiff
open Set Manifold

variable {X Y X' Y' : CompactOrientedCurve} (W : OpenClosedBordism X Y)
  (W' : OpenClosedBordism X' Y')

theorem inEnd_sum_inl (x : X.carrier) :
    (W.sum W').inEnd (Sum.inl x) = Sum.inl (W.inEnd x) := rfl

theorem inEnd_sum_inr (x : X'.carrier) :
    (W.sum W').inEnd (Sum.inr x) = Sum.inr (W'.inEnd x) := rfl

theorem outEnd_sum_inl (y : Y.carrier) :
    (W.sum W').outEnd (Sum.inl y) = Sum.inl (W.outEnd y) := rfl

theorem outEnd_sum_inr (y : Y'.carrier) :
    (W.sum W').outEnd (Sum.inr y) = Sum.inr (W'.outEnd y) := rfl

theorem not_joined_summands (x : X.carrier) (y : Y'.carrier) :
    ¬ Joined ((W.sum W').inEnd (Sum.inl x)) ((W.sum W').outEnd (Sum.inr y)) := by
  rintro ⟨γ⟩
  have hc : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have hcl : IsClopen (range (Sum.inl : W.carrier → W.carrier ⊕ W'.carrier)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  obtain ⟨_, he⟩ := hc.subset_isClopen hcl ⟨_, ⟨0, γ.source⟩, _, rfl⟩ ⟨1, γ.target⟩
  exact Sum.inl_ne_inr he

theorem joined_summand {x : X.carrier} {y : Y.carrier} (h : Joined (W.inEnd x) (W.outEnd y)) :
    Joined ((W.sum W').inEnd (Sum.inl x)) ((W.sum W').outEnd (Sum.inl y)) :=
  ⟨h.somePath.map continuous_inl⟩

/-- The first summand sits on the first ends, also when the four ends agree. -/
theorem joined_first_summand {X : CompactOrientedCurve} (W W' : OpenClosedBordism X X)
    (x y : X.carrier) (h : Joined (W.inEnd x) (W.outEnd y)) :
    Joined ((W.sum W').inEnd (Sum.inl x)) ((W.sum W').outEnd (Sum.inl y)) :=
  joined_summand W W' h

theorem isEmpty_sum [IsEmpty W.carrier] [IsEmpty W'.carrier] : IsEmpty (W.sum W').carrier :=
  inferInstanceAs (IsEmpty (W.carrier ⊕ W'.carrier))

theorem sum_cylinder_equiv (A B : CompactOrientedCurve) :
    ((cylinder A).sum (cylinder B)).Equiv (cylinder (A.sum B)) :=
  cylinder_sum_equiv A B

theorem equiv_sum {V : OpenClosedBordism X Y} {V' : OpenClosedBordism X' Y'}
    (h : W.Equiv V) (h' : W'.Equiv V') : (W.sum W').Equiv (V.sum V') :=
  Equiv.sum h h'

theorem preserves_inclusions :
    W.orientation.Preserves (W.sum W').orientation (Sum.inl : W.carrier → W.carrier ⊕ W'.carrier) ∧
      W'.orientation.Preserves (W.sum W').orientation
        (Sum.inr : W'.carrier → W.carrier ⊕ W'.carrier) :=
  ⟨Manifold.Orientation.preserves_inl _ _, Manifold.Orientation.preserves_inr _ _⟩

theorem freeBoundary_sum :
    (W.sum W').freeBoundary = Sum.inl '' W.freeBoundary ∪ Sum.inr '' W'.freeBoundary := by
  have hb : quarterPlane.boundary (W.sum W').carrier =
      Sum.inl '' quarterPlane.boundary W.carrier ∪ Sum.inr '' quarterPlane.boundary W'.carrier :=
    ModelWithCorners.boundary_disjointUnion
  have hx : (𝓡∂ 1).interior (X.sum X').carrier =
      Sum.inl '' (𝓡∂ 1).interior X.carrier ∪ Sum.inr '' (𝓡∂ 1).interior X'.carrier :=
    ModelWithCorners.interior_disjointUnion
  have hy : (𝓡∂ 1).interior (Y.sum Y').carrier =
      Sum.inl '' (𝓡∂ 1).interior Y.carrier ∪ Sum.inr '' (𝓡∂ 1).interior Y'.carrier :=
    ModelWithCorners.interior_disjointUnion
  have hi : (W.sum W').inEnd '' (𝓡∂ 1).interior (X.sum X').carrier =
      Sum.inl '' (W.inEnd '' (𝓡∂ 1).interior X.carrier) ∪
        Sum.inr '' (W'.inEnd '' (𝓡∂ 1).interior X'.carrier) := by
    rw [hx]
    ext v
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, rfl⟩
      · exact Or.inl ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
      · exact ⟨_, Or.inl ⟨x, hx, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨x, hx, rfl⟩, rfl⟩
  have ho : (W.sum W').outEnd '' (𝓡∂ 1).interior (Y.sum Y').carrier =
      Sum.inl '' (W.outEnd '' (𝓡∂ 1).interior Y.carrier) ∪
        Sum.inr '' (W'.outEnd '' (𝓡∂ 1).interior Y'.carrier) := by
    rw [hy]
    ext v
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, rfl⟩
      · exact Or.inl ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
      · exact ⟨_, Or.inl ⟨x, hx, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨x, hx, rfl⟩, rfl⟩
  have key : ∀ (A C E : Set W.carrier) (B D F : Set W'.carrier),
      (Sum.inl '' A ∪ Sum.inr '' B) \ ((Sum.inl '' C ∪ Sum.inr '' D) ∪
          (Sum.inl '' E ∪ Sum.inr '' F)) =
        Sum.inl '' (A \ (C ∪ E)) ∪ Sum.inr '' (B \ (D ∪ F)) := fun A C E B D F => by
    ext (a | b) <;> simp
  unfold freeBoundary
  rw [hb, hi, ho]
  exact key _ _ _ _ _ _

theorem sum_assoc {A B : CompactOrientedCurve} (W'' : OpenClosedBordism A B) :
    (((W.sum W').sum W'').relabelOut (CompactOrientedCurve.sumAssoc Y Y' B)
        (CompactOrientedCurve.preserves_sumAssoc Y Y' B)).Equiv
      ((W.sum (W'.sum W'')).relabelIn (CompactOrientedCurve.sumAssoc X X' A)
        (CompactOrientedCurve.preserves_sumAssoc X X' A)) :=
  sum_assoc_equiv W W' W''

theorem sum_comm :
    ((W.sum W').relabelOut (CompactOrientedCurve.sumComm Y Y')
        (CompactOrientedCurve.preserves_sumComm Y Y')).Equiv
      ((W'.sum W).relabelIn (CompactOrientedCurve.sumComm X X')
        (CompactOrientedCurve.preserves_sumComm X X')) :=
  sum_comm_equiv W W'

theorem sum_unit :
    ((W.sum (cylinder CompactOrientedCurve.empty)).relabelOut (CompactOrientedCurve.sumEmpty Y)
        (CompactOrientedCurve.preserves_sumEmpty Y)).Equiv
      (W.relabelIn (CompactOrientedCurve.sumEmpty X)
        (CompactOrientedCurve.preserves_sumEmpty X)) :=
  haveI : IsEmpty (cylinder CompactOrientedCurve.empty).carrier :=
    ⟨fun p => isEmptyElim p.2⟩
  sum_empty_equiv W (cylinder CompactOrientedCurve.empty)

/-- The union of reversed cobordisms is the reversed union. -/
theorem reverse_sum (W : OpenClosedBordism X Y) (W' : OpenClosedBordism X' Y') :
    (W.sum W').reverse.Equiv (W.reverse.sum W'.reverse) := by
  refine ⟨Diffeomorph.refl _ _ _, ?_, fun y => ?_, fun x => ?_⟩
  · have e : -(W.orientation.sum W'.orientation) = (-W.orientation).sum (-W'.orientation) := by
      apply Manifold.Orientation.ext
      rintro (w | w) <;> rfl
    show (-(W.orientation.sum W'.orientation)).Preserves
      ((-W.orientation).sum (-W'.orientation)) _
    rw [e]
    exact Manifold.Orientation.preserves_diffeomorph_refl _
  · rcases y with y | y <;> rfl
  · rcases x with x | x <;> rfl

/-- The union is the only cobordism into which the two summands include with their orientations
and ends. -/
theorem equiv_sum_of_inclusions {V : OpenClosedBordism (X.sum X') (Y.sum Y')}
    {W : OpenClosedBordism X Y} {W' : OpenClosedBordism X' Y'}
    {j : W.carrier → V.carrier} {j' : W'.carrier → V.carrier}
    (hj : IsLocalDiffeomorph quarterPlane quarterPlane ∞ j)
    (hj' : IsLocalDiffeomorph quarterPlane quarterPlane ∞ j')
    (hb : Function.Bijective (Sum.elim j j'))
    (ho : W.orientation.Preserves V.orientation j) (ho' : W'.orientation.Preserves V.orientation j')
    (hi : ∀ x, j (W.inEnd x) = V.inEnd (Sum.inl x)) (hi' : ∀ x, j' (W'.inEnd x) = V.inEnd (Sum.inr x))
    (he : ∀ y, j (W.outEnd y) = V.outEnd (Sum.inl y))
    (he' : ∀ y, j' (W'.outEnd y) = V.outEnd (Sum.inr y)) : (W.sum W').Equiv V := by
  have h : IsLocalDiffeomorph quarterPlane quarterPlane ∞ (Sum.elim j j') :=
    isLocalDiffeomorph_sum_iff.2 ⟨hj, hj'⟩
  refine ⟨h.diffeomorphOfBijective hb, ?_, ?_, ?_⟩
  · exact (Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨ho, ho'⟩
  · rintro (x | x)
    exacts [hi x, hi' x]
  · rintro (y | y)
    exacts [he y, he' y]

/-- Unions of gluings are gluings of unions. -/
theorem interchange {Z Z' : CompactOrientedCurve} {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z}
    {V : OpenClosedBordism X Z} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    {W₁' : OpenClosedBordism X' Y'} {W₂' : OpenClosedBordism Y' Z'}
    {V' : OpenClosedBordism X' Z'} {j₁' : W₁'.carrier → V'.carrier}
    {j₂' : W₂'.carrier → V'.carrier}
    (h : IsGluing W₁ W₂ V j₁ j₂) (h' : IsGluing W₁' W₂' V' j₁' j₂') :
    ∃ k₁ k₂, IsGluing (W₁.sum W₁') (W₂.sum W₂') (V.sum V') k₁ k₂ :=
  ⟨_, _, h.sum h'⟩

/-- Euler characteristics add. -/
theorem euler_sum (W : OpenClosedBordism X Y) (W' : OpenClosedBordism X' Y') :
    AlgebraicTopology.eulerCharacteristic (W.sum W').carrier =
      AlgebraicTopology.eulerCharacteristic W.carrier +
        AlgebraicTopology.eulerCharacteristic W'.carrier := by
  obtain ⟨n, f⟩ := AlgebraicTopology.exists_isHomologyFinite_of_compactSpace quarterPlane W.carrier
  obtain ⟨m, g⟩ := AlgebraicTopology.exists_isHomologyFinite_of_compactSpace quarterPlane W'.carrier
  exact ((f.mono (le_max_left n m)).sum (g.mono (le_max_right n m))).2

/-! ### Two discs, a disc and a half disc -/

theorem two_discs :
    (disc.sum disc).freeBoundary = ∅ ∧
      ¬ PreconnectedSpace (disc.sum disc).carrier := by
  refine ⟨?_, fun h => ?_⟩
  · rw [freeBoundary_sum, GeneratorsSanity.disc_freeBoundary, image_empty, image_empty, union_empty]
    rfl
  · obtain ⟨y⟩ := GeneratorsSanity.exists_circle_point
    have : PreconnectedSpace (disc.carrier ⊕ disc.carrier) := h
    rcases isClopen_iff.1 (isClopen_range_inl : IsClopen (range (Sum.inl :
      disc.carrier → disc.carrier ⊕ disc.carrier))) with e | e
    · exact (range_nonempty_iff_nonempty.2 ⟨disc.outEnd y⟩).ne_empty e
    · obtain ⟨u, hu⟩ := e.symm.subset (mem_univ (Sum.inr (disc.outEnd y)))
      exact Sum.inl_ne_inr hu

theorem disc_sum_halfDisc_freeBoundary :
    (disc.sum halfDisc).freeBoundary = Sum.inr '' halfDisc.freeBoundary ∧
      (disc.sum halfDisc).freeBoundary.Nonempty := by
  have h : (disc.sum halfDisc).freeBoundary = Sum.inr '' halfDisc.freeBoundary := by
    rw [freeBoundary_sum, GeneratorsSanity.disc_freeBoundary, image_empty, empty_union]
  obtain ⟨w, hw, -⟩ := GeneratorsSanity.halfDisc_freeBoundary_mid
  exact ⟨h, h ▸ ⟨_, w, hw, rfl⟩⟩

end OpenClosedBordism.DisjointUnionSanity

end
