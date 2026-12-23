import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive
import Canon.AlgebraicTopology.Spectrum.Excisive
import Canon.InfinityFoundations.Spectra.Sanity
import Canon.Lemmas.FoundationalLemmas.SpectrificationBelow.PointedSpacesExample
import Canon.Lemmas.Quasicategory.ExactCube
import Canon.Lemmas.Quasicategory.ExcisiveDegree
import Canon.Lemmas.Quasicategory.ReducedPointwise
import Canon.Lemmas.Quasicategory.SpectrumModels
import Canon.Lemmas.Quasicategory.StaircaseGrid
import Canon.Models.NerveConeConverse
import Canon.Models.NervePushoutConverse

/-!
# Checks for limits over a set, cubes, cartesian squares, slices, reduced functors and `Ω^∞`

The nerve `N(P)` of a preorder `P` is a quasi-category in which a limit of a diagram is a
greatest lower bound of its vertices and a colimit a least upper bound.  The checks below
compute, in such nerves, the limit and colimit diagrams over a set, the cartesian and the
strongly cocartesian cubes, the maps preserving cartesian squares and the spectrum objects with
their map `Ω^∞`, and give the values of the slice inclusions of a product.  They also compute the
excisive, the reduced and the homogeneous functors between such nerves, in one and several
variables.  There the degree does not matter; on categories of finite sets with signs there is, for
every family of degrees, a functor that is homogeneous of these degrees and of no others.  The
shapes of cones and cubes are computed, and in the nerve of a category with parallel maps limits and
colimits over a set are seen to depend on the legs.

In a quasi-category the spectrum objects are those of `SSet.stabilization`.  In the nerve of a
category with a zero object they have zero objects as values, and in pointed spaces there is the
Eilenberg–MacLane spectrum of a group with two elements.  The derivative is compared with the
composition of reduced excisive functors on pointed finite spaces.

In the nerve of a partial order with a greatest element there is a join functor, and its values are
known.  Iterated precomposition with a join functor is computed on functors and subsets, and seen to
leave constant functors as they are.
-/

namespace SSet.ExcisiveSanity

open CategoryTheory MonoidalClosed Limits Simplicial Opposite NerveCube

universe u w

section Limits

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- The nerve of a monotone map `f` exhibits `f b` as a limit of `f` on a set `A` above `b`
exactly when `f b` is a greatest lower bound of `f '' A`. -/
theorem isLimitOver_nerveMap_iff (f : P →o Q) (A : Set P) (b : P) (hb : ∀ a ∈ A, b ≤ a) :
    IsLimitOver (nerveMap f.monotone.functor) A b hb ↔ IsGLB (f '' A) (f b) :=
  isLimitOver_iff _ A b hb

/-- The nerve of a monotone map `f` exhibits `f t` as a colimit of `f` on a set `A` below `t`
exactly when `f t` is a least upper bound of `f '' A`. -/
theorem isColimitOver_nerveMap_iff (f : P →o Q) (A : Set P) (t : P) (ht : ∀ a ∈ A, a ≤ t) :
    IsColimitOver (nerveMap f.monotone.functor) A t ht ↔ IsLUB (f '' A) (f t) :=
  isColimitOver_iff _ A t ht

/-- In the chain `0 < 1 < 2`, the element `1` is the limit of `{1, 2}`. -/
theorem isLimitOver_id_fin_three (hb : ∀ a ∈ ({1, 2} : Set (Fin 3)), 1 ≤ a) :
    IsLimitOver (𝟙 (nerve (Fin 3))) {1, 2} 1 hb :=
  (isLimitOver_iff _ _ _ hb).2 ⟨by rintro _ ⟨a, ha, rfl⟩; exact hb a ha,
    fun _ hy ↦ hy ⟨1, Set.mem_insert _ _, rfl⟩⟩

/-- In the chain `0 < 1 < 2`, the element `0` lies below `{1, 2}` and is not its limit. -/
theorem not_isLimitOver_id_fin_three (hb : ∀ a ∈ ({1, 2} : Set (Fin 3)), 0 ≤ a) :
    ¬ IsLimitOver (𝟙 (nerve (Fin 3))) {1, 2} 0 hb := fun h ↦
  absurd (((isLimitOver_iff _ _ _ hb).1 h).2 (show (1 : Fin 3) ∈ lowerBounds _ by
    rintro _ ⟨a, ha, rfl⟩
    rcases ha with rfl | rfl
    · exact le_rfl
    · exact (by decide : (1 : Fin 3) ≤ 2))) (by decide)

/-- In the chain `0 < 1 < 2`, the element `1` is the colimit of `{0, 1}`. -/
theorem isColimitOver_id_fin_three (ht : ∀ a ∈ ({0, 1} : Set (Fin 3)), a ≤ 1) :
    IsColimitOver (𝟙 (nerve (Fin 3))) {0, 1} 1 ht :=
  (isColimitOver_iff _ _ _ ht).2 ⟨by rintro _ ⟨a, ha, rfl⟩; exact ht a ha,
    fun _ hy ↦ hy ⟨1, Set.mem_insert_of_mem _ rfl, rfl⟩⟩

/-- In the chain `0 < 1 < 2`, the element `2` lies above `{0, 1}` and is not its colimit. -/
theorem not_isColimitOver_id_fin_three (ht : ∀ a ∈ ({0, 1} : Set (Fin 3)), a ≤ 2) :
    ¬ IsColimitOver (𝟙 (nerve (Fin 3))) {0, 1} 2 ht := fun h ↦
  absurd (((isColimitOver_iff _ _ _ ht).1 h).2 (show (1 : Fin 3) ∈ upperBounds _ by
    rintro _ ⟨a, ha, rfl⟩
    rcases ha with rfl | rfl
    · exact (by decide : (0 : Fin 3) ≤ 1)
    · exact le_rfl)) (by decide)

/-- In any simplicial set, a limit over the empty set is a terminal vertex. -/
theorem isLimitOver_empty_iff {X : SSet.{u}} (q : nerve P ⟶ X) (b : P)
    (hb : ∀ a ∈ (∅ : Set P), b ≤ a) :
    IsLimitOver q ∅ b hb ↔ IsHomTerminal X (q.app (op ⦋0⦌) (nerveEquiv.symm b)) :=
  isLimitOver_iff_of_isEmpty q ∅ b hb

/-- In any simplicial set, a colimit over the empty set is an initial vertex. -/
theorem isColimitOver_empty_iff {X : SSet.{u}} (q : nerve P ⟶ X) (t : P)
    (ht : ∀ a ∈ (∅ : Set P), a ≤ t) :
    IsColimitOver q ∅ t ht ↔ IsHomInitial X (q.app (op ⦋0⦌) (nerveEquiv.symm t)) :=
  isColimitOver_iff_of_isEmpty q ∅ t ht

end Limits

section Cubes

variable {Q : Type u}

/-- A cube in the nerve of a preorder, given by a monotone map `f` on the subsets of
`{0, …, k - 1}`, is cartesian exactly when `f ∅` is a greatest lower bound of the values of `f`
on the nonempty subsets. -/
theorem isCartesianCube_nerveMap_iff [Preorder Q] {k : ℕ} (f : ULift.{u} (Finset (Fin k)) →o Q) :
    IsCartesianCube (nerveMap f.monotone.functor) ↔
      IsGLB (f '' {U | U.down.Nonempty}) (f ⟨∅⟩) :=
  isCartesianCube_iff _

/-- A square in the nerve of a semilattice is cartesian exactly when its initial vertex is the
meet of the two middle vertices: it is a pullback square. -/
theorem isCartesianCube_square_nerveMap_iff [SemilatticeInf Q]
    (f : ULift.{u} (Finset (Fin 2)) →o Q) :
    IsCartesianCube (nerveMap f.monotone.functor) ↔ f ⟨∅⟩ = f ⟨{0}⟩ ⊓ f ⟨{1}⟩ :=
  isCartesianCube_square_iff _

/-- A cube in the nerve of a preorder, given by a monotone map `f`, is strongly cocartesian
exactly when each `f T` is a least upper bound of the values of `f` on the subsets of `T` with
at most one element. -/
theorem isStronglyCocartesianCube_nerveMap_iff [Preorder Q] {k : ℕ}
    (f : ULift.{u} (Finset (Fin k)) →o Q) :
    IsStronglyCocartesianCube (nerveMap f.monotone.functor) ↔
      ∀ T, IsLUB (f '' {U | U ≤ T ∧ U.down.card ≤ 1}) (f T) :=
  isStronglyCocartesianCube_iff _

/-- A square in the nerve of a semilattice is strongly cocartesian exactly when its final
vertex is the join of the two middle vertices: it is a pushout square. -/
theorem isStronglyCocartesianCube_square_nerveMap_iff [SemilatticeSup Q]
    (f : ULift.{u} (Finset (Fin 2)) →o Q) :
    IsStronglyCocartesianCube (nerveMap f.monotone.functor) ↔
      f ⟨Finset.univ⟩ = f ⟨{0}⟩ ⊔ f ⟨{1}⟩ :=
  isStronglyCocartesianCube_square_iff _

/-- In any simplicial set, a cube of dimension `0` is cartesian exactly when its vertex is
terminal. -/
theorem isCartesianCube_zero_iff {X : SSet.{u}} (q : cube.{u} 0 ⟶ X) :
    IsCartesianCube q ↔ IsHomTerminal X (q.app (op ⦋0⦌) (nerveEquiv.symm ⟨∅⟩)) :=
  NerveCube.isCartesianCube_zero_iff q

/-- The square of the subsets of `{0, 1}` is cartesian: `∅ = {0} ∩ {1}`. -/
theorem isCartesianCube_id_two : IsCartesianCube (𝟙 (cube.{u} 2)) :=
  (isCartesianCube_square_iff _).2 rfl

/-- The square of the subsets of `{0, 1}` is strongly cocartesian: `{0, 1} = {0} ∪ {1}`. -/
theorem isStronglyCocartesianCube_id_two : IsStronglyCocartesianCube (𝟙 (cube.{u} 2)) :=
  (isStronglyCocartesianCube_square_iff _).2 rfl

/-- The monotone map on the subsets of `{0, 1}` with value `0` at `∅` and `1` elsewhere. -/
def nonemptyIndicator : ULift.{0} (Finset (Fin 2)) →o Fin 2 where
  toFun U := if U.down = ∅ then 0 else 1
  monotone' U V h := by
    have hUV : U.down ⊆ V.down := h
    show (if U.down = ∅ then (0 : Fin 2) else 1) ≤ if V.down = ∅ then 0 else 1
    split_ifs with h₁ h₂ h₂
    exacts [le_rfl, Fin.zero_le _, absurd (Finset.subset_empty.1 (h₂ ▸ hUV)) h₁, le_rfl]

/-- The monotone map on the subsets of `{0, 1}` with value `1` at `{0, 1}` and `0` elsewhere. -/
def univIndicator : ULift.{0} (Finset (Fin 2)) →o Fin 2 where
  toFun U := if U.down = Finset.univ then 1 else 0
  monotone' U V h := by
    have hUV : U.down ⊆ V.down := h
    show (if U.down = Finset.univ then (1 : Fin 2) else 0) ≤
      if V.down = Finset.univ then 1 else 0
    split_ifs with h₁ h₂ h₂
    exacts [le_rfl, absurd (Finset.univ_subset_iff.1 (h₁ ▸ hUV)) h₂, Fin.zero_le _, le_rfl]

/-- The square `0, 1, 1, 1` in the chain `0 < 1` is not cartesian, since `0 ≠ min 1 1`; it is
strongly cocartesian. -/
theorem not_isCartesianCube_nonemptyIndicator :
    ¬ IsCartesianCube (nerveMap nonemptyIndicator.monotone.functor) ∧
      IsStronglyCocartesianCube (nerveMap nonemptyIndicator.monotone.functor) :=
  ⟨fun h ↦ absurd ((isCartesianCube_square_iff _).1 h) (by decide),
    (isStronglyCocartesianCube_square_iff _).2 (by decide)⟩

/-- The square `0, 0, 0, 1` in the chain `0 < 1` is not strongly cocartesian, since
`1 ≠ max 0 0`; it is cartesian. -/
theorem not_isStronglyCocartesianCube_univIndicator :
    ¬ IsStronglyCocartesianCube (nerveMap univIndicator.monotone.functor) ∧
      IsCartesianCube (nerveMap univIndicator.monotone.functor) :=
  ⟨fun h ↦ absurd ((isStronglyCocartesianCube_square_iff _).1 h) (by decide),
    (isCartesianCube_square_iff _).2 (by decide)⟩

end Cubes

section Squares

/-- The nerve of a monotone map from a lattice to a semilattice preserves cartesian squares
exactly when the map preserves binary meets. -/
theorem preservesCartesianSquares_nerveMap_iff {P Q : Type u} [Lattice P] [SemilatticeInf Q]
    (f : P →o Q) :
    PreservesCartesianSquares (nerveMap f.monotone.functor) ↔
      ∀ a b : P, f (a ⊓ b) = f a ⊓ f b :=
  preservesCartesianSquares_iff _

/-- The nerve of a monotone map of linear orders preserves cartesian squares. -/
theorem preservesCartesianSquares_nerveMap_of_linearOrder {P Q : Type u} [LinearOrder P]
    [LinearOrder Q] (f : P →o Q) : PreservesCartesianSquares (nerveMap f.monotone.functor) :=
  (preservesCartesianSquares_iff _).2 fun _ _ ↦ f.monotone.map_min

/-- The identity preserves cartesian squares. -/
theorem preservesCartesianSquares_id (C : SSet.{u}) : PreservesCartesianSquares (𝟙 C) :=
  fun q hq ↦ by rwa [Category.comp_id]

/-- A composite of maps preserving cartesian squares preserves cartesian squares. -/
theorem preservesCartesianSquares_comp {C D E : SSet.{u}} {F : C ⟶ D} {G : D ⟶ E}
    (hF : PreservesCartesianSquares F) (hG : PreservesCartesianSquares G) :
    PreservesCartesianSquares (F ≫ G) :=
  fun q hq ↦ by
    rw [← Category.assoc]
    exact hG _ (hF q hq)

/-- A left exact map preserves cartesian squares, so it has a derivative. -/
theorem preservesCartesianSquares_of_isLeftExact {C D : SSet.{u}} {F : C ⟶ D}
    (hF : IsLeftExact F) : PreservesCartesianSquares F :=
  fun _ hq ↦ ExactCube.isCartesianCube_comp hF hq

/-- The map from the subsets of `{0, 1}` to the chain `0 < 1` with value `0` at `∅` and `1`
elsewhere does not preserve cartesian squares: it takes `{0} ∩ {1} = ∅` to `0 ≠ min 1 1`. -/
theorem not_preservesCartesianSquares_nonemptyIndicator :
    ¬ PreservesCartesianSquares (nerveMap nonemptyIndicator.monotone.functor) := fun h ↦
  absurd ((preservesCartesianSquares_iff _).1 h ⟨{0}⟩ ⟨{1}⟩) (by decide)

end Squares

section Spectrum

/-- The map `Ω^∞` takes a spectrum object `E` to its value `E(0, 0)`. -/
theorem omegaInfty_app (C : SSet.{u}) (E : (spectrumObjects C : SSet.{u}) _⦋0⦌) :
    (omegaInfty C).app _ E = (homOfVertex E.1).app (op ⦋0⦌) (nerveEquiv.symm ⟨(0, 0)⟩) :=
  NerveCube.omegaInfty_app C E

/-- The derivative of a left exact functor `F` commutes with the maps `Ω^∞`. -/
theorem leftExactDerivative_comp_omegaInfty {C D : SSet.{u}} (F : C ⟶ D)
    (hF : PreservesTerminalVertices F) (hF' : PreservesCartesianSquares F) :
    leftExactDerivative F hF hF' ≫ omegaInfty D = omegaInfty C ≫ F :=
  leftExactDerivative_omegaInfty F hF hF'

/-- The derivative takes a spectrum object `X` to `F ∘ X`, at every place of the grid. -/
theorem homOfVertex_leftExactDerivative {C D : SSet.{u}} (F : C ⟶ D)
    (hF : PreservesTerminalVertices F) (hF' : PreservesCartesianSquares F)
    (E : (spectrumObjects C : SSet.{u}) _⦋0⦌) :
    homOfVertex ((leftExactDerivative F hF hF').app _ E).1 = homOfVertex E.1 ≫ F := by
  have h : leftExactDerivative F hF hF' ≫ (spectrumObjects D).ι =
      (spectrumObjects C).ι ≫ (ihom _).map F := Subcomplex.lift_ι _ _
  have e : ((leftExactDerivative F hF hF').app _ E).1 = ((ihom _).map F).app _ E.1 :=
    congrArg (fun G ↦ G.app (op ⦋0⦌) E) h
  rw [e]
  simp only [homOfVertex, Category.assoc, ← uncurry_natural_right, yonedaEquiv_symm_comp]

/-- The derivative of the identity is the identity. -/
theorem leftExactDerivative_id (C : SSet.{u}) :
    leftExactDerivative (𝟙 C) (fun _ h ↦ h) (preservesCartesianSquares_id C) = 𝟙 _ :=
  (cancel_mono (spectrumObjects C).ι).1 ((Subcomplex.lift_ι _ _).trans (by simp))

/-- In the nerve of a preorder, `Ω^∞` of a spectrum object is a greatest element: the spectrum
objects of a preorder are the diagrams of greatest elements. -/
theorem le_omegaInfty_app {Q : Type u} [Preorder Q]
    (E : (spectrumObjects (nerve Q) : SSet.{u}) _⦋0⦌) (b : Q) :
    b ≤ nerveEquiv ((omegaInfty (nerve Q)).app _ E) := by
  rw [NerveCube.omegaInfty_app]
  exact (mem_spectrumObjects_nerve_iff E.1).1 E.2 ⟨(0, 0)⟩ b

/-- The chain of natural numbers has no greatest element, so its nerve has no spectrum
object. -/
theorem isEmpty_spectrumObjects_nerve_nat :
    IsEmpty ((spectrumObjects (nerve ℕ) : SSet.{0}) _⦋0⦌) :=
  ⟨fun E ↦ absurd ((mem_spectrumObjects_nerve_iff E.1).1 E.2 ⟨(0, 0)⟩
    (value (homOfVertex E.1) ⟨(0, 0)⟩ + 1)) (by omega)⟩

/-- In the nerve of a preorder with a greatest element `⊤`, there is a spectrum object, and
`Ω^∞` takes it to `⊤`. -/
theorem exists_omegaInfty_app_eq_top {Q : Type u} [Preorder Q] [OrderTop Q] :
    ∃ E : (spectrumObjects (nerve Q) : SSet.{u}) _⦋0⦌,
      (omegaInfty (nerve Q)).app _ E = nerveEquiv.symm ⊤ := by
  let g : nerve (ULift.{u} (ℤ × ℤ)) ⟶ nerve Q := const (nerveEquiv.symm ⊤)
  have hg : ∀ p : (nerve (ULift.{u} (ℤ × ℤ))) _⦋0⦌, g.app _ p = nerveEquiv.symm ⊤ := fun p ↦
    InitialVertex.const_app_zero _ p
  have hv : ∀ p : ULift.{u} (ℤ × ℤ), value (homOfVertex (diagramVertex g)) p = ⊤ := fun p ↦ by
    rw [NerveLimit.homOfVertex_diagramVertex]
    exact (congrArg nerveEquiv (hg _)).trans (Equiv.apply_symm_apply _ _)
  refine ⟨⟨diagramVertex g, (mem_spectrumObjects_nerve_iff _).2 fun p b ↦
    (hv p).ge.trans' le_top⟩, (NerveCube.omegaInfty_app _ _).trans ?_⟩
  show (homOfVertex (diagramVertex g)).app (op ⦋0⦌) (nerveEquiv.symm ⟨(0, 0)⟩) = _
  rw [NerveLimit.homOfVertex_diagramVertex]
  exact hg _

/-- Two elements, each below the other. -/
structure Twin : Type u where
  /-- Which of the two. -/
  val : Bool

instance : Preorder Twin.{u} where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

/-- `Ω^∞` is the value at `(0, 0)` itself and not one at another diagonal place: some spectrum
object differs from its own value there at `(1, 1)`. -/
theorem exists_omegaInfty_app_ne_value_one :
    ∃ (C : SSet.{u}) (E : (spectrumObjects C : SSet.{u}) _⦋0⦌),
      (omegaInfty C).app _ E ≠ (homOfVertex E.1).app (op ⦋0⦌) (nerveEquiv.symm ⟨(1, 1)⟩) := by
  let g : nerve (ULift.{u} (ℤ × ℤ)) ⟶ nerve Twin.{u} := nerveMap (Monotone.functor
    (f := fun p : ULift.{u} (ℤ × ℤ) ↦ (⟨decide (p.down = (0, 0))⟩ : Twin.{u})) fun _ _ _ ↦ trivial)
  refine ⟨nerve Twin.{u}, ⟨diagramVertex g, (mem_spectrumObjects_nerve_iff _).2 fun _ _ ↦ trivial⟩,
    fun h ↦ ?_⟩
  replace h := (NerveCube.omegaInfty_app _ _).symm.trans h
  change (homOfVertex (diagramVertex g)).app (op ⦋0⦌) (nerveEquiv.symm ⟨(0, 0)⟩) =
    (homOfVertex (diagramVertex g)).app (op ⦋0⦌) (nerveEquiv.symm ⟨(1, 1)⟩) at h
  rw [NerveLimit.homOfVertex_diagramVertex] at h
  exact absurd (congrArg (fun s : (nerve Twin.{u}) _⦋0⦌ ↦ (nerveEquiv s).val) h) (by decide)

/-- In a quasi-category the spectrum objects are those of `SSet.stabilization`, which asks for
pullback squares made of two triangles in place of cartesian cubes. -/
theorem spectrumObjects_eq (C : SSet.{u}) [Quasicategory C] : spectrumObjects C = stabilization C :=
  spectrumObjects_eq_stabilization C

/-- In the nerve of a category with a zero object, `Ω^∞` of every spectrum object is a zero object,
as all loop objects there are. -/
theorem isZeroVertex_omegaInfty_nerve {D : Type u} [SmallCategory D] [HasZeroObject D]
    (E : (spectrumObjects (nerve D) : SSet.{u}) _⦋0⦌) :
    IsZeroVertex (nerve D) ((omegaInfty (nerve D)).app _ E) := by
  have hz : ∀ y, IsHomTerminal (nerve D) y → IsZeroVertex (nerve D) y := fun y hy ↦ by
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨ht⟩ := (isHomTerminal_nerve_iff_isTerminal y).1 hy
    exact (isZeroVertex_nerve_iff_isZero y).2
      ((isZero_zero D).of_iso (ht.uniqueUpToIso (isZero_zero D).isTerminal))
  obtain ⟨h, e⟩ := InfinityFoundations.SpectraSanity.stabilization_restrict hz
    ⟨E.1, (spectrumObjects_eq (nerve D)).le _ E.2⟩
  obtain ⟨y, hy⟩ := nerveEquiv.symm.surjective ((omegaInfty (nerve D)).app _ E)
  rw [← hy]
  refine (isZeroVertex_nerve_iff_isZero y).2
    (InfinityFoundations.SpectraSanity.isZero_of_nerve ⟨_, h⟩ 0 y ?_)
  exact (evalAt_app_eq_homOfVertex_app _ _).symm.trans (e.trans hy.symm)

open InfinityFoundations in
/-- **The Eilenberg–MacLane spectrum of a group with two elements** is a spectrum object of pointed
spaces.  With the base point forgotten, `Ω^∞` of it is the discrete space with two points, so it is
not contractible. -/
theorem exists_omegaInfty_eilenbergMacLane :
    ∃ E : (spectrumObjects infinityCategoryOfPointedSpaces.{w} : SSet.{w + 1}) _⦋0⦌,
      (pointedObjectCategory.forget infinityCategoryOfSpaces.{w}).app _ ((omegaInfty _).app _ E) =
          CoherentNerve.vertexOf
            (InfinityCat.EilenbergMacLaneSquares.stage (ULift.{w} (ZMod 2)) 0) ∧
        ¬ IsHomTerminal infinityCategoryOfSpaces.{w}
          ((pointedObjectCategory.forget _).app _ ((omegaInfty _).app _ E)) := by
  obtain ⟨E, hE, hE', -⟩ := SpectraSanity.exists_nonzero_spectrum.{w}
  have := quasicategory_infinityCategoryOfPointedSpaces.{w}
  obtain ⟨Z, -, hZ⟩ := exists_stabilization_extension
    FoundationalLemmas.SpectrificationBelow.hasFiniteColimits_op_pointedSpaces.{w}
    (InfinityCat.isZeroVertex_constPointedObject isHomTerminal_pt) E
  have e := congrArg ((pointedObjectCategory.forget infinityCategoryOfSpaces.{w}).app _) hZ
  exact ⟨⟨Z.1, (spectrumObjects_eq _).ge _ Z.2⟩, e.trans hE,
    fun h ↦ hE' ((congrArg (IsHomTerminal infinityCategoryOfSpaces.{w}) e).mp h)⟩

open InfinityFoundations in
/-- Forgetting the base points of spaces preserves terminal objects and pullback squares, and its
derivative takes the Eilenberg–MacLane spectrum of a group with two elements to a spectrum object of
spaces with `Ω^∞` the discrete space with two points. -/
theorem exists_leftExactDerivative_forget :
    ∃ (h₁ : PreservesTerminalVertices (pointedObjectCategory.forget infinityCategoryOfSpaces.{w}))
      (h₂ : PreservesCartesianSquares (pointedObjectCategory.forget infinityCategoryOfSpaces.{w}))
      (E : (spectrumObjects infinityCategoryOfPointedSpaces.{w} : SSet.{w + 1}) _⦋0⦌),
      (omegaInfty _).app _ ((leftExactDerivative _ h₁ h₂).app _ E) = CoherentNerve.vertexOf
        (InfinityCat.EilenbergMacLaneSquares.stage (ULift.{w} (ZMod 2)) 0) := by
  have := quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory infinityCategoryOfPointedSpaces.{w} := fullSubcomplex_isQuasicategory _
  refine ⟨fun f hf ↦ (InfinityCat.isZeroVertex_pointedObject_iff f).1
    (InfinityCat.isZeroVertex_of_isStronglyFinal
      ⟨_, InfinityCat.isZeroVertex_constPointedObject isHomTerminal_pt⟩
      ((InfinityCat.isStronglyFinal_iff_isHomTerminal f).2 hf)), fun q hq ↦ ?_, ?_⟩
  · rw [isCartesianCube_iff_isPullbackSquare] at hq ⊢
    rw [← Category.assoc]
    exact (InfinityCat.isPullbackSquare_pointedObject_iff
      FoundationalLemmas.SigmaInfinity.exists_isFinalCone_spaces_cospan (squareCube ≫ q)).1 hq
  · obtain ⟨E, hE, -⟩ := exists_omegaInfty_eilenbergMacLane.{w}
    refine ⟨E, Eq.trans ?_ hE⟩
    exact congrArg (fun f : (spectrumObjects infinityCategoryOfPointedSpaces.{w} : SSet.{w + 1}) ⟶
      infinityCategoryOfSpaces.{w} ↦ f.app _ E)
        (leftExactDerivative_comp_omegaInfty (pointedObjectCategory.forget _) _ _)

/-- The reduced excisive functors on pointed finite spaces, the spectrum objects of the source. -/
theorem mem_excSpectrumObjects_iff {C : SSet.{w + 1}}
    (X : (pointedFiniteSpaces.{w} : SSet.{w + 1}) ⟶ C) :
    diagramVertex X ∈ (excSpectrumObjects.{w} C).obj (op ⦋0⦌) ↔
      IsNExcisive 1 X ∧ MapsInitialToTerminal X := by
  have e : (IsNExcisive 1 (homOfVertex (diagramVertex X)) ∧
      MapsInitialToTerminal (homOfVertex (diagramVertex X))) ↔
        IsNExcisive 1 X ∧ MapsInitialToTerminal X := by
    rw [NerveLimit.homOfVertex_diagramVertex]
  refine Iff.trans ⟨fun hX ↦ ?_, fun hX f ↦ ?_⟩ e
  · have := hX (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this
  · rw [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply]
    exact hX

/-- **The derivative on reduced excisive functors.**  Let `X` be a reduced excisive functor on
pointed finite spaces, and `E` a spectrum object that agrees with `X` on some part `K` of the grid,
where `s` gives the pointed finite spaces (at `(n, n)`, for `n ≥ 0`, an `n`-sphere).  Then `F ∘ X`
is reduced and excisive too, and `∂F` takes `E` to a spectrum object that agrees with `F ∘ X` on
`K`. -/
theorem leftExactDerivative_excSpectrumObjects {C D K : SSet.{w + 1}} {F : C ⟶ D}
    (hF : PreservesTerminalVertices F) (hF' : PreservesCartesianSquares F)
    {X : (pointedFiniteSpaces.{w} : SSet.{w + 1}) ⟶ C}
    (hX : diagramVertex X ∈ (excSpectrumObjects.{w} C).obj (op ⦋0⦌))
    {i : K ⟶ nerve (ULift.{w + 1} (ℤ × ℤ))} {s : K ⟶ (pointedFiniteSpaces.{w} : SSet.{w + 1})}
    {E : (spectrumObjects C : SSet.{w + 1}) _⦋0⦌} (hE : i ≫ homOfVertex E.1 = s ≫ X) :
    diagramVertex (X ≫ F) ∈ (excSpectrumObjects.{w} D).obj (op ⦋0⦌) ∧
      i ≫ homOfVertex ((leftExactDerivative F hF hF').app _ E).1 = s ≫ X ≫ F := by
  rw [mem_excSpectrumObjects_iff] at hX ⊢
  refine ⟨⟨fun q hq ↦ ?_, fun c hc ↦ hF _ (hX.2 c hc)⟩, ?_⟩
  · rw [← Category.assoc]
    exact hF' _ (hX.1 q hq)
  · rw [homOfVertex_leftExactDerivative, ← Category.assoc, hE, Category.assoc]

end Spectrum

section Slice

variable {ι : Type u} (C : ι → SSet.{u})

/-- The slice through `x` in the direction `i` is a section of the projection to `C i`. -/
theorem sliceIncl_π_self (x : (∏ᶜ C) _⦋0⦌) (i : ι) : sliceIncl C x i ≫ Pi.π C i = 𝟙 (C i) :=
  NerveCube.sliceIncl_π_self C x i

/-- The slice through `x` in the direction `i` is constant at `x` in the other directions. -/
theorem sliceIncl_π_of_ne (x : (∏ᶜ C) _⦋0⦌) {i j : ι} (h : i ≠ j) :
    sliceIncl C x i ≫ Pi.π C j = const ((Pi.π C j).app _ x) :=
  NerveCube.sliceIncl_π_of_ne C x h

/-- The slice through `x` in the direction `i` takes the `i`-th coordinate of `x` to `x`. -/
theorem sliceIncl_app (x : (∏ᶜ C) _⦋0⦌) (i : ι) :
    (sliceIncl C x i).app _ ((Pi.π C i).app _ x) = x :=
  NerveCube.sliceIncl_app C x i

/-- The slice through `x` in the direction `i` is the only section of the projection to `C i`
that is constant at `x` in the other directions. -/
theorem eq_sliceIncl (x : (∏ᶜ C) _⦋0⦌) (i : ι) (s : C i ⟶ ∏ᶜ C)
    (h₁ : s ≫ Pi.π C i = 𝟙 (C i))
    (h₂ : ∀ j, i ≠ j → s ≫ Pi.π C j = const ((Pi.π C j).app _ x)) : s = sliceIncl C x i :=
  NerveCube.eq_sliceIncl C x i s h₁ h₂

end Slice

section Reduced

variable {P Q : Type u} [Preorder P]

/-- For every `n`, the nerve of a monotone map of preorders into a partial order is `n`-excisive
exactly when the map has equal values at comparable elements. -/
theorem isNExcisive_nerveMap_iff [PartialOrder Q] (n : ℕ) (f : P →o Q) :
    IsNExcisive n (nerveMap f.monotone.functor) ↔ ∀ a b : P, a ≤ b → f a = f b :=
  (NerveFunction.isNExcisive_iff n _).trans
    ⟨fun h a b hab ↦ le_antisymm (f.monotone hab) (h a b hab), fun h a b hab ↦ (h a b hab).ge⟩

/-- On a preorder with a greatest element, `P_{n-1}` of a monotone map is constant at its value
there, so the map is `n`-reduced exactly when that value is a greatest element. -/
theorem isNReduced_nerveMap_iff [OrderTop P] [Preorder Q] (n : ℕ+) (f : P →o Q) :
    IsNReduced n (nerveMap f.monotone.functor) ↔ IsTop (f ⊤) :=
  NerveFunction.isNReduced_iff n _

/-- The identity of the chain `0 < 1` is `n`-reduced and is not `n`-excisive. -/
theorem isNReduced_id_fin_two (n : ℕ+) :
    IsNReduced n (nerveMap (OrderHom.id : Fin 2 →o Fin 2).monotone.functor) ∧
      ¬ IsNExcisive n (nerveMap (OrderHom.id : Fin 2 →o Fin 2).monotone.functor) :=
  ⟨(isNReduced_nerveMap_iff n _).2 fun b ↦ le_top, fun h ↦
    absurd ((isNExcisive_nerveMap_iff _ _).1 h 0 1 (by decide)) (by decide)⟩

/-- The constant map at `0` of the chain `0 < 1` is `n`-excisive for every `n` and is `m`-reduced
for no `m`. -/
theorem isNExcisive_const_fin_two (n : ℕ) (m : ℕ+) :
    IsNExcisive n (nerveMap (OrderHom.const (Fin 2) (0 : Fin 2)).monotone.functor) ∧
      ¬ IsNReduced m (nerveMap (OrderHom.const (Fin 2) (0 : Fin 2)).monotone.functor) :=
  ⟨(isNExcisive_nerveMap_iff n _).2 fun _ _ _ ↦ rfl, fun h ↦
    absurd ((isNReduced_nerveMap_iff m _).1 h 1) (by decide)⟩

variable {ι : Type u} (P' : ι → Type u) [∀ i, Preorder (P' i)] [Preorder Q]

/-- In several variables the nerves of preorders with greatest elements give `n⃗`-reduced functors
exactly when each frozen functor has a greatest value at the greatest element. -/
theorem isNReducedInEachVariable_nerve_iff [∀ i, OrderTop (P' i)] (n : ι → ℕ+)
    (F : ∏ᶜ (fun i ↦ nerve (P' i)) ⟶ nerve Q) :
    IsNReducedInEachVariable (fun i ↦ nerve (P' i)) n F ↔
      ∀ i x, IsTop (value (sliceIncl (fun i ↦ nerve (P' i)) x i ≫ F) ⊤) :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ NerveFunction.isNReduced_iff _ _

/-- The chain `0 < 1` in each of two variables. -/
abbrev twoChains : Fin 2 → SSet.{0} := fun _ ↦ nerve (Fin 2)

/-- The join of the two variables. -/
noncomputable def joinFunctor : ∏ᶜ twoChains ⟶ nerve (Fin 2) :=
  CartesianMonoidalCategory.lift (Pi.π twoChains 0) (Pi.π twoChains 1) ≫
    { app := fun _ ↦ ↾fun z ↦ Monotone.functor (f := fun i ↦ z.1.obj i ⊔ z.2.obj i)
        fun _ _ h ↦ sup_le_sup (z.1.monotone h) (z.2.monotone h)
      naturality := fun _ _ _ ↦ rfl }

lemma value_sliceIncl_proj (x : (∏ᶜ twoChains) _⦋0⦌) (i j : Fin 2) (a : Fin 2) :
    value (sliceIncl twoChains x i ≫ Pi.π twoChains j) a =
      if i = j then a else nerveEquiv ((Pi.π twoChains j).app _ x) := by
  by_cases h : i = j
  · subst h
    rw [NerveCube.sliceIncl_π_self, if_pos rfl]
    rfl
  · rw [NerveCube.sliceIncl_π_of_ne _ x h, if_neg h]
    exact congrArg nerveEquiv (InitialVertex.const_app_zero _ _)

lemma value_sliceIncl_joinFunctor (x : (∏ᶜ twoChains) _⦋0⦌) (i : Fin 2) (a : Fin 2) :
    value (sliceIncl twoChains x i ≫ joinFunctor) a =
      value (sliceIncl twoChains x i ≫ Pi.π twoChains 0) a ⊔
        value (sliceIncl twoChains x i ≫ Pi.π twoChains 1) a :=
  rfl

/-- The vertex `(0, 0)` of the two chains. -/
noncomputable def origin : (∏ᶜ twoChains) _⦋0⦌ :=
  (Pi.lift fun _ ↦ const (nerveEquiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ ∏ᶜ twoChains).app _
    (stdSimplex.obj₀Equiv.symm 0)

lemma proj_origin (j : Fin 2) : nerveEquiv ((Pi.π twoChains j).app _ origin) = 0 := by
  have h := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ twoChains j ↦
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    (Pi.lift_π (fun _ ↦ (const (nerveEquiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2))) j)
  exact congrArg nerveEquiv (h.trans (InitialVertex.const_app_zero _ _))

/-- The join is reduced in each of its two variables, and excisive in neither, so it is not
homogeneous. -/
theorem joinFunctor_reduced_not_homogeneous (n : Fin 2 → ℕ+) :
    IsNReducedInEachVariable twoChains n joinFunctor ∧
      ¬ IsNHomogeneous twoChains n joinFunctor := by
  refine ⟨(isNReducedInEachVariable_nerve_iff (fun _ ↦ Fin 2) n _).2 fun i x b ↦ ?_, fun h ↦ ?_⟩
  · refine le_of_le_of_eq (le_top (a := b)) ?_
    show ⊤ = value (sliceIncl twoChains x i ≫ joinFunctor) ⊤
    rw [value_sliceIncl_joinFunctor, value_sliceIncl_proj, value_sliceIncl_proj]
    fin_cases i <;> simp
  · have h1 := (NerveFunction.isNExcisive_iff _ _).1 (h.2 0 origin) 0 1 (by decide)
    change value (sliceIncl twoChains origin 0 ≫ joinFunctor) 1 ≤
      value (sliceIncl twoChains origin 0 ≫ joinFunctor) 0 at h1
    rw [value_sliceIncl_joinFunctor, value_sliceIncl_joinFunctor, value_sliceIncl_proj,
      value_sliceIncl_proj, value_sliceIncl_proj, value_sliceIncl_proj, proj_origin,
      proj_origin] at h1
    exact absurd h1 (by decide)

/-- The first projection is reduced in the first variable, and not `n⃗`-reduced: with the first
variable frozen at `0` it is constant at `0`. -/
theorem proj_not_reduced (n : Fin 2 → ℕ+) :
    (∀ x, IsNReduced (n 0) (sliceIncl twoChains x 0 ≫ Pi.π twoChains 0)) ∧
      ¬ IsNReducedInEachVariable twoChains n (Pi.π twoChains 0) := by
  refine ⟨fun x ↦ (NerveFunction.isNReduced_iff _ _).2 fun b ↦ ?_, fun h ↦ ?_⟩
  · rw [value_sliceIncl_proj, if_pos rfl]
    exact le_top
  · have h1 := (isNReducedInEachVariable_nerve_iff (fun _ ↦ Fin 2) n _).1 h 1 origin 1
    change (1 : Fin 2) ≤ value (sliceIncl twoChains origin 1 ≫ Pi.π twoChains 0) ⊤ at h1
    rw [value_sliceIncl_proj, if_neg (by decide), proj_origin] at h1
    exact absurd h1 (by decide)

/-- The constant functor at `0` is excisive in each variable and is not homogeneous; the constant
functor at `1` is homogeneous for every `n⃗`. -/
theorem const_homogeneous_iff (n : Fin 2 → ℕ+) (a : Fin 2) :
    IsExcisiveInEachVariable twoChains (fun i ↦ n i)
        (const (nerveEquiv.symm a) : ∏ᶜ twoChains ⟶ nerve (Fin 2)) ∧
      (IsNHomogeneous twoChains n (const (nerveEquiv.symm a) : ∏ᶜ twoChains ⟶ nerve (Fin 2)) ↔
        a = 1) := by
  have hval : ∀ i x b, value (sliceIncl twoChains x i ≫
      (const (nerveEquiv.symm a) : ∏ᶜ twoChains ⟶ nerve (Fin 2))) b = a := fun i x b ↦
    (congrArg nerveEquiv (InitialVertex.const_app_zero _ _)).trans (Equiv.apply_symm_apply _ _)
  have hexc : IsExcisiveInEachVariable twoChains (fun i ↦ n i)
      (const (nerveEquiv.symm a) : ∏ᶜ twoChains ⟶ nerve (Fin 2)) := fun i x ↦
    (NerveFunction.isNExcisive_iff _ _).2 fun c d _ ↦ (hval i x d).le.trans (hval i x c).ge
  refine ⟨hexc, fun h ↦ ?_, fun h ↦ ⟨(isNReducedInEachVariable_nerve_iff (fun _ ↦ Fin 2) n _).2
    fun i x b ↦ ?_, hexc⟩⟩
  · have h1 := (isNReducedInEachVariable_nerve_iff (fun _ ↦ Fin 2) n _).1 h.1 0 origin 1
    exact le_antisymm (by omega) (h1.trans_eq (hval 0 origin ⊤))
  · exact (le_top (a := b)).trans_eq (h.symm.trans (hval i x ⊤).symm)

end Reduced

section Degree

open ExcisiveDegree

/-- For a quasicategory `X` with a final object, a functor `F` to `X` is `n`-reduced exactly when
`P_{n-1} F` takes every object to a final object. -/
theorem isNReduced_iff_forall_value {K X : SSet.{u}} [Quasicategory X] {t : X _⦋0⦌}
    (ht : IsHomTerminal X t) (n : ℕ+) (F : K ⟶ X) :
    IsNReduced n F ↔ ∃ c : (coconeSpace (yonedaEquiv.symm (diagramVertex F))) _⦋0⦌,
      IsExcisiveApproximation (n - 1 : ℕ) c ∧
        ∀ k, IsHomTerminal X ((homOfVertex (coconeApex c)).app (op ⦋0⦌) k) :=
  isNReduced_iff_forall_isHomTerminal ht n F

/-- On the category of the subsets of a set of `k` elements, whose maps carry signs, the functor
that sees whether a set is empty has degree `k`: it is `n`-excisive exactly for `k ≤ n` and
`n`-reduced exactly for `n ≤ k`. -/
theorem occupied_degree (k : ℕ) [NeZero k] (n : ℕ+) :
    (IsNExcisive n (nerveMap (occupied k)) ↔ k ≤ n) ∧
      (IsNReduced n (nerveMap (occupied k)) ↔ (n : ℕ) ≤ k) :=
  ⟨isNExcisive_occupied_iff k n, isNReduced_occupied_iff n⟩

/-- In several variables the functor that sees whether one of the sets is nonempty has the degrees
`d⃗`: it is `n⃗`-reduced exactly for `n⃗ ≤ d⃗`, excisive of the degrees `m⃗` exactly for `d⃗ ≤ m⃗`,
and `n⃗`-homogeneous for `n⃗ = d⃗` only. -/
theorem someOccupied_degree {ι : Type} (d n : ι → ℕ+) (m : ι → ℕ) :
    (IsNReducedInEachVariable (signedSets d) n (someOccupied d) ↔ ∀ i, n i ≤ d i) ∧
      (IsExcisiveInEachVariable (signedSets d) m (someOccupied d) ↔ ∀ i, (d i : ℕ) ≤ m i) ∧
      (IsNHomogeneous (signedSets d) n (someOccupied d) ↔ n = d) :=
  ⟨isNReducedInEachVariable_someOccupied_iff d n, isExcisiveInEachVariable_someOccupied_iff d m,
    isNHomogeneous_someOccupied_iff d n⟩

end Degree

section Product

open MonoidalCategory CartesianMonoidalCategory

/-- The nerve of a preorder, as a function of the order; the nerve of a product of preorders is the
nerve of the product order. -/
abbrev orderNerve (P : Type u) [Preorder P] : SSet.{u} := nerve P

/-- The nerve of a monotone map. -/
abbrev orderNerveMap {P Q : Type u} [Preorder P] [Preorder Q] (f : P →o Q) :
    orderNerve P ⟶ orderNerve Q :=
  nerveMap f.monotone.functor

/-- A monotone map to `{0 < 1}` gives a map from the nerve to the interval. -/
def toInterval {P : Type u} [Preorder P] (g : P →o Fin 2) : orderNerve P ⟶ (Δ[1] : SSet.{u}) where
  app _ := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ g (x.obj i), fun _ _ h ↦ g.monotone (x.monotone h)⟩)
  naturality _ _ _ := rfl

/-- The nerve of `{0 < 1} × A` is the product `Δ[1] × N(A)`, by its two coordinates, and under this
identification `prodNerveMap f` is the nerve of `f`, on simplices of every dimension. -/
theorem exists_iso_comp_prodNerveMap (A : Type u) [Preorder A] :
    ∃ e : orderNerve (Fin 2 × A) ≅ Δ[1] ⊗ nerve A, e.hom ≫ fst _ _ = toInterval OrderHom.fst ∧
      e.hom ≫ snd _ _ = orderNerveMap OrderHom.snd ∧
      ∀ {P : Type u} [Preorder P] (f : Fin 2 × A →o P),
        e.hom ≫ prodNerveMap f = orderNerveMap f := by
  refine ⟨⟨lift (toInterval OrderHom.fst) (orderNerveMap OrderHom.snd), prodNerveMap OrderHom.id,
    rfl, CartesianMonoidalCategory.hom_ext _ _ ?_ rfl⟩, rfl, rfl, fun _ ↦ rfl⟩
  refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_)))
  exact funext fun _ ↦ rfl

end Product

section Shapes

variable {P : Type u} [Preorder P]

/-- The cone shape has its apex at `0` and the diagram at `1`. -/
theorem coneShape_values (hb : ∀ a ∈ ({1, 2} : Set (Fin 3)), 0 ≤ a) :
    coneShape ({1, 2} : Set (Fin 3)) 0 hb (0, ⟨2, Or.inr rfl⟩) = 0 ∧
      coneShape ({1, 2} : Set (Fin 3)) 0 hb (1, ⟨2, Or.inr rfl⟩) = 2 :=
  ⟨rfl, rfl⟩

/-- The cocone shape has the diagram at `0` and its apex at `1`. -/
theorem coconeShape_values (ht : ∀ a ∈ ({0, 1} : Set (Fin 3)), a ≤ 2) :
    coconeShape ({0, 1} : Set (Fin 3)) 2 ht (0, ⟨0, Or.inl rfl⟩) = 0 ∧
      coconeShape ({0, 1} : Set (Fin 3)) 2 ht (1, ⟨0, Or.inl rfl⟩) = 2 :=
  ⟨rfl, rfl⟩

/-- The map of nerves of a monotone map on `{0 < 1} × A` takes the vertices over each end to its
values there, as seen on the cocone shape of `{0, 1}` in the chain `0 < 1 < 2`. -/
theorem prodNerveMap_values (ht : ∀ a ∈ ({0, 1} : Set (Fin 3)), a ≤ 2) :
    (prodNerveMap (coconeShape ({0, 1} : Set (Fin 3)) 2 ht)).app _
        (InitialVertex.V 0, nerveEquiv.symm ⟨1, Or.inr rfl⟩) = nerveEquiv.symm 1 ∧
      (prodNerveMap (coconeShape ({0, 1} : Set (Fin 3)) 2 ht)).app _
        (InitialVertex.V 1, nerveEquiv.symm ⟨1, Or.inr rfl⟩) = nerveEquiv.symm 2 :=
  ⟨NerveCube.prodNerveMap_app _ 0 _, NerveCube.prodNerveMap_app _ 1 _⟩

/-- The nerve of the inclusion of a subset takes each of its vertices to the same element. -/
theorem nerveIncl_vertex (A : Set P) (a : A) :
    (nerveIncl A).app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm a.1 :=
  NerveCube.nerveIncl_app A _

/-- The inclusion of `{0, 1}` into the chain `0 < 1 < 2` keeps each element. -/
theorem nerveIncl_vertex_chain (a : ({0, 1} : Set (Fin 3))) :
    (nerveIncl ({0, 1} : Set (Fin 3))).app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm a.1 :=
  nerveIncl_vertex _ a

/-- The legs of a cone go from its apex to the diagram. -/
theorem legsMap_coneLegs {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    (legsMap (coneLegs c)).app _ (InitialVertex.V 0, k) = coneApex c ∧
      (legsMap (coneLegs c)).app _ (InitialVertex.V 1, k) = p.app _ k :=
  ⟨(NerveCube.legsMap_app _ _ k).trans (NerveLimit.ev₂_coneLegs_zero p c k),
    (NerveCube.legsMap_app _ _ k).trans (NerveLimit.ev₂_coneLegs_one p c k)⟩

/-- The legs of a cocone go from the diagram to its apex. -/
theorem legsMap_coconeLegs {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    (legsMap (coconeLegs c)).app _ (InitialVertex.V 0, k) = p.app _ k ∧
      (legsMap (coconeLegs c)).app _ (InitialVertex.V 1, k) = coconeApex c :=
  ⟨(NerveCube.legsMap_app _ _ k).trans (ChainColimit.ev₂_legs_zero p c k),
    (NerveCube.legsMap_app _ _ k).trans (ChainColimit.ev₂_legs_one p c k)⟩

/-- On a diagram of one vertex in the chain `0 < 1` the legs of a cone go from its apex to that
vertex. -/
theorem legsMap_coneLegs_chain (p : nerve (Fin 1) ⟶ nerve (Fin 2)) (c : (coneSpace p) _⦋0⦌)
    (k : (nerve (Fin 1)) _⦋0⦌) :
    (legsMap (coneLegs c)).app _ (InitialVertex.V 0, k) = coneApex c ∧
      (legsMap (coneLegs c)).app _ (InitialVertex.V 1, k) = p.app _ k :=
  legsMap_coneLegs c k

/-- The nerve of a subset embeds as the full simplicial subset on its elements: no two simplices
have the same image, and a simplex is an image exactly when all of its vertices lie in the
subset. -/
theorem nerveIncl_full (A : Set P) (n : ℕ) :
    Function.Injective ((nerveIncl A).app (op ⦋n⦌)) ∧
      ∀ s : (nerve P) _⦋n⦌, s ∈ Set.range ((nerveIncl A).app (op ⦋n⦌)) ↔ ∀ i, s.obj i ∈ A := by
  refine ⟨fun s t h ↦ CategoryTheory.Functor.ext
      (fun i ↦ Subtype.ext (CategoryTheory.Functor.congr_obj h i))
      fun _ _ _ ↦ Subsingleton.elim _ _, fun s ↦ ⟨?_, fun hs ↦ ?_⟩⟩
  · rintro ⟨t, rfl⟩ i
    exact (t.obj i).2
  · exact ⟨Monotone.functor (f := fun i ↦ (⟨s.obj i, hs i⟩ : A))
        fun _ _ h ↦ (s.monotone h : s.obj _ ≤ s.obj _),
      CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- A monotone map taking `A` into `B` takes the inclusion of the one to that of the other. -/
theorem nerveIncl_natural {Q : Type u} [Preorder Q] {A : Set P} {B : Set Q} (f : P →o Q)
    (g : A →o B) (h : ∀ a, (g a : Q) = f a) :
    nerveIncl A ≫ orderNerveMap f = orderNerveMap g ≫ nerveIncl B :=
  nerve_hom_ext_of_vertices (nerveEquiv.symm.surjective.forall.2 fun a ↦
    nerveEquiv.injective (h a).symm)

/-- The definition of `nerveIncl` makes no choice: it is the only map from the nerve of a subset to
the nerve of the preorder that is natural in the preorder and the subset. -/
theorem eq_nerveIncl_of_natural
    (F : ∀ (P : Type u) [Preorder P] (A : Set P), orderNerve A ⟶ orderNerve P)
    (hF : ∀ {P Q : Type u} [Preorder P] [Preorder Q] {A : Set P} {B : Set Q} (f : P →o Q)
      (g : A →o B), (∀ a, (g a : Q) = f a) → F P A ≫ orderNerveMap f = orderNerveMap g ≫ F Q B)
    (A : Set P) : F P A = nerveIncl A := by
  refine nerve_hom_ext_of_vertices (nerveEquiv.symm.surjective.forall.2 fun a ↦ ?_)
  have h := hF (A := Set.univ) (B := A) (OrderHom.const PUnit.{u + 1} a.1) (OrderHom.const _ a)
    fun _ ↦ rfl
  have h' := congrArg (fun g ↦ nerveEquiv (g.app (op ⦋0⦌) (nerveEquiv.symm ⟨⟨⟩, trivial⟩))) h
  exact nerveEquiv.injective (h'.symm.trans rfl)

/-- The `k`-cube has `2 ^ k` vertices. -/
theorem card_cube_vertices (k : ℕ) : Nat.card ((cube.{u} k) _⦋0⦌) = 2 ^ k := by
  exact (Nat.card_congr (nerveEquiv.trans Equiv.ulift)).trans (by simp)

/-- The edges of the cube run along inclusions: there is one from `∅` to `{0}` and none back. -/
theorem cube_edges :
    Nonempty (Edge (X := cube.{0} 1) (nerveEquiv.symm ⟨∅⟩) (nerveEquiv.symm ⟨{0}⟩)) ∧
      IsEmpty (Edge (X := cube.{0} 1) (nerveEquiv.symm ⟨{0}⟩) (nerveEquiv.symm ⟨∅⟩)) :=
  ⟨⟨nerve.edgeMk (homOfLE (Finset.empty_subset _))⟩, ⟨fun e ↦ by
    have h : ({0} : Finset (Fin 1)) ⊆ ∅ := (nerve.homEquiv e).le
    simp at h⟩⟩

end Shapes

section ParallelMaps

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory

/-- The exponential law: every map `Δ[1] × K → X` is the legs map of exactly one vertex of
`[K, [Δ[1], X]]`. -/
theorem legsMap_bijective {K X : SSet.{u}} :
    Function.Bijective (legsMap : ((ihom K).obj (sHom Δ[1] X)) _⦋0⦌ → (Δ[1] ⊗ K ⟶ X)) := by
  let e : K ≅ K ⊗ (Δ[0] : SSet.{u}) :=
    ⟨lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K), fst _ _, lift_fst _ _,
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have h : (legsMap : ((ihom K).obj (sHom Δ[1] X)) _⦋0⦌ → (Δ[1] ⊗ K ⟶ X)) =
      fun v ↦ uncurry (e.hom ≫ uncurry (yonedaEquiv.symm v)) :=
    funext fun v ↦ (uncurry_eq _).symm
  rw [h]
  exact ⟨fun a b hab ↦ yonedaEquiv.symm.injective
      (uncurry_injective ((Iso.cancel_iso_hom_left e _ _).1 (uncurry_injective hab))),
    fun f ↦ ⟨yonedaEquiv (curry (e.inv ≫ curry f)), by
      refine Eq.trans (congrArg (fun g ↦ uncurry (e.hom ≫ uncurry g))
        (yonedaEquiv.symm_apply_apply (curry (e.inv ≫ curry f)))) ?_
      rw [uncurry_curry, Iso.hom_inv_id_assoc, uncurry_curry]⟩⟩

noncomputable section

namespace Idempotent

/-- The category with one object `*` and two endomorphisms, `1` and an idempotent `0`. -/
abbrev C : Type := SingleObj (Fin 2)

/-- The endomorphisms of `*`. -/
abbrev E0 : Type := (SingleObj.star (Fin 2) : C) ⟶ SingleObj.star (Fin 2)

/-- The idempotent endomorphism. -/
abbrev e : E0 := (0 : Fin 2)

/-- The edge `0 : * ⟶ *`, as a diagram on the nerve of the chain `0 < 1`. -/
def edgeDiagram : nerve (Fin 2) ⟶ nerve C := nerveMap (ComposableArrows.mk₁ e)

/-- The composable pair `0`, `m`. -/
def pair (m : E0) : Fin 3 ⥤ C :=
  ComposableArrows.mk₂ e m

/-- The place of the vertex `(a, t)` of a moving cocone: `0` for the diagram, then the two
apexes. -/
def psi (a t : Fin 2) : Fin 3 := if a = 0 then 0 else if t = 0 then 1 else 2

/-- `psi` is monotone. -/
theorem psi_mono : ∀ a a' t t' : Fin 2, a ≤ a' → t ≤ t' → psi a t ≤ psi a' t' := by
  unfold psi; decide

/-- The map of nerves given by `psi`. -/
def shape (K : SSet.{0}) : (Δ[1] : SSet.{0}) ⊗ (K ⊗ Δ[1]) ⟶ nerve (Fin 3) where
  app _ := ↾fun x ↦ Monotone.functor (f := fun i ↦ psi ((stdSimplex.objEquiv x.1).toOrderHom i)
    ((stdSimplex.objEquiv x.2.2).toOrderHom i)) fun _ _ h ↦ psi_mono _ _ _ _
      ((stdSimplex.objEquiv x.1).toOrderHom.monotone h)
      ((stdSimplex.objEquiv x.2.2).toOrderHom.monotone h)
  naturality _ _ _ := rfl

/-- The edge from the first apex to the second. -/
def apexShape : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 3) where
  app _ := ↾fun x ↦ Monotone.functor (f := fun i ↦ psi 1 ((stdSimplex.objEquiv x).toOrderHom i))
    fun _ _ h ↦ psi_mono _ _ _ _ le_rfl ((stdSimplex.objEquiv x).toOrderHom.monotone h)
  naturality _ _ _ := rfl

/-- The vertex `0` of the chain. -/
abbrev A : Set (Fin 2) := {0}

/-- `1` lies above `0`. -/
theorem le_one : ∀ a ∈ A, a ≤ (1 : Fin 2) := fun a _ ↦ Fin.le_last a

/-- At the diagram end the moving cocone is the diagram. -/
theorem face_zero (m : E0) :
    ((const (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) :
      (Δ[0] : SSet.{0}) ⟶ Δ[1]) ▷ (nerve A ⊗ Δ[1])) ≫ shape (nerve A) ≫ nerveMap (pair m) =
      snd _ _ ≫ fst _ _ ≫ nerveIncl A ≫ edgeDiagram := by
  apply NervePushout.esep_nerve C
  rintro ⟨t, k, b⟩
  exact ComposableArrows.ext₁ rfl rfl (by
    have h0 : ∀ i, (k.obj i).1 = 0 := fun i ↦ (k.obj i).2
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    have hq : ∀ (a b : Fin 2) (h : a ≤ b), a = 0 → b = 0 →
        (ComposableArrows.mk₁ e).map (homOfLE h) = 𝟙 _ := by
      rintro a b h rfl rfl; rfl
    have hF : ∀ (a b : Fin 3) (h : a ≤ b), a = 0 → b = 0 → (pair m).map (homOfLE h) = 𝟙 _ := by
      rintro a b h rfl rfl; rfl
    exact ((hF 0 0 le_rfl rfl rfl).trans
      (hq _ _ (k.map (homOfLE (Fin.zero_le _))).le (h0 _) (h0 1)).symm))

/-- At the apex end the moving cocone is the edge between the apexes. -/
theorem face_one (m : E0) :
    ((const (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) :
      (Δ[0] : SSet.{0}) ⟶ Δ[1]) ▷ (nerve A ⊗ Δ[1])) ≫ shape (nerve A) ≫ nerveMap (pair m) =
      snd _ _ ≫ snd _ _ ≫ apexShape ≫ nerveMap (pair m) := rfl

/-- An endomorphism `m` of `*` as an edge of the space of cocones under the diagram on `0`. -/
def movingCocone (m : E0) : (Δ[1] : SSet.{0}) ⟶ coconeSpace (nerveIncl A ≫ edgeDiagram) :=
  pullback.lift ((NervePushout.expIhom _ _).Φ.symm ((NervePushout.expSHom Δ[1] (nerve C)).Φ.symm
      (shape (nerve A) ≫ nerveMap (pair m))))
    (apexShape ≫ nerveMap (pair m))
    (NervePushout.cocone_cond _ _ (face_zero m) (face_one m))

/-- The legs of the edge of cocones of `m`. -/
theorem legs_movingCocone (m : E0) :
    NervePushout.simplexLegs (yonedaEquiv (movingCocone m)) =
      shape (nerve A) ≫ nerveMap (pair m) := by
  rw [NervePushout.simplexLegs, movingCocone, ← yonedaEquiv_comp, pullback.lift_fst,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The apex of the edge of cocones of `m` is `m`. -/
theorem apex_movingCocone (m : E0) :
    (pullback.snd _ _ : coconeSpace (nerveIncl A ≫ edgeDiagram) ⟶ _).app _
        (yonedaEquiv (movingCocone m)) =
      ComposableArrows.mk₁ m := by
  rw [← yonedaEquiv_comp, movingCocone, pullback.lift_snd]
  exact ComposableArrows.ext₁ rfl rfl (by
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl)

/-- The edge of cocones of `m` begins and ends at the cocone with leg `0` when `0 ≫ m = 0`. -/
theorem ends_movingCocone (m : E0) (hm : e ≫ m = e)
    (c : (coconeSpace (nerveIncl A ≫ edgeDiagram)) _⦋0⦌)
    (hl : legsMap (coconeLegs c) = prodNerveMap (coconeShape A 1 le_one) ≫ edgeDiagram)
    (i : Fin 2) : (coconeSpace _).δ i (yonedaEquiv (movingCocone m)) = c := by
  refine NervePushout.coconeSpace_vertex_ext (ComposableArrows.ext₀ rfl) fun x ↦ ?_
  have h := congrArg (fun G ↦ G.app (op ⦋1⦌) (NervePushout.ι₁, (nerve A).σ 0 x)) hl
  refine Eq.trans ?_ h.symm
  show (NervePushout.simplexLegs ((coconeSpace _).map (SimplexCategory.δ i).op _)).app _ _ = _
  rw [NervePushout.simplexLegs_map, legs_movingCocone]
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  obtain ⟨⟨x, hx⟩, rfl⟩ := nerveEquiv.symm.surjective x
  obtain rfl : x = 0 := hx
  fin_cases i
  · exact hm
  · rfl

/-- In a category with parallel maps a colimit over a set depends on the legs: the object `*` is a
colimit of itself, but not through the idempotent edge `0`, which the endomorphisms `1` and `0`
both carry to itself. -/
theorem not_isColimitOver_idempotent : ¬ IsColimitOver edgeDiagram A 1 le_one := by
  rintro ⟨c, -, hl, hc⟩
  have hE : ∀ m : E0, e ≫ m = e → ∃ E : Edge c c,
      (pullback.snd _ _ : coconeSpace (nerveIncl A ≫ edgeDiagram) ⟶ _).app _ E.edge =
        ComposableArrows.mk₁ m := fun m hm ↦
    ⟨Edge.mk _ (ends_movingCocone m hm c hl 1) (ends_movingCocone m hm c hl 0),
      apex_movingCocone m⟩
  obtain ⟨E₀, h₀⟩ := hE (𝟙 _) (Category.comp_id _)
  obtain ⟨E₁, h₁⟩ := hE e rfl
  have h := app_edge_eq_of_isHomInitial hc (pullback.snd _ _) E₀ E₁
  rw [h₀, h₁] at h
  exact absurd (show (1 : Fin 2) = 0 from NervePushout.mk₁_inj h) (by decide)

open NerveConeConverse HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic in
/-- A limit over a set depends on the legs too: the square of `*` with every edge out of its first
corner the idempotent `0` and the others `1` is not cartesian, since both `1` and `0` factor its
cone through itself. -/
theorem not_isLimitOver_idempotent :
    ¬ IsLimitOver (nerveMap (nonemptyIndicator.monotone.functor ⋙ ComposableArrows.mk₁ e))
      {U | U.down.Nonempty} ⟨∅⟩ fun U _ ↦ Finset.empty_subset U.down := fun h ↦ by
  obtain ⟨L⟩ := isLimit_sqCone_of_isCartesianCube _ h
  have key : (𝟙 _ : E0) = e := L.hom_ext fun j ↦ by
    obtain ⟨⟨U⟩, hU⟩ := j
    have hU' : U.Nonempty := hU
    fin_cases U <;> first | (exact absurd hU' (by decide)) | rfl
  exact absurd (show (1 : Fin 2) = 0 from key) (by decide)

end Idempotent

end

end ParallelMaps

section JoinFunctor

open MonoidalCategory CartesianMonoidalCategory

variable {n : ℕ} {P : Type u}

/-- The vertices of a map of two variables with the second one frozen. -/
theorem lift_const_right_app {K X Y : SSet.{u}} (F : K ⊗ X ⟶ Y) (x : X _⦋0⦌) (k : K _⦋0⦌) :
    (lift (𝟙 K) (const x) ≫ F).app (op ⦋0⦌) k = F.app (op ⦋0⦌) (k, x) :=
  congrArg (fun v : X _⦋0⦌ ↦ F.app (op ⦋0⦌) (k, v)) (InitialVertex.const_app_zero x k)

/-- The vertices of a map of two variables with the first one frozen. -/
theorem lift_const_left_app {K X Y : SSet.{u}} (F : K ⊗ X ⟶ Y) (k : K _⦋0⦌) (x : X _⦋0⦌) :
    (lift (const k) (𝟙 X) ≫ F).app (op ⦋0⦌) x = F.app (op ⦋0⦌) (k, x) :=
  congrArg (fun v : K _⦋0⦌ ↦ F.app (op ⦋0⦌) (v, x)) (InitialVertex.const_app_zero k x)

/-- In the nerve of a partial order with a greatest element `⊤` a join functor keeps an element for
the empty subset and takes it to `⊤` for every other one. -/
theorem joinFunctor_app [PartialOrder P] [OrderTop P] (J : JoinFunctor n (nerve P))
    (S : ULift.{u} (Finset (Fin (n + 1)))) (x : P) :
    J.obj.app (op ⦋0⦌) (nerveEquiv.symm S, nerveEquiv.symm x) =
      nerveEquiv.symm (if S.down = ∅ then x else ⊤) := by
  split_ifs with hS
  · obtain rfl : S = ⟨∅⟩ := ULift.ext _ _ hS
    exact (lift_const_left_app J.obj (nerveEquiv.symm ⟨∅⟩) (nerveEquiv.symm x)).symm.trans
      (congrArg (fun F : nerve P ⟶ nerve P ↦ F.app (op ⦋0⦌) (nerveEquiv.symm x)) J.obj_empty)
  · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 hS
    refine nerveEquiv.injective ((top_unique ?_).trans (Equiv.apply_symm_apply _ _).symm)
    have hsS : (⟨{s}⟩ : ULift.{u} (Finset (Fin (n + 1)))) ≤ S := Finset.singleton_subset_iff.2 hs
    exact ((isHomTerminal_app_iff _ _).1 (J.isFinal (nerveEquiv.symm x) s) ⊤).trans
      ((value_monotone _ hsS).trans_eq (congrArg nerveEquiv (lift_const_right_app J.obj _ _)))

/-- Such a join functor exists. -/
theorem nonempty_joinFunctor [PartialOrder P] [OrderTop P] :
    Nonempty (JoinFunctor n (nerve P)) := by
  let f : ULift.{u} (Finset (Fin (n + 1))) × P →o P :=
    ⟨fun z ↦ if z.1.down = ∅ then z.2 else ⊤, fun z z' h ↦ by
      show (if z.1.down = ∅ then z.2 else ⊤) ≤ if z'.1.down = ∅ then z'.2 else ⊤
      split_ifs with h₁ h₂ h₂
      exacts [h.2, le_top, absurd (Finset.subset_empty.1 (h₂ ▸ (h.1 : z.1.down ⊆ z'.1.down))) h₁,
        le_rfl]⟩
  let F : cube.{u} (n + 1) ⊗ nerve P ⟶ nerve P :=
    { app := fun _ ↦ ↾fun z ↦ Monotone.functor (f := fun i ↦ f (z.1.obj i, z.2.obj i))
        fun _ _ h ↦ f.monotone ⟨z.1.monotone h, z.2.monotone h⟩
      naturality := fun _ _ _ ↦ rfl }
  have hF : ∀ (x : P) (S : ULift.{u} (Finset (Fin (n + 1)))),
      value (lift (𝟙 (cube.{u} (n + 1))) (const (nerveEquiv.symm x)) ≫ F) S =
        if S.down = ∅ then x else ⊤ := fun x S ↦
    congrArg nerveEquiv (lift_const_right_app F _ _)
  refine ⟨⟨F, nerve_hom_ext_of_vertices fun v ↦ ?_, fun x ↦ ?_, fun x s ↦ ?_⟩⟩
  · refine (lift_const_left_app F _ v).trans (ComposableArrows.ext₀ ?_)
    show (if (∅ : Finset (Fin (n + 1))) = ∅ then v.obj 0 else ⊤) = v.obj 0
    exact if_pos rfl
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    refine (isStronglyCocartesianCube_iff _).2 fun T ↦ ⟨?_, fun y hy ↦ ?_⟩
    · rintro _ ⟨U, ⟨hU, -⟩, rfl⟩
      exact value_monotone _ hU
    · rcases T.down.eq_empty_or_nonempty with hT | ⟨s, hs⟩
      · exact hy ⟨T, ⟨le_rfl, by simp [hT]⟩, rfl⟩
      · have hsT : (⟨{s}⟩ : ULift.{u} (Finset (Fin (n + 1)))) ≤ T :=
          Finset.singleton_subset_iff.2 hs
        refine le_of_eq_of_le ?_ (hy ⟨⟨{s}⟩, ⟨hsT, by simp⟩, rfl⟩)
        rw [hF, hF, if_neg (Finset.ne_empty_of_mem hs), if_neg (Finset.singleton_ne_empty s)]
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    refine (isHomTerminal_app_iff _ _).2 fun b ↦ ?_
    rw [hF, if_neg (Finset.singleton_ne_empty s)]
    exact le_top

end JoinFunctor

section IteratedPrecomp

open MonoidalCategory CartesianMonoidalCategory

variable {n : ℕ} {C E : SSet.{u}} (J : JoinFunctor n C)

/-- The nonempty subsets of `{0, …, n}`. -/
abbrev nonemptySubsets (n : ℕ) : Set (ULift.{u} (Finset (Fin (n + 1)))) :=
  Set.ofPred fun U ↦ U.down.Nonempty

/-- The functor `C_S : C ⟶ C`, the value of a join functor at the subset `S`. -/
noncomputable def joinAt (S : ULift.{u} (Finset (Fin (n + 1)))) : C ⟶ C :=
  lift (const (nerveEquiv.symm S)) (𝟙 C) ≫ J.obj

/-- Precomposition with a join functor takes a functor `F` and a nonempty subset `S` to
`F ∘ C_S`. -/
theorem homOfVertex_precomp (F : ((ihom C).obj E) _⦋0⦌) (S : nonemptySubsets.{u} n) :
    homOfVertex ((J.precomp E).app _ (F, nerveEquiv.symm S)) = joinAt J S.1 ≫ homOfVertex F := by
  let v : (Δ[0] : SSet.{u}) ⟶ (ihom C).obj E ⊗ nerve _ := yonedaEquiv.symm (F, nerveEquiv.symm S)
  have hv : yonedaEquiv.symm ((J.precomp E).app _ (F, nerveEquiv.symm S)) = v ≫ J.precomp E := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp]
    exact (Equiv.apply_symm_apply _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _).symm)
  have h₁ : v ≫ fst _ _ = yonedaEquiv.symm F := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp]
    exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _).symm
  have h₂ : v ≫ snd _ _ ≫ nerveIncl _ = const (nerveEquiv.symm S.1) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp]
    exact congrArg _ (Equiv.apply_symm_apply _ _)
  unfold homOfVertex
  rw [hv, JoinFunctor.precomp, ← curry_natural_left, uncurry_curry, uncurry_eq, joinAt]
  simp only [lift_whiskerLeft_assoc, comp_lift_assoc, lift_fst, lift_snd_assoc, Category.assoc,
    h₁, h₂, Category.comp_id]
  congr 2

/-- Two precompositions take `F` and the subsets `S₁`, `S₂` to `F ∘ C_{S₁} ∘ C_{S₂}`, in this
order. -/
theorem homOfVertex_iteratedPrecomp_two (F : ((ihom C).obj E) _⦋0⦌)
    (S₁ S₂ : nonemptySubsets.{u} n) :
    homOfVertex ((J.iteratedPrecomp E 2).app _
      ((F, nerveEquiv.symm S₁), nerveEquiv.symm S₂)) =
        joinAt J S₂.1 ≫ joinAt J S₁.1 ≫ homOfVertex F :=
  (homOfVertex_precomp J _ S₂).trans (congrArg (joinAt J S₂.1 ≫ ·) (homOfVertex_precomp J F S₁))

/-- Precomposition leaves a constant functor as it is. So it is no cross-effect, which would take
a constant functor to a final one. -/
theorem homOfVertex_iteratedPrecomp_const (e : E _⦋0⦌) (S : nonemptySubsets.{u} n) :
    homOfVertex ((J.iteratedPrecomp E 1).app _ (diagramVertex (const e), nerveEquiv.symm S)) =
      const e := by
  refine (homOfVertex_precomp J _ S).trans ?_
  simp only [homOfVertex, diagramVertex, Equiv.symm_apply_apply, uncurry_curry, comp_const]

end IteratedPrecomp

end SSet.ExcisiveSanity
