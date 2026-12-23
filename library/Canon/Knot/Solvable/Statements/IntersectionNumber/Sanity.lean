/-
Tests for intersection numbers of middle homology classes.
-/
import Canon.Knot.Solvable.Statements.IntersectionNumber
import Canon.Knot.Solvable.Statements.IntersectionNumber.Witnesses.BilinearForm
import Canon.Knot.Solvable.Statements.IntersectionNumber.Witnesses.NumberPiece
import Canon.Lemmas.Manifold.TorusIntersectionForm
import Canon.Lemmas.RelativeCohomology.CupCover
import Canon.Lemmas.MixedLemmas.HalfSolvable.ClosedDual
import Canon.Lemmas.TopManifold.Basic
import Canon.TopologicalFour.HCobordism.Witnesses.ProjectivePlane

/-!
# Tests for intersection numbers

* Two classes have exactly one intersection number, and the numbers are the values of a bilinear
  form, symmetric up to the sign `(-1)ᵏ`.  On closed smooth manifolds this is the intersection form
  of the library.
* On the torus the two circles have the number `1`, and `-1` in the other order; on the complex
  projective plane a class has the number `1` with itself.
* Open embeddings that preserve the orientation keep the intersection numbers, and the opposite
  orientation changes their sign.  Classes carried by disjoint sets have the number zero.
-/

noncomputable section

namespace MixedLemmas.IntersectionNumberSanity

open AlgebraicTopology CategoryTheory Manifold Module TopManifold
open scoped Manifold

section General

variable {X : Type} [TopologicalSpace X] {k : ℕ} (hX : IsTopologicalManifold (k + k) X) (hk : 0 < k)
  (o : TopManifold.Orientation (k + k) X)

include hX hk

/-- **Two classes have exactly one intersection number.** -/
theorem existsUnique (x y) : ∃! m, IsIntersectionNumber o x y m :=
  (exists_isIntersectionNumber hX hk o x y).imp fun _ h => ⟨h, fun _ h' => h'.eq hX hk h⟩

/-- **The intersection form.**  The intersection numbers are the values of a bilinear form, which is
symmetric up to the sign `(-1)ᵏ`. -/
theorem exists_bilinForm : ∃ B : LinearMap.BilinForm ℤ (((singularHomologyFunctor
    (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)),
    (∀ x y, B y x = (-1) ^ k * B x y) ∧ ∀ x y m, IsIntersectionNumber o x y m ↔ m = B x y :=
  exists_bilinForm_isIntersectionNumber hX hk o

omit hX hk

/-- The opposite orientation changes the sign. -/
theorem opposite {o o' : TopManifold.Orientation (k + k) X}
    (ho : ∀ p, (o'.toFun p).val = -(o.toFun p).val) {x y m} (h : IsIntersectionNumber o x y m) :
    IsIntersectionNumber o' x y (-m) :=
  h.neg_orientation ho

end General

section Piece

variable {T X : Type} [TopologicalSpace T] [TopologicalSpace X] [T2Space X] {k : ℕ}
  {oT : TopManifold.Orientation (k + k) T} {o : TopManifold.Orientation (k + k) X} {f : C(T, X)}
  {x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of T)} {m : ℤ}

/-- **Open pieces.**  An orientation-preserving open embedding keeps the intersection numbers. -/
theorem openPiece (hf : Topology.IsOpenEmbedding f) (ho : oT.PreservesOn o f Set.univ)
    (h : IsIntersectionNumber oT x y m) : IsIntersectionNumber o
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom x)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom y) m :=
  h.map_isOpenEmbedding hf ho

/-- **Disjoint classes** have the intersection number zero: one comes from an open piece, the other
from a space mapped to the interior outside the piece. -/
theorem disjoint (hf : Topology.IsOpenEmbedding f) (ho : oT.PreservesOn o f Set.univ)
    (h : IsIntersectionNumber oT x y m) {S : Type} [TopologicalSpace S] (s : C(S, X))
    (hs : ∀ u, s u ∈ manifoldInterior (k + k) X) (hsf : ∀ u, s u ∉ Set.range f) (z) :
    IsIntersectionNumber o
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom x)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom s)).hom z) 0 :=
  h.zero_of_disjoint hf ho s hs hsf z

end Piece

section Closed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [SecondCountableTopology M] {k : ℕ}

/-- **Closed manifolds.**  On a closed oriented smooth manifold the intersection numbers are the
values of the intersection form `Q`, for the orientation represented by the fundamental cycles. -/
theorem isIntersectionNumber_iff (hk : 0 < k) {o : Manifold.Orientation I M}
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))} (hQ : IsHomologyIntersectionForm o Q) :
    ∃ o' : TopManifold.Orientation (k + k) M,
      (∀ z, IsFundamentalCycle o
          (singularChainPush (k + k) (interiorInclusion (k + k) M) z) →
        ∀ p, relChainClass {p}ᶜ (k + k) z = (o'.toFun p).val) ∧
      ∀ x y m, IsIntersectionNumber o' x y m ↔ m = Q x y := by
  obtain ⟨o', ho', μ, hμ, hμ0, hα⟩ := exists_dual_of_isHomologyIntersectionForm hk hQ
  have hn : finrank ℝ E = k + k := hμ.1
  have hX : IsTopologicalManifold (k + k) M :=
    isTopologicalManifold_of_forall_exists_euclidean_chart (exists_euclidean_chart I hn)
  have : NeZero (k + k) := ⟨by omega⟩
  have hu : manifoldInterior (k + k) M = Set.univ :=
    Set.eq_univ_of_forall (mem_manifoldInterior I hn)
  have : CompactSpace ↥(manifoldInterior (k + k) M) :=
    isCompact_iff_compactSpace.1 (hu ▸ isCompact_univ)
  refine ⟨o', ho', fun x y m => ?_⟩
  obtain ⟨x', rfl⟩ := (bijective_homologyMap_manifoldInterior hX k).2 x
  obtain ⟨y', rfl⟩ := (bijective_homologyMap_manifoldInterior hX k).2 y
  obtain ⟨α, hα, hv⟩ := hα x'
  have h : IsIntersectionNumber o' _ _ (Q _ _) :=
    ⟨x', y', Set.univ, μ, ⟨α.1, Set.compl_univ ▸ mem_relativeCochains_empty _, α.2⟩, rfl, rfl,
      isCompact_univ, by rw [hμ0]; exact zero_mem _, fun p _ => ho' μ hμ p, hα, hv y'⟩
  exact ⟨fun h' => h'.eq hX hk h, fun h' => h' ▸ h⟩

end Closed

/-- **The torus.**  With its standard orientation the two circles have the intersection number `1`,
and `-1` in the other order. -/
theorem torus : ∃ o : TopManifold.Orientation (1 + 1) (FlatTorus 2),
    (∀ z, IsFundamentalCycle (FlatTorus.orientation 2)
        (singularChainPush (1 + 1) (interiorInclusion (1 + 1) (FlatTorus 2)) z) →
      ∀ p, relChainClass {p}ᶜ (1 + 1) z = (o.toFun p).val) ∧
    (∀ x y m, IsIntersectionNumber o x y m ↔ m = FlatTorus.homologyForm x y) ∧
    IsIntersectionNumber o FlatTorus.circleOne FlatTorus.circleTwo 1 ∧
    IsIntersectionNumber o FlatTorus.circleTwo FlatTorus.circleOne (-1) := by
  obtain ⟨o, ho, h⟩ := isIntersectionNumber_iff one_pos
    FlatTorus.isHomologyIntersectionForm_homologyForm
  exact ⟨o, ho, h, (h _ _ _).2 FlatTorus.homologyForm_circleOne_circleTwo.symm,
    (h _ _ _).2 FlatTorus.homologyForm_circleTwo_circleOne.symm⟩

/-- **The complex projective plane.**  A class has the intersection number `1` with itself. -/
theorem projectivePlane : ∃ (o : TopManifold.Orientation (2 + 2) Kirby.ProjectivePlane) (x : _),
    IsIntersectionNumber o x x 1 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4))
    Kirby.ProjectivePlane
  obtain ⟨Q, hQ, x, hx, -⟩ := TopologicalFour.HCobordism.exists_planeForm
  obtain ⟨o, ho, h⟩ := isIntersectionNumber_iff two_pos hQ
  rcases hx with hx | hx
  · exact ⟨o, x, (h x x 1).2 hx.symm⟩
  · obtain ⟨o', ho'⟩ := exists_orientation_neg o
    exact ⟨o', x, ((h x x (-1)).2 hx.symm).neg_orientation ho'⟩

end MixedLemmas.IntersectionNumberSanity

end
