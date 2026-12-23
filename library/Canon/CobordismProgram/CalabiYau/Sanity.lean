import Canon.Bordism.Higher.CobordismCategory
import Canon.CobordismProgram.CalabiYau
import Canon.CobordismProgram.HalfDualizable.Sanity
import Canon.Lemmas.Bordism.Higher.CircleLoop
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.CobordismProgram.CalabiYau.CellFace
import Canon.Lemmas.CobordismProgram.CalabiYau.CounitIdentification
import Canon.Lemmas.CobordismProgram.CalabiYau.CounitModel
import Canon.Lemmas.CobordismProgram.CalabiYau.CutMiddle
import Canon.Lemmas.CobordismProgram.CalabiYau.DiscModel
import Canon.Lemmas.CobordismProgram.CalabiYau.EmptinessLift
import Canon.Lemmas.CobordismProgram.CalabiYau.FrameTurns
import Canon.Lemmas.CobordismProgram.CalabiYau.FullSubspace
import Canon.Lemmas.CobordismProgram.CalabiYau.ModelUnique
import Canon.Lemmas.CobordismProgram.CalabiYau.MovingCounit
import Canon.Lemmas.CobordismProgram.CalabiYau.MovingValues
import Canon.Lemmas.CobordismProgram.CalabiYau.OffEquatorCut
import Canon.Lemmas.CobordismProgram.CalabiYau.PathIso
import Canon.Lemmas.CobordismProgram.CalabiYau.PlaneCut
import Canon.Lemmas.CobordismProgram.CalabiYau.PlaneDisc
import Canon.Lemmas.CobordismProgram.CalabiYau.RingLift
import Canon.Lemmas.CobordismProgram.CalabiYau.RoundDiscs.Base
import Canon.Lemmas.CobordismProgram.CalabiYau.ShiftedDisc
import Canon.Lemmas.CobordismProgram.CalabiYau.TiltedCut
import Canon.Lemmas.CobordismProgram.CalabiYau.TrivialLift
import Canon.Lemmas.CobordismProgram.CalabiYau.TurningDisc
import Canon.Lemmas.CobordismProgram.CalabiYau.TwoPointTarget
import Canon.Lemmas.CobordismProgram.CalabiYau.ZeroLift
import Canon.Lemmas.CobordismProgram.MonotoneSquareAdjoint
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.ZeroLineSquareComplete

/-!
# Tests for Calabi–Yau objects

The counits are tested in the 2-category of the unit and `Z`, with truth values as 1-morphisms
and 2-morphisms in one direction.  With the 2-morphisms going upwards `Z ⟶ 1` is left adjoint to
`1 ⟶ Z`.

* A counit starts at the composite of the pair.
* The counit of an adjunction, given by an edge, is one for its own triangle: the strict notion is
  contained in this one; going upwards every counit is of this strict kind.
* Example: going upwards, the 2-morphism from `1 ⟶ Z ⟶ 1` to the identity of the unit is a counit.
* Non-examples: the identity of `1 ⟶ Z ⟶ 1`; any 2-morphism for the pair `Z ⟶ 1 ⟶ Z`; going
  downwards, any 2-morphism for the pair `1 ⟶ Z ⟶ 1`.

* Where the triangle identities are seen: in the 2-category of the unit and `Z` with 2-morphisms in
  both directions the identity of the identity of the unit is a counit, and the zero endomorphism,
  parallel to it, is none.

The round discs and the lifts:

* There is a round disc with a cut circle, and discs in every plane with every tilt, untilted ones
  among them; every round disc has a nonempty circle at the lower end, nothing at the upper one, and
  an isometric structure over one point; the empty surface is none.  A disc turns by half a turn
  along an edge.
* The one-dimensional bordisms are all objects and 1-morphisms of the bordisms; the circle is one of
  them.
* The discs model the base of the bundle, `BSO(2)` for the universal oriented plane bundle.
* The circle cut about the time `0` is a cut into two hemispheres, and every unit vector of every
  plane in `ℝ^∞` occurs as the normal of such a cut of some disc, as does every tilt other than
  zero; a circle followed by an identity is none, and so is a cut at the time `1/2` into a long and
  a short arc, and one with middle `(0, 3/4)`, whose second arc lacks the equator; the middle of
  every cut lies about the equator, the two points at the time `0`, with exactly two points over
  each pair of times; the circle of an untilted disc has no cut.
* The point carries its frame, different frames give different points, and the emptiness theory has
  the value `Z` there; a strict theory has there its value on the point, and the identity theory the
  point with the given orientation, which is not the one with the opposite orientation; the two arcs
  of a cut circle run between the empty manifold and two such opposite points.
* A lift is a theory and a family whose faces are the values of the theory on the circles and on the
  empty 1-manifolds, and nothing more, and restriction to these faces is a fibration, so they are
  the homotopy fibre product; two lifts of one theory start at the same values, and in the
  2-category of the unit and `Z` the target of every family is the identity of the unit.
* The lift of a theory has the values of the theory on one-dimensional bordisms and on discs.
* In every target a lift has exactly one value on each cut disc, and an untilted disc has none,
  even in the contractible 2-category with two objects.
* A value on a cut disc goes from the composite of the values on the arcs to the target of the value
  on the disc, and going upwards it is the only one; none goes the other way, and a counit runs this
  way to the identity at the end of the pair.
* The theory that records where the bordisms are empty gives a Calabi–Yau object, with the value `Z`
  at every point, a half dualizable object other than the unit; the trivial theory with the zero
  endomorphism of the identity on every disc gives none.
* Example from algebra: in the 2-category of the free module of rank one over a ring `R` whose
  only unit is `1`, a linear form `t` on the algebra `R` gives a pair, and it is a Calabi–Yau
  object exactly when the trace pairing `(x, y) ↦ t (x * y)` is perfect; over `𝔽₂ × 𝔽₂` the
  identity gives one, while the first projection, nonzero but degenerate, gives none.
* In every target the theory constant at a unit gives a Calabi–Yau object.  In a symmetric monoidal
  complete target the same one-dimensional theory carries a second family that gives none; the
  theory that records where the bordisms are empty gives one, with a counit that is no endomorphism.
* In the contractible 2-category with two objects every lift is a counit, though at one of them the
  values on the discs end at another point than the identity at the end of a cut.
* Whether a lift is a counit does not change when its values on cut discs are followed by invertible
  2-morphisms at the value on the empty 1-manifold.
* Example: in the product of the 2-category of the unit and `Z` with spheres labelled by the discs,
  the theory that records where the bordisms are empty has a fixed point that is not the same at any
  two discs and is a counit: a Calabi–Yau object with value `Z` at a point.  Another one has the
  same theory and the same values on all discs and a different fixed point.
* Over an orientation bundle the discs model the base, the pairs are a homotopy fibre product and
  Calabi–Yau objects exist; in any pair `η` has one class at the two ends of a turning disc.
* The identity theory of the bordisms takes each disc to itself, from its circle, which is not
  empty, to the empty 1-manifold.
* An edge of lifts is in the Calabi–Yau objects when both ends are; in every target these objects
  are a union of components, a Kan complex, and in a target with constant paths one end of an edge
  among them brings the other; along a moving disc the fixed point of a theory is its value.
-/

namespace CobordismProgram.CalabiYauSanity

open CategoryTheory Simplicial Opposite HigherCat HigherBord Bundle
open MonoidalCategory CartesianMonoidalCategory Limits
open HigherCat.NUpleSimplicialSpace (truncation)
open HigherCat.monotoneSquareHo HigherCat.monotoneSquareNerve

/-- A counit starts at the composite that the triangle gives for the pair. -/
theorem isCounitArrow_src (Y : NUpleSimplicialSpace.{0} (1 + 1)) (hY : IsCompleteNFoldSegal Y)
    {t : ((pairLevels Y _⦋2⦌) _⦋0⦌) _⦋0⦌} {e : HoArrow (pairLevels Y _⦋1⦌)}
    (h : IsCounitArrow Y hY t e) :
    e.src = (((pairLevels Y).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) t := by
  obtain ⟨-, a, ω, η, ε, W, v, -, -, -, rfl, hc, -⟩ := h
  exact hc.endpoints.1.symm.trans (HoArrow.tgt_map _ _)

/-- The counit of an adjunction of the two objects, given by an edge, is a counit for the first
triangle of the adjunction: no identification is needed. -/
theorem isCounitArrow_counit (Y : NUpleSimplicialSpace.{0} (1 + 1)) (hY : IsCompleteNFoldSegal Y)
    {a : Fin 2 → Y.Obj}
    {ω : (((twoObjects Y a) _⦋4⦌) _⦋0⦌) _⦋0⦌} {η ε : HoArrow ((twoObjects Y a) _⦋1⦌)}
    (h : IsTwoDualizableObject.IsAdjunctionCellOf (twoObjects Y a) ω η ε)
    {c : ((pairLevels Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hc : ε.map ((twoObjectsFst Y a).app (op ⦋1⦌)) = HoArrow.ofEdge c) :
    IsCounitArrow Y hY ((((twoObjectsFst Y a).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (triangleOf (twoObjects Y a) ω 0 1 2)) (HoArrow.ofEdge c) := by
  let t := (((twoObjectsFst Y a).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
    (triangleOf (twoObjects Y a) ω 0 1 2)
  have htgt : edgeTarget (pairLevels Y _⦋1⦌) c = edgeOf (pairLevels Y) t 2 2 := by
    refine (congrArg HoArrow.tgt hc).symm.trans
      ((UnitCounitCellOf.map (twoObjectsFst Y a) h).ends.2.2.2.trans ?_)
    refine Eq.trans ?_ ((congrArg (fun z => edgeOf (pairLevels Y) z 2 2)
      (triangleOf_map (twoObjectsFst Y a) ω 0 1 2)).trans rfl)
    exact (upTarget.edgeOf_two_two _ 0 1 2).symm
  refine ⟨htgt, a, ω, η, ε, HoArrow.id _, HoArrow.ofEdge c, h, HoArrow.isIso_id _,
    HoArrow.src_id _, HoArrow.tgt_id _, ?_, ?_⟩
  · rw [HoArrow.map_id_arrow]
    erw [← triangleOf_map (twoObjectsFst Y a)]
    have hd : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.mkOfLeComp (0 : Fin 5)
        (0 ⊔ 1) (0 ⊔ 1 ⊔ 2) le_sup_left le_sup_left =
          SimplexCategory.mkOfLe (0 : Fin 5) (0 ⊔ 2) le_sup_left := by decide
    have he : edgeSource (pairLevels Y _⦋1⦌) c =
        edgeOf (pairLevels Y) ((((twoObjectsFst Y a).app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω)
          0 2 := by
      refine (congrArg HoArrow.src hc).symm.trans ?_
      exact (UnitCounitCellOf.map (twoObjectsFst Y a) h).ends.2.2.1
    unfold triangleOf
    erw [map_op_map_op (Y := pairLevels Y) _ (SimplexCategory.δ 1), hd]
    have hu := HoArrow.isComposite_id_ofEdge c
    rw [he] at hu
    exact hu
  · rw [hc, HoArrow.map_id_arrow]
    erw [show ((((pairLevels Y).map (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl).op).app
      (op ⦋0⦌)).app (op ⦋0⦌)) t = edgeTarget (pairLevels Y _⦋1⦌) c from htgt.symm]
    exact HoArrow.isComposite_ofEdge_id c

/-- Going upwards there is a 2-morphism from the composite of `1 ⟶ Z` and `Z ⟶ 1` to the identity
of the unit, and it is the counit of an adjunction of the pair. -/
theorem exists_isCounitArrow :
    ∃ e : HoArrow (pairLevels (target true) _⦋1⦌),
      e.src = chainPoint true (ZeroLineChain.alternating 1 true true false) ∧
      e.tgt = chainPoint true (ZeroLineChain.alternating 1 true true true) ∧
      IsCounitArrow (target true)
      ((isSymmetricMonoidalComplete_monotoneSquareGamma true).2 (1 : ℕ))
        (chainPoint true (ZeroLineChain.alternating 2 true false false)) e := by
  obtain ⟨ω, η, ε, h, hω, hs, ht⟩ := counitModel.exists_adjunction
  refine ⟨_, hs, ht, upTarget.isCounitArrow (fun a b => ?_) _ (hs.trans (ext_val (by decide)))
    fun a b => ?_⟩
  · revert a b
    decide
  · rw [ht]
    exact upTarget.alternating_unit a b

/-- The identity of the composite is not a counit: its target is not an identity. -/
theorem not_isCounitArrow_id :
    ¬ IsCounitArrow (target true)
      ((isSymmetricMonoidalComplete_monotoneSquareGamma true).2 (1 : ℕ))
      (chainPoint true (ZeroLineChain.alternating 2 true false false))
      (HoArrow.id (X := monotoneSquareNerve true _⦋1⦌)
        (chainPoint true (ZeroLineChain.alternating 1 true true false))) := by
  rintro ⟨htgt, -⟩
  have h₂ : chainPoint true (ZeroLineChain.alternating 1 true true false) =
      edgeOf (pairLevels (target true))
        (chainPoint true (ZeroLineChain.alternating 2 true false false)) 2 2 := htgt
  exact absurd (congrArg (fun p => (upTarget.diagram p).val 0 1 0 0) h₂) (by decide)

/-- Going upwards nothing is a counit for the pair from `Z` through the unit to `Z`: the arrow
from the unit to `Z` has no right adjoint. -/
theorem not_isCounitArrow_reversed (e : HoArrow (pairLevels (target true) _⦋1⦌)) :
    ¬ IsCounitArrow (target true)
      ((isSymmetricMonoidalComplete_monotoneSquareGamma true).2 (1 : ℕ))
      (chainPoint true (ZeroLineChain.alternating 2 false true false)) e := by
  rintro ⟨-, a, ω, η, ε, W, v, h, -, hs, ht, -⟩
  have hW := counitModel.vertex_eq W (by decide : (0 : Fin 5) ≤ 1) (by decide)
    (hs.trans (counitModel.triangleOf_image a ω 0 1 2))
  exact counitModel.not_adjunction_up h ((hW 1).trans (by erw [ht]; decide))
    ((hW 2).trans (by erw [ht]; decide))

/-- Going downwards nothing is a counit for the pair `1 ⟶ Z ⟶ 1`: the arrow from `Z` to the unit
is left adjoint to nothing. -/
theorem not_isCounitArrow_downward (e : HoArrow (pairLevels (target false) _⦋1⦌)) :
    ¬ IsCounitArrow (target false)
      ((isSymmetricMonoidalComplete_monotoneSquareGamma false).2 (1 : ℕ))
      (chainPoint false (ZeroLineChain.alternating 2 true false false)) e := by
  rintro ⟨-, a, ω, η, ε, W, v, h, -, hs, ht, -⟩
  have hW := counitModel.vertex_eq W (by decide : (0 : Fin 5) ≤ 1) (by decide)
    (hs.trans (counitModel.triangleOf_image a ω 0 1 2))
  exact counitModel.not_adjunction_down h ((hW 1).trans (by erw [ht]; decide))
    ((hW 2).trans (by erw [ht]; decide))

/-- Going upwards a counit in the sense used here is the counit of an adjunction of that pair on
the nose. -/
theorem exists_adjunction_of_isCounitArrow
    {t : ((pairLevels (target true) _⦋2⦌) _⦋0⦌) _⦋0⦌}
    {e : HoArrow (pairLevels (target true) _⦋1⦌)} (h : IsCounitArrow (target true)
      ((isSymmetricMonoidalComplete_monotoneSquareGamma true).2 (1 : ℕ)) t e) :
    ∃ (a : Fin 2 → (target true).Obj) (ω : (((twoObjects (target true) a) _⦋4⦌) _⦋0⦌) _⦋0⦌)
      (η ε : HoArrow ((twoObjects (target true) a) _⦋1⦌)),
      IsTwoDualizableObject.IsAdjunctionCellOf (twoObjects (target true) a) ω η ε ∧
        (((twoObjectsFst (target true) a).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (triangleOf (twoObjects (target true) a) ω 0 1 2) = t ∧
        ε.map ((twoObjectsFst (target true) a).app (op ⦋1⦌)) = e :=
  upTarget.exists_adjunction_of_isCounitArrow h

/-- In every target the identity of the identity of an object is the counit of the adjunction of
that identity with itself. -/
theorem isCounitArrow_degenerate (Y : NUpleSimplicialSpace.{0} (1 + 1))
    (hY : IsCompleteNFoldSegal Y) (c : Y.Obj) :
    IsCounitArrow Y hY (degenerateSimplex (pairLevels Y) 2 (objPoint Y c))
      (HoArrow.id (degenerateSimplex (pairLevels Y) 1 (objPoint Y c))) := by
  have hp : ∀ n, (((twoObjectsFst Y fun _ => c).app (op ⦋n⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (degenerateSimplex (twoObjects Y fun _ => c) n (labelledObj Y c)) =
        degenerateSimplex (pairLevels Y) n (objPoint Y c) := fun n =>
    (congrArg (fun t => (ConcreteCategory.hom ((t.app (op ⦋0⦌)).app (op ⦋0⦌))) (labelledObj Y c))
      ((twoObjectsFst Y fun _ => c).naturality (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)).trans
      (congrArg (((pairLevels Y).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op).app (op ⦋0⦌)
        |>.app (op ⦋0⦌)) (labelledObj_fst Y c))
  refine ⟨?_, fun _ => c, _, _, _,
    HoArrow.id (degenerateSimplex (pairLevels Y) 2 (objPoint Y c)),
    HoArrow.id (degenerateSimplex (pairLevels Y) 1 (objPoint Y c)),
    unitCounitCellOf_degenerateSimplex (labelledObj Y c), HoArrow.isIso_id _, ?_, ?_, ?_, ?_⟩
  · rw [HoArrow.tgt_id]
    exact (map_degenerateSimplex (pairLevels Y) (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl)
      (objPoint Y c)).symm
  · rw [triangleOf_degenerateSimplex, HoArrow.src_id]
    exact (hp 2).symm
  · rw [HoArrow.tgt_id]
  · rw [HoArrow.map_id_arrow]
    erw [map_degenerateSimplex (pairLevels Y) (SimplexCategory.δ 1) (objPoint Y c)]
    exact HoArrow.isComposite_id _
  · rw [HoArrow.map_id_arrow, HoArrow.map_id_arrow, hp 1]
    erw [map_degenerateSimplex (pairLevels Y) (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl)
      (objPoint Y c)]
    exact HoArrow.isComposite_id _

/-- In the 2-category of the unit and `Z` with 2-morphisms in both directions, a 2-morphism that
is zero is no counit for a pair of identities of the unit: it fails a triangle identity. -/
theorem not_isCounitArrow_zero (hY : IsCompleteNFoldSegal (zeroSquareGamma.obj (1 : ℕ)))
    {t : ((pairLevels (zeroSquareGamma.obj (1 : ℕ)) _⦋2⦌) _⦋0⦌) _⦋0⦌}
    (ht : ∀ a b, (zeroSquareNerve.square (i := 2) (j := 0) t).val a b 0 0 = true)
    (c : ((zeroSquareNerve _⦋1⦌) _⦋1⦌) _⦋0⦌) (hc : (zeroSquareNerve.square c).val 0 1 0 1 = false) :
    ¬ IsCounitArrow (zeroSquareGamma.obj (1 : ℕ)) hY t (HoArrow.ofEdge c) :=
  zeroTarget.not_isCounitArrow ht hY fun h =>
    Bool.false_ne_true (hc.symm.trans ((zeroTarget.nonzero_ofEdge_iff c 0 1).1 h))

/-- Example where the triangle identities are seen: of two parallel endomorphisms of the identity
of the unit, the identity is a counit for the pair of identities and zero is none. -/
theorem exists_isCounitArrow_parallel :
    ∃ (t : ((pairLevels (zeroSquareGamma.obj (1 : ℕ)) _⦋2⦌) _⦋0⦌) _⦋0⦌)
      (e e' : HoArrow (pairLevels (zeroSquareGamma.obj (1 : ℕ)) _⦋1⦌)),
      e.src = e'.src ∧ e.tgt = e'.tgt ∧
        IsCounitArrow (zeroSquareGamma.obj (1 : ℕ))
          (isSymmetricMonoidalComplete_zeroSquareGamma.2 (1 : ℕ)) t e ∧
        ¬ IsCounitArrow (zeroSquareGamma.obj (1 : ℕ))
          (isSymmetricMonoidalComplete_zeroSquareGamma.2 (1 : ℕ)) t e' := by
  let c : (zeroSquareGamma.obj (1 : ℕ)).Obj :=
    unitCell zeroSquareGamma emptyUnit (1 : ℕ) (op (zeroIndex (1 + 1)))
  let z : ((zeroSquareNerve _⦋1⦌) _⦋1⦌) _⦋0⦌ := zeroSquareNerve.point zeroCellSquare
  refine ⟨_, _, HoArrow.ofEdge z, ?_, ?_, isCounitArrow_degenerate _ _ c,
    not_isCounitArrow_zero _ (fun a b => ?_) z (by decide)⟩
  · refine (HoArrow.src_id _).trans (zeroSquareNerve.ext_val (i := 1) (j := 0) ?_)
    intro a b u v
    fin_cases u; fin_cases v; fin_cases a <;> fin_cases b <;> rfl
  · refine (HoArrow.tgt_id _).trans (zeroSquareNerve.ext_val (i := 1) (j := 0) ?_)
    intro a b u v
    fin_cases u; fin_cases v; fin_cases a <;> fin_cases b <;> rfl
  · fin_cases a <;> fin_cases b <;> rfl

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-! ### The round discs -/

/-- An orthonormal frame gives a round disc, and its boundary circle has a cut with nonempty
middle. -/
theorem exists_roundDiscs_with_cut (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    ∃ (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
      (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌),
      IsCircleCut E k T :=
  ⟨modelDisc p e, modelCut p e, modelCut_comp p e, modelCut_hemispheres p e⟩

/-- Over a point with the trivial plane bundle there is a round disc. -/
theorem exists_roundDiscs_trivialBundle :
    Nonempty ((roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌) :=
  ⟨modelDisc PUnit.unit (EuclideanSpace.basisFun (Fin 2) ℝ)⟩

/-- The discs are not confined to one plane of `ℝ^∞`: some disc has a point outside the plane of
the first two coordinates. -/
theorem exists_roundDiscs_other_plane :
    ∃ k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌,
      ∃ z ∈ k.1.1.1.2 (0 : Fin 1), z.1.1.1 2 ≠ 0 :=
  ⟨shiftedDisc PUnit.unit (EuclideanSpace.basisFun (Fin 2) ℝ), exists_mem_shiftedDisc _ _⟩

/-- Every plane is realised: over each point and frame, every orthonormal pair of some `ℝ^N`
spans the plane of a round disc, so the discs see all oriented planes of `ℝ^∞`, not those of a
fixed finite-dimensional space. -/
theorem exists_roundDiscs_plane (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) {N : ℕ}
    (u : Fin 2 → EuclideanSpace ℝ (Fin N)) (hu : Orthonormal ℝ u) :
    ∃ k : (roundDiscs E : SSet.{0}) _⦋0⦌, ∀ w : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 < 4 →
      ∃ z ∈ k.1.1.1.2 (0 : Fin 1),
        z.1.1.1 = w 0 • extendZero N (fun r => u 0 r) + w 1 • extendZero N (fun r => u 1 r) := by
  obtain ⟨k, hk⟩ := exists_roundDisc_plane p e
    (v := fun i => extendZero N (fun r => u i r)) ⟨N, fun i r hr => dif_neg (not_lt.2 hr),
      fun i j => by
        rw [Finset.sum_range, ← orthonormal_iff_ite.1 hu i j, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun r _ => by simp [extendZero, mul_comm]⟩
  exact ⟨k, fun w hw => ⟨_, (hk _).2 ⟨ExtSimplex.vertex 0, w, 0, hw, rfl⟩, rfl⟩⟩

/-- Over a point with the trivial plane bundle every plane of `ℝ^∞` bounds a disc. -/
theorem exists_roundDiscs_every_plane :
    ∀ (N : ℕ) (u : Fin 2 → EuclideanSpace ℝ (Fin N)), Orthonormal ℝ u →
      ∃ k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌,
        ∀ w : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 < 4 → ∃ z ∈ k.1.1.1.2 (0 : Fin 1),
          z.1.1.1 = w 0 • extendZero N (fun r => u 0 r) + w 1 • extendZero N (fun r => u 1 r) :=
  fun _ u hu => exists_roundDiscs_plane PUnit.unit (EuclideanSpace.basisFun (Fin 2) ℝ) u hu

/-- Every frame is realised: over each point of `X` and each orthonormal frame there, some round
disc carries two tangent vectors at its centre to the frame. -/
theorem exists_roundDiscs_frame (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    ∃ k : (roundDiscs E : SSet.{0}) _⦋0⦌, ∀ i : Fin 2,
      ∃ z ∈ k.1.1.1.2 (0 : Fin 1),
        z.1.1.1 = 0 ∧ z.2 = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p (e i) :=
  ⟨modelDisc p e, fun i => ⟨roundPoint E coordPair ![1, 0] p e (ExtSimplex.vertex 0) 0
      (Pi.single i 1),
    (mem_discTuple_iff p e 0 _).2 ⟨_, 0, Pi.single i 1, by norm_num, rfl⟩,
    by simp [roundPoint],
    by fin_cases i <;> simp [roundPoint]⟩⟩

/-- Every tilt of length at most one is realised, the zero tilt among them: the times of the
points of some round disc are the linear function of the tilt and minus the squared radius. -/
theorem exists_roundDiscs_tilt (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) {c : Fin 2 → ℝ}
    (hc : c 0 ^ 2 + c 1 ^ 2 ≤ 1) :
    ∃ k : (roundDiscs E : SSet.{0}) _⦋0⦌, ∀ t : Fin 2 → ℝ,
      (∃ z ∈ k.1.1.1.2 (0 : Fin 1), z.1.1.2.1 = t) ↔
        ∃ w : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 < 4 ∧
          t = ![c 0 * w 0 + c 1 * w 1, -(w 0 ^ 2 + w 1 ^ 2)] := by
  obtain ⟨k, hk⟩ := exists_roundDisc p e isOrthonormalPair_coordPair hc
  refine ⟨k, fun t => ⟨?_, fun ⟨w, hw, ht⟩ => ?_⟩⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, w, a, hw, rfl⟩ := (hk z).1 hz
    exact ⟨w, hw, rfl⟩
  · exact ⟨_, (hk _).2 ⟨ExtSimplex.vertex 0, w, 0, hw, rfl⟩, ht.symm⟩

/-- Over a point with the trivial plane bundle some disc lies untilted at the time zero, so it
is symmetric under all rotations of its plane. -/
theorem exists_roundDiscs_untilted_trivialBundle :
    ∃ k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌,
      ∀ z ∈ k.1.1.1.2 (0 : Fin 1), z.1.1.2.1 0 = 0 := by
  obtain ⟨k, hk⟩ := exists_roundDiscs_tilt
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) PUnit.unit (EuclideanSpace.basisFun (Fin 2) ℝ)
    (c := 0) (by norm_num)
  refine ⟨k, fun z hz => ?_⟩
  obtain ⟨w, -, ht⟩ := (hk _).1 ⟨z, hz, rfl⟩
  simpa using congrFun ht 0

/-- Discs move: an edge of round discs has two different ends, the model disc and the disc
turned by half a turn, so the space is not discrete. -/
theorem exists_roundDiscs_moving :
    ∃ σ : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋1⦌,
      (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}).map
          (SimplexCategory.δ (1 : Fin 2)).op σ ≠
        (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}).map
          (SimplexCategory.δ (0 : Fin 2)).op σ :=
  ⟨turningDisc, turningDisc_ends_ne⟩

/-- Every round disc is bounded by a circle at the lower end: that face is not empty. -/
theorem roundDiscs_source_nonempty (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    ((((discFace E 0).app ⟨(1, none), Or.inl rfl⟩).app _ k).1.1.2 (0 : Fin 1)).Nonempty := by
  rw [discFace_app E 0]
  obtain ⟨v, c, x, b, -, hc, -, hiff⟩ := k.2.2 (ExtSimplex.vertex 0)
  have hbd : (c 0 * (3 / 2) + c 1 * (3 / 4)) ^ 2 < 4 := by
    nlinarith [sq_nonneg (c 0 * (3 / 4) - c 1 * (3 / 2))]
  refine ⟨roundPoint E v c x b (ExtSimplex.vertex 0) ![3 / 2, 3 / 4] 0,
    Set.mem_iUnion.2 ⟨(0 : Fin 1), Set.mem_iUnion.2 ⟨rfl,
      (hiff _ rfl).2 ⟨![3 / 2, 3 / 4], 0, by simp; norm_num, rfl⟩⟩⟩,
    Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · refine (k.2.1 0 _ _).1.trans_lt ?_
    show -4 < c 0 * (3 / 2) + c 1 * (3 / 4)
    nlinarith
  · refine lt_of_lt_of_eq ?_ (k.2.1 0 _ _).2.symm
    show c 0 * (3 / 2) + c 1 * (3 / 4) < 4
    nlinarith
  · refine (k.2.1 1 _ _).1.trans_lt ?_
    show (-4 : ℝ) < -((3 / 2) ^ 2 + (3 / 4) ^ 2)
    norm_num
  · refine lt_of_lt_of_eq ?_ (k.2.1 1 _ _).2.symm
    show -((3 / 2 : ℝ) ^ 2 + (3 / 4) ^ 2) < -2
    norm_num

/-- Every round disc ends at the empty 1-manifold. -/
theorem roundDiscs_target_empty (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    ((((discFace E 1).app ⟨(1, none), Or.inl rfl⟩).app _ k).1.1.2 (0 : Fin 1)) = ∅ := by
  rw [discFace_app E 1]
  refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
  obtain ⟨hz, hbox⟩ := hz
  obtain ⟨β, hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hz
  exact not_occurs_disc E k Set.univ 0 1 1 1 (Or.inr ⟨rfl, rfl⟩)
    ⟨β, trivial, z, hz, hbox 0, hbox 1⟩

/-- The structure of a round disc lies over one point and carries the lengths in the plane of
`ℝ^∞` to those of the fibre. -/
theorem roundDiscs_isometric (k : (roundDiscs E : SSet.{0}) _⦋0⦌) (s : ExtSimplex 0) :
    ∃ (x : X) (N : ℕ), ∀ z ∈ k.1.1.1.2 (0 : Fin 1), z.1.1.2.2 = s →
      z.2.proj = x ∧ ‖z.2.2‖ ^ 2 = ∑ r ∈ Finset.range N, z.1.2.1 r ^ 2 := by
  obtain ⟨v, c, x, b, ⟨N, -, hv⟩, -, hb, hiff⟩ := k.2.2 s
  refine ⟨x, N, fun z hz hs => ?_⟩
  obtain ⟨w, a, -, rfl⟩ := (hiff z hs).1 hz
  refine ⟨rfl, ?_⟩
  show ‖a 0 • b 0 + a 1 • b 1‖ ^ 2 =
    ∑ r ∈ Finset.range N, (a 0 * v 0 r + a 1 * v 1 r) ^ 2
  have e : ∀ r : ℕ, (a 0 * v 0 r + a 1 * v 1 r) ^ 2 = a 0 * a 0 * (v 0 r * v 0 r) +
      2 * a 0 * a 1 * (v 0 r * v 1 r) + a 1 * a 1 * (v 1 r * v 1 r) := fun r => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hv]
  have h00 := hb.1 0
  have h11 := hb.1 1
  have h01 := hb.2 (show (0 : Fin 2) ≠ 1 by decide)
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, h00, h11, h01]
  simp [sq_abs]
  ring

/-- Round discs move continuously: over a simplex the points of `X` that carry them depend
continuously on the parameter. -/
theorem roundDiscs_continuous {L : SimplexCategoryᵒᵖ} (k : (roundDiscs E : SSet.{0}).obj L) :
    ∃ g : C(ExtSimplex L.unop.len, X), ∀ z ∈ k.1.1.1.2 (0 : Fin 1), z.2.proj = g z.1.1.2.2 := by
  obtain ⟨⟨r, hr⟩, -⟩ := k.1.1.2
  obtain ⟨σ, -, hG⟩ := hr (0 : Fin 1)
  have hc : ∀ s : ExtSimplex L.unop.len,
      ((fun _ => 0, fun _ => 0, s) : HigherBord.Total r 2 L.unop.len) ∈ σ.M ∧
        ∀ h, ∀ z ∈ k.1.1.1.2 (0 : Fin 1), z.1.1.2.2 = s →
          z.2.proj = σ.base ⟨(fun _ => 0, fun _ => 0, s), h⟩ := fun s => by
    obtain ⟨v, c, x, b, -, -, -, hiff⟩ := k.2.2 s
    have hmem := (hiff (roundPoint E v c x b s 0 0) rfl).2 ⟨0, 0, by norm_num, rfl⟩
    rw [← hG] at hmem
    obtain ⟨q, hq⟩ := hmem
    have e : q.1.1 = (fun _ => 0, fun _ => 0, s) := by
      refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
      · have := congrFun (congrArg (fun z => z.1.1.1) hq) i.val
        simpa [HigherBord.Total.toInf, extendZero, roundPoint] using this
      · have := congrFun (congrArg (fun z => z.1.1.2.1) hq) i
        fin_cases i <;> simpa [HigherBord.Total.toInf, roundPoint] using this
      · exact congrArg (fun z => z.1.1.2.2) hq
    refine ⟨e ▸ q.2.1, fun h z hz hzs => ?_⟩
    obtain ⟨w, a, -, rfl⟩ := (hiff z hzs).1 hz
    have hp : σ.base ⟨q.1.1, q.2.1⟩ = x := congrArg (fun z => z.2.proj) hq
    exact hp.symm.trans (congrArg σ.base (Subtype.ext e))
  refine ⟨⟨fun s => σ.base ⟨_, (hc s).1⟩, σ.continuous_base.comp (Continuous.subtype_mk
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)) _)⟩,
    fun z hz => (hc _).2 _ z hz rfl⟩

/-- The round discs model the base: sending discs to the points of `X` that carry them is a weak
equivalence with the singular simplices of `X`.  For the universal oriented plane bundle, whose
base is `BSO(2)`, coherence over the round discs is therefore coherence over `BSO(2)`; for any
bundle it is coherence over `X`. -/
theorem exists_isWeakEquivalence_roundDiscs_base
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] :
    ∃ f : (roundDiscs E : SSet.{0}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop X,
      HigherCat.IsWeakEquivalence f ∧
      ∀ (k : (roundDiscs E : SSet.{0}) _⦋0⦌) (s : ExtSimplex 0) (v : Fin 2 → ℕ → ℝ)
        (c : Fin 2 → ℝ) (x : X) (b : Fin 2 → E x),
        RoundDiscs.IsDiscAt (k.1.1.1.2 (0 : Fin 1)) s v c x b →
          (show C(ExtSimplex 0, X) from f.app _ k) s = x :=
  ⟨roundDiscsBase E, isWeakEquivalence_roundDiscsBase,
    fun k _ _ _ _ _ hd => roundDiscsBase_app k hd⟩

/-- The empty surface over the same intervals is in the noncompact part and is no round disc. -/
theorem empty_notMem_roundDiscs (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    ∃ q : ((Functor.uncurry.obj (ncPart E)).obj cellTop) _⦋0⦌,
      q.1.1.2 (0 : Fin 1) = ∅ ∧ q.1.1.1 = k.1.1.1.1 ∧ q ∉ (roundDiscs E).obj (op ⦋0⦌) := by
  refine ⟨⟨StableStrTuple.empty (EuclideanSpace ℝ (Fin 2)) E 2 1 k.1.1.1.1,
    fun β s lo hi _ x hx => ?_⟩, rfl, rfl, ?_⟩
  · obtain ⟨⟨z, hz, -⟩, -⟩ := hx
    exact absurd hz (Set.notMem_empty z)
  rintro ⟨-, h'⟩
  obtain ⟨v, c, x, b, -, -, -, hiff⟩ := h' (ExtSimplex.vertex 0)
  exact ((hiff (roundPoint E v c x b (ExtSimplex.vertex 0) 0 0) rfl).2
    ⟨0, 0, by norm_num, rfl⟩ : _ ∈ (∅ : Set _))

/-! ### The one-dimensional bordisms -/

/-- Nothing is lost in the truncation: with last index zero every bordism with an `(X, E)`-structure
belongs to the noncompact part, so the one-dimensional bordisms are all objects and 1-morphisms
of these bordisms. -/
theorem isIso_oneDimensional_inclusion :
    IsIso (Functor.whiskerRight (PBordStrNcGamma.inclusion (EuclideanSpace ℝ (Fin 2)) E)
      (truncation 1 1) :
        oneDimensional E ⟶ PBordStrGamma (EuclideanSpace ℝ (Fin 2)) E 2 2 ⋙ truncation 1 1) := by
  have : ∀ m, IsIso ((Functor.whiskerRight
      (PBordStrNcGamma.inclusion (EuclideanSpace ℝ (Fin 2)) E) (truncation 1 1)).app m) := fun m => by
    have : ∀ K, IsIso (((Functor.whiskerRight
        (PBordStrNcGamma.inclusion (EuclideanSpace ℝ (Fin 2)) E) (truncation 1 1)).app m).app K) :=
      fun K => by
        have : ∀ L, IsIso ((((Functor.whiskerRight
            (PBordStrNcGamma.inclusion (EuclideanSpace ℝ (Fin 2)) E) (truncation 1 1)).app m).app
              K).app L) := fun L => (isIso_iff_bijective _).2
          ⟨fun a b h => Subtype.ext h, fun p => ⟨⟨p, isNoncompactTuple_of_eq_zero rfl _⟩, rfl⟩⟩
        exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The circle of a round disc is a 1-morphism of the one-dimensional bordisms from the empty
0-manifold to itself that is not empty. -/
theorem exists_circle_oneDimensional (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    ∃ T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
      (T.1.1.2 (0 : Fin 1)).Nonempty ∧ ∀ j : Fin 2,
        ((((oneDimensional E).obj (1 : ℕ)).map
          (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ j :
            zeroIndex 1 ⟶ fun _ => ⦋1⦌))).app _ T).1.1.2 (0 : Fin 1) = ∅ := by
  refine ⟨_, roundDiscs_source_nonempty k, fun j => Set.eq_empty_iff_forall_notMem.2 ?_⟩
  rintro z ⟨hz, hbox⟩
  have hz' := hz
  erw [discFace_app E 0] at hz'
  obtain ⟨hz', -⟩ := hz'
  obtain ⟨β, hz'⟩ := Set.mem_iUnion.1 hz'
  obtain ⟨-, hz'⟩ := Set.mem_iUnion.1 hz'
  exact not_occurs_disc E k Set.univ j j 0 0 (Or.inl rfl) ⟨β, trivial, z, hz', hbox 0, hbox 1⟩

/-! ### Cuts of the circles -/

/-- The circle of the model disc is cut at the time `0` into two arcs. -/
theorem isCircleCut_modelCut (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    IsCircleCut E (modelDisc p e) (modelCut p e) :=
  ⟨modelCut_comp p e, modelCut_hemispheres p e⟩

/-- The cut into the two hemispheres of a vector `v` is a cut: on the model circle the direction
of composition measures the first coordinate, so for `v` the first coordinate vector the sides
are `v · w ≤ 0` and `v · w ≥ 0`, and the middle is about the equator `v · w = 0`, in two
opposite points. -/
theorem isCircleCut_hemispheres (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    IsCircleCut E (modelDisc p e) (modelCut p e) ∧
      (∀ z ∈ (modelCut p e).1.1.2 (0 : Fin 1), z.1.1.1 0 = z.1.1.2.1 0) ∧
      (∀ s, ((modelCut p e).1.1.1 (0 : Fin 2)).a (1 : Fin 3) s < 0 ∧
        0 < ((modelCut p e).1.1.1 (0 : Fin 2)).b (1 : Fin 3) s) ∧
      ∀ σ : ℝ, σ ^ 2 = 1 → ∃ z ∈ (modelCut p e).1.1.2 (0 : Fin 1),
        z.1.1.2.1 0 = 0 ∧ z.1.1.1 1 = σ * (3 / 2) := by
  refine ⟨isCircleCut_modelCut p e, fun z hz => ?_,
    fun s => ⟨show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩, fun σ hσ => ?_⟩
  · obtain ⟨w, a, s, -, rfl⟩ := (StrSimplex.mem_graphInf_graphSurface isCutGraph_cut p e z).1 hz
    simp [extendZero, tiltTimes]
  · refine ⟨_, (StrSimplex.mem_graphInf_graphSurface isCutGraph_cut p e _).2
      ⟨![0, σ * (3 / 2)], 0, ExtSimplex.vertex 0, ?_, rfl⟩, ?_, ?_⟩
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · show (-4 : ℝ) < 0 ∧ (0 : ℝ) < 4
        norm_num
      · show -4 < -((0 : ℝ) ^ 2 + (σ * (3 / 2)) ^ 2) ∧ -((0 : ℝ) ^ 2 + (σ * (3 / 2)) ^ 2) < -2
        constructor <;> nlinarith
    · simp [tiltTimes]
    · simp [extendZero]

/-- Over a point with the trivial plane bundle some circle has a cut. -/
theorem exists_isCircleCut_trivialBundle :
    ∃ (k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌)
      (T : (((oneDimensional (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))).obj (1 : ℕ)).obj
        (op fun _ => ⦋2⦌)) _⦋0⦌),
      IsCircleCut (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) k T :=
  ⟨_, _, isCircleCut_modelCut PUnit.unit (EuclideanSpace.basisFun (Fin 2) ℝ)⟩

/-- The hemispheres of every vector: for each tilt `c ≠ 0`, so for each unit vector `v = c / |c|`,
some disc of that tilt has a cut, whose first side has the points over `w` with `c · w ≤ 0` and
whose second those with `c · w ≥ 0`. -/
theorem exists_isCircleCut_of_tilt (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) {c : Fin 2 → ℝ}
    (hc : c 0 ^ 2 + c 1 ^ 2 ≤ 1) (hc₀ : c ≠ 0) :
    ∃ (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
      (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌),
      IsCircleCut E k T ∧ ∀ q ∈ cutSide E T 1, ∃ w : Fin 2 → ℝ,
        q.1 = w 0 • coordPair 0 + w 1 • coordPair 1 ∧
          (c 0 * w 0 + c 1 * w 1 ≤ 0 → q ∈ cutSide E T 2) ∧
          (0 ≤ c 0 * w 0 + c 1 * w 1 → q ∈ cutSide E T 0) := by
  obtain ⟨k, -, hk, ht⟩ := exists_isCircleCut_tilt p e hc hc₀
  refine ⟨k, _, hk, fun q hq => ?_⟩
  obtain ⟨w, hw, htime⟩ := ht q hq
  exact ⟨w, hw, fun h => (hk.2 q hq).1 (htime.trans_le h),
    fun h => (hk.2 q hq).2 (h.trans_eq htime.symm)⟩

/-- The circle followed by the identity of the empty 0-manifold composes to the circle and is no
cut: its middle is empty. -/
theorem not_isCircleCut_degenerate (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    let T := (((oneDimensional E).obj (1 : ℕ)).map
      (Quiver.Hom.op (fun _ => SimplexCategory.σ 1 :
        (fun _ : Fin 1 => (⦋2⦌ : SimplexCategory)) ⟶ fun _ => ⦋1⦌))).app _
          (((discFace E 0).app ⟨(1, none), Or.inl rfl⟩).app _ k)
    (((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ T =
        ((discFace E 0).app ⟨(1, none), Or.inl rfl⟩).app _ k ∧ ¬ IsCircleCut E k T := by
  intro T
  have hcomp : (((oneDimensional E).obj (1 : ℕ)).map
      (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
        (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ T =
      ((discFace E 0).app ⟨(1, none), Or.inl rfl⟩).app _ k := by
    have h : @CategoryStruct.comp (Fin 1 → SimplexCategory) _
        (fun _ => ⦋1⦌) (fun _ => ⦋2⦌) (fun _ => ⦋1⦌)
        (fun _ => SimplexCategory.δ 1) (fun _ => SimplexCategory.σ 1) =
          𝟙 (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) :=
      funext fun _ => SimplexCategory.δ_comp_σ_self (i := (1 : Fin 2))
    have key : ∀ (A : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) {a b : Fin 1 → SimplexCategory}
        (f : a ⟶ b) (g : b ⟶ a), f ≫ g = 𝟙 a → ∀ z : (A.obj (op a)) _⦋0⦌,
          (A.map f.op).app _ ((A.map g.op).app _ z) = z := fun A a b f g e z => by
      rw [← NatTrans.comp_app_apply, ← A.map_comp, ← op_comp, e, op_id, A.map_id]
      rfl
    exact key _ _ _ h _
  refine ⟨hcomp, fun h => ?_⟩
  obtain ⟨_, ⟨z, ⟨hz, hbox⟩, rfl⟩, -⟩ := h.exists_equator
  have hz' := hz.1
  erw [discFace_app E 0] at hz'
  obtain ⟨hz, -⟩ := hz'
  obtain ⟨β, hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hz
  exact not_occurs_disc E k Set.univ 1 1 0 0 (Or.inl rfl) ⟨β, trivial, z, hz, hbox 0, hbox 1⟩

/-- Over a point with the trivial plane bundle some composable pair has the circle as composite
and is no cut. -/
theorem exists_not_isCircleCut_trivialBundle :
    ∃ (k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌)
      (T : (((oneDimensional (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))).obj (1 : ℕ)).obj
        (op fun _ => ⦋2⦌)) _⦋0⦌),
      (((oneDimensional (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))).obj (1 : ℕ)).map
          (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
            (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ T =
          ((discFace _ 0).app ⟨(1, none), Or.inl rfl⟩).app _ k ∧
        ¬ IsCircleCut (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) k T :=
  ⟨modelDisc PUnit.unit (EuclideanSpace.basisFun (Fin 2) ℝ), _, not_isCircleCut_degenerate _⟩

/-- A value on a cut disc is asked only at cuts. -/
theorem not_isCutDiscValue_degenerate (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
    (x : (circleLifts E (monotoneSquareGamma true)
      (isSymmetricMonoidalComplete_monotoneSquareGamma true)) _⦋0⦌)
    (v : HoArrow (pairLevels ((monotoneSquareGamma true).obj (1 : ℕ)) _⦋1⦌)) :
    ¬ IsCutDiscValue E (monotoneSquareGamma true)
      (isSymmetricMonoidalComplete_monotoneSquareGamma true) x k
      ((((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.σ 1 :
          (fun _ : Fin 1 => (⦋2⦌ : SimplexCategory)) ⟶ fun _ => ⦋1⦌))).app _
            (((discFace E 0).app ⟨(1, none), Or.inl rfl⟩).app _ k)) v :=
  fun h => (not_isCircleCut_degenerate k).2 h.1

/-- Over each pair of times in the middle of a cut there are exactly two points of the circle:
the two arcs meet in two points. -/
theorem isCircleCut_middle_two_points {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
    {T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌}
    (h : IsCircleCut E k T) {t : Fin 2 → ℝ} {s : ExtSimplex 0}
    (ht : (t, s) ∈ boxFamily (((((oneDimensional E).obj (1 : ℕ)).map
      (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
        zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ T).1.1.1)) :
    ∃ y y' : ℕ → ℝ, y ≠ y' ∧ ∀ z : ℕ → ℝ,
      (z, t, s) ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E
        (((((oneDimensional E).obj (1 : ℕ)).map
          (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
            zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ T).1.1.2 (0 : Fin 1)) ↔ z = y ∨ z = y' :=
  h.middle_two_points ht

/-- The cuts are along the tilt: the circle of an untilted disc lies at one time of the direction
of composition, so it has none. -/
theorem not_isCircleCut_untilted {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
    (hk : ∀ z ∈ k.1.1.1.2 (0 : Fin 1), z.1.1.2.1 0 = 0)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌) :
    ¬ IsCircleCut E k T := by
  intro h
  let M := (((oneDimensional E).obj (1 : ℕ)).map
    (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
      zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ T
  have hcomp := h.1
  rw [discFace_app E 0] at hcomp
  have hG := congrArg (fun p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 _ 0 =>
    p.1.2 (0 : Fin 1)) (congrArg Subtype.val hcomp)
  -- the middle lies at the time `0`
  have h0 : ∀ (z : ℕ → ℝ) (u : Fin 2 → ℝ) (s : ExtSimplex 0),
      (z, u, s) ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (M.1.1.2 (0 : Fin 1)) →
        u 0 = 0 ∧ (u, s) ∈ boxFamily M.1.1.1 := by
    rintro z u s ⟨g, ⟨hg, hgB⟩, e⟩
    have e' : g.1.1.2 = (u, s) := congrArg Prod.snd e
    replace hgB : (u, s) ∈ boxFamily M.1.1.1 := e' ▸ (hgB : g.1.1.2 ∈ boxFamily M.1.1.1)
    have hfull := (Set.ext_iff.1 hG g).1 ⟨hg, by
      show g.1.1.2 ∈ boxFamily _
      rw [e']
      exact Fin.forall_fin_two.2
        ⟨⟨((T.1.1.1 0).a_mono 0 1 (by decide) s).trans_lt (hgB 0).1,
          (hgB 0).2.trans_le ((T.1.1.1 0).b_mono 1 2 (by decide) s)⟩, hgB 1⟩⟩
    obtain ⟨β, hz⟩ := Set.mem_iUnion.1 hfull.1
    obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hz
    obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨(congrFun (congrArg Prod.fst e') 0).symm.trans (hk g hz), hgB⟩
  obtain ⟨⟨z, u, s⟩, hz, -⟩ := h.exists_equator
  obtain ⟨hu, hbox⟩ := h0 z u s hz
  obtain ⟨h₁, h₂⟩ := hbox 0
  simp only at h₁ h₂
  rw [hu] at h₁ h₂
  obtain ⟨t₀, ht₀, ht₁⟩ := exists_between h₂
  have ht : (![t₀, u 1], s) ∈ boxFamily M.1.1.1 :=
    Fin.forall_fin_two.2 ⟨⟨h₁.trans ht₀, ht₁⟩, hbox 1⟩
  obtain ⟨y, y', -, hy⟩ := h.middle_two_points ht
  exact ht₀.ne' (h0 y ![t₀, u 1] s ((hy y).2 (Or.inl rfl))).1

/-- Over a point with the trivial plane bundle some circle has no cut: its disc is untilted. -/
theorem exists_no_isCircleCut_trivialBundle :
    ∃ k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌,
      ∀ T, ¬ IsCircleCut (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) k T :=
  let ⟨k, hk⟩ := exists_roundDiscs_untilted_trivialBundle
  ⟨k, not_isCircleCut_untilted hk⟩

/-- The middle of a cut is about the equator: its interval contains the time `0` inside, so the
first side ends above `0` and the second starts below, and at the time `0` lie exactly two points,
those where the direction of the tilt is orthogonal to the radius. -/
theorem isCircleCut_equator {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
    {T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌}
    (h : IsCircleCut E k T) :
    (∀ s, (T.1.1.1 (0 : Fin 2)).a (1 : Fin 3) s < 0 ∧ 0 < (T.1.1.1 (0 : Fin 2)).b (1 : Fin 3) s) ∧
      ∃ (u : ℝ) (s : ExtSimplex 0) (y y' : ℕ → ℝ), y ≠ y' ∧ ∀ z : ℕ → ℝ,
        (z, ![0, u], s) ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E
          (((((oneDimensional E).obj (1 : ℕ)).map
            (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
              zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ T).1.1.2 (0 : Fin 1)) ↔ z = y ∨ z = y' := by
  obtain ⟨⟨z, u, s⟩, ⟨g, ⟨-, hgB⟩, e⟩, hu⟩ := h.exists_equator
  have e' : g.1.1.2 = (u, s) := congrArg Prod.snd e
  replace hgB : (u, s) ∈ boxFamily (((((oneDimensional E).obj (1 : ℕ)).map
      (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
        zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ T).1.1.1) := e' ▸ hgB
  have hu' : u = ![0, u 1] := funext (Fin.forall_fin_two.2 ⟨hu, rfl⟩)
  refine ⟨fun s' => ?_, u 1, s, h.middle_two_points (hu' ▸ hgB)⟩
  obtain rfl : s' = s := Subsingleton.elim _ _
  exact ⟨(hgB 0).1.trans_eq hu, hu.symm.trans_lt (hgB 0).2⟩

/-- A long and a short arc are no hemispheres: the cut of the model circle at the time `1/2` has
the circle as composite and a middle that is not empty, and is no cut. -/
theorem not_isCircleCut_offEquator (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    ¬ IsCircleCut E (modelDisc p e) (offEquatorCut p e) := fun h =>
  let ⟨z, hz, h0⟩ := h.exists_equator
  (offEquatorCut_middle_pos p e z hz).ne' h0

/-- The model cut separates the halves: the point `(-3/2, 0)` of the circle, at a negative time,
is in the first factor alone and `(3/2, 0)`, at a positive one, in the second alone. -/
theorem modelCut_halves (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    (∃ q ∈ cutSide E (modelCut p e) 1, q.2.1 0 < 0 ∧ q ∉ cutSide E (modelCut p e) 0) ∧
      ∃ q ∈ cutSide E (modelCut p e) 1, 0 < q.2.1 0 ∧ q ∉ cutSide E (modelCut p e) 2 := by
  have hmem : ∀ σ : ℝ, σ ^ 2 = 1 →
      ∃ q ∈ cutSide E (modelCut p e) 1, q.2.1 0 = σ * (3 / 2) := by
    intro σ hσ
    refine ⟨_, ⟨_, ⟨(StrSimplex.mem_graphInf_graphSurface isCutGraph_cut p e _).2
      ⟨![σ * (3 / 2), 0], 0, ExtSimplex.vertex 0, ?_, rfl⟩, ?_⟩, rfl⟩, ?_⟩
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · show (-4 : ℝ) < σ * (3 / 2) ∧ σ * (3 / 2) < 4
        constructor <;> nlinarith [sq_nonneg (σ - 1), sq_nonneg (σ + 1)]
      · show -4 < -((σ * (3 / 2)) ^ 2 + (0 : ℝ) ^ 2) ∧ -((σ * (3 / 2)) ^ 2 + (0 : ℝ) ^ 2) < -2
        constructor <;> nlinarith
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · show (-4 : ℝ) < σ * (3 / 2) ∧ σ * (3 / 2) < 4
        constructor <;> nlinarith [sq_nonneg (σ - 1), sq_nonneg (σ + 1)]
      · show -4 < -((σ * (3 / 2)) ^ 2 + (0 : ℝ) ^ 2) ∧ -((σ * (3 / 2)) ^ 2 + (0 : ℝ) ^ 2) < -2
        constructor <;> nlinarith
    · simp [tiltTimes]
  constructor
  · obtain ⟨q, hq, ht⟩ := hmem (-1) (by norm_num)
    refine ⟨q, hq, by linarith, ?_⟩
    rintro ⟨g, ⟨-, hb⟩, rfl⟩
    have h : (-1 : ℝ) < g.1.1.2.1 0 := (hb 0).1
    linarith
  · obtain ⟨q, hq, ht⟩ := hmem 1 (by norm_num)
    refine ⟨q, hq, by linarith, ?_⟩
    rintro ⟨g, ⟨-, hb⟩, rfl⟩
    have h : g.1.1.2.1 0 < (1 : ℝ) := (hb 0).2
    linarith

/-- Over a point with the trivial plane bundle some cut has a point of each half that the other
factor misses. -/
theorem exists_isCircleCut_halves_trivialBundle :
    ∃ (k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌)
      (T : (((oneDimensional (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))).obj (1 : ℕ)).obj
        (op fun _ => ⦋2⦌)) _⦋0⦌),
      IsCircleCut (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) k T ∧
        (∃ q ∈ cutSide _ T 1, q.2.1 0 < 0 ∧ q ∉ cutSide _ T 0) ∧
        ∃ q ∈ cutSide _ T 1, 0 < q.2.1 0 ∧ q ∉ cutSide _ T 2 :=
  ⟨_, _, isCircleCut_modelCut PUnit.unit (EuclideanSpace.basisFun (Fin 2) ℝ), modelCut_halves _ _⟩

/-- Over a point with the trivial plane bundle some circle is composed of two arcs that meet and
are no hemispheres. -/
theorem exists_offEquator_not_isCircleCut_trivialBundle :
    ∃ (k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌)
      (T : (((oneDimensional (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))).obj (1 : ℕ)).obj
        (op fun _ => ⦋2⦌)) _⦋0⦌),
      (((oneDimensional (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))).obj (1 : ℕ)).map
          (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
            (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ T =
          ((discFace _ 0).app ⟨(1, none), Or.inl rfl⟩).app _ k ∧
        (GraphInf.support (EuclideanSpace ℝ (Fin 2))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
          (((((oneDimensional (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))).obj (1 : ℕ)).map
            (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
              zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ T).1.1.2 (0 : Fin 1))).Nonempty ∧
        ¬ IsCircleCut (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) k T :=
  ⟨_, offEquatorCut PUnit.unit (EuclideanSpace.basisFun (Fin 2) ℝ), offEquatorCut_comp _ _,
    offEquatorCut_middle_nonempty _ _, not_isCircleCut_offEquator _ _⟩

/-- Over a point with the trivial plane bundle some circle is composed of a long arc that carries
the whole half at negative times and a short one, and these are no hemispheres. -/
theorem exists_longArc_not_isCircleCut_trivialBundle :
    ∃ (k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌)
      (T : (((oneDimensional (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))).obj (1 : ℕ)).obj
        (op fun _ => ⦋2⦌)) _⦋0⦌),
      (((oneDimensional (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))).obj (1 : ℕ)).map
          (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
            (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ T =
          ((discFace _ 0).app ⟨(1, none), Or.inl rfl⟩).app _ k ∧
        (∀ q ∈ cutSide _ T 1, q.2.1 0 ≤ 0 → q ∈ cutSide _ T 2) ∧
        ¬ IsCircleCut (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) k T := by
  refine ⟨_, offEquatorCut PUnit.unit (EuclideanSpace.basisFun (Fin 2) ℝ), offEquatorCut_comp _ _,
    ?_, not_isCircleCut_offEquator _ _⟩
  rintro _ ⟨g, ⟨hg, hb⟩, rfl⟩ h
  refine ⟨g, ⟨hg, Fin.forall_fin_two.2 ⟨⟨(hb 0).1, ?_⟩, hb 1⟩⟩, rfl⟩
  show g.1.1.2.1 0 < (3 / 4 : ℝ)
  linarith

/-- The equator belongs to both hemispheres: over a point with the trivial plane bundle some circle
is composed of two arcs that contain the strict halves of either sign and are no hemispheres, their
middle beginning at the equator. -/
theorem exists_strictHalves_not_isCircleCut_trivialBundle :
    ∃ (k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌)
      (T : (((oneDimensional (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))).obj (1 : ℕ)).obj
        (op fun _ => ⦋2⦌)) _⦋0⦌),
      (((oneDimensional (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))).obj (1 : ℕ)).map
          (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
            (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ T =
          ((discFace _ 0).app ⟨(1, none), Or.inl rfl⟩).app _ k ∧
        (∀ q ∈ cutSide _ T 1,
          (q.2.1 0 < 0 → q ∈ cutSide _ T 2) ∧ (0 < q.2.1 0 → q ∈ cutSide _ T 0)) ∧
        ¬ IsCircleCut (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) k T :=
  ⟨_, equatorEndCut PUnit.unit (EuclideanSpace.basisFun (Fin 2) ℝ), sideCut_comp _ _ _ _,
    equatorEndCut_sides _ _, fun h =>
      let ⟨z, hz, h0⟩ := h.exists_equator
      (sideCut_middle_pos _ _ _ _ z hz).ne' h0⟩

/-- What is cut is the circle, which is not empty: over a point with the trivial plane bundle the
composite of every cut has a point. -/
theorem isCircleCut_circle_nonempty_trivialBundle :
    ∀ (k : (roundDiscs (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌)
      (T : (((oneDimensional (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2)))).obj (1 : ℕ)).obj
        (op fun _ => ⦋2⦌)) _⦋0⦌),
      IsCircleCut (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))) k T →
        (cutSide (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))) T 1).Nonempty := by
  intro k T h
  unfold cutSide
  rw [h.1]
  exact (roundDiscs_source_nonempty k).image _

/-- Every vector occurs: for each orthonormal pair of `ℝ^∞` some round disc in its plane has a cut
in which the time that splits the two factors is the inner product with the first vector, so its
factors are the hemispheres of that vector. -/
theorem exists_isCircleCut_every_vector (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) {N : ℕ}
    (v : Fin 2 → ℕ → ℝ) (hzero : ∀ i r, N ≤ r → v i r = 0)
    (horth : ∀ i j, ∑ r ∈ Finset.range N, v i r * v j r = if i = j then 1 else 0) :
    ∃ (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
      (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌),
      IsCircleCut E k T ∧ ∀ q ∈ cutSide E T 1,
        ((∃ w : Fin 2 → ℝ, q.1 = w 0 • v 0 + w 1 • v 1) ∧
        (∑ r ∈ Finset.range N, v 0 r * q.1 r ≤ 0 → q ∈ cutSide E T 2) ∧
        (0 ≤ ∑ r ∈ Finset.range N, v 0 r * q.1 r → q ∈ cutSide E T 0)) := by
  obtain ⟨k, T, h, hq⟩ := exists_planeCut p e hzero horth
  refine ⟨k, T, h, fun q hmem => ?_⟩
  obtain ⟨ht, hw⟩ := hq q hmem
  exact ⟨hw, fun h' => (h.2 q hmem).1 (ht ▸ h'), fun h' => (h.2 q hmem).2 (ht ▸ h')⟩

/-! ### The value at a point -/

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)} {hC : IsSymmetricMonoidalComplete C}

/-- The point is the unit square and carries each coordinate direction to the frame: it is not
the empty 0-manifold. -/
theorem oneDimensional_point_mem (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) (i : Fin 2) :
    ∃ z ∈ (oneDimensional.point E x b).1.1.2 (0 : Fin 1),
      z.1.1.2.1 = (fun _ => 1 / 2) ∧ z.1.2.2 = Pi.single i 1 ∧
        z.2 = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x (b i) := by
  have hb : ((fun _ => 1 / 2 : Fin 2 → ℝ), ExtSimplex.vertex (0 : Fin 1)) ∈
      boxFamily fun _ : Fin 2 => IntSimplex.unitFamily 0 0 := fun _ => by
    show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  refine ⟨(((0, fun _ => 1 / 2, ExtSimplex.vertex (0 : Fin 1)), (0, Pi.single i 1)),
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x (b i)),
    ⟨(PBordStrGamma.mem_point_graph x b _).2 ⟨rfl, hb, rfl, ?_⟩,
      Fin.forall_fin_two.2 ⟨hb 0, hb 1⟩⟩, rfl, rfl, rfl⟩
  fin_cases i <;> simp

/-- Different frames give different points. -/
theorem oneDimensional_point_injective (x : X) :
    Function.Injective (oneDimensional.point E x) := by
  intro b b' h
  refine DFunLike.ext _ _ fun i => ?_
  obtain ⟨z, hz, -, hv, he⟩ := oneDimensional_point_mem x b i
  rw [h] at hz
  obtain ⟨-, -, -, he'⟩ := (PBordStrGamma.mem_point_graph x b' z).1 hz.1
  have h₂ := (TotalSpace.mk.injEq _ _ _ _ ▸ he.symm.trans he' :
    x = x ∧ HEq (b i) (∑ j, z.1.2.2 j • b' j))
  rw [eq_of_heq h₂.2, hv]
  fin_cases i <;> simp

/-- For a theory on the noncompact part the value of its restriction at the point is its value at
this point. -/
theorem theoryRestrict_evalPoint (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) :
    theoryRestrict E C ≫ oneDimensional.evalPoint E C x b =
      symmMonoidalFun.evalAt (A := ncPart E) C ((appendZeroFunctor 1 1).op.obj (op (zeroIndex 1)))
        (oneDimensional.point E x b) := by
  refine (congrArg (_ ≫ ·) (symmMonoidalFun.evalObj_eq (C ⋙ truncation 1 1)
    (oneDimensional.point E x b))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
  refine (congrArg (fun t => _ ≫ _ ≫ t) (coherentNat.precomp_evalAt _ _ _)).trans ?_
  refine (congrArg (_ ≫ ·) (coherentNat.reindex_evalAt _ _ _ _ _)).trans ?_
  exact coherentNat.precomp_evalAt _ _ _

open Classical in
/-- The theory that records where the bordisms are empty has the value `Z` at every point, which
is not the unit. -/
theorem evalPoint_emptiness (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) :
    (square (up := true) ((oneDimensional.evalPoint E (monotoneSquareGamma true) x b).app _
      ((theoryRestrict E (monotoneSquareGamma true)).app _ (emptinessTheory E)))).val 0 0 0 0 =
        false := by
  have h := (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (emptinessTheory E))
    (theoryRestrict_evalPoint (C := monotoneSquareGamma true) x b)).trans
      (coherentNat.evalAt_ofNatTrans _ _ _)
  refine (congrArg (fun q => (square (up := true) q).val 0 0 0 0) h).trans ?_
  refine (emptySquare_val ⟨(oneDimensional.point E x b).1, (oneDimensional.point E x b).2⟩ _
    le_rfl le_rfl).trans (decide_eq_false (not_not.2 ?_))
  obtain ⟨z, hz, -⟩ := oneDimensional_point_mem x b 0
  exact ⟨0, ⟨by decide, le_rfl⟩, z, hz, hz.2 0, hz.2 1⟩

/-- Over a point with the trivial plane bundle the emptiness theory has the value `Z` at the
point of the standard frame. -/
theorem evalPoint_emptiness_trivialBundle :
    (square (up := true) ((oneDimensional.evalPoint
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) (monotoneSquareGamma true) PUnit.unit
        (EuclideanSpace.basisFun (Fin 2) ℝ)).app _
      ((theoryRestrict _ (monotoneSquareGamma true)).app _
        (symmMonoidalFun.ofNatTrans
          (emptinessTrans (EuclideanSpace ℝ (Fin 2)) _))))).val 0 0 0 0 = false :=
  evalPoint_emptiness _ _

/-- A strict theory takes at the point its value on the point. -/
theorem evalPoint_ofNatTrans (F : ncPart E ⟶ C) (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) :
    (oneDimensional.evalPoint E C x b).app (op ⦋0⦌)
        ((theoryRestrict E C).app _ (symmMonoidalFun.ofNatTrans F)) =
      ((F.app (1 : ℕ)).app ((appendZeroFunctor 1 1).op.obj (op (zeroIndex 1)))).app (op ⦋0⦌)
        (oneDimensional.point E x b) :=
  (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (symmMonoidalFun.ofNatTrans F))
    (theoryRestrict_evalPoint (C := C) x b)).trans (coherentNat.evalAt_ofNatTrans _ _ _)

/-- The identity theory takes at `b` the point whose structure sends the `i`th coordinate
direction to `b i`. -/
theorem evalPoint_id_frame (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) (i : Fin 2) :
    ∃ z ∈ ((oneDimensional.evalPoint E (ncPart E) x b).app (op ⦋0⦌)
        ((theoryRestrict E (ncPart E)).app _
          (symmMonoidalFun.ofNatTrans (𝟙 (ncPart E))))).1.1.2 (0 : Fin 1),
      z.1.2.2 = Pi.single i 1 ∧ z.2 = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x (b i) := by
  obtain ⟨z, hz, -, hv, he⟩ := oneDimensional_point_mem x b i
  rw [evalPoint_ofNatTrans (𝟙 (ncPart E)) x b]
  exact ⟨z, hz, hv, he⟩

/-- The value of the identity theory is not self-dual on the nose: at the opposite orientation,
the two frame vectors exchanged, it is another point. -/
theorem evalPoint_id_opposite_ne (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) :
    (oneDimensional.evalPoint E (ncPart E) x b).app (op ⦋0⦌)
        ((theoryRestrict E (ncPart E)).app _ (symmMonoidalFun.ofNatTrans (𝟙 (ncPart E)))) ≠
      (oneDimensional.evalPoint E (ncPart E) x (b.reindex (Equiv.swap 0 1))).app (op ⦋0⦌)
        ((theoryRestrict E (ncPart E)).app _ (symmMonoidalFun.ofNatTrans (𝟙 (ncPart E)))) := by
  rw [evalPoint_ofNatTrans (𝟙 (ncPart E)) x b,
    evalPoint_ofNatTrans (𝟙 (ncPart E)) x (b.reindex (Equiv.swap 0 1))]
  intro h
  have h₀ := congrArg (fun c : OrthonormalBasis (Fin 2) ℝ (E x) => c 0)
    (oneDimensional_point_injective x h)
  simp only [OrthonormalBasis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left] at h₀
  exact zero_ne_one (b.toBasis.injective (by simpa using h₀))

/-- Over a point with the trivial plane bundle the identity theory takes at the standard frame the
positively oriented point: each coordinate direction goes to that coordinate vector. -/
theorem evalPoint_id_trivialBundle :
    ∀ i : Fin 2, ∃ z ∈ ((oneDimensional.evalPoint
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) (ncPart _) PUnit.unit
          (EuclideanSpace.basisFun (Fin 2) ℝ)).app (op ⦋0⦌)
        ((theoryRestrict _ (ncPart _)).app _
          (symmMonoidalFun.ofNatTrans (𝟙 (ncPart _))))).1.1.2 (0 : Fin 1),
      z.1.2.2 = Pi.single i 1 ∧ z.2 = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) PUnit.unit
        (EuclideanSpace.basisFun (Fin 2) ℝ i) :=
  fun i => evalPoint_id_frame PUnit.unit _ i

/-- Reversing the orientation of the frame gives the dual.  The cut circle goes from the empty
manifold to the middle of the cut and back, the coevaluation and the evaluation, and the middle is
two points: up to a positive scaling of the coordinate directions one has the structure of the
value of the identity theory at `e`, the other that of its value at `e` with the second vector
reversed. -/
theorem evalPoint_id_cut_middle_dual (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    let opposite := e.map ((ℝ ∙ e 1)ᗮ).reflection
    (opposite 0 = e 0 ∧ opposite 1 = -e 1) ∧
    ∃ y : Bool → ℕ → ℝ, y true ≠ y false ∧ ∀ (σ : Bool) (i : Fin 2), ∃ r : ℝ, 0 < r ∧
      ∃ z ∈ (((((oneDimensional E).obj (1 : ℕ)).map
          (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
            zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ (modelCut p e)).1.1.2 (0 : Fin 1)),
      ∃ z' ∈ ((oneDimensional.evalPoint E (ncPart E) p (if σ then e else opposite)).app (op ⦋0⦌)
          ((theoryRestrict E (ncPart E)).app _
            (symmMonoidalFun.ofNatTrans (𝟙 (ncPart E))))).1.1.2 (0 : Fin 1),
        z.1.1.1 = y σ ∧ z.1.2.2 = Pi.single i 1 ∧ z'.1.2.2 = Pi.single i 1 ∧
          z.2 = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p
            (r • (if σ then e else opposite) i) ∧
          z'.2 = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p ((if σ then e else opposite) i) := by
  intro opposite
  have h₀ : opposite 0 = e 0 := by
    rw [OrthonormalBasis.map_apply]
    exact Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2
        (e.orthonormal.2 (show (1 : Fin 2) ≠ 0 by decide)))
  have h₁ : opposite 1 = -e 1 := by
    rw [OrthonormalBasis.map_apply]
    exact Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  let w : Bool → Fin 2 → ℝ := fun σ => ![0, if σ then -(3 / 2) else 3 / 2]
  let a : Bool → Fin 2 → Fin 2 → ℝ := fun σ i =>
    ![![1, 0], ![0, if σ then 1 / 3 else -(1 / 3)]] i
  refine ⟨⟨h₀, h₁⟩, fun σ => extendZero 2 (w σ), fun h => ?_, fun σ i => ?_⟩
  · have := congrFun (show extendZero 2 (w true) = extendZero 2 (w false) from h) 1
    rw [extendZero_two, extendZero_two] at this
    simp [w, coordPair] at this
    norm_num at this
  obtain ⟨z', hz', hv', he'⟩ := evalPoint_id_frame p (if σ then e else opposite) i
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  refine ⟨![1, 1 / 3] i, by fin_cases i <;> simp, (((extendZero 2 (w σ), tiltTimes (w σ), s),
      (extendZero 2 (a σ i), fderiv ℝ tiltTimes (w σ) (a σ i))),
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p (a σ i 0 • e 0 + a σ i 1 • e 1)),
    ⟨(StrSimplex.mem_graphInf_graphSurface isCutGraph_cut p e _).2
      ⟨w σ, a σ i, s, ?_, rfl⟩, ?_⟩, z', hz', rfl, ?_, hv', ?_, he'⟩
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show (-4 : ℝ) < w σ 0 ∧ w σ 0 < 4
      simp [w]
    · show -4 < -(w σ 0 ^ 2 + w σ 1 ^ 2) ∧ -(w σ 0 ^ 2 + w σ 1 ^ 2) < -2
      cases σ <;> simp [w] <;> norm_num
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show (-1 : ℝ) < w σ 0 ∧ w σ 0 < 1
      simp [w]
    · show -4 < -(w σ 0 ^ 2 + w σ 1 ^ 2) ∧ -(w σ 0 ^ 2 + w σ 1 ^ 2) < -2
      cases σ <;> simp [w] <;> norm_num
  · show fderiv ℝ tiltTimes (w σ) (a σ i) = _
    rw [fderiv_tiltTimes]
    funext j
    cases σ <;> fin_cases i <;> fin_cases j <;> simp [w, a] <;> norm_num
  · refine congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p) ?_
    cases σ <;> fin_cases i <;> simp [a, h₀, h₁]

/-! ### Lifts over the round discs -/

/-- A lift is determined by its theory and its family. -/
theorem circleLifts_ext {K : SSet.{0}} {f g : K ⟶ circleLifts E C hC}
    (h₁ : f ≫ circleLifts.family E C hC = g ≫ circleLifts.family E C hC)
    (h₂ : f ≫ circleLifts.theory E C hC = g ≫ circleLifts.theory E C hC) : f = g :=
  pullback.hom_ext h₁ h₂

/-- A theory and a family with its values at both ends make a lift. -/
theorem exists_circleLifts {K : SSet.{0}} (Ψ : K ⟶ cellFamilies E C)
    (Z : K ⟶ (symmMonoidalFun (oneDimensional E) (C ⋙ truncation 1 1)).core)
    (h : ∀ j, Ψ ≫ cellFace E C j = Z ≫ theoryFace E C j) :
    ∃ f : K ⟶ circleLifts E C hC,
      f ≫ circleLifts.family E C hC = Ψ ∧ f ≫ circleLifts.theory E C hC = Z :=
  ⟨pullback.lift Ψ Z (CartesianMonoidalCategory.hom_ext _ _ (by simpa using h 0)
    (by simpa using h 1)), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

section Fibration

open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

include hC in
/-- Into a symmetric monoidal complete target restriction of a family to its two boundaries is a
fibration, so the theory of a lift is one, and the lifts form a Kan complex. -/
theorem fibration_circleLifts_boundary :
    Fibration (lift (cellFace E C 0) (cellFace E C 1)) ∧
      Fibration (circleLifts.theory E C hC) ∧ SSet.KanComplex (circleLifts E C hC) := by
  have := fibration_lift_cellFace E C fun d => (hC.2 d.1).2.1 d.2.unop
  have h : Fibration (circleLifts.theory E C hC) :=
    fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.KanComplex (symmMonoidalFun (oneDimensional E) (C ⋙ truncation 1 1)).core :=
    coherentNat.kanComplex_of_kanComplex fun d => (hC.2 d.1).2.1 _
  exact ⟨‹_›, h, isFibrant_of_fibration (circleLifts.theory E C hC)⟩

include hC in
/-- The data of pairs are the homotopy fibre product of the theories and the families of
2-morphisms over the families of boundary values. -/
theorem isHomotopyPullback_circleLifts :
    IsHomotopyPullback (circleLifts.family E C hC) (circleLifts.theory E C hC)
      (lift (cellFace E C 0) (cellFace E C 1)) (lift (theoryFace E C 0) (theoryFace E C 1)) := by
  have := fibration_lift_cellFace E C fun d => (hC.2 d.1).2.1 d.2.unop
  have : SSet.KanComplex (cellFamilies E C) :=
    coherentNat.kanComplex_of_kanComplex fun d => (hC.2 _).2.1 _
  have : SSet.KanComplex (arrowFamilies E C) :=
    coherentNat.kanComplex_of_kanComplex fun d => (hC.2 _).2.1 _
  have : SSet.KanComplex (symmMonoidalFun (oneDimensional E) (C ⋙ truncation 1 1)).core :=
    coherentNat.kanComplex_of_kanComplex fun d => (hC.2 d.1).2.1 _
  have := kanComplex_tensor (arrowFamilies E C) (arrowFamilies E C)
  exact IsHomotopyPullback.of_isWeakEquivalence_lift _
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst (IsPullback.of_hasPullback _ _))

end Fibration

/-- The family of a lift goes, on each disc, from the value of the theory on the boundary circle
(`j = 0`) to its value on the empty 1-manifold (`j = 1`). -/
theorem family_face (j : Fin 2) (x : (circleLifts E C hC) _⦋0⦌)
    (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    (coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
        (roundDiscs E : SSet.{0}))
      (G := unitalCellIndex ⋙ Functor.uncurry.obj C)
      ((some j : Ends), ⟨(1, none), Or.inl rfl⟩) k).app _
        ((circleLifts.family E C hC).app _ x) =
      (symmMonoidalFun.evalAt (A := oneDimensional E) (C ⋙ truncation 1 1) (op fun _ => ⦋1⦌)
        (((discFace E j).app ⟨(1, none), Or.inl rfl⟩).app _ k)).app _
          ((circleLifts.theory E C hC).app _ x) :=
  congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) x) (family_face_evalAt E C hC j k)

/-- `dim X = ev ∘ coev`: along a cut of a circle the theory of a pair identifies the composite of
its values on the two arcs, `coev` followed by `ev`, with its value on the circle. -/
theorem theory_circle_eq_ev_coev (x : (circleLifts E C hC) _⦋0⦌)
    (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌)
    (hT : IsCircleCut E k T) :
    ∃ u : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌), u.IsIso ∧
      u.src = (((pairLevels (C.obj (1 : ℕ))).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌)
        (cutValue E C hC x T) ∧
      u.tgt = ((C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op).app _
        ((symmMonoidalFun.evalAt (A := oneDimensional E) (C ⋙ truncation 1 1) (op fun _ => ⦋1⦌)
          (((discFace E 0).app ⟨(1, none), Or.inl rfl⟩).app _ k)).app _
            ((circleLifts.theory E C hC).app _ x)) := by
  refine ⟨pathHoArrow _ _, pathHoArrow_isIso _ _, (cutPath_source E C hC x T).symm, ?_⟩
  refine (yonedaEquiv_pathMap_comp _ _ _).trans (congrArg _ ?_)
  refine (circlePath_target E C hC x k T hT.1).symm.trans ?_
  refine (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
      ((circleLifts.family E C hC).app _ x))
    (evalEdge_ev_one (G := unitalCellIndex ⋙ Functor.uncurry.obj C) topArrow
      (F := (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0})) k)).trans ?_
  exact family_face 0 x k

/-- In the 2-category of the unit and `Z` every lift has at every disc the identity of the unit
as its target, whatever its theory: the empty 1-manifold is the image of the empty product. -/
theorem family_target_unit (x : (circleLifts E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma) _⦋0⦌)
    (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    (zeroSquareNerve.square (i := 1) (j := 0) ((coherentNat.evalAt
        (F := (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
        (G := unitalCellIndex ⋙ Functor.uncurry.obj zeroSquareGamma)
        ((some 1 : Ends), ⟨(1, none), Or.inl rfl⟩) k).app _
          ((circleLifts.family E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ x))).val 0 1 0 0 = true := by
  let T₀ := ((discFace E 1).app ⟨(1, none), Or.inl rfl⟩).app (op ⦋0⦌) k
  let T₀₀ := (((oneDimensional E).map (SegalGamma.zeroHom (1 : ℕ))).app (op fun _ => ⦋1⦌)).app
    (op ⦋0⦌) T₀
  let Z := (circleLifts.theory E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app (op ⦋0⦌) x
  let α : (((0 : ℕ), op fun _ => ⦋1⦌) : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) ⟶
      ((1 : ℕ), op fun _ => ⦋1⦌) := Prod.mkHom (SegalGamma.unitHom (1 : ℕ)) (𝟙 _)
  let P := (evalEdge (F := objectsDiagram (oneDimensional E))
    (G := Functor.uncurry.obj (zeroSquareGamma ⋙ truncation 1 1)) α
    (withCell (A := oneDimensional E) (d := ((0 : ℕ), op fun _ => ⦋1⦌)) T₀₀)).app (op ⦋0⦌) Z
  have hP := (intervalVertex_pathMap P 1).symm.trans
    ((upTarget.path_ends_eq (S := MonoidChain (ZeroLineSquare 1 0) 1) (pathMap P) 1).trans
      ((upTarget.path_ends_eq (S := MonoidChain (ZeroLineSquare 1 0) 1) (pathMap P) 0).symm.trans
        (intervalVertex_pathMap P 0)))
  have h₁ := congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) Z)
    (evalEdge_ev_one (F := objectsDiagram (oneDimensional E))
      (G := Functor.uncurry.obj (zeroSquareGamma ⋙ truncation 1 1)) α
      (withCell (A := oneDimensional E) (d := ((0 : ℕ), op fun _ => ⦋1⦌)) T₀₀))
  have h₀ := congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) Z)
    (evalEdge_ev_zero (F := objectsDiagram (oneDimensional E))
      (G := Functor.uncurry.obj (zeroSquareGamma ⋙ truncation 1 1)) α
      (withCell (A := oneDimensional E) (d := ((0 : ℕ), op fun _ => ⦋1⦌)) T₀₀))
  have hT : ((objectsDiagram (oneDimensional E)).map α).app (op ⦋0⦌)
      (withCell (A := oneDimensional E) (d := ((0 : ℕ), op fun _ => ⦋1⦌)) T₀₀) =
        withCell (A := oneDimensional E) (d := ((1 : ℕ), op fun _ => ⦋1⦌)) T₀ := by
    refine Prod.ext ?_ (congrArg (fun t => ULift.up (Quot.mk _ t)) (hom_zeroIndex_ext _ _))
    show (((oneDimensional E).obj (1 : ℕ)).map (𝟙 _)).app (op ⦋0⦌)
      ((((oneDimensional E).map (SegalGamma.unitHom (1 : ℕ))).app _).app (op ⦋0⦌) T₀₀) = T₀
    rw [CategoryTheory.Functor.map_id]
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun (β : Fin 1) => ?_)))
    obtain rfl : β = (0 : Fin 1) := Subsingleton.elim _ _
    refine Eq.trans (Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_)
      (roundDiscs_target_empty k).symm
    obtain ⟨β', hz⟩ := Set.mem_iUnion.1 hz
    exact β'.elim0
  rw [family_face 1 x k]
  have hval := h₁.symm.trans (hP.trans h₀)
  erw [hT] at hval
  refine (congrArg (fun p => (zeroSquareNerve.square (i := 1) (j := 0) p).val 0 1 0 0) hval).trans ?_
  have key : ∀ c : ((Functor.uncurry.obj (zeroSquareGamma ⋙ truncation 1 1)).obj
      (((0 : ℕ), op fun _ => ⦋1⦌) : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ)) _⦋0⦌,
      (zeroSquareNerve.square (i := 1) (j := 0)
        (((Functor.uncurry.obj (zeroSquareGamma ⋙ truncation 1 1)).map α).app (op ⦋0⦌) c)).val
          0 1 0 0 = true := fun c => by
    rw [chain_zero_eq (M := ZeroLineSquare 1 0) c (MonoidChain.unit (ZeroLineSquare 1 0) 0)]
    rfl
  exact key _

/-- Over a point with the trivial plane bundle every lift goes to the identity of the unit. -/
theorem family_target_unit_trivialBundle :
    ∀ (x : (circleLifts (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma) _⦋0⦌)
      (k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌),
      (zeroSquareNerve.square (i := 1) (j := 0) ((coherentNat.evalAt
          (F := (Functor.const (Ends × UnitalArrowShape)).obj
            (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}))
          (G := unitalCellIndex ⋙ Functor.uncurry.obj zeroSquareGamma)
          ((some 1 : Ends), ⟨(1, none), Or.inl rfl⟩) k).app _
            ((circleLifts.family _ zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ x))).val 0 1 0 0 = true :=
  fun x k => family_target_unit x k

/-- The source of `η` depends on the theory alone: two lifts of one theory start, at each disc,
at the same 1-morphism, the value of the theory on the circle. -/
theorem family_source_eq_of_theory_eq_trivialBundle :
    ∀ (x y : (circleLifts (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma) _⦋0⦌),
      (circleLifts.theory _ zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ x =
          (circleLifts.theory _ zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ y →
        ∀ k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌,
          (coherentNat.evalAt
            (F := (Functor.const (Ends × UnitalArrowShape)).obj
              (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}))
            (G := unitalCellIndex ⋙ Functor.uncurry.obj zeroSquareGamma)
            ((some 0 : Ends), ⟨(1, none), Or.inl rfl⟩) k).app _
              ((circleLifts.family _ zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ x) =
          (coherentNat.evalAt
            (F := (Functor.const (Ends × UnitalArrowShape)).obj
              (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}))
            (G := unitalCellIndex ⋙ Functor.uncurry.obj zeroSquareGamma)
            ((some 0 : Ends), ⟨(1, none), Or.inl rfl⟩) k).app _
              ((circleLifts.family _ zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ y) :=
  fun x y h k => by rw [family_face 0 x k, family_face 0 y k, h]

/-! ### The lift of a theory -/

/-- The lift of a theory has its values on one-dimensional bordisms. -/
theorem evalDiscs_theory_value (k : (Fin 1 → SimplexCategory)ᵒᵖ)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj k) _⦋0⦌) :
    evalDiscs E C hC ≫ circleLifts.theory E C hC ≫
        symmMonoidalFun.evalAt (A := oneDimensional E) (C ⋙ truncation 1 1) k T =
      symmMonoidalFun.evalAt (A := ncPart E) C ((appendZeroFunctor 1 1).op.obj k) T :=
  evalDiscs_theory_evalAt E C hC k T

/-- The theory of the lift of a theory is its restriction. -/
theorem evalDiscs_theory_app (Z : (symmMonoidalFun (ncPart E) C).core _⦋0⦌) :
    (circleLifts.theory E C hC).app _ ((evalDiscs E C hC).app _ Z) =
      (theoryRestrict E C).app _ Z :=
  congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) Z)
    (pullback.lift_snd _ _ _ : evalDiscs E C hC ≫ circleLifts.theory E C hC = theoryRestrict E C)

/-- Over a point with the trivial plane bundle the theory of the lift of the emptiness theory has
the value `Z` at the point, not the unit. -/
theorem theory_evalDiscs_emptiness_trivialBundle :
    (square (up := true) ((oneDimensional.evalPoint
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) (monotoneSquareGamma true) PUnit.unit
        (EuclideanSpace.basisFun (Fin 2) ℝ)).app _
      ((circleLifts.theory _ (monotoneSquareGamma true)
          (isSymmetricMonoidalComplete_monotoneSquareGamma true)).app _
        ((evalDiscs _ (monotoneSquareGamma true)
          (isSymmetricMonoidalComplete_monotoneSquareGamma true)).app _
            (symmMonoidalFun.ofNatTrans
              (emptinessTrans (EuclideanSpace ℝ (Fin 2)) _)))))).val 0 0 0 0 = false := by
  have h : ∀ Z, (square (up := true) ((oneDimensional.evalPoint
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) (monotoneSquareGamma true) PUnit.unit
        (EuclideanSpace.basisFun (Fin 2) ℝ)).app (op ⦋0⦌) ((circleLifts.theory _ _
          (isSymmetricMonoidalComplete_monotoneSquareGamma true)).app _ ((evalDiscs _ _
            (isSymmetricMonoidalComplete_monotoneSquareGamma true)).app _ Z)))).val 0 0 0 0 =
      (square (up := true) ((oneDimensional.evalPoint
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) (monotoneSquareGamma true) PUnit.unit
          (EuclideanSpace.basisFun (Fin 2) ℝ)).app (op ⦋0⦌)
            ((theoryRestrict _ _).app _ Z))).val 0 0 0 0 := fun Z => by rw [evalDiscs_theory_app]
  exact (h _).trans evalPoint_emptiness_trivialBundle

/-- The family of the lift of a theory is, on each disc, the value of the theory on the disc. -/
theorem evalDiscs_family_value (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    evalDiscs E C hC ≫ circleLifts.family E C hC ≫
        coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
            (roundDiscs E : SSet.{0}))
          (G := unitalCellIndex ⋙ Functor.uncurry.obj C) cTop k =
      symmMonoidalFun.evalAt (A := ncPart E) C cellTop.2 k.1 := by
  refine (evalDiscs_family_evalAt E C hC cTop k).trans ?_
  rw [roundDiscFaces_cTop E k]
  rfl

open Classical in
/-- The theory of the lift of the emptiness theory has on every boundary circle, as `dim X`, the
arrow that a nonempty circle has, not the identity of the unit. -/
theorem theory_evalDiscs_circle_emptiness_trivialBundle :
    ∀ k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌,
      (square (up := true) (i := 1) (j := 0) ((symmMonoidalFun.evalAt
        (A := oneDimensional (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))))
        (monotoneSquareGamma true ⋙ truncation 1 1) (op fun _ => ⦋1⦌)
          (((discFace (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 0).app
            ⟨(1, none), Or.inl rfl⟩).app _ k)).app _
        ((circleLifts.theory _ (monotoneSquareGamma true)
            (isSymmetricMonoidalComplete_monotoneSquareGamma true)).app _
          ((evalDiscs _ (monotoneSquareGamma true)
            (isSymmetricMonoidalComplete_monotoneSquareGamma true)).app _
              (symmMonoidalFun.ofNatTrans
                (emptinessTrans (EuclideanSpace ℝ (Fin 2)) _)))))).val 0 1 0 0 = false := by
  intro k
  have hv := (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (emptinessTheory (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))))
      (evalDiscs_theory_value (hC := isSymmetricMonoidalComplete_monotoneSquareGamma true)
        (op fun _ => ⦋1⦌) (((discFace (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 0).app ⟨(1, none), Or.inl rfl⟩).app _ k))).trans
    (coherentNat.evalAt_ofNatTrans _ _ _)
  refine (congrArg (fun q => (square (up := true) (i := 1) (j := 0) q).val 0 1 0 0) hv).trans ?_
  refine (emptySquare_val ⟨_, ((((discFace (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 0).app ⟨(1, none), Or.inl rfl⟩).app (op ⦋0⦌)) k).2⟩ _
    (by decide) le_rfl).trans (decide_eq_false (not_not.2 ?_))
  obtain ⟨z, hz⟩ := roundDiscs_source_nonempty k
  exact ⟨(0 : Fin 1), ⟨by decide, le_rfl⟩, z, hz, hz.2 0, hz.2 1⟩

open Classical in
/-- The family of that lift goes on every disc from this value on the circle to the identity of
the unit, not the other way. -/
theorem family_evalDiscs_emptiness_trivialBundle :
    ∀ k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌,
      let value := fun j : Fin 2 => (square (up := true) (i := 1) (j := 0) ((coherentNat.evalAt
        (F := (Functor.const (Ends × UnitalArrowShape)).obj
          (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}))
        (G := unitalCellIndex ⋙ Functor.uncurry.obj (monotoneSquareGamma true))
        ((some j : Ends), ⟨(1, none), Or.inl rfl⟩) k).app _
        ((circleLifts.family _ (monotoneSquareGamma true)
            (isSymmetricMonoidalComplete_monotoneSquareGamma true)).app _
          ((evalDiscs _ (monotoneSquareGamma true)
            (isSymmetricMonoidalComplete_monotoneSquareGamma true)).app _
              (symmMonoidalFun.ofNatTrans
                (emptinessTrans (EuclideanSpace ℝ (Fin 2)) _)))))).val 0 1 0 0
      value 0 = false ∧ value 1 = true := by
  intro k value
  refine ⟨?_, ?_⟩
  · exact (congrArg (fun q => (square (up := true) (i := 1) (j := 0) q).val 0 1 0 0)
      (family_face 0 _ k)).trans (theory_evalDiscs_circle_emptiness_trivialBundle k)
  · have hv := (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (emptinessTheory (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))))
      (evalDiscs_theory_value (hC := isSymmetricMonoidalComplete_monotoneSquareGamma true)
        (op fun _ => ⦋1⦌) (((discFace (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 1).app ⟨(1, none), Or.inl rfl⟩).app _ k))).trans
      (coherentNat.evalAt_ofNatTrans _ _ _)
    refine (congrArg (fun q => (square (up := true) (i := 1) (j := 0) q).val 0 1 0 0)
      ((family_face 1 _ k).trans hv)).trans ?_
    refine (emptySquare_val ⟨_, ((((discFace (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 1).app ⟨(1, none), Or.inl rfl⟩).app (op ⦋0⦌)) k).2⟩ _
      (by decide) le_rfl).trans (decide_eq_true ?_)
    rintro ⟨β, -, z, hz, -⟩
    obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact Set.eq_empty_iff_forall_notMem.1 (roundDiscs_target_empty k) z hz

/-! ### Values on cut discs -/

/-- A value on a cut disc goes from the composite of the values on the two arcs to the target of
the value on the disc. -/
theorem isCutDiscValue_ends {x : (circleLifts E C hC) _⦋0⦌} {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
    {T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌}
    {v : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌)} (h : IsCutDiscValue E C hC x k T v) :
    v.src = (((pairLevels (C.obj (1 : ℕ))).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) (cutValue E C hC x T) ∧
      v.tgt = edgeTarget (pairLevels (C.obj (1 : ℕ)) _⦋1⦌)
        (((C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
          ((coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
              (roundDiscs E : SSet.{0}))
            (G := unitalCellIndex ⋙ Functor.uncurry.obj C) cTop k).app _
              ((circleLifts.family E C hC).app _ x))) := by
  obtain ⟨-, u, hu, hv⟩ := h
  exact ⟨hv.endpoints.2.1.trans (hu.endpoints.2.1.symm.trans (cutPath_source E C hC x T).symm),
    hv.endpoints.2.2⟩

/-- Over a point with the trivial plane bundle a value on a cut disc starts at the composite of
the values on the two arcs. -/
theorem isCutDiscValue_src_trivialBundle :
    ∀ (x : (circleLifts (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
        (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true)) _⦋0⦌)
      (k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌)
      (T : (((oneDimensional (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))).obj (1 : ℕ)).obj
        (op fun _ => ⦋2⦌)) _⦋0⦌)
      (v : HoArrow (pairLevels ((monotoneSquareGamma true).obj (1 : ℕ)) _⦋1⦌)),
      IsCutDiscValue (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true)
          x k T v →
        v.src = (((pairLevels ((monotoneSquareGamma true).obj (1 : ℕ))).δ 1).app (op ⦋0⦌)).app
          (op ⦋0⦌) (cutValue (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
            (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true) x T) :=
  fun _ _ _ _ h => (isCutDiscValue_ends h).1

/-- The lift of the emptiness theory has a value on every disc with a cut circle. -/
theorem exists_isCutDiscValue_emptinessLift (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    ∃ v, IsCutDiscValue E (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true) (emptinessLift E) (modelDisc p e)
        (modelCut p e) v ∧
      IsCounitArrow (target true)
      ((isSymmetricMonoidalComplete_monotoneSquareGamma true).2 (1 : ℕ))
        (cutValue E (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true) (emptinessLift E) (modelCut p e)) v :=
  by
    obtain ⟨v, q, w, hv, hq, hw, hc⟩ := isCounitLift_emptinessLift E (modelDisc p e) (modelCut p e)
      ⟨modelCut_comp p e, modelCut_hemispheres p e⟩
    obtain rfl : w = v := counitModel.eq_of_ends w v hw.endpoints.2.1
      (hw.endpoints.2.2.trans ((upTarget.src_eq_tgt_of_isIso q hq).symm.trans
        hw.endpoints.1.symm))
    exact ⟨w, hv, hc⟩

open Classical in
/-- A value of that lift on the disc is no endomorphism: the composite of the arcs is not the
identity of the unit, which is its target. -/
theorem isCutDiscValue_src_ne_tgt (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p))
    {v : HoArrow (pairLevels (target true) _⦋1⦌)}
    (h : IsCutDiscValue E (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true) (emptinessLift E) (modelDisc p e)
      (modelCut p e) v) : v.src ≠ v.tgt := by
  intro he
  have ht := congrArg (fun q => (upTarget.diagram q).val 0 1 0 0)
    ((isCutDiscValue_ends h).1.symm.trans (he.trans (isCutDiscValue_ends h).2))
  refine Bool.false_ne_true (Eq.trans ?_ (ht.trans ?_))
  · refine ((diagram_cutValue_val E (modelCut p e) (a := 0) (b := 2) (by decide)).trans
      (decide_eq_false (not_not.2 ?_))).symm
    refine (occurs_split_fst (modelCut p e).1 _ (a := 0) (b := 1) (c := 2) (by decide) (by decide)
      0 0).2 (Or.inl ((occurs_split_fst (modelCut p e).1 _ (a := 0) (b := 1) (c := 1) (by decide)
        le_rfl 0 0).2 (Or.inr ?_)))
    obtain ⟨_, u, ⟨hz, hbox⟩, rfl⟩ := modelCut_middle_nonempty p e
    exact ⟨0, ⟨by decide, le_rfl⟩, u, hz, hbox 0, hbox 1⟩
  · exact (diagram_discCell_tgt E (modelDisc p e) (a := 0) (b := 1) (by decide)).trans
      (decide_eq_true (not_occurs_disc E (modelDisc p e) _ 0 1 1 1 (Or.inr ⟨rfl, rfl⟩)))

/-- The identity of the composite of the arcs is no value of that lift on the disc: the value
goes to the identity of the unit. -/
theorem not_isCutDiscValue_id (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    ¬ IsCutDiscValue E (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true) (emptinessLift E) (modelDisc p e)
      (modelCut p e) (HoArrow.id ((((pairLevels (target true)).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌)
        (cutValue E (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true) (emptinessLift E) (modelCut p e)))) :=
  fun h => isCutDiscValue_src_ne_tgt p e h ((HoArrow.src_id _).trans (HoArrow.tgt_id _).symm)

/-- A lift has one value on a cut disc, in every symmetric monoidal complete target. -/
theorem isCutDiscValue_unique {x : (circleLifts E C hC) _⦋0⦌}
    {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
    {T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌}
    {v v' : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌)}
    (h : IsCutDiscValue E C hC x k T v) (h' : IsCutDiscValue E C hC x k T v') : v = v' := by
  simp only [IsCutDiscValue] at h h'
  obtain ⟨-, u, hu, hv⟩ := h
  obtain ⟨-, u', hu', hv'⟩ := h'
  obtain rfl := isComposite_left_unique (isSegalSpace_pairLevels_obj (hC.2 (1 : ℕ)) (op ⦋1⦌))
    (pathHoArrow_isIso _ _) hu hu'
  exact isComposite_unique_of_segal (isSegalSpace_pairLevels_obj (hC.2 (1 : ℕ)) (op ⦋1⦌)) hv hv'

/-- In every symmetric monoidal complete target each lift has exactly one value on each disc
with a cut circle. -/
theorem existsUnique_isCutDiscValue (x : (circleLifts E C hC) _⦋0⦌)
    {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
    {T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌}
    (hcut : IsCircleCut E k T) : ∃! v, IsCutDiscValue E C hC x k T v := by
  have hS := isSegalSpace_pairLevels_obj (hC.2 (1 : ℕ)) (op ⦋1⦌)
  have hJ := congrArg ((C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op |>.app (op ⦋0⦌))
    (circlePath_target E C hC x k T hcut.1)
  have hJ' := (yonedaEquiv_pathMap_comp _ _ _).trans (hJ.trans
    (yonedaEquiv_pathMap_comp _ _ _).symm)
  have he := discEdge_source E C k ((circleLifts.family E C hC).app _ x)
  let J₁ : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌) := pathHoArrow _
    (pathMap ((evalEdge (F := objectsDiagram (oneDimensional E))
      (G := Functor.uncurry.obj (C ⋙ truncation 1 1))
      (Prod.mkHom (𝟙 _) (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
        (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌)) :
          (((1 : ℕ), op fun _ => ⦋2⦌) : SegalGamma × _) ⟶ ((1 : ℕ), op fun _ => ⦋1⦌))
      (withCell (A := oneDimensional E) (d := ((1 : ℕ), op fun _ => ⦋2⦌)) T)).app _
        ((circleLifts.theory E C hC).app _ x)) ≫ (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op)
  let J₂ : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌) := pathHoArrow _
    (pathMap ((evalEdge (G := unitalCellIndex ⋙ Functor.uncurry.obj C) topArrow k).app _
      ((circleLifts.family E C hC).app _ x)) ≫ (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op)
  have hu : ∃! u : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌), HoArrow.IsComposite u J₂ J₁ :=
    existsUnique_isComposite_left hS (pathHoArrow_isIso _ _) hJ'
  obtain ⟨u, hu', -⟩ := id hu
  obtain ⟨v, hv⟩ := exists_isComposite_of_segal hS
    (u := u) (v := HoArrow.ofEdge (((C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
      ((coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
          (roundDiscs E : SSet.{0}))
        (G := unitalCellIndex ⋙ Functor.uncurry.obj C) cTop k).app _
          ((circleLifts.family E C hC).app _ x))))
    (hu'.endpoints.1.trans he.symm)
  have h : IsCutDiscValue E C hC x k T v := ⟨hcut, u, hu', hv⟩
  exact ⟨v, h, fun v' h' => isCutDiscValue_unique h' h⟩

/-- `η` is read through hemispheres only: over a point with the trivial plane bundle some disc,
an untilted one, has no value for any lift and any pair of 1-morphisms, even in the contractible
2-category with two objects, where every two points are joined by a 2-morphism. -/
theorem exists_no_isCutDiscValue_trivialBundle :
    ∃ k : (roundDiscs (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌,
      ∀ (hC : IsSymmetricMonoidalComplete ((Functor.const SegalGamma).obj
          (NUpleSimplicialSpace.const (1 + 1) (nerve (Codiscrete (ULift.{0} Bool))))))
        (x : (circleLifts (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2)))
          ((Functor.const SegalGamma).obj
            (NUpleSimplicialSpace.const (1 + 1) (nerve (Codiscrete (ULift.{0} Bool))))) hC) _⦋0⦌)
        T v, ¬ IsCutDiscValue (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))) _ hC x k T v :=
  let ⟨k, hk⟩ := exists_no_isCircleCut_trivialBundle
  ⟨k, fun _ _ T _ h => hk T h.1⟩

/-- `η` runs from `dim X` to the unit and not back: no 2-morphism from the value on the empty
1-manifold to the composite of the arcs is a value of that lift on the disc. -/
theorem not_isCutDiscValue_reversed (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p))
    {v w : HoArrow (pairLevels (target true) _⦋1⦌)}
    (h : IsCutDiscValue E (monotoneSquareGamma true)
      (isSymmetricMonoidalComplete_monotoneSquareGamma true) (emptinessLift E) (modelDisc p e)
      (modelCut p e) v) (hsrc : w.src = v.tgt) (htgt : w.tgt = v.src) :
    ¬ IsCutDiscValue E (monotoneSquareGamma true)
      (isSymmetricMonoidalComplete_monotoneSquareGamma true) (emptinessLift E) (modelDisc p e)
      (modelCut p e) w := fun h' => by
  obtain rfl := isCutDiscValue_unique h h'
  exact isCutDiscValue_src_ne_tgt p e h hsrc

/-- Over a point with the trivial plane bundle some value on a cut disc is no endomorphism: it
carries the value of the disc and is not only the identification of the two sources. -/
theorem exists_isCutDiscValue_ne_ends :
    ∃ (x : (circleLifts (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
          (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true)) _⦋0⦌)
      (k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌)
      (T : (((oneDimensional (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))).obj
        (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌)
      (v : HoArrow (pairLevels ((monotoneSquareGamma true).obj (1 : ℕ)) _⦋1⦌)),
      IsCutDiscValue (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
        (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true) x k T v ∧ v.src ≠ v.tgt :=
  let ⟨v, hv, _⟩ := exists_isCutDiscValue_emptinessLift
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) PUnit.unit
    (EuclideanSpace.basisFun (Fin 2) ℝ)
  ⟨_, _, _, v, hv, isCutDiscValue_src_ne_tgt _ _ hv⟩

/-! ### Calabi–Yau objects -/

/-- The lift of the emptiness theory is a counit. -/
theorem isCounitLift_emptiness :
    IsCounitLift E (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true) (emptinessLift E) :=
  isCounitLift_emptinessLift E

/-- With the zero endomorphism on every disc the trivial theory is no counit. -/
theorem not_isCounitLift_zero (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    ¬ IsCounitLift E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma (zeroLift E) :=
  not_isCounitLift_zeroLift E _ _ (⟨modelCut_comp p e, modelCut_hemispheres p e⟩)

/-- Over a point with the trivial plane bundle some lift is no counit. -/
theorem exists_not_isCounitLift :
    ∃ x : (circleLifts (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma) _⦋0⦌,
      ¬ IsCounitLift (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma x :=
  ⟨zeroLift _, not_isCounitLift_zero PUnit.unit (EuclideanSpace.basisFun (Fin 2) ℝ)⟩

/-- Going upwards the identification of the value at the empty 1-manifold changes nothing: a
lift is a counit exactly when its value on each cut disc is one. -/
theorem isCounitLift_monotoneSquare_iff
    (x : (circleLifts E (monotoneSquareGamma true)
      (isSymmetricMonoidalComplete_monotoneSquareGamma true)) _⦋0⦌) :
    IsCounitLift E (monotoneSquareGamma true)
        (isSymmetricMonoidalComplete_monotoneSquareGamma true) x ↔
      ∀ k T, IsCircleCut E k T → ∃ v, IsCutDiscValue E (monotoneSquareGamma true)
          (isSymmetricMonoidalComplete_monotoneSquareGamma true) x k T v ∧
        IsCounitArrow (target true)
          ((isSymmetricMonoidalComplete_monotoneSquareGamma true).2 (1 : ℕ))
          (cutValue E (monotoneSquareGamma true)
            (isSymmetricMonoidalComplete_monotoneSquareGamma true) x T) v := by
  refine ⟨fun h k T hT => ?_, fun h k T hT => ?_⟩
  · obtain ⟨v, q, w, hv, hq, hw, hc⟩ := h k T hT
    obtain rfl : w = v := counitModel.eq_of_ends w v hw.endpoints.2.1
      (hw.endpoints.2.2.trans ((upTarget.src_eq_tgt_of_isIso q hq).symm.trans
        hw.endpoints.1.symm))
    exact ⟨w, hv, hc⟩
  · obtain ⟨v, hv, hc⟩ := h k T hT
    exact ⟨v, HoArrow.id v.tgt, v, hv, HoArrow.isIso_id _,
      upTarget.isComposite_id_right ((HoArrow.src_id _).trans (HoArrow.tgt_id _).symm)
        (HoArrow.src_id _).symm rfl (HoArrow.tgt_id _).symm, hc⟩

/-- The direction of nondegeneracy: `η`, read with the identification of the empty value, runs
from `ev ∘ coev`, the composite of the arcs, to the identity at the end of the pair, as a counit
does. -/
theorem isCounitLift_ends {x : (circleLifts E C hC) _⦋0⦌} (h : IsCounitLift E C hC x)
    {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
    {T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌} (hT : IsCircleCut E k T) :
    ∃ v q e : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌), IsCutDiscValue E C hC x k T v ∧
      q.IsIso ∧ HoArrow.IsComposite v q e ∧
      v.src = (((pairLevels (C.obj (1 : ℕ))).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌)
        (cutValue E C hC x T) ∧
      e.tgt = edgeOf (pairLevels (C.obj (1 : ℕ))) (cutValue E C hC x T) 2 2 := by
  obtain ⟨v, q, e, hv, hq, hvq, he⟩ := h k T hT
  exact ⟨v, q, e, hv, hq, hvq, (isCutDiscValue_ends hv).1, he.1⟩

/-- The vertices of the space of Calabi–Yau objects are the counit lifts. -/
theorem mem_calabiYauSpace_vertex_iff (x : (circleLifts E C hC) _⦋0⦌) :
    x ∈ (calabiYauSpace E C hC).obj (op ⦋0⦌) ↔ IsCounitLift E C hC x := by
  constructor
  · intro h
    have h' := h (𝟙 _)
    rwa [op_id, CategoryTheory.Functor.map_id] at h'
  · intro h v
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rwa [op_id, CategoryTheory.Functor.map_id]

/-- A map of lifts lands in the Calabi–Yau objects exactly when it does so on vertices. -/
theorem range_le_calabiYauSpace_iff {K : SSet.{0}} (f : K ⟶ circleLifts E C hC) :
    SSet.Subcomplex.range f ≤ calabiYauSpace E C hC ↔
      ∀ v : K _⦋0⦌, IsCounitLift E C hC (f.app (op ⦋0⦌) v) := by
  constructor
  · intro h v
    exact (mem_calabiYauSpace_vertex_iff _).1 (h _ ⟨v, rfl⟩)
  · rintro h Δ _ ⟨s, rfl⟩ v
    have h' := h (K.map v.op s)
    rwa [NatTrans.naturality_apply] at h'

/-- The emptiness theory gives a Calabi–Yau object. -/
theorem emptinessLift_mem_calabiYauSpace :
    emptinessLift E ∈ (calabiYauSpace E (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true)).obj (op ⦋0⦌) :=
  (mem_calabiYauSpace_vertex_iff _).2 (isCounitLift_emptinessLift E)

/-- Not every lift is a Calabi–Yau object. -/
theorem calabiYauSpace_ne_top (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    calabiYauSpace E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma ≠ ⊤ := fun h =>
  not_isCounitLift_zero p e ((mem_calabiYauSpace_vertex_iff (zeroLift E)).1
    (h ▸ (trivial : zeroLift E ∈ (⊤ : (circleLifts E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).Subcomplex).obj (op ⦋0⦌))))

/-- Over a point with the trivial plane bundle not every lift is a Calabi–Yau object. -/
theorem calabiYauSpace_ne_top_trivialBundle :
    calabiYauSpace (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma ≠ ⊤ :=
  calabiYauSpace_ne_top PUnit.unit (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- The lifts are wider than the Calabi–Yau objects: some lift, whose family is no counit, is
outside, and those inside are exactly the counits. -/
theorem circleLifts_wider_trivialBundle :
    ∃ x : (circleLifts (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma) _⦋0⦌,
      x ∉ (calabiYauSpace (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
        zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).obj (op ⦋0⦌) := by
  obtain ⟨x, hx⟩ := exists_not_isCounitLift
  exact ⟨x, fun h => hx ((mem_calabiYauSpace_vertex_iff x).1 h)⟩

/-! ### Edges and moving discs -/

/-- An edge of lifts is one of Calabi–Yau objects exactly when both of its ends are counits. -/
theorem mem_calabiYauSpace_edge_iff (s : (circleLifts E C hC) _⦋1⦌) :
    s ∈ (calabiYauSpace E C hC).obj (op ⦋1⦌) ↔
      IsCounitLift E C hC ((circleLifts E C hC).map (SimplexCategory.δ (1 : Fin 2)).op s) ∧
        IsCounitLift E C hC ((circleLifts E C hC).map (SimplexCategory.δ (0 : Fin 2)).op s) := by
  refine ⟨fun h => ⟨h _, h _⟩, fun h v => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin 2, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ j :=
    ⟨v.toOrderHom 0, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
      rw [Subsingleton.elim (α := Fin 1) i 0]; rfl))⟩
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ 1 by decide]
    exact h.1
  · rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ 0 by decide]
    exact h.2

/-- In every target the Calabi–Yau objects are a union of components of the pairs: being one does
not change along paths. -/
theorem mem_calabiYauSpace_iff_of_component {x y : (circleLifts E C hC) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    x ∈ (calabiYauSpace E C hC).obj (op ⦋0⦌) ↔ y ∈ (calabiYauSpace E C hC).obj (op ⦋0⦌) :=
  mem_calabiYauSpace_iff_of_π₀_eq E C hC h

include hC in
/-- So in every target their space is a Kan complex, as a space of objects is. -/
theorem kanComplex_calabiYauSpace_of_complete :
    SSet.KanComplex (calabiYauSpace E C hC : SSet.{0}) :=
  have := (fibration_circleLifts_boundary (E := E) (hC := hC)).2.2
  kanComplex_calabiYauSpace E C hC

/-- Families in levels with constant paths do not move along an edge. -/
theorem coherentNat_edge_ends_eq {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{0}}
    (hG : ∀ d, HasConstantPaths (G.obj d)) (φ : (coherentNat F G) _⦋1⦌) (i j : Fin 2) :
    (coherentNat F G).map (SimplexCategory.δ i).op φ =
      (coherentNat F G).map (SimplexCategory.δ j).op φ := by
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  let sw : Δ[1] ⊗ (F.obj σ.left ⊗ Δ[n]) ⟶ F.obj σ.left ⊗ Δ[n] ⊗ Δ[1] :=
    lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _))
  have h := hG σ.right _ (sw ≫ φ.1 n σ)
  refine NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun ⟨a, b, t⟩ => ?_)
  have key : ∀ u : (Δ[1] : SSet.{0}).obj q, (φ.1 n σ).app q ⟨a, b, u⟩ =
      (φ.1 n σ).app q ⟨a, b, (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
        (F.obj σ.left ⊗ Δ[n]) ⟶ Δ[1]).app q ⟨a, b⟩⟩ := fun u =>
    congrArg (fun g : Δ[1] ⊗ (F.obj σ.left ⊗ Δ[n]) ⟶ G.obj σ.right => g.app q ⟨u, a, b⟩) h
  exact (key _).trans (key _).symm

/-- In a target whose levels have constant paths, where the ends of an edge agree, an edge has
both ends among the counits or neither. -/
theorem isCounitLift_edge_iff_of_constantPaths
    (hpaths : ∀ d, HasConstantPaths ((Functor.uncurry.obj C).obj d)) (s : (circleLifts E C hC) _⦋1⦌) :
    IsCounitLift E C hC ((circleLifts E C hC).map (SimplexCategory.δ (1 : Fin 2)).op s) ↔
      IsCounitLift E C hC ((circleLifts E C hC).map (SimplexCategory.δ (0 : Fin 2)).op s) := by
  refine Iff.of_eq (congrArg _ ?_)
  have hext : ∀ a b : (circleLifts E C hC) _⦋0⦌,
      (circleLifts.family E C hC).app _ a = (circleLifts.family E C hC).app _ b →
      (circleLifts.theory E C hC).app _ a = (circleLifts.theory E C hC).app _ b → a = b := by
    intro a b h₁ h₂
    apply SSet.yonedaEquiv.symm.injective
    exact circleLifts_ext (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₁])
      (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₂])
  refine hext _ _ ?_ ?_
  · rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact coherentNat_edge_ends_eq
      (F := (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
      (G := unitalCellIndex ⋙ Functor.uncurry.obj C) (fun w => hpaths (unitalCellIndex.obj w)) _ _ _
  · rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact coherentNat_edge_ends_eq
      (F := objectsDiagram (oneDimensional E))
      (G := Functor.uncurry.obj (C ⋙ truncation 1 1)) (fun w => hpaths (lowIndex.obj w)) _ _ _

/-- In the 2-category of the unit and `Z` an edge has both ends among the counits or neither. -/
theorem isCounitLift_edge_iff_monotoneSquare (s : (circleLifts E (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true)) _⦋1⦌) :
    IsCounitLift E (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true)
        ((circleLifts E (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true)).map (SimplexCategory.δ (1 : Fin 2)).op s) ↔
      IsCounitLift E (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true)
        ((circleLifts E (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true)).map (SimplexCategory.δ (0 : Fin 2)).op s) :=
  isCounitLift_edge_iff_of_constantPaths (fun ⟨_, K⟩ => by
    exact hasConstantPaths_discrete _) s

/-- On every simplex of round discs the family of the lift of a theory is the value of the theory:
along a moving disc it moves with the disc. -/
theorem evalDiscs_family_simplex (Z : (symmMonoidalFun (ncPart E) C).core _⦋0⦌)
    {Δ : SimplexCategoryᵒᵖ} (σ : (roundDiscs E : SSet.{0}).obj Δ)
    (q : ((objectsDiagram (ncPart E)).obj cellTop).obj Δ) (hq : q.1 = σ.1) :
    (coherentNat.component (F := (Functor.const (Ends × UnitalArrowShape)).obj
          (roundDiscs E : SSet.{0})) (G := unitalCellIndex ⋙ Functor.uncurry.obj C)
        ((evalDiscs E C hC ≫ circleLifts.family E C hC).app _ Z) cTop).app Δ σ =
      (coherentNat.component (F := objectsDiagram (ncPart E)) (G := Functor.uncurry.obj C)
        Z cellTop).app Δ q := by
  have h : evalDiscs E C hC ≫ circleLifts.family E C hC = discValues E C := pullback.lift_fst _ _ _
  have htop : topHom cTop = 𝟙 cellTop := Prod.ext rfl (squareIndex.map_id _)
  have hσ : ((roundDiscFaces E).app cTop).app Δ σ = σ.1 := by
    show ((Functor.uncurry.obj (ncPart E)).map (topHom cTop)).app Δ σ.1 = σ.1
    rw [htop, CategoryTheory.Functor.map_id]
    rfl
  have hc : ((oneCell (ncPart E)).app cellTop).app Δ σ.1 = q := by
    obtain ⟨q₁, q₂⟩ := q
    subst hq
    refine Prod.ext rfl ?_
    obtain ⟨⟨f⟩⟩ := q₂
    exact congrArg ULift.up (congrArg (Quot.mk _) (hom_zeroIndex_ext _ _))
  rw [h, ← hc, ← hσ]
  have key : ∀ (τ : ComposableArrows (SegalGamma × (Fin (1 + 1) → SimplexCategory)ᵒᵖ) 0)
      (_ : τ = ComposableArrows.mk₀ cellTop) (y : ((objectsDiagram (ncPart E)).obj τ.left).obj Δ)
      (y' : ((objectsDiagram (ncPart E)).obj cellTop).obj Δ) (_ : HEq y y')
      (u : (Δ[0] : SSet.{0}).obj Δ),
      HEq ((Z.1 0 τ).app Δ ⟨y, u, u⟩) ((Z.1 0 (ComposableArrows.mk₀ cellTop)).app Δ ⟨y', u, u⟩) :=
    fun τ e y y' hy u => by subst e; cases hy; rfl
  exact eq_of_heq (key (ComposableArrows.mk₀ cTop ⋙ unitalCellIndex) (ComposableArrows.ext₀ rfl)
    _ _ HEq.rfl _)

/-! ### Theories landing in the Calabi–Yau objects -/

/-- For a theory given by a natural transformation the value on a cut disc is the image of the
disc, the identification of the two sources being trivial. -/
theorem isCutDiscValue_natTrans (α : ncPart E ⟶ C) (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌)
    (hcut : IsCircleCut E k T) :
    IsCutDiscValue E C hC ((evalDiscs E C hC).app _ (symmMonoidalFun.ofNatTrans α)) k T
      (HoArrow.ofEdge (((C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
        (((α.app (1 : ℕ)).app cellTop.2).app _ k.1))) :=
  isCutDiscValue_ofNatTrans hC α k T hcut

/-- In every target the theory constant at a unit gives a Calabi–Yau object. -/
theorem evalDiscs_unit_mem_calabiYauSpace (u : (C.obj (0 : ℕ)).Obj) :
    (evalDiscs E C hC).app _ (symmMonoidalFun.unitObj (ncPart E) C u) ∈
      (calabiYauSpace E C hC).obj (op ⦋0⦌) :=
  (mem_calabiYauSpace_vertex_iff _).2 (isCounitLift_unit hC u)

/-- On the theories constant at units `evalDiscs` factors through the Calabi–Yau objects. -/
theorem range_evalDiscs_unit_le :
    SSet.Subcomplex.range (symmMonoidalFun.unitMap (ncPart E) C ≫ evalDiscs E C hC) ≤
      calabiYauSpace E C hC := by
  refine (range_le_calabiYauSpace_iff _).2 fun u => ?_
  erw [NatTrans.comp_app_apply, symmMonoidalFun.unitMap_app_zero]
  exact isCounitLift_unit hC u

/-- In a symmetric monoidal complete target the counit is a condition on the 2-morphism: the lift
of the trivial theory is a Calabi–Yau object, and the zero endomorphism over the same
one-dimensional theory gives none. -/
theorem evalDiscs_trivial_vs_zeroLift (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    IsSymmetricMonoidalComplete zeroSquareGamma ∧
      (evalDiscs E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ (zeroTargetTheory E) ∈
        (calabiYauSpace E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).obj (op ⦋0⦌) ∧
      zeroLift E ∉ (calabiYauSpace E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).obj (op ⦋0⦌) ∧
      (circleLifts.theory E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ (zeroLift E) =
        (circleLifts.theory E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _
          ((evalDiscs E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ (zeroTargetTheory E)) ∧
      (circleLifts.family E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ (zeroLift E) ≠
        (circleLifts.family E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _
          ((evalDiscs E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ (zeroTargetTheory E)) := by
  have hin := evalDiscs_unit_mem_calabiYauSpace (E := E) (C := zeroSquareGamma)
    (hC := isSymmetricMonoidalComplete_zeroSquareGamma) emptyUnit
  have hout : zeroLift E ∉ (calabiYauSpace E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).obj (op ⦋0⦌) := fun h =>
    not_isCounitLift_zero p e ((mem_calabiYauSpace_vertex_iff _).1 h)
  have hth : (circleLifts.theory E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ (zeroLift E) =
      (circleLifts.theory E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _
        ((evalDiscs E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ (zeroTargetTheory E)) :=
    (zeroLift_theory E).trans (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
      (zeroTargetTheory E)) (pullback.lift_snd _ _ _ :
        evalDiscs E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma ≫ circleLifts.theory E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma = _).symm)
  refine ⟨isSymmetricMonoidalComplete_zeroSquareGamma, hin, hout, hth, fun hf => hout ?_⟩
  have : SSet.yonedaEquiv.symm (zeroLift E) =
      SSet.yonedaEquiv.symm ((evalDiscs E zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ (zeroTargetTheory E)) :=
    circleLifts_ext (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hf])
      (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hth])
  rw [SSet.yonedaEquiv.symm.injective this]
  exact hin

/-- In the symmetric monoidal complete 2-category of the unit and `Z` the evaluation of the
emptiness theory is a Calabi–Yau object. -/
theorem evalDiscs_emptiness_mem_calabiYauSpace :
    IsSymmetricMonoidalComplete (monotoneSquareGamma true) ∧
      (evalDiscs E (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true)).app _ (emptinessTheory E) ∈
        (calabiYauSpace E (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true)).obj (op ⦋0⦌) :=
  ⟨isSymmetricMonoidalComplete_monotoneSquareGamma true, emptinessLift_mem_calabiYauSpace⟩

/-- The Calabi–Yau object of the 2-category of the unit and `Z` that records where the bordisms
are empty is a genuine one: at every point its dualizable object is `Z`, which is not the unit. -/
theorem exists_mem_calabiYauSpace_evalPoint (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) :
    ∃ s ∈ (calabiYauSpace E (monotoneSquareGamma true)
        (isSymmetricMonoidalComplete_monotoneSquareGamma true)).obj (op ⦋0⦌),
      (square (up := true) ((oneDimensional.evalPoint E (monotoneSquareGamma true) x b).app _
        ((circleLifts.theory E (monotoneSquareGamma true)
          (isSymmetricMonoidalComplete_monotoneSquareGamma true)).app _ s))).val 0 0 0 0 =
        false := by
  refine ⟨_, evalDiscs_emptiness_mem_calabiYauSpace.2, ?_⟩
  rw [evalDiscs_theory_app]
  exact evalPoint_emptiness x b

/-- The object `X` of the example is what Definition 4.2.6 asks: it is not the unit, it has a dual
and the evaluation has the coevaluation as right adjoint, so it is half dualizable. -/
theorem exists_mem_calabiYauSpace_isHalfDualizable (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) :
    ∃ s ∈ (calabiYauSpace E (monotoneSquareGamma true)
        (isSymmetricMonoidalComplete_monotoneSquareGamma true)).obj (op ⦋0⦌),
      let Z : (target true).Obj :=
        ofTruncObj (target true) ((oneDimensional.evalPoint E (monotoneSquareGamma true) x b).app _
          ((circleLifts.theory E (monotoneSquareGamma true)
            (isSymmetricMonoidalComplete_monotoneSquareGamma true)).app _ s))
      Z ≠ object true true ∧
        IsHalfDualizable (isSymmetricMonoidalComplete_monotoneSquareGamma true) Z := by
  obtain ⟨s, hs, hv⟩ := exists_mem_calabiYauSpace_evalPoint x b
  refine ⟨s, hs, ?_⟩
  intro Z
  have hval : ((show MonoidChain (monotoneSquares true 0 0) 1 from Z).1 0 1).1.val 0 0 0 0 =
      false := hv
  have hZ : Z = object true false := MonoidChain.ext_one (monotoneSquares.ext_of_zero hval)
  refine ⟨fun h => ?_, hZ ▸ HalfDualizableSanity.isHalfDualizable_object_Z⟩
  exact Bool.false_ne_true (hval.symm.trans (congrArg (fun w : (target true).Obj =>
    ((show MonoidChain (monotoneSquares true 0 0) 1 from w).1 0 1).1.val 0 0 0 0) h))

/-- Over an orientation bundle, whose base is `BSO(2)`, a pair is a theory with a family of
2-morphisms coherent over a model of `BSO(2)`: the discs model the base and restriction to the
theory is a fibration; and Calabi–Yau objects exist there. -/
theorem circleLifts_orientation [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
    (hE : IsOrientationBundle 2 E) :
    (∃ f : (roundDiscs E : SSet.{0}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop X,
      HigherCat.IsWeakEquivalence f) ∧
    (∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)) (hC : IsSymmetricMonoidalComplete C),
      IsHomotopyPullback (circleLifts.family E C hC) (circleLifts.theory E C hC)
        (lift (cellFace E C 0) (cellFace E C 1)) (lift (theoryFace E C 0) (theoryFace E C 1))) ∧
    ((calabiYauSpace E (monotoneSquareGamma true)
        (isSymmetricMonoidalComplete_monotoneSquareGamma true)).obj (op ⦋0⦌)).Nonempty ∧
      Nonempty X :=
  ⟨⟨roundDiscsBase E, isWeakEquivalence_roundDiscsBase⟩,
    fun _ hC => isHomotopyPullback_circleLifts (hC := hC),
    ⟨_, emptinessLift_mem_calabiYauSpace⟩,
    let ⟨_, _, _, pr, _, hφ⟩ := hE.2 two_ne_zero
    let ⟨q⟩ := hφ.2.1.1
    ⟨pr q⟩⟩

/-- Over an orientation bundle some disc other than a model disc has in every pair the class of
`η` of that model disc, as an edge of turned discs joins them, and in a Calabi–Yau object `η` is at
the model disc the counit of an adjunction between the values on the two halves. -/
theorem calabiYauSpace_orientation_invariant [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
    (hE : IsOrientationBundle 2 E) :
    ∃ (p : X) (b : OrthonormalBasis (Fin 2) ℝ (E p)) (k : (roundDiscs E : SSet.{0}) _⦋0⦌),
      k ≠ modelDisc p b ∧
      ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)) (hC : IsSymmetricMonoidalComplete C)
        (x : (circleLifts E C hC) _⦋0⦌), x ∈ (calabiYauSpace E C hC).obj (op ⦋0⦌) →
        SSet.π₀.mk ((coherentNat.evalAt
            (F := (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
            (G := unitalCellIndex ⋙ Functor.uncurry.obj C) cTop (modelDisc p b)).app _
              ((circleLifts.family E C hC).app _ x)) =
          SSet.π₀.mk ((coherentNat.evalAt
            (F := (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
            (G := unitalCellIndex ⋙ Functor.uncurry.obj C) cTop k).app _
              ((circleLifts.family E C hC).app _ x)) ∧
        ∃ v q e, IsCutDiscValue E C hC x (modelDisc p b) (modelCut p b) v ∧ q.IsIso ∧
          HoArrow.IsComposite v q e ∧ IsCounitArrow (C.obj (1 : ℕ)) (hC.2 (1 : ℕ))
            (cutValue E C hC x (modelCut p b)) e := by
  obtain ⟨Q, _, _, pr, φ, hφ⟩ := hE.2 two_ne_zero
  obtain ⟨q⟩ := hφ.2.1.1
  obtain ⟨σ, h₁, h₀⟩ := exists_turned_discs (φ q).1 (φ q).2
  refine ⟨(φ q).1, (φ q).2, _, h₀, fun C hC x hx => ⟨?_, ?_⟩⟩
  · have h := π₀_mk_evalAt_eq_of_edge
      (F := (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
      (unitalCellIndex ⋙ Functor.uncurry.obj C) cTop σ ((circleLifts.family E C hC).app _ x)
    dsimp only [Functor.const_obj_obj] at h
    rw [h₁] at h
    exact h
  · exact (mem_calabiYauSpace_vertex_iff x).1 hx _ _
      ⟨modelCut_comp _ _, modelCut_hemispheres _ _⟩

/-- The identity theory of the bordisms takes a disc to itself, from its circle to the empty
1-manifold: this is the family of values that `evalDiscs` takes. -/
theorem evalDiscs_id_family (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    let Z := symmMonoidalFun.ofNatTrans (𝟙 (ncPart E))
    let value := fun w => (coherentNat.evalAt
      (F := (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
      (G := unitalCellIndex ⋙ Functor.uncurry.obj (ncPart E)) w k).app _
        ((discValues E (ncPart E)).app _ Z)
    value cTop = k.1 ∧
      ((value ((some 0 : Ends), ⟨(1, none), Or.inl rfl⟩)).1.1.2 (0 : Fin 1)).Nonempty ∧
      (value ((some 1 : Ends), ⟨(1, none), Or.inl rfl⟩)).1.1.2 (0 : Fin 1) = ∅ := by
  intro Z value
  have hw : ∀ w, discValues E (ncPart E) ≫ coherentNat.evalAt
        (F := (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
        (G := unitalCellIndex ⋙ Functor.uncurry.obj (ncPart E)) w k =
      coherentNat.evalAt (F := objectsDiagram (ncPart E)) (G := Functor.uncurry.obj (ncPart E))
        (unitalCellIndex.obj w)
        (withCell (A := ncPart E) (d := unitalCellIndex.obj w)
          (((roundDiscFaces E).app w).app _ k)) := fun w => discValues_evalAt E (ncPart E) w k
  have h : ∀ j : Fin 2, value ((some j : Ends), ⟨(1, none), Or.inl rfl⟩) =
      ((discFace E j).app ⟨(1, none), Or.inl rfl⟩).app _ k := fun j => by
    refine (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) Z)
      (hw ((some j : Ends), ⟨(1, none), Or.inl rfl⟩))).trans
      ((coherentNat.evalAt_ofNatTrans _ _ _).trans ?_)
    rw [discFace_app E j]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · refine (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) Z) (hw cTop)).trans
      ((coherentNat.evalAt_ofNatTrans _ _ _).trans ?_)
    exact roundDiscFaces_cTop E k
  · rw [h 0]
    exact roundDiscs_source_nonempty k
  · rw [h 1]
    exact roundDiscs_target_empty k

/-- The family of the lift of a theory is that of its values on the discs. -/
theorem evalDiscs_family_discValues :
    evalDiscs E C hC ≫ circleLifts.family E C hC = discValues E C :=
  pullback.lift_fst _ _ _

/-- Over a point with the trivial plane bundle the identity theory takes every disc to itself,
from its circle, which is not empty, to the empty 1-manifold. -/
theorem evalDiscs_id_family_trivialBundle :
    ∀ k : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌,
      let value := fun w => (coherentNat.evalAt
        (F := (Functor.const (Ends × UnitalArrowShape)).obj
          (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}))
        (G := unitalCellIndex ⋙ Functor.uncurry.obj (ncPart _)) w k).app _
          ((discValues _ (ncPart _)).app _ (symmMonoidalFun.ofNatTrans (𝟙 _)))
      value (none, ⟨(1, none), Or.inl rfl⟩) = k.1 ∧
        ((value ((some 0 : Ends), ⟨(1, none), Or.inl rfl⟩)).1.1.2 (0 : Fin 1)).Nonempty ∧
        (value ((some 1 : Ends), ⟨(1, none), Or.inl rfl⟩)).1.1.2 (0 : Fin 1) = ∅ :=
  fun k => evalDiscs_id_family k

/-- Over a point with the trivial plane bundle two lifts with one theory have two families: the
family is part of the datum, not determined by the theory. -/
theorem exists_families_ne_trivialBundle :
    ∃ x y : (circleLifts (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma) _⦋0⦌,
      (circleLifts.theory _ zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ x =
          (circleLifts.theory _ zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ y ∧
        (circleLifts.family _ zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ x ≠
          (circleLifts.family _ zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ y :=
  let ⟨_, _, _, h₁, h₂⟩ := evalDiscs_trivial_vs_zeroLift
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) PUnit.unit
    (EuclideanSpace.basisFun (Fin 2) ℝ)
  ⟨_, _, h₁, h₂⟩

section Identification

/-- In the contractible 2-category with two objects every lift is the counit of an adjunction. -/
theorem isCounitLift_twoPointTarget :
    ∀ (X : Type) [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
      [∀ x, InnerProductSpace ℝ (E x)]
      [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
      [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
      (hC : IsSymmetricMonoidalComplete ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + 1) (nerve (Codiscrete (ULift.{0} Bool))))))
      (x : (circleLifts E ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + 1) (nerve (Codiscrete (ULift.{0} Bool))))) hC) _⦋0⦌),
      IsCounitLift E ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + 1) (nerve (Codiscrete (ULift.{0} Bool))))) hC x :=
  fun _ _ E _ _ _ _ _ hC x => isCounitLift_twoPoint E hC x

/-- At one of these lifts the counit is not the value on the disc itself: that value ends at the
other point than the counit, and an invertible 2-morphism after it carries it there. -/
theorem twoPointLift_identification (hC : IsSymmetricMonoidalComplete twoPointGamma) (p : X)
    (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    ∃ v q w : HoArrow (pairLevels (twoPointGamma.obj (1 : ℕ)) _⦋1⦌),
      IsCutDiscValue E twoPointGamma hC (twoPointLift E hC) (modelDisc p e) (modelCut p e) v ∧
      q.IsIso ∧ HoArrow.IsComposite v q w ∧
      IsCounitArrow (twoPointGamma.obj (1 : ℕ)) (hC.2 (1 : ℕ))
        (cutValue E twoPointGamma hC (twoPointLift E hC) (modelCut p e)) w ∧ v ≠ w := by
  obtain ⟨v, q, w, hv, hq, hw, hc⟩ := isCounitLift_twoPoint E hC (twoPointLift E hC)
    (modelDisc p e) (modelCut p e) ⟨modelCut_comp p e, modelCut_hemispheres p e⟩
  exact ⟨v, q, w, hv, hq, hw, hc, fun h => twoPointLift_tgt_ne E hC hv (h ▸ hc.1)⟩

/-- Which identification of the value on the empty 1-manifold is taken does not matter: a lift is
a counit if and only if, on every disc with a cut, its value followed by any invertible 2-morphism
still becomes a counit after some invertible 2-morphism. -/
theorem isCounitLift_iff_forall_identification (x : (circleLifts E C hC) _⦋0⦌) :
    IsCounitLift E C hC x ↔
      ∀ (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
        (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌),
        IsCircleCut E k T → ∃ v, IsCutDiscValue E C hC x k T v ∧
          ∀ r w : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌),
            r.IsIso → HoArrow.IsComposite v r w →
            ∃ q e : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌), q.IsIso ∧
              HoArrow.IsComposite w q e ∧
              IsCounitArrow (C.obj (1 : ℕ)) (hC.2 (1 : ℕ)) (cutValue E C hC x T) e := by
  have hS : IsSegalSpace (pairLevels (C.obj (1 : ℕ)) _⦋1⦌) :=
    isSegalSpace_pairLevels_obj (hC.2 (1 : ℕ)) (op ⦋1⦌)
  refine ⟨fun h k T hT => ?_, fun h k T hT => ?_⟩
  · obtain ⟨v, q, e, hv, hq, hvq, he⟩ := h k T hT
    exact ⟨v, hv, fun r w hr hvr =>
      (exists_identification_iff (hC.2 (1 : ℕ)) hr hvr).1 ⟨q, e, hq, hvq, he⟩⟩
  · obtain ⟨v, hv, h⟩ := h k T hT
    obtain ⟨q, e, hq, hvq, he⟩ :=
      h _ _ (HoArrow.isIso_id _) (isComposite_id_right_of_segal hS v)
    exact ⟨v, q, e, hv, hq, hvq, he⟩

/-- A counit whose fixed point moves: paired with the spheres of the discs, the theory that
records where the bordisms are empty is a counit, and different discs have different values. -/
theorem isCounitLift_moving :
    IsCounitLift E (movingTarget (monotoneSquareGamma true) (roundDiscs E : SSet.{0}))
        (isSymmetricMonoidalComplete_tensor (isSymmetricMonoidalComplete_monotoneSquareGamma true)
          (isSymmetricMonoidalComplete_sphereGammaTarget _))
        (movingLift (emptinessTrans (EuclideanSpace ℝ (Fin 2)) E)
          (isSymmetricMonoidalComplete_tensor (isSymmetricMonoidalComplete_monotoneSquareGamma true)
            (isSymmetricMonoidalComplete_sphereGammaTarget _))) ∧
      Function.Injective fun k : (roundDiscs E : SSet.{0}) _⦋0⦌ =>
        ((movingFamily (emptinessTrans (EuclideanSpace ℝ (Fin 2)) E)).1 2 sphereChainOfFaces).app
          (op ⦋2⦌) (triangleOver _ k) :=
  ⟨isCounitLift_movingLift (isSymmetricMonoidalComplete_monotoneSquareGamma true) _ _
      (isCounitLift_emptinessLift E),
    movingFamily_injective _⟩

end Identification

/-! ### A fixed point that moves with the disc -/

section Moving

/-- The 2-category of the unit and `Z` times the 2-spheres over the round discs is a symmetric
monoidal complete 2-fold Segal space. -/
theorem isSymmetricMonoidalComplete_movingTarget :
    IsSymmetricMonoidalComplete
      (movingTarget (monotoneSquareGamma true) (roundDiscs E : SSet.{0})) :=
  isSymmetricMonoidalComplete_tensor (isSymmetricMonoidalComplete_monotoneSquareGamma true)
    (isSymmetricMonoidalComplete_sphereGammaTarget _)

/-- A Calabi–Yau object whose fixed point moves with the disc: the emptiness theory, with the
value of the theory on each disc paired with a 2-sphere labelled by that disc. -/
theorem movingLift_mem_calabiYauSpace :
    movingLift (emptinessTrans (EuclideanSpace ℝ (Fin 2)) E)
        isSymmetricMonoidalComplete_movingTarget ∈
      (calabiYauSpace E (movingTarget (monotoneSquareGamma true) (roundDiscs E : SSet.{0}))
        isSymmetricMonoidalComplete_movingTarget).obj (op ⦋0⦌) :=
  (mem_calabiYauSpace_vertex_iff _).2 isCounitLift_moving.1

/-- Its dualizable object is `Z` at every point, not the unit. -/
theorem movingLift_evalPoint (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) :
    (square (up := true) ((oneDimensional.evalPoint E
      (movingTarget (monotoneSquareGamma true) (roundDiscs E : SSet.{0})) x b).app _
        ((circleLifts.theory E _ isSymmetricMonoidalComplete_movingTarget).app _
          (movingLift (emptinessTrans (EuclideanSpace ℝ (Fin 2)) E)
            isSymmetricMonoidalComplete_movingTarget))).1).val 0 0 0 0 = false := by
  rw [movingLift_theory]
  have h := (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
      (movingTheory (emptinessTrans (EuclideanSpace ℝ (Fin 2)) E)))
    (theoryRestrict_evalPoint
      (C := movingTarget (monotoneSquareGamma true) (roundDiscs E : SSet.{0})) x b)).trans
      (coherentNat.evalAt_ofNatTrans _ _ _)
  have h₀ := (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (emptinessTheory E))
    (theoryRestrict_evalPoint (C := monotoneSquareGamma true) x b)).trans
      (coherentNat.evalAt_ofNatTrans _ _ _)
  refine (congrArg (fun q => (square (up := true) q).val 0 0 0 0)
    ((congrArg Prod.fst h).trans h₀.symm)).trans ?_
  exact evalPoint_emptiness x b

/-- Its fixed point is seen to move: at different discs, in particular at a disc and at the disc
turned by a rotation, it has different 2-cells. -/
theorem movingLift_family_injective :
    Function.Injective fun k : (roundDiscs E : SSet.{0}) _⦋0⦌ =>
      (((circleLifts.family E (movingTarget (monotoneSquareGamma true) (roundDiscs E : SSet.{0}))
        isSymmetricMonoidalComplete_movingTarget).app _
          (movingLift (emptinessTrans (EuclideanSpace ℝ (Fin 2)) E)
            isSymmetricMonoidalComplete_movingTarget)).1 2 sphereChainOfFaces).app (op ⦋2⦌)
              (triangleOver _ k) := by
  rw [movingLift_family]
  exact movingFamily_injective _

/-- Turning a disc along an edge moves the 2-cell. -/
theorem exists_turned_discs_movingLift (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) :
    ∃ σ : (roundDiscs E : SSet.{0}) _⦋1⦌,
      let value := fun k => (((circleLifts.family E
        (movingTarget (monotoneSquareGamma true) (roundDiscs E : SSet.{0}))
          isSymmetricMonoidalComplete_movingTarget).app _
            (movingLift (emptinessTrans (EuclideanSpace ℝ (Fin 2)) E)
              isSymmetricMonoidalComplete_movingTarget)).1 2 sphereChainOfFaces).app (op ⦋2⦌)
                (triangleOver _ k)
      value ((roundDiscs E : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op σ) ≠
        value ((roundDiscs E : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op σ) := by
  obtain ⟨σ, h₁, h₀⟩ := exists_turned_discs x b
  exact ⟨σ, fun h => h₀ ((movingLift_family_injective h).trans h₁)⟩

/-- The fixed point is more than its values on the discs: wherever there is a disc the moving
object and the one of the theory are two Calabi–Yau objects with one theory and one value on
every cut disc, and their fixed points differ. -/
theorem exists_calabiYau_same_values_ne (k₀ : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    let C := movingTarget (monotoneSquareGamma true) (roundDiscs E : SSet.{0})
    let hC : IsSymmetricMonoidalComplete C := isSymmetricMonoidalComplete_movingTarget
    ∃ x y : (circleLifts E C hC) _⦋0⦌,
      x ∈ (calabiYauSpace E C hC).obj (op ⦋0⦌) ∧ y ∈ (calabiYauSpace E C hC).obj (op ⦋0⦌) ∧
      (circleLifts.theory E C hC).app _ x = (circleLifts.theory E C hC).app _ y ∧
      (∀ k T v, IsCutDiscValue E C hC x k T v ↔ IsCutDiscValue E C hC y k T v) ∧
      (circleLifts.family E C hC).app _ x ≠ (circleLifts.family E C hC).app _ y := by
  intro C hC
  let α := emptinessTrans (EuclideanSpace ℝ (Fin 2)) E
  let x := movingLift α hC
  let y := (evalDiscs E C hC).app _
    (symmMonoidalFun.ofNatTrans (α ≫ movingSection (monotoneSquareGamma true) _))
  have ht := movingLift_theory_evalDiscs α hC
  have hv : ∀ k T v, IsCutDiscValue E C hC x k T v ↔ IsCutDiscValue E C hC y k T v := fun k T v =>
    ⟨isCutDiscValue_congr ht.symm (movingLift_evalAt α hC k).symm
      (movingLift_evalEdge α hC k).symm,
    isCutDiscValue_congr ht (movingLift_evalAt α hC k) (movingLift_evalEdge α hC k)⟩
  have hx : x ∈ (calabiYauSpace E C hC).obj (op ⦋0⦌) := movingLift_mem_calabiYauSpace
  refine ⟨x, y, hx, (mem_calabiYauSpace_vertex_iff _).2 fun k T hcut => ?_, ht, hv, ?_⟩
  · obtain ⟨v, q, e, h₁, h₂, h₃, h₄⟩ := (mem_calabiYauSpace_vertex_iff x).1 hx k T hcut
    refine ⟨v, q, e, (hv k T v).1 h₁, h₂, h₃, ?_⟩
    simp only [cutValue] at h₄ ⊢
    rwa [ht] at h₄
  · erw [movingLift_family, evalDiscs_movingTheory_family]
    exact movingFamily_ne α k₀

/-- Over a point with the trivial plane bundle some fixed point depends on the disc: it is not
the value at one disc alone. -/
theorem exists_family_moving_trivialBundle :
    ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)) (hC : IsSymmetricMonoidalComplete C)
      (x : (circleLifts (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) C hC) _⦋0⦌)
      (σ : ComposableArrows (Ends × UnitalArrowShape) 2)
      (k k' : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}) _⦋0⦌),
      (((circleLifts.family _ C hC).app _ x).1 2 σ).app (op ⦋2⦌)
          ⟨(roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}).map
              (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op k,
            SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌),
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)⟩ ≠
        (((circleLifts.family _ C hC).app _ x).1 2 σ).app (op ⦋2⦌)
          ⟨(roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}).map
              (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op k',
            SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌),
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)⟩ :=
  let ⟨σ, hσ⟩ := exists_roundDiscs_moving
  ⟨_, isSymmetricMonoidalComplete_movingTarget, _, sphereChainOfFaces,
    (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}).map
      (SimplexCategory.δ (1 : Fin 2)).op σ,
    (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}).map
      (SimplexCategory.δ (0 : Fin 2)).op σ,
    fun h => hσ (movingLift_family_injective h)⟩

end Moving

/-- Being a Calabi–Yau object is a property of `η`, not of the dualizable object alone: over a
point with the trivial plane bundle one theory has a fixed point inside and one outside. -/
theorem exists_sameTheory_mem_and_notMem_trivialBundle :
    ∃ x y : (circleLifts (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) zeroSquareGamma
        isSymmetricMonoidalComplete_zeroSquareGamma) _⦋0⦌,
      (circleLifts.theory _ zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _ x =
          (circleLifts.theory _ zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).app _
            y ∧
        y ∈ (calabiYauSpace _ zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).obj
          (op ⦋0⦌) ∧
        x ∉ (calabiYauSpace _ zeroSquareGamma isSymmetricMonoidalComplete_zeroSquareGamma).obj
          (op ⦋0⦌) :=
  let ⟨_, hy, hx, h, _⟩ := evalDiscs_trivial_vs_zeroLift
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) PUnit.unit
    (EuclideanSpace.basisFun (Fin 2) ℝ)
  ⟨_, _, h, hy, hx⟩

/-- The Calabi–Yau objects form a space and not only a set: an edge between two units whose
images at the point differ gives an edge of Calabi–Yau objects with two different ends. -/
theorem exists_mem_calabiYauSpace_edge_ne (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x))
    (ε : (C.obj (0 : ℕ)).core _⦋1⦌)
    (hne : unitCell C ((C.obj (0 : ℕ)).core.map (SimplexCategory.δ (1 : Fin 2)).op ε) (1 : ℕ)
        ((appendZeroFunctor 1 1).op.obj (op (zeroIndex 1))) ≠
      unitCell C ((C.obj (0 : ℕ)).core.map (SimplexCategory.δ (0 : Fin 2)).op ε) (1 : ℕ)
        ((appendZeroFunctor 1 1).op.obj (op (zeroIndex 1)))) :
    ∃ s ∈ (calabiYauSpace E C hC).obj (op ⦋1⦌),
      (circleLifts E C hC).map (SimplexCategory.δ (1 : Fin 2)).op s ≠
        (circleLifts E C hC).map (SimplexCategory.δ (0 : Fin 2)).op s := by
  refine ⟨_, range_evalDiscs_unit_le (E := E) (hC := hC) _ ⟨ε, rfl⟩, fun h => hne ?_⟩
  erw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, NatTrans.comp_app_apply,
    NatTrans.comp_app_apply, symmMonoidalFun.unitMap_app_zero,
    symmMonoidalFun.unitMap_app_zero] at h
  have h' := congrArg (fun z => (oneDimensional.evalPoint E C x b).app (op ⦋0⦌)
    ((circleLifts.theory E C hC).app _ z)) h
  simp only [symmMonoidalFun.unitObj] at h'
  erw [evalDiscs_theory_app, evalDiscs_theory_app, evalPoint_ofNatTrans, evalPoint_ofNatTrans,
    unitTransFrom_app_app, unitTransFrom_app_app] at h'
  exact h'

/-- In the contractible 2-category with two objects, over a point with the trivial plane bundle,
an edge of Calabi–Yau objects joins two different ones. -/
theorem exists_calabiYauSpace_edge_ne_trivialBundle :
    ∃ hC : IsSymmetricMonoidalComplete ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + 1) (nerve (Codiscrete (ULift.{0} Bool))))),
      ∃ s ∈ (calabiYauSpace (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
        ((Functor.const SegalGamma).obj
          (NUpleSimplicialSpace.const (1 + 1) (nerve (Codiscrete (ULift.{0} Bool))))) hC).obj
        (op ⦋1⦌),
        (circleLifts _ _ hC).map (SimplexCategory.δ (1 : Fin 2)).op s ≠
          (circleLifts _ _ hC).map (SimplexCategory.δ (0 : Fin 2)).op s :=
  ⟨isSymmetricMonoidalComplete_twoPointGamma,
    exists_mem_calabiYauSpace_edge_ne PUnit.unit (EuclideanSpace.basisFun (Fin 2) ℝ)
      (ComposableArrows.mk₁ (show Codiscrete.mk (ULift.up false) ⟶ Codiscrete.mk (ULift.up true)
        from PUnit.unit) : ComposableArrows (Codiscrete (ULift.{0} Bool)) 1)
      fun h => Bool.false_ne_true (congrArg
        (fun z : ComposableArrows (Codiscrete (ULift.{0} Bool)) 0 => (z.obj 0).as.down) h)⟩

/-! ### Traces on an algebra -/

section Traces

/-- In the 2-category of the free module of rank one an element is a Calabi–Yau structure on the
unit exactly when it is `1`. -/
theorem traceLift_mem_calabiYauSpace_iff {M : Type} [CommMonoid M] [Subsingleton Mˣ] (r : M)
    (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    traceLift E r ∈ (calabiYauSpace E (ringTarget M)
        (isSymmetricMonoidalComplete_ringTarget M)).obj (op ⦋0⦌) ↔ r = 1 := by
  refine (mem_calabiYauSpace_vertex_iff _).trans ⟨fun h => ?_, ?_⟩
  · exact eq_one_of_isCounitLift_traceLift E (modelDisc p e) (modelCut p e)
      ⟨modelCut_comp p e, modelCut_hemispheres p e⟩ h
  · rintro rfl
    exact isCounitLift_traceLift_one E

/-- A linear form on the algebra `R`, read as its value at `1`, is a Calabi–Yau structure exactly
when its trace pairing is perfect. -/
theorem traceLift_mem_calabiYauSpace_iff_perfect {R : Type} [CommRing R] [Subsingleton Rˣ]
    (t : R →ₗ[R] R) (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p)) :
    traceLift E (t 1) ∈ (calabiYauSpace E (ringTarget R)
        (isSymmetricMonoidalComplete_ringTarget R)).obj (op ⦋0⦌) ↔
      Function.Bijective ((LinearMap.mul R R).compr₂ t) := by
  have ht : ∀ x, t x = x * t 1 := fun x => by
    simpa [smul_eq_mul] using t.map_smul x 1
  rw [traceLift_mem_calabiYauSpace_iff (t 1) p e]
  refine ⟨fun h => ⟨fun x y hxy => ?_, fun f => ⟨f 1, ?_⟩⟩, fun h => ?_⟩
  · simpa [ht x, ht y, h] using LinearMap.congr_fun hxy 1
  · refine LinearMap.ext fun y => ?_
    have hy : f y = y * f 1 := by simpa [smul_eq_mul] using f.map_smul y 1
    rw [show (LinearMap.mul R R).compr₂ t (f 1) y = t (f 1 * y) from rfl, ht, h, mul_one, hy]
    exact mul_comm _ _
  · obtain ⟨x, hx⟩ := h.2 LinearMap.id
    have h1 : t x = 1 := by simpa using LinearMap.congr_fun hx 1
    exact eq_one_of_mul_left ((ht x).symm.trans h1)

/-- Every trace lies over the one theory of the unit: the dualizable object of the pair is the
algebra itself, and the traces differ only in `η`. -/
theorem traceLift_theory {M : Type} [CommMonoid M] [Subsingleton Mˣ] (r : M) :
    (circleLifts.theory E (ringTarget M) (isSymmetricMonoidalComplete_ringTarget M)).app _
        (traceLift E r) =
      (theoryRestrict E (ringTarget M)).app _ (ringUnitTheory M E) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ _)).trans (Equiv.apply_symm_apply _ _))

/-- The algebra `𝔽₂ × 𝔽₂` has only the unit `1`. -/
instance subsingleton_units_zmod_two_prod : Subsingleton (ZMod 2 × ZMod 2)ˣ := by
  have key : ∀ x y : ZMod 2 × ZMod 2, x * y = 1 → x = 1 := by decide
  exact ⟨fun u v => Units.ext ((key _ _ u.mul_inv).trans (key _ _ v.mul_inv).symm)⟩

/-- Over `𝔽₂ × 𝔽₂` the trace that is the identity is a Calabi–Yau structure; the first projection,
which is not zero and whose pairing is degenerate, is none. -/
theorem traceLift_zmod_two_prod :
    let E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))
    let R := ZMod 2 × ZMod 2
    let hC := isSymmetricMonoidalComplete_ringTarget R
    traceLift E ((1, 1) : R) ∈ (calabiYauSpace E (ringTarget R) hC).obj (op ⦋0⦌) ∧
      traceLift E ((1, 0) : R) ∉ (calabiYauSpace E (ringTarget R) hC).obj (op ⦋0⦌) ∧
      ((1, 0) : R) ≠ 0 := by
  intro E R hC
  refine ⟨(traceLift_mem_calabiYauSpace_iff _ PUnit.unit
    (EuclideanSpace.basisFun (Fin 2) ℝ)).2 rfl, fun h => ?_, by decide⟩
  exact absurd ((traceLift_mem_calabiYauSpace_iff _ PUnit.unit
    (EuclideanSpace.basisFun (Fin 2) ℝ)).1 h) (by decide)

end Traces

end CobordismProgram.CalabiYauSanity
