/-
Khovanov's complex of bimodules of a tangle diagram.
-/
import Canon.Khovanov.ArcAlgebra.Bimodule
import Canon.Khovanov.SkewCubeComplex
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Tactic.Ring

/-!
# The complex of a tangle diagram

The resolutions of a tangle diagram with `2 n` bottom and `2 m` top end points form a cube of
graded `Hᵐ`-`Hⁿ`-bimodules with the saddles as edges.  Made skew-commutative and flattened, it
gives after the shifts by the numbers `x`, `y` of negative and positive crossings the complex
`F(D)`.

## Main definitions

* `KhovanovArc.resolutionAt D L`: the resolution with the 1-resolution exactly at `L`.
* `KhovanovArc.tangleCube D e`: the skew cube of the bimodules of the resolutions.
* `KhovanovArc.tangleComplex D o`: the complex `F(D)`.
* `KhovanovArc.vertexInclusion`: the summand of a resolution in `F(D)`.
-/

open CategoryTheory TangleB RightGradedModuleCat

namespace KhovanovArc

variable {m n : ℕ} (D : PD (2 * n) (2 * m))

/-- The resolution that has the 1-resolution exactly at the crossings in `L`. -/
def resolutionAt (L : Finset D.Crossing) : D.State := fun k => decide (k ∈ L)

/-- At a crossing outside `L` the resolution is the 0-resolution. -/
theorem resolutionAt_eq_false {L : Finset D.Crossing} {a : D.Crossing} (ha : a ∉ L) :
    resolutionAt D L a = false :=
  decide_eq_false ha

/-- Adding a crossing changes the resolution at that crossing. -/
theorem resolutionAt_insert (L : Finset D.Crossing) (a : D.Crossing) :
    resolutionAt D (insert a L) = Function.update (resolutionAt D L) a true := by
  funext k
  rcases eq_or_ne k a with rfl | h
  · simp [resolutionAt]
  · simp [resolutionAt, h]

/-- The sign of the edge that adds `a` to `L`: minus one to the number of elements of `L` before
`a`, the sign by which putting `a` first differs from the increasing order. -/
def cubeSign (L : Finset D.Crossing) (a : D.Crossing) : ℤ :=
  (-1) ^ (L.filter (· < a)).card

/-- Round a square the signs of the edges multiply to opposite values. -/
theorem cubeSign_anticomm (L : Finset D.Crossing) {a b : D.Crossing} (ha : a ∉ L) (hb : b ∉ L)
    (hab : a ≠ b) : cubeSign D L a * cubeSign D (insert a L) b +
      cubeSign D L b * cubeSign D (insert b L) a = 0 := by
  have key : ∀ {a b : D.Crossing}, a ∉ L → a < b →
      cubeSign D (insert a L) b = -cubeSign D L b ∧ cubeSign D (insert b L) a = cubeSign D L a :=
    fun {a b} ha h => by
      simp [cubeSign, Finset.filter_insert, h, not_lt.2 h.le, ha, pow_succ]
  rcases lt_or_gt_of_ne hab with h | h
  · rw [(key ha h).1, (key ha h).2]; ring
  · rw [(key hb h).1, (key hb h).2]; ring

/-- The edge of the cube that adds the crossing `a` to `L`, into the object at a set equal to
`L` with `a` added, without its sign. -/
def cubeEdge (e : ℤ) {L M : Finset D.Crossing} (a : D.Crossing) (ha : a ∉ L)
    (hM : M = insert a L) :
    (resolutionBimodule D (resolutionAt D L)).shift (e - L.card) ⟶
      (resolutionBimodule D (resolutionAt D M)).shift (e - M.card) :=
  saddleHom D a (resolutionAt_eq_false D ha) (by rw [hM, resolutionAt_insert])
    (by rw [hM, Finset.card_insert_of_notMem ha]; push_cast; ring)

/-- Carrying an edge along an equality of sets gives the edge to the new set. -/
theorem cubeEdge_eqToHom (e : ℤ) {L M M' : Finset D.Crossing} (a : D.Crossing) (ha : a ∉ L)
    (hM : M = insert a L) (h : M = M') :
    cubeEdge D e a ha hM ≫ eqToHom (congrArg
      (fun K => (resolutionBimodule D (resolutionAt D K)).shift (e - K.card)) h) =
      cubeEdge D e a ha (h ▸ hM) := by
  subst h
  exact Category.comp_id _

/-- The squares of saddles commute. -/
theorem cubeEdge_comm (e : ℤ) {L M : Finset D.Crossing} (a b : D.Crossing) (ha : a ∉ L)
    (hb : b ∉ L) (hab : b ∉ insert a L) (hba : a ∉ insert b L) (hM : M = insert b (insert a L))
    (hM' : M = insert a (insert b L)) :
    cubeEdge D e a ha rfl ≫ cubeEdge D e b hab hM =
      cubeEdge D e b hb rfl ≫ cubeEdge D e a hba hM' := by
  refine GradedBimodule.hom_ext fun v => ?_
  show saddleMap D (resolutionAt D (insert a L)) (resolutionAt D M) b
      (saddleMap D (resolutionAt D L) (resolutionAt D (insert a L)) a v) =
    saddleMap D (resolutionAt D (insert b L)) (resolutionAt D M) a
      (saddleMap D (resolutionAt D L) (resolutionAt D (insert b L)) b v)
  rw [hM, resolutionAt_insert D (insert a L) b, resolutionAt_insert D L a,
    resolutionAt_insert D L b]
  exact saddleMap_comm D _ (resolutionAt_eq_false D ha) (resolutionAt_eq_false D hb)
    (fun h : a = b => hab (h ▸ Finset.mem_insert_self a L)) v

/-- The skew cube of the resolutions of `D`: at the set `L` of crossings with the 1-resolution
stands the bimodule of that resolution shifted by `{e - |L|}`, and the edge that adds `a` is the
saddle at `a` times minus one to the number of elements of `L` before `a`. -/
def tangleCube (e : ℤ) : KhovanovB.SkewCube D.Crossing
    (GradedBimodule (ArcAlgebra.grading m) (ArcAlgebra.grading n) ℤ) where
  obj L := (resolutionBimodule D (resolutionAt D L)).shift (e - L.card)
  map L a ha := cubeSign D L a • cubeEdge D e a ha rfl
  anticomm L a b ha hb hab hba := by
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
      cubeEdge_comm D e a b ha hb hab hba rfl (Finset.insert_comm b a L)]
    erw [cubeEdge_eqToHom D e a hba rfl (Finset.insert_comm a b L)]
    rw [← add_smul, mul_comm (cubeSign D (insert a L) b), mul_comm (cubeSign D (insert b L) a),
      cubeSign_anticomm D L ha hb fun h => hab (h ▸ Finset.mem_insert_self a L), zero_smul]

/-- Khovanov's complex `F(D)` of graded `Hᵐ`-`Hⁿ`-bimodules of an oriented tangle diagram `D`
with `2 n` bottom and `2 m` top end points: the cube whose vertex at the set `L` of crossings
resolved by the 1-resolution is `F(D(L)){-|L|}` and whose edges are the saddles, made
skew-commutative, flattened to a complex with `L` in degree `|L|`, and shifted by `[x]` and
`{2 x - y}`, where `x` and `y` count the crossings at which the 1-, respectively the
0-resolution respects the orientation.

See more: khovanov-functor-valued-tangles p.34
See more: khovanov-functor-valued-tangles p.30
Convention: the cube is made skew-commutative by the orientation cube in the basis of increasing orderings, so an edge has the sign minus one to the number of earlier crossings with the 1-resolution; `[x]` moves degree `i + x` to degree `i` and multiplies the differential by `(-1) ^ x`. -/
noncomputable def tangleComplex (o : D.Orientation) :
    CochainComplex (GradedBimodule (ArcAlgebra.grading m) (ArcAlgebra.grading n) ℤ) ℤ :=
  (CategoryTheory.shiftFunctor (CochainComplex _ ℤ) (D.xCount o : ℤ)).obj
    (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).totalComplex

/-- The inclusion of the summand `F(D(L))` of the resolution with the 1-resolution exactly at `L`
into `F(D)` in the degree `i = |L| - x`, on underlying groups; the shifts do not change the
groups. -/
noncomputable def vertexInclusion (o : D.Orientation) (L : Finset D.Crossing) {i : ℤ}
    (h : (L.card : ℤ) = i + D.xCount o) :
    (Generator D (resolutionAt D L) → ℤ) →+ ((tangleComplex D o).X i).carrier :=
  (Limits.biproduct.ι (fun K : {K : Finset D.Crossing // (K.card : ℤ) = i + D.xCount o} =>
    (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).obj K.1) ⟨L, h⟩).1

end KhovanovArc
