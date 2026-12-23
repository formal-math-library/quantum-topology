/-
Tests for reduced Khovanov homology.
-/
import Canon.Khovanov.Reduced
import Canon.Diagram.Basic.Sanity
import Canon.Diagram.Component
import Canon.Diagram.Witnesses.Standard
import Canon.LinkPoly.Jones
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Homology.DegreeTotal
import Canon.Lemmas.Homology.EulerPoincare
import Canon.Lemmas.Homology.TablePiece
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.IsoHomology
import Canon.Lemmas.Khovanov.MarkedCircle
import Canon.Lemmas.Khovanov.MarkedPointModTwo
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for reduced Khovanov homology

The reduced complex is the quotient of the Khovanov complex by the chains whose marked circle is
labelled `x`; its differential raises the height by one and keeps the degree.  The reduced
homology is bigraded; it does not change under relabelling of the code or reversal of the
orientation.  Over a field the alternating sum of its graded dimensions is the Jones
polynomial of the diagram, and `q + q⁻¹` times this sum is the same sum for Khovanov homology.
The homology is computed over every commutative ring, in every bidegree, for the round circle,
two disjoint circles, the two diagrams of the unknot with one crossing, the Hopf link marked on
either component, and both trefoils: the right-handed trefoil has rank one in the bidegrees
`(0, 2)`, `(2, 6)`, `(3, 8)`, its mirror image in `(0, -2)`, `(-2, -6)`, `(-3, -8)`.  Each value
comes from a certificate over the integers: see `Canon.Lemmas.Homology.TablePiece`.  For a diagram
of a knot it does not depend on the orientation, and the marked point of the trefoil may be moved
to any arc.  For the split link of the trefoil and the unknot it depends on the marked component:
over the integers the group of bidegree `(3, 7)` is infinite cyclic when the marked point is on
the trefoil and is killed by `2` when it is on the unknot, whereas over a ring in which `2 = 0`
the two choices give isomorphic groups in every bidegree.  In general, over a ring in which
`2 = 0` the reduced homology of a planar diagram does not depend on the marked arc.  The merge
and the split are checked on the two diagrams with one crossing.  For a planar diagram the sum
over all bidegrees is the homology of the whole reduced complex, the cycles modulo the
boundaries; it is infinite cyclic over the integers for the three diagrams of the unknot and is
not for the other diagrams.
-/

namespace KhovanovB

namespace ReducedSanity

open Diagram

/-! ### Plumbing -/

/-- The value of the reduced differential at a reduced state. -/
theorem reducedDifferential_apply (R : Type*) [CommRing R] (D : PD) (p : D.Edge)
    (f : ReducedState D p → R) (y : ReducedState D p) :
    reducedDifferential R D p f y = ∑ x, f x * ((reducedIncidence D p x y : ℤ) : R) :=
  rfl

/-- A module over the integers that is free of rank one is an infinite cyclic group. -/
theorem nonempty_addEquiv_int {M : Type*} [AddCommGroup M] [Module ℤ M]
    (h : Nonempty (M ≃ₗ[ℤ] (Fin 1 → ℤ))) : Nonempty (M ≃+ ℤ) :=
  h.map fun e => (e.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)).toAddEquiv

/-- A module over the integers that is free of a rank other than one is not an infinite cyclic
group. -/
theorem not_nonempty_addEquiv_int {M : Type*} [AddCommGroup M] [inst : Module ℤ M] {k : ℕ}
    (hk : k ≠ 1) (h : Nonempty (M ≃ₗ[ℤ] (Fin k → ℤ))) : ¬ Nonempty (M ≃+ ℤ) := by
  obtain rfl : inst = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  rintro ⟨f⟩
  obtain ⟨e⟩ := h
  have h1 := (e.symm.trans f.toIntLinearEquiv).finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_self] at h1
  exact hk h1

/-! ### The two gradings -/

/-- The number of negative crossings of an oriented diagram. -/
def nNeg (D : PD) (o : D.Orientation) : ℤ :=
  (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card

/-- The number of positive crossings of an oriented diagram. -/
def nPos (D : PD) (o : D.Orientation) : ℤ :=
  (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card

/-- The height and the degree in the reduced complex of an enhanced state whose marked circle is
labelled `1`. -/
def stateDegree {D : PD} {p : D.Edge} (x : ReducedState D p) : ℤ × ℤ :=
  (x.1.height, x.1.qDegree - 1)

/-- The chains of height `i` and degree `j` are the chains supported on the states of height `i`
and degree `j`. -/
theorem mem_reducedPiece_iff (R : Type*) [CommRing R] (D : PD) (p : D.Edge) (i j : ℤ)
    (f : ReducedState D p → R) :
    f ∈ reducedPiece R D p i j ↔ ∀ x, f x ≠ 0 → stateDegree x = (i, j) :=
  forall₂_congr fun _ _ =>
    ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

/-- The reduced Khovanov homology in bidegree `(i, j)` of a diagram with `n₊` positive and `n₋`
negative crossings is the homology of the reduced complex in height `i + n₋` and degree
`j - n₊ + 2 n₋`: the cycles of that height and degree modulo the boundaries of the chains one step
lower. -/
theorem reducedHomology_eq (R : Type*) [CommRing R] (D : PD) (o : D.Orientation) (p : D.Edge)
    (i j : ℤ) :
    reducedHomology R D o p i j =
      (↥(LinearMap.ker (reducedDifferential R D p) ⊓
          reducedPiece R D p (i + nNeg D o) (j - nPos D o + 2 * nNeg D o)) ⧸
        ((reducedPiece R D p (i + nNeg D o - 1) (j - nPos D o + 2 * nNeg D o)).map
          (reducedDifferential R D p)).comap
          (LinearMap.ker (reducedDifferential R D p) ⊓
            reducedPiece R D p (i + nNeg D o) (j - nPos D o + 2 * nNeg D o)).subtype) :=
  rfl

/-! ### Classes of cycles -/

/-- The class in the reduced homology of bidegree `(i, j)` of a cycle of the reduced complex of
height `i + n₋` and degree `j - n₊ + 2 n₋`. -/
def cycleClass (R : Type*) [CommRing R] (D : PD) (o : D.Orientation) (p : D.Edge) (i j : ℤ) :
    ↥(LinearMap.ker (reducedDifferential R D p) ⊓
        reducedPiece R D p (i + nNeg D o) (j - nPos D o + 2 * nNeg D o)) →ₗ[R]
      reducedHomology R D o p i j :=
  Submodule.mkQ _

/-- Every element of the reduced homology of bidegree `(i, j)` is the class of a cycle of that
bidegree. -/
theorem cycleClass_surjective (R : Type*) [CommRing R] (D : PD) (o : D.Orientation) (p : D.Edge)
    (i j : ℤ) : Function.Surjective (cycleClass R D o p i j) :=
  Submodule.mkQ_surjective _

/-- A cycle of the reduced complex has class zero in the reduced homology of its bidegree if and
only if it is the boundary of a chain one step lower and of the same degree. -/
theorem cycleClass_eq_zero_iff (R : Type*) [CommRing R] (D : PD) (o : D.Orientation) (p : D.Edge)
    (i j : ℤ) (z : ↥(LinearMap.ker (reducedDifferential R D p) ⊓
      reducedPiece R D p (i + nNeg D o) (j - nPos D o + 2 * nNeg D o))) :
    cycleClass R D o p i j z = 0 ↔
      ∃ c ∈ reducedPiece R D p (i + nNeg D o - 1) (j - nPos D o + 2 * nNeg D o),
        reducedDifferential R D p c = z :=
  (Submodule.Quotient.mk_eq_zero (p := ((reducedPiece R D p (i + nNeg D o - 1)
    (j - nPos D o + 2 * nNeg D o)).map (reducedDifferential R D p)).comap
    (LinearMap.ker (reducedDifferential R D p) ⊓
      reducedPiece R D p (i + nNeg D o) (j - nPos D o + 2 * nNeg D o)).subtype)).trans Iff.rfl

/-! ### The reduced complex is a quotient of the Khovanov complex -/

/-- The restriction of a chain of the Khovanov complex to the enhanced states whose marked circle
is labelled `1`. -/
def restrict (R : Type*) [CommRing R] (D : PD) (p : D.Edge) :
    (EnhancedState D → R) →ₗ[R] (ReducedState D p → R) :=
  LinearMap.funLeft R R Subtype.val

/-- Every chain of the reduced complex is the restriction of a chain of the Khovanov complex. -/
theorem restrict_surjective (R : Type*) [CommRing R] (D : PD) (p : D.Edge) :
    Function.Surjective (restrict R D p) := by
  classical
  intro g
  refine ⟨fun x => if h : x.label (D.circleOf x.state p) = false then g ⟨x, h⟩ else 0, ?_⟩
  funext y
  show (if h : y.1.label (D.circleOf y.1.state p) = false then g ⟨y.1, h⟩ else 0) = g y
  rw [dif_pos y.2]
  rfl

/-- The chains of the Khovanov complex with zero restriction are the chains supported on the
enhanced states whose marked circle is labelled `x`. -/
theorem restrict_eq_zero_iff (R : Type*) [CommRing R] (D : PD) (p : D.Edge)
    (f : EnhancedState D → R) :
    restrict R D p f = 0 ↔
      ∀ x : EnhancedState D, f x ≠ 0 → x.label (D.circleOf x.state p) = true := by
  constructor
  · intro h x hx
    by_contra hx'
    have hx'' : x.label (D.circleOf x.state p) = false := by simpa using hx'
    exact hx (congrFun h ⟨x, hx''⟩)
  · intro h
    funext y
    by_contra hy
    have := h y.1 hy
    rw [y.2] at this
    exact Bool.false_ne_true this

/-- For a planar diagram the Khovanov differential has no component from an enhanced state
whose marked circle is labelled `x` to one whose marked circle is labelled `1`. -/
theorem incidence_eq_zero_of_marked {D : PD} (hD : D.IsPlanar) (p : D.Edge)
    (x y : EnhancedState D) (hx : x.label (D.circleOf x.state p) = true)
    (hy : y.label (D.circleOf y.state p) = false) : incidence D x y = 0 :=
  incidence_marked_eq_zero hD p x y hx hy

/-- For a planar diagram the restriction is a chain map from the Khovanov complex onto the
reduced complex.  With the two statements before, the reduced complex is the quotient of the
Khovanov complex by the chains supported on the enhanced states whose marked circle is
labelled `x`, and these form a subcomplex. -/
theorem reducedDifferential_restrict (R : Type*) [CommRing R] {D : PD} (hD : D.IsPlanar)
    (p : D.Edge) (f : EnhancedState D → R) :
    reducedDifferential R D p (restrict R D p f) = restrict R D p (differential R D f) :=
  differential_comp_val hD p (reducedDifferential R D p) (fun _ _ => rfl) f

/-- For a planar diagram the reduced differential squares to zero. -/
theorem reducedDifferential_comp_self (R : Type*) [CommRing R] {D : PD} (hD : D.IsPlanar)
    (p : D.Edge) : reducedDifferential R D p ∘ₗ reducedDifferential R D p = 0 := by
  refine LinearMap.ext fun g => ?_
  obtain ⟨f, rfl⟩ := restrict_surjective R D p g
  rw [LinearMap.comp_apply, reducedDifferential_restrict R hD, reducedDifferential_restrict R hD,
    LinearMap.zero_apply]
  have h : differential R D (differential R D f) = 0 :=
    LinearMap.congr_fun (differential_comp_differential R hD) f
  rw [h, map_zero]


/-! ### Heights and degrees -/

/-- For a planar diagram the reduced differential raises the height by one and preserves the
degree: a coefficient of the differential between two enhanced states vanishes unless the second
is one step higher than the first and has the same degree. -/
theorem reducedIncidence_ne_zero {D : PD} (hD : D.IsPlanar) (p : D.Edge) {x y : ReducedState D p}
    (h : reducedIncidence D p x y ≠ 0) :
    y.1.height = x.1.height + 1 ∧ y.1.qDegree = x.1.qDegree :=
  incidence_ne_zero hD h

/-- For a planar diagram the reduced differential sends the chains of height `i` and degree `j`
to chains of height `i + 1` and the same degree `j`. -/
theorem reducedDifferential_mem (R : Type*) [CommRing R] {D : PD} (hD : D.IsPlanar) (p : D.Edge)
    (i j : ℤ) (f : ReducedState D p → R) (hf : f ∈ reducedPiece R D p i j) :
    reducedDifferential R D p f ∈ reducedPiece R D p (i + 1) j := by
  intro y hy
  rw [reducedDifferential_apply] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hfx : f x ≠ 0 := fun h => hx (by rw [h, zero_mul])
  have hinc : reducedIncidence D p x y ≠ 0 := fun h => hx (by rw [h, Int.cast_zero, mul_zero])
  obtain ⟨h1, h2⟩ := hf x hfx
  obtain ⟨h3, h4⟩ := reducedIncidence_ne_zero hD p hinc
  exact ⟨by rw [h3, h1], by rw [h4, h2]⟩

/-- The restriction of a chain of the Khovanov complex of height `i` and degree `j + 1` is a
chain of the reduced complex of height `i` and degree `j`: the reduced degree does not count the
label `1` of the marked circle. -/
theorem restrict_mem (R : Type*) [CommRing R] (D : PD) (p : D.Edge) (i j : ℤ)
    (f : EnhancedState D → R) (hf : f ∈ bracketPiece R D i (j + 1)) :
    restrict R D p f ∈ reducedPiece R D p i j := by
  intro x hx
  obtain ⟨h1, h2⟩ := hf x.1 hx
  exact ⟨h1, by rw [h2, add_sub_cancel_right]⟩

/-- For a planar diagram the boundary of a chain of height `i + n₋ - 1` and degree
`j - n₊ + 2 n₋` is a cycle of height `i + n₋` and the same degree, and its class in the reduced
homology of bidegree `(i, j)` is zero: the reduced homology is the homology of a complex. -/
theorem cycleClass_boundary (R : Type*) [CommRing R] {D : PD} (hD : D.IsPlanar)
    (o : D.Orientation) (p : D.Edge) (i j : ℤ) (c : ReducedState D p → R)
    (hc : c ∈ reducedPiece R D p (i + nNeg D o - 1) (j - nPos D o + 2 * nNeg D o)) :
    ∃ h : reducedDifferential R D p c ∈ LinearMap.ker (reducedDifferential R D p) ⊓
        reducedPiece R D p (i + nNeg D o) (j - nPos D o + 2 * nNeg D o),
      cycleClass R D o p i j ⟨reducedDifferential R D p c, h⟩ = 0 := by
  have h1 := reducedDifferential_mem R hD p _ _ c hc
  rw [sub_add_cancel] at h1
  exact ⟨⟨LinearMap.mem_ker.2 (LinearMap.congr_fun (reducedDifferential_comp_self R hD p) c), h1⟩,
    (cycleClass_eq_zero_iff R D o p i j _).2 ⟨c, hc, rfl⟩⟩

/-- For a planar diagram, the reduced complex is the quotient of the Khovanov complex by the
chains supported on the enhanced states whose marked circle is labelled `x`: the restriction of
chains is onto, its kernel consists of these chains, and it commutes with the differentials.
It lowers the degree by one.  Hence it takes a cycle of the Khovanov complex of height `i + n₋`
and degree `j + 1 - n₊ + 2 n₋`, which has a class in the Khovanov homology of bidegree
`(i, j + 1)`, to a cycle with a class in the reduced homology of bidegree `(i, j)`, and this
class is zero if the cycle is the boundary of a chain one step lower. -/
theorem cycleClass_restrict (R : Type*) [CommRing R] {D : PD} (hD : D.IsPlanar)
    (o : D.Orientation) (p : D.Edge) (i j : ℤ) :
    Function.Surjective (restrict R D p) ∧
      (∀ f, restrict R D p f = 0 ↔
        ∀ x : EnhancedState D, f x ≠ 0 → x.label (D.circleOf x.state p) = true) ∧
      (∀ f, reducedDifferential R D p (restrict R D p f) =
        restrict R D p (differential R D f)) ∧
      ∀ z ∈ bracketPiece R D (i + nNeg D o) (j - nPos D o + 2 * nNeg D o + 1),
        differential R D z = 0 →
        ∃ h : restrict R D p z ∈ LinearMap.ker (reducedDifferential R D p) ⊓
            reducedPiece R D p (i + nNeg D o) (j - nPos D o + 2 * nNeg D o),
          ∀ c ∈ bracketPiece R D (i + nNeg D o - 1) (j - nPos D o + 2 * nNeg D o + 1),
            differential R D c = z → cycleClass R D o p i j ⟨restrict R D p z, h⟩ = 0 := by
  refine ⟨restrict_surjective R D p, restrict_eq_zero_iff R D p,
    reducedDifferential_restrict R hD p, fun z hzP hz => ?_⟩
  have h : restrict R D p z ∈ LinearMap.ker (reducedDifferential R D p) ⊓
      reducedPiece R D p (i + nNeg D o) (j - nPos D o + 2 * nNeg D o) :=
    ⟨LinearMap.mem_ker.2 (by rw [reducedDifferential_restrict R hD, hz, map_zero]),
      restrict_mem R D p _ _ z hzP⟩
  refine ⟨h, fun c hcP hc => ?_⟩
  rw [cycleClass_eq_zero_iff]
  exact ⟨restrict R D p c, restrict_mem R D p _ _ c hcP,
    by rw [reducedDifferential_restrict R hD, hc]⟩

/-! ### Independence of the code of the diagram -/

/-- The homology of the reduced complex in each height and degree does not depend on the code of
the diagram: relabelling the crossings and turning the labels of the ends at each crossing, with
the marked arc carried along, gives an isomorphic module. -/
theorem reducedBracketHomology_relabel (R : Type*) [CommRing R] {D D' : PD}
    {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D' e r)
    (hD : D.IsPlanar) (p : D.Edge) {a b a' b' : ℤ} (ha : a' = a) (hb : b' = b) :
    Nonempty (reducedBracketHomology R D' (h.edgeMap p) a' b' ≃ₗ[R]
      reducedBracketHomology R D p a b) := by
  subst ha hb
  exact ⟨PlanarCube.isoPieceHomologyEquiv h hD
    (fun x : ReducedState D p => EnhancedState.equivSigma D x.1)
    (fun x : ReducedState D' (h.edgeMap p) => EnhancedState.equivSigma D' x.1)
    ((EnhancedState.isoEquiv h).subtypeEquiv fun x => by rw [EnhancedState.isoEquiv_label])
    (fun x => (EnhancedState.equivSigma D').apply_symm_apply _)
    (reducedDifferential R D p) (reducedDifferential R D' (h.edgeMap p))
    (fun f y => Finset.sum_congr rfl fun x _ => by rw [← incidence_eq_planarCube hD]; rfl)
    (fun f y => Finset.sum_congr rfl fun x _ => by
      rw [← incidence_eq_planarCube (h.isPlanar_iff.1 hD)]; rfl)
    a' (b' + 1) (a' - 1) (b' + 1)
    (reducedPiece R D p (a' - 1) b') (reducedPiece R D p a' b')
    (reducedPiece R D' (h.edgeMap p) (a' - 1) b') (reducedPiece R D' (h.edgeMap p) a' b')
    (fun f => forall₂_congr fun x _ => by
      rw [← height_eq_cube, ← qDegree_eq_cube]
      exact and_congr Iff.rfl sub_eq_iff_eq_add)
    (fun f => forall₂_congr fun x _ => by
      rw [← height_eq_cube, ← qDegree_eq_cube]
      exact and_congr Iff.rfl sub_eq_iff_eq_add)
    (fun f => forall₂_congr fun x _ => by
      rw [← height_eq_cube, ← qDegree_eq_cube]
      exact and_congr Iff.rfl sub_eq_iff_eq_add)
    (fun f => forall₂_congr fun x _ => by
      rw [← height_eq_cube, ← qDegree_eq_cube]
      exact and_congr Iff.rfl sub_eq_iff_eq_add)⟩

/-- The reduced Khovanov homology does not depend on the code of the diagram: relabelling the
crossings and turning the labels of the ends at each crossing, with the orientation and the
marked arc carried along, gives an isomorphic module in every bidegree. -/
theorem reducedHomology_relabel (R : Type*) [CommRing R] {D D' : PD}
    {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D' e r)
    (hD : D.IsPlanar) (o : D.Orientation) (p : D.Edge) (i j : ℤ) :
    Nonempty (reducedHomology R D' (h.mapOrientation o) (h.edgeMap p) i j ≃ₗ[R]
      reducedHomology R D o p i j) := by
  have hn : nNeg D' (h.mapOrientation o) = nNeg D o :=
    congrArg Nat.cast (h.card_filter_sign o (-1))
  have hp : nPos D' (h.mapOrientation o) = nPos D o :=
    congrArg Nat.cast (h.card_filter_sign o 1)
  exact reducedBracketHomology_relabel R h hD p
    (show i + nNeg D' (h.mapOrientation o) = i + nNeg D o by rw [hn])
    (show j - nPos D' (h.mapOrientation o) + 2 * nNeg D' (h.mapOrientation o) =
      j - nPos D o + 2 * nNeg D o by rw [hn, hp])

/-! ### The orientation -/

/-- The orientation enters only through the signs of the crossings: reversing the orientation of
every component does not change the reduced Khovanov homology.  So the reduced homology of a
diagram of a knot does not depend on its orientation. -/
theorem reducedHomology_reverse (R : Type*) [CommRing R] (D : PD) (o : D.Orientation)
    (p : D.Edge) (i j : ℤ) :
    reducedHomology R D (BasicTest.reverse o) p i j = reducedHomology R D o p i j := by
  unfold reducedHomology
  simp only [BasicTest.sign_reverse]

/-- The reduced Khovanov homology depends on the orientation only through the signs of the
crossings. -/
theorem reducedHomology_congr_sign (R : Type*) [CommRing R] (D : PD) (o o' : D.Orientation)
    (h : ∀ c, D.sign o c = D.sign o' c) (p : D.Edge) (i j : ℤ) :
    Nonempty (reducedHomology R D o p i j ≃ₗ[R] reducedHomology R D o' p i j) := by
  have e : ∀ a b a' b' : ℤ, a = a' → b = b' →
      Nonempty (reducedBracketHomology R D p a b ≃ₗ[R] reducedBracketHomology R D p a' b') := by
    rintro a b _ _ rfl rfl
    exact ⟨LinearEquiv.refl _ _⟩
  exact e _ _ _ _ (by simp only [h]) (by simp only [h])

/-- The reduced Khovanov homology of a diagram of a knot, a diagram with one component, does not
depend on its orientation. -/
theorem reducedHomology_orientation (R : Type*) [CommRing R] (D : PD) (h1 : D.numComponentsB = 1)
    (o o' : D.Orientation) (p : D.Edge) (i j : ℤ) :
    Nonempty (reducedHomology R D o p i j ≃ₗ[R] reducedHomology R D o' p i j) :=
  reducedHomology_congr_sign R D o o' (D.sign_eq_of_numComponents_eq_one h1 o o') p i j

/-! ### The graded Euler characteristic -/

section Euler

open LaurentPolynomial

/-- The enhanced state obtained from one whose marked circle is labelled `1` by labelling the
marked circle `x`. -/
def markX {D : PD} {p : D.Edge} (x : ReducedState D p) : EnhancedState D :=
  ⟨x.1.state, Function.update x.1.label (D.circleOf x.1.state p) true⟩

/-- In the relabelled state the marked circle is labelled `x`. -/
theorem markX_label {D : PD} {p : D.Edge} (x : ReducedState D p) :
    (markX x).label (D.circleOf (markX x).state p) = true :=
  Function.update_self ..

/-- Relabelling the marked circle does not change the height. -/
theorem markX_height {D : PD} {p : D.Edge} (x : ReducedState D p) :
    (markX x).height = x.1.height := rfl

/-- Relabelling the marked circle from `1` to `x` lowers the degree by two. -/
theorem markX_qDegree {D : PD} {p : D.Edge} (x : ReducedState D p) :
    (markX x).qDegree = x.1.qDegree - 2 := by
  obtain ⟨⟨s, ℓ⟩, hx⟩ := x
  change ℓ (D.circleOf s p) = false at hx
  have h := EnhancedState.qDegree_update D s ℓ (D.circleOf s p)
  have e : Function.update ℓ (D.circleOf s p) false = ℓ := Function.update_eq_self_iff.2 hx.symm
  rwa [e] at h

/-- Labelling the marked circle `x` is a bijection from the enhanced states whose marked circle is
labelled `1` onto those whose marked circle is labelled `x`. -/
def markXEquiv (D : PD) (p : D.Edge) :
    ReducedState D p ≃ {x : EnhancedState D // ¬ x.label (D.circleOf x.state p) = false} where
  toFun x := ⟨markX x, by simp [markX_label]⟩
  invFun y := ⟨⟨y.1.state, Function.update y.1.label (D.circleOf y.1.state p) false⟩,
    Function.update_self ..⟩
  left_inv x := by
    obtain ⟨⟨s, ℓ⟩, hx⟩ := x
    change ℓ (D.circleOf s p) = false at hx
    refine Subtype.ext ?_
    show (⟨s, Function.update (Function.update ℓ (D.circleOf s p) true) (D.circleOf s p) false⟩ :
      EnhancedState D) = ⟨s, ℓ⟩
    rw [Function.update_idem, ← hx, Function.update_eq_self]
  right_inv y := by
    obtain ⟨⟨s, ℓ⟩, hy⟩ := y
    have hy' : ℓ (D.circleOf s p) = true := by simpa using hy
    refine Subtype.ext ?_
    show (⟨s, Function.update (Function.update ℓ (D.circleOf s p) false) (D.circleOf s p) true⟩ :
      EnhancedState D) = ⟨s, ℓ⟩
    rw [Function.update_idem, ← hy', Function.update_eq_self]

/-- A sum over all enhanced states is the sum over the enhanced states whose marked circle is
labelled `1` of the terms of the state and of the state with the marked circle relabelled `x`. -/
theorem sum_enhancedState_eq {M : Type*} [AddCommMonoid M] (D : PD) (p : D.Edge)
    (f : EnhancedState D → M) :
    ∑ x : EnhancedState D, f x = ∑ x : ReducedState D p, (f x.1 + f (markX x)) := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun x : EnhancedState D => x.label (D.circleOf x.state p) = false) f, Finset.sum_add_distrib]
  congr 1
  exact (Fintype.sum_equiv (markXEquiv D p) (fun x => f (markX x)) (fun y => f y.1)
    fun x => rfl).symm

/-- **The graded Euler characteristic of the reduced complex and the Jones polynomial.**  For an
oriented diagram with `n₊` positive and `n₋` negative crossings, give an enhanced state `x` of the
reduced complex the homological degree `height x - n₋` and the degree
`qDegree x - 1 + n₊ - 2 n₋`: these are the shifts of Khovanov homology, the label `1` of the
marked circle, of degree `1`, being no longer counted.  The differential raises the first by one
and preserves the second (`reducedIncidence_ne_zero`), so the alternating sum of the monomials
`q ^ degree` over the states is the graded Euler characteristic of the reduced complex.  Then
`q + q⁻¹` times this sum is the unnormalized Jones polynomial of the diagram: the relation
`(q + q⁻¹) J = Ĵ` between the reduced theory and the normalized Jones polynomial. -/
theorem sum_reducedState_eq_unnormalizedJones (D : PD) (o : D.Orientation) (p : D.Edge) :
    (T 1 + T (-1)) * ∑ x : ReducedState D p,
        (((x.1.height - (Finset.univ.filter fun c => D.sign o c = -1).card).negOnePow : ℤˣ) : ℤ) •
          (T (x.1.qDegree - 1 + (Finset.univ.filter fun c => D.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card) : ℤ[T;T⁻¹]) =
      LinkPoly.unnormalizedJones D o := by
  rw [← PlanarCube.sum_states_eq_unnormalizedJones D o, ← PlanarCube.sum_enhancedStates D _ _,
    ← Fintype.sum_equiv (EnhancedState.equivSigma D)
      (fun x : EnhancedState D =>
        (((x.height - (Finset.univ.filter fun c => D.sign o c = -1).card).negOnePow : ℤˣ) : ℤ) •
          (T (x.qDegree - (-((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card)) : ℤ[T;T⁻¹])) _
      (fun x => by rw [height_equivSigma, qDegree_equivSigma]),
    sum_enhancedState_eq D p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [markX_height, markX_qDegree, ← smul_add, mul_smul_comm, add_mul, ← T_add, ← T_add]
  congr 2
  · congr 1
    ring
  · congr 1
    ring

/-- A diagram with an arc has a component. -/
theorem numComponents_pos_of_edge (D : PD) (p : D.Edge) : 0 < D.numComponentsB := by
  rw [← D.card_component]
  refine Fintype.card_pos_iff.mpr ?_
  obtain (a | i) := (p : Quotient D.edgeSetoid ⊕ Fin D.loops)
  · obtain ⟨d, -⟩ := a.exists_rep
    exact ⟨D.componentOf d⟩
  · exact ⟨D.loopComponent i⟩

/-- The graded Euler characteristic of the reduced complex is the Jones polynomial: with the
degrees of `sum_reducedState_eq_unnormalizedJones`, the alternating sum of the monomials
`q ^ degree` over the enhanced states of the reduced complex is the Jones polynomial of the
diagram with `-q` substituted for `t ^ (1 / 2)`. -/
theorem sum_reducedState_eq_jones (D : PD) (o : D.Orientation) (p : D.Edge) :
    ∑ x : ReducedState D p,
        (((x.1.height - (Finset.univ.filter fun c => D.sign o c = -1).card).negOnePow : ℤˣ) : ℤ) •
          (T (x.1.qDegree - 1 + (Finset.univ.filter fun c => D.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card) : ℤ[T;T⁻¹]) =
      eval₂ C (-(isUnit_T (R := ℤ) 1).unit) (LinkPoly.jones D o) := by
  have h1 := sum_reducedState_eq_unnormalizedJones D o p
  have h2 := PlanarCube.sum_states_eq_jones D o (numComponents_pos_of_edge D p)
  rw [PlanarCube.sum_states_eq_unnormalizedJones D o] at h2
  rw [h2] at h1
  refine mul_left_cancel₀ ?_ h1
  intro h
  have h' := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 1) h
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h'
  simp at h'

/-- For a planar diagram and a field, the alternating sum of the graded dimensions of the reduced
Khovanov homology is the alternating sum of the monomials `q ^ degree` over the enhanced states
of the reduced complex: the Euler characteristic of the homology is that of the chains. -/
theorem finsum_negOnePow_finrank_reducedHomology (F : Type*) [Field F] {D : PD} (hD : D.IsPlanar)
    (o : D.Orientation) (p : D.Edge) :
    ∑ᶠ q : ℤ × ℤ, ((q.1.negOnePow : ℤ) *
        (Module.finrank F (reducedHomology F D o p q.1 q.2) : ℤ)) • (T q.2 : ℤ[T;T⁻¹]) =
      ∑ x : ReducedState D p,
        (((x.1.height - (Finset.univ.filter fun c => D.sign o c = -1).card).negOnePow : ℤˣ) : ℤ) •
          (T (x.1.qDegree - 1 + (Finset.univ.filter fun c => D.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card) : ℤ[T;T⁻¹]) := by
  have h := EulerPoincare.finsum_negOnePow_finrank_subquotient_shift (K := F)
    (reducedDifferential F D p) stateDegree (fun i j => reducedPiece F D p i j)
    (fun i j f => mem_reducedPiece_iff F D p i j f)
    (fun f => LinearMap.congr_fun (reducedDifferential_comp_self F hD p) f)
    (fun i j f hf => reducedDifferential_mem F hD p i j f hf)
    (nNeg D o) (-nPos D o + 2 * nNeg D o) (fun j => (T j : ℤ[T;T⁻¹]))
  have h2 : ∀ x : ReducedState D p,
      (((stateDegree x).1 - nNeg D o).negOnePow : ℤ) •
          (T ((stateDegree x).2 - (-nPos D o + 2 * nNeg D o)) : ℤ[T;T⁻¹]) =
        (((x.1.height - (Finset.univ.filter fun c => D.sign o c = -1).card).negOnePow : ℤˣ) : ℤ) •
          (T (x.1.qDegree - 1 + (Finset.univ.filter fun c => D.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card) : ℤ[T;T⁻¹]) := by
    intro x
    have e : (stateDegree x).2 - (-nPos D o + 2 * nNeg D o) =
        x.1.qDegree - 1 + (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card := by
      show x.1.qDegree - 1 - (-nPos D o + 2 * nNeg D o) = x.1.qDegree - 1 + nPos D o - 2 * nNeg D o
      ring
    rw [e]
    rfl
  rw [← Finset.sum_congr rfl fun x _ => h2 x, ← h]
  refine finsum_congr fun q => ?_
  have e : q.2 - nPos D o + 2 * nNeg D o = q.2 + (-nPos D o + 2 * nNeg D o) := by ring
  have e' : Module.finrank F (reducedHomology F D o p q.1 q.2) =
      Module.finrank F (reducedBracketHomology F D p (q.1 + nNeg D o)
        (q.2 + (-nPos D o + 2 * nNeg D o))) := by
    rw [← e]
    rfl
  rw [e']
  rfl

/-- **The graded Euler characteristic of reduced Khovanov homology is the Jones polynomial.**  For
a planar oriented diagram and a field, the alternating sum `∑ (-1) ^ i q ^ j dim Khr^{i,j}` of
the graded dimensions of the reduced Khovanov homology is the Jones polynomial of the diagram,
with value one on the unknot, with `-q` substituted for `t ^ (1 / 2)`. -/
theorem finsum_negOnePow_finrank_reducedHomology_eq_jones (F : Type*) [Field F] {D : PD}
    (hD : D.IsPlanar) (o : D.Orientation) (p : D.Edge) :
    ∑ᶠ q : ℤ × ℤ, ((q.1.negOnePow : ℤ) *
        (Module.finrank F (reducedHomology F D o p q.1 q.2) : ℤ)) • (T q.2 : ℤ[T;T⁻¹]) =
      eval₂ C (-(isUnit_T (R := ℤ) 1).unit) (LinkPoly.jones D o) := by
  rw [finsum_negOnePow_finrank_reducedHomology F hD o p, sum_reducedState_eq_jones D o p]

/-- **Reduced and unreduced Khovanov homology.**  For a planar oriented diagram and a field,
`q + q⁻¹` times the graded Euler characteristic of the reduced Khovanov homology is the graded
Euler characteristic of the Khovanov homology: the relation `(q + q⁻¹) J = Ĵ` between the
Jones polynomial and the unnormalized Jones polynomial. -/
theorem finsum_reducedHomology_mul_eq_finsum_homology (F : Type) [Field F] {D : PD}
    (hD : D.IsPlanar) (o : D.Orientation) (p : D.Edge) :
    (T 1 + T (-1)) * ∑ᶠ q : ℤ × ℤ, ((q.1.negOnePow : ℤ) *
        (Module.finrank F (reducedHomology F D o p q.1 q.2) : ℤ)) • (T q.2 : ℤ[T;T⁻¹]) =
      ∑ᶠ q : ℤ × ℤ, ((q.1.negOnePow : ℤ) *
        (Module.finrank F (homology F D o q.1 q.2) : ℤ)) • (T q.2 : ℤ[T;T⁻¹]) := by
  rw [finsum_negOnePow_finrank_reducedHomology F hD o p,
    sum_reducedState_eq_unnormalizedJones D o p,
    finsum_negOnePow_finrank_homology_eq_unnormalizedJones F hD o]

end Euler

/-! ### The reduced complex as a subcomplex of the Khovanov complex -/

/-- **The two models of the reduced complex agree.**  For a planar diagram the enhanced states
whose marked circle is labelled `x` span a subcomplex of the Khovanov complex
(`incidence_eq_zero_of_marked`): the other model of the reduced complex.  Relabelling the marked
circle from `1` to `x`, which is multiplication by `x` at the marked point, is a bijection from
the enhanced states whose marked circle is labelled `1` onto these states (`markXEquiv`), and it
preserves every coefficient of the differential.  So this subcomplex is isomorphic to the reduced
complex, the quotient. -/
theorem incidence_markX {D : PD} (hD : D.IsPlanar) (p : D.Edge) (x y : ReducedState D p) :
    incidence D (markX x) (markX y) = reducedIncidence D p x y := by
  rw [incidence_eq_planarCube hD]
  exact (PlanarCube.incidence_update_marked hD p _ _ x.2 y.2).trans
    (incidence_eq_planarCube hD x.1 y.1).symm

/-! ### Values -/

open scoped DirectSum

/-- The enhanced state of `D` with the state `s` in which the circles through the darts of the
list `l` are labelled `x` and all other circles are labelled `1`. -/
def gen (D : PD) (s : D.State) (l : List D.Dart) : EnhancedState D :=
  ⟨s, fun C => l.any fun d => C == D.dartCircle s d⟩

/-- The enhanced state of a diagram without crossings in which the circles of the list `l` are
labelled `x` and the others `1`. -/
def loopGen (D : PD) (l : List (Fin D.loops)) : EnhancedState D :=
  ⟨fun _ => false, fun C => l.any fun i => C == D.loopCircle (fun _ => false) i⟩

/-- The arc of a diagram that is its `i`-th component without crossings. -/
def loopArc (D : PD) (i : Fin D.loops) : D.Edge :=
  Sum.inr i

/-- **Reduced homology from a table, modulo an integer.**  Let `g` list the enhanced states of a
planar diagram whose marked circle is labelled `1`, let `T` be the table of the reduced
differential along the list, and let `Z`, `Q`, `S`, `U` be a certificate for the total homology
as in `HomologyCertificate.tablePieceOfRowsMod`: cycles, dual functionals and the two homotopies
of a contraction, whose identities hold modulo an integer `n` that is zero in the ring `R`.  If
the `a`-th cycle is a combination of states of height `i + n₋` and degree `j - n₊ + 2 n₋`, where
`(i, j) = deg a`, then the reduced Khovanov homology over `R` of every bidegree `(i, j)` is free
on the cycles `a` with `deg a = (i, j)`. -/
theorem reducedHomology_of_table_mod (R : Type*) [CommRing R] (n : ℤ) (hn : (n : R) = 0) {D : PD}
    (hD : D.IsPlanar) (o : D.Orientation) (p : D.Edge) {N k : ℕ} (g : Fin N → ReducedState D p)
    (hg : Function.Injective g) (hN : Fintype.card (ReducedState D p) = N)
    (T : Fin N → List (Fin N × ℤ))
    (hT : ∀ a b, reducedIncidence D p (g a) (g b) = HomologyCertificate.rowEntry (T a) b)
    (Z : Fin k → List (Fin N × ℤ)) (Q : Fin N → List (Fin k × ℤ))
    (S U : Fin N → List (Fin N × ℤ))
    (hZT : ∀ a b, n ∣ HomologyCertificate.rowMul (Z a) T b)
    (hTQ : ∀ a b, n ∣ HomologyCertificate.rowMul (T a) Q b)
    (hZQ : ∀ a b, n ∣ HomologyCertificate.rowMul (Z a) Q b - if a = b then 1 else 0)
    (hid : ∀ a b, n ∣ HomologyCertificate.rowMul (S a) T b +
      HomologyCertificate.rowMul (Q a) Z b + HomologyCertificate.rowMul (T a) U b -
        if a = b then 1 else 0)
    (deg : Fin k → ℤ × ℤ)
    (hdeg : ∀ a m, HomologyCertificate.rowEntry (Z a) m ≠ 0 →
      (stateDegree (g m)).1 = (deg a).1 + nNeg D o ∧
        (stateDegree (g m)).2 = (deg a).2 - nPos D o + 2 * nNeg D o)
    (i j : ℤ) :
    Nonempty (reducedHomology R D o p i j ≃ₗ[R] ({a : Fin k // deg a = (i, j)} → R)) := by
  have e := HomologyCertificate.tablePieceOfRowsMod (R := R) n hn (reducedIncidence D p)
    (reducedDifferential R D p) (reducedDifferential_apply R D p) stateDegree
    (i + nNeg D o, j - nPos D o + 2 * nNeg D o) (i + nNeg D o - 1, j - nPos D o + 2 * nNeg D o)
    (fun x y hxy => by
      obtain ⟨h1, h2⟩ := reducedIncidence_ne_zero hD p hxy
      constructor
      · intro h
        have h3 := congrArg Prod.fst h
        have h4 := congrArg Prod.snd h
        exact Prod.ext (show y.1.height = i + nNeg D o by
          rw [h1, show x.1.height = i + nNeg D o - 1 from h3, sub_add_cancel])
          (show y.1.qDegree - 1 = _ by rw [h2]; exact h4)
      · intro h
        have h3 := congrArg Prod.fst h
        have h4 := congrArg Prod.snd h
        exact Prod.ext (show x.1.height = i + nNeg D o - 1 by
          rw [← show y.1.height = i + nNeg D o from h3, h1, add_sub_cancel_right])
          (show x.1.qDegree - 1 = _ by rw [← h2]; exact h4))
    (reducedPiece R D p (i + nNeg D o) (j - nPos D o + 2 * nNeg D o))
    (reducedPiece R D p (i + nNeg D o - 1) (j - nPos D o + 2 * nNeg D o))
    (mem_reducedPiece_iff R D p _ _) (mem_reducedPiece_iff R D p _ _)
    g hg hN T hT Z Q S U hZT hTQ hZQ hid
    (fun a => ((deg a).1 + nNeg D o, (deg a).2 - nPos D o + 2 * nNeg D o))
    (fun a m h => Prod.ext (hdeg a m h).1 (hdeg a m h).2)
  refine ⟨e.trans (LinearEquiv.funCongrLeft R R (Equiv.subtypeEquivRight fun a => ?_))⟩
  constructor
  · intro h
    rw [h]
  · intro h
    have h3 : (deg a).1 + nNeg D o = i + nNeg D o := congrArg Prod.fst h
    have h4 : (deg a).2 - nPos D o + 2 * nNeg D o = j - nPos D o + 2 * nNeg D o :=
      congrArg Prod.snd h
    exact Prod.ext (add_right_cancel h3) (sub_left_injective (add_right_cancel h4))

/-- **Reduced homology from a table.**  Let `g` list the enhanced states of a planar diagram whose
marked circle is labelled `1`, let `T` be the table of the reduced differential along the list,
and let `Z`, `Q`, `S`, `U` be a certificate for the total homology as in
`HomologyCertificate.tableFreeOfRows`: cycles, dual functionals and the two homotopies of a
contraction.  If the `a`-th cycle is a combination of states of height `i + n₋` and degree
`j - n₊ + 2 n₋`, where `(i, j) = deg a`, then the reduced Khovanov homology of every bidegree
`(i, j)` is free on the cycles `a` with `deg a = (i, j)`. -/
theorem reducedHomology_of_table (R : Type*) [CommRing R] {D : PD} (hD : D.IsPlanar)
    (o : D.Orientation) (p : D.Edge) {N k : ℕ} (g : Fin N → ReducedState D p)
    (hg : Function.Injective g) (hN : Fintype.card (ReducedState D p) = N)
    (T : Fin N → List (Fin N × ℤ))
    (hT : ∀ a b, reducedIncidence D p (g a) (g b) = HomologyCertificate.rowEntry (T a) b)
    (Z : Fin k → List (Fin N × ℤ)) (Q : Fin N → List (Fin k × ℤ))
    (S U : Fin N → List (Fin N × ℤ))
    (hZT : ∀ a b, HomologyCertificate.rowMul (Z a) T b = 0)
    (hTQ : ∀ a b, HomologyCertificate.rowMul (T a) Q b = 0)
    (hZQ : ∀ a b, HomologyCertificate.rowMul (Z a) Q b = if a = b then 1 else 0)
    (hid : ∀ a b, HomologyCertificate.rowMul (S a) T b + HomologyCertificate.rowMul (Q a) Z b +
      HomologyCertificate.rowMul (T a) U b = if a = b then 1 else 0)
    (deg : Fin k → ℤ × ℤ)
    (hdeg : ∀ a m, HomologyCertificate.rowEntry (Z a) m ≠ 0 →
      (stateDegree (g m)).1 = (deg a).1 + nNeg D o ∧
        (stateDegree (g m)).2 = (deg a).2 - nPos D o + 2 * nNeg D o)
    (i j : ℤ) :
    Nonempty (reducedHomology R D o p i j ≃ₗ[R] ({a : Fin k // deg a = (i, j)} → R)) :=
  reducedHomology_of_table_mod R 0 Int.cast_zero hD o p g hg hN T hT Z Q S U
    (fun a b => by rw [hZT a b]) (fun a b => by rw [hTQ a b])
    (fun a b => by rw [hZQ a b, sub_self]) (fun a b => by rw [hid a b, sub_self]) deg hdeg i j

/-- A module that is free on the indices of one bidegree among those of a list of bidegrees, when
exactly one index of the list has this bidegree, is free of rank one. -/
theorem nonempty_linearEquiv_of_unique {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {k : ℕ} {deg : Fin k → ℤ × ℤ} {b : ℤ × ℤ}
    (h : Nonempty (M ≃ₗ[R] ({a : Fin k // deg a = b} → R))) (a₀ : Fin k)
    (h₀ : ∀ a, deg a = b ↔ a = a₀) : Nonempty (M ≃ₗ[R] R) := by
  obtain ⟨e⟩ := h
  have : Unique {a : Fin k // deg a = b} :=
    ⟨⟨⟨a₀, (h₀ a₀).2 rfl⟩⟩, fun x => Subtype.ext ((h₀ x.1).1 x.2)⟩
  exact ⟨e.trans (LinearEquiv.funUnique _ R R)⟩

/-- A module that is free on the indices of one bidegree among those of a list of bidegrees, when
no index of the list has this bidegree, is zero. -/
theorem subsingleton_of_forall_ne {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] {k : ℕ} {deg : Fin k → ℤ × ℤ} {b : ℤ × ℤ}
    (h : Nonempty (M ≃ₗ[R] ({a : Fin k // deg a = b} → R))) (h₀ : ∀ a, deg a ≠ b) :
    Subsingleton M := by
  obtain ⟨e⟩ := h
  have : IsEmpty {a : Fin k // deg a = b} := ⟨fun x => h₀ x.1 x.2⟩
  exact e.toEquiv.subsingleton

/-- A diagram without crossings has no negative crossing. -/
theorem nNeg_unlink (k : ℕ) (o : (Example.unlink k).Orientation) : nNeg (Example.unlink k) o = 0 :=
  congrArg Nat.cast (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => c.elim0))

/-- A diagram without crossings has no positive crossing. -/
theorem nPos_unlink (k : ℕ) (o : (Example.unlink k).Orientation) : nPos (Example.unlink k) o = 0 :=
  congrArg Nat.cast (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => c.elim0))

/-! ### The round circle -/

/-- The marked arc of the round circle. -/
def unknotArc : Example.unknot.Edge :=
  loopArc Example.unknot ⟨0, by decide⟩

/-- The enhanced states of the round circle whose marked circle is labelled `1`, listed by height.
-/
def unknotGen : Fin 1 → ReducedState Example.unknot unknotArc :=
  ![⟨loopGen Example.unknot [], by decide⟩]

/-- The differential of the reduced complex of the round circle along the list `unknotGen`: the
`i`-th entry lists the non-zero coefficients of the differential of the `i`-th state. -/
def unknotRows : Fin 1 → List (Fin 1 × ℤ) :=
  ![[]]

/-- Cycles of the reduced complex of the round circle whose classes form a basis of its homology,
by their non-zero coefficients along `unknotGen`. -/
def unknotCycles : Fin 1 → List (Fin 1 × ℤ) :=
  ![[(0, 1)]]

/-- Functionals on the chains of the reduced complex of the round circle which vanish on boundaries
and are dual to `unknotCycles`: the `i`-th entry lists their non-zero values at the `i`-th state.
-/
def unknotDual : Fin 1 → List (Fin 1 × ℤ) :=
  ![[(0, 1)]]

/-- A contraction of the reduced complex of the round circle onto the span of `unknotCycles`: the
homotopy applied before the differential. -/
def unknotHomotopy : Fin 1 → List (Fin 1 × ℤ) :=
  ![[]]

/-- A contraction of the reduced complex of the round circle onto the span of `unknotCycles`: the
homotopy applied after the differential. -/
def unknotHomotopy' : Fin 1 → List (Fin 1 × ℤ) :=
  ![[]]

set_option maxRecDepth 100000 in
/-- The round circle has 1 enhanced states whose marked circle is labelled `1`. -/
theorem card_reducedState_unknot :
    Fintype.card (ReducedState Example.unknot unknotArc) = 1 := by
  decide +kernel

/-- The bidegree of the cycle `unknotCycles` in the reduced homology of the round circle. -/
def unknotDegree : Fin 1 → ℤ × ℤ :=
  ![(0, 0)]

set_option maxRecDepth 100000 in
/-- Value. The reduced Khovanov homology of the round circle, with either orientation, is free of
rank one in bidegree `(0, 0)` and zero in every other bidegree, over every ring: in bidegree
`(i, j)` it is free on the indices `a` with `unknotDegree a = (i, j)`. -/
theorem reducedHomology_unknot (R : Type*) [CommRing R] (o : Example.unknot.Orientation)
    (i j : ℤ) :
    Nonempty (reducedHomology R Example.unknot o unknotArc i j ≃ₗ[R]
      ({a : Fin 1 // unknotDegree a = (i, j)} → R)) :=
  reducedHomology_of_table R (by decide) _ _ unknotGen (by decide +kernel) card_reducedState_unknot
    unknotRows (by decide +kernel) unknotCycles unknotDual unknotHomotopy unknotHomotopy'
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) unknotDegree
    (fun a m => by
      rw [show nNeg Example.unknot o = 0 from nNeg_unlink 1 o,
        show nPos Example.unknot o = 0 from nPos_unlink 1 o]
      revert a m
      decide +kernel) i j

/-- Value. The reduced Khovanov homology of the round circle in bidegree `(0, 0)` is free of rank
one, and it is zero in every other bidegree. -/
theorem reducedHomology_unknot_zero_zero (R : Type*) [CommRing R]
    (o : Example.unknot.Orientation) :
    Nonempty (reducedHomology R Example.unknot o unknotArc 0 0 ≃ₗ[R] R) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, 0) →
        Subsingleton (reducedHomology R Example.unknot o unknotArc i j) :=
  ⟨nonempty_linearEquiv_of_unique (reducedHomology_unknot R o 0 0) 0 (by decide),
    fun i j h => subsingleton_of_forall_ne (reducedHomology_unknot R o i j) fun a => by
      fin_cases a
      exact fun h' => h h'.symm⟩

/-! ### Two disjoint circles -/

/-- The differential of the reduced complex of a diagram without crossings is zero. -/
theorem reducedDifferential_unlink (R : Type*) [CommRing R] (k : ℕ) (p : (Example.unlink k).Edge) :
    reducedDifferential R (Example.unlink k) p = 0 := by
  refine LinearMap.ext fun f => funext fun y => ?_
  rw [reducedDifferential_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h : reducedIncidence (Example.unlink k) p x y = 0 := by
    have : IsEmpty (Example.unlink k).Crossing := (inferInstance : IsEmpty (Fin 0))
    show cubeIncidence mulCoeff comulCoeff (Example.unlink k) x.1 y.1 = 0
    unfold cubeIncidence
    exact Finset.sum_of_isEmpty _
  rw [h, Int.cast_zero, mul_zero]


/-- The marked arc of the diagram of two disjoint circles: its first circle. -/
def unlinkTwoArc : (Example.unlink 2).Edge :=
  loopArc (Example.unlink 2) ⟨0, by decide⟩

/-- The enhanced states of two disjoint circles whose marked circle is labelled `1`: the other
circle labelled `1`, the other circle labelled `x`. -/
def unlinkTwoGen : Fin 2 → ReducedState (Example.unlink 2) unlinkTwoArc :=
  ![⟨loopGen (Example.unlink 2) [], by decide⟩,
    ⟨loopGen (Example.unlink 2) [⟨1, by decide⟩], by decide⟩]

/-- The differential of the reduced complex of two disjoint circles along the list `unlinkTwoGen`:
it is zero. -/
def unlinkTwoRows : Fin 2 → List (Fin 2 × ℤ) :=
  ![[], []]

/-- Cycles of the reduced complex of two disjoint circles whose classes form a basis of its
homology: the two states. -/
def unlinkTwoCycles : Fin 2 → List (Fin 2 × ℤ) :=
  ![[(0, 1)], [(1, 1)]]

/-- Functionals on the chains of the reduced complex of two disjoint circles dual to
`unlinkTwoCycles`. -/
def unlinkTwoDual : Fin 2 → List (Fin 2 × ℤ) :=
  ![[(0, 1)], [(1, 1)]]

/-- The zero homotopy of the reduced complex of two disjoint circles. -/
def unlinkTwoHomotopy : Fin 2 → List (Fin 2 × ℤ) :=
  ![[], []]

set_option maxRecDepth 100000 in
/-- Two disjoint circles have 2 enhanced states whose marked circle is labelled `1`. -/
theorem card_reducedState_unlinkTwo :
    Fintype.card (ReducedState (Example.unlink 2) unlinkTwoArc) = 2 := by
  decide +kernel

/-- The bidegrees of the cycles `unlinkTwoCycles` in the reduced homology of two disjoint
circles. -/
def unlinkTwoDegree : Fin 2 → ℤ × ℤ :=
  ![(0, 1), (0, -1)]

set_option maxRecDepth 100000 in
/-- Value. The reduced Khovanov homology of two disjoint circles, with any orientation, is
`q + q⁻¹`, the factor `V` of the circle that is not marked: it is free of rank one in the
bidegrees `(0, 1)` and `(0, -1)` and zero elsewhere, over every ring. -/
theorem reducedHomology_unlinkTwo (R : Type*) [CommRing R]
    (o : (Example.unlink 2).Orientation) (i j : ℤ) :
    Nonempty (reducedHomology R (Example.unlink 2) o unlinkTwoArc i j ≃ₗ[R]
      ({a : Fin 2 // unlinkTwoDegree a = (i, j)} → R)) :=
  reducedHomology_of_table R (by decide) _ _ unlinkTwoGen (by decide +kernel)
    card_reducedState_unlinkTwo unlinkTwoRows (by decide +kernel) unlinkTwoCycles unlinkTwoDual
    unlinkTwoHomotopy unlinkTwoHomotopy
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) unlinkTwoDegree
    (fun a m => by
      rw [nNeg_unlink 2 o, nPos_unlink 2 o]
      revert a m
      decide +kernel) i j

/-! ### The diagrams of the unknot with one crossing -/

/-- The marked arc of the unknot diagram with one positive crossing. -/
def kinkArc : Example.kink.Edge :=
  Example.kink.edgeOf ((0 : Fin 1), (0 : ZMod 4))

/-- The enhanced states of the unknot diagram with one positive crossing whose marked circle is
labelled `1`, listed by height. -/
def kinkGen : Fin 3 → ReducedState Example.kink kinkArc :=
  ![⟨gen Example.kink ![false] [], by decide⟩,
    ⟨gen Example.kink ![false] [((0 : Fin 1), (2 : ZMod 4))], by decide⟩,
    ⟨gen Example.kink ![true] [], by decide⟩]

/-- The differential of the reduced complex of the unknot diagram with one positive crossing along
the list `kinkGen`: the `i`-th entry lists the non-zero coefficients of the differential of the
`i`-th state. -/
def kinkRows : Fin 3 → List (Fin 3 × ℤ) :=
  ![[(2, 1)], [], []]

/-- Cycles of the reduced complex of the unknot diagram with one positive crossing whose classes
form a basis of its homology, by their non-zero coefficients along `kinkGen`. -/
def kinkCycles : Fin 1 → List (Fin 3 × ℤ) :=
  ![[(1, 1)]]

/-- Functionals on the chains of the reduced complex of the unknot diagram with one positive
crossing which vanish on boundaries and are dual to `kinkCycles`: the `i`-th entry lists their
non-zero values at the `i`-th state. -/
def kinkDual : Fin 3 → List (Fin 1 × ℤ) :=
  ![[], [(0, 1)], []]

/-- A contraction of the reduced complex of the unknot diagram with one positive crossing onto the
span of `kinkCycles`: the homotopy applied before the differential. -/
def kinkHomotopy : Fin 3 → List (Fin 3 × ℤ) :=
  ![[], [], [(0, 1)]]

/-- A contraction of the reduced complex of the unknot diagram with one positive crossing onto the
span of `kinkCycles`: the homotopy applied after the differential. -/
def kinkHomotopy' : Fin 3 → List (Fin 3 × ℤ) :=
  ![[], [], [(0, 1)]]

set_option maxRecDepth 100000 in
/-- The unknot diagram with one positive crossing has 3 enhanced states whose marked circle is
labelled `1`. -/
theorem card_reducedState_kink :
    Fintype.card (ReducedState Example.kink kinkArc) = 3 := by
  decide +kernel

/-- The bidegrees of the cycles `kinkCycles` in the reduced homology of the unknot diagram with one
positive crossing. -/
def kinkDegree : Fin 1 → ℤ × ℤ :=
  ![(0, 0)]

set_option maxRecDepth 100000 in
/-- Value. The reduced Khovanov homology of the unknot diagram with one positive crossing is that
of the round circle, in every bidegree and over every ring: free of rank one in bidegree `(0, 0)`
and zero elsewhere.  The shifts by the numbers of positive and negative crossings enter here. -/
theorem reducedHomology_kink (R : Type*) [CommRing R] (i j : ℤ) :
    Nonempty (reducedHomology R Example.kink Example.kinkOrientation kinkArc i j ≃ₗ[R]
      ({a : Fin 1 // kinkDegree a = (i, j)} → R)) :=
  reducedHomology_of_table R (by decide) _ _ kinkGen (by decide +kernel) card_reducedState_kink
    kinkRows (by decide +kernel) kinkCycles kinkDual kinkHomotopy kinkHomotopy'
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kinkDegree
    (by decide +kernel) i j

/-- The marked arc of the unknot diagram with one negative crossing. -/
def kinkNegArc : Example.kinkNeg.Edge :=
  Example.kinkNeg.edgeOf ((0 : Fin 1), (0 : ZMod 4))

/-- The enhanced states of the unknot diagram with one negative crossing whose marked circle is
labelled `1`, listed by height. -/
def kinkNegGen : Fin 3 → ReducedState Example.kinkNeg kinkNegArc :=
  ![⟨gen Example.kinkNeg ![false] [], by decide⟩,
    ⟨gen Example.kinkNeg ![true] [], by decide⟩,
    ⟨gen Example.kinkNeg ![true] [((0 : Fin 1), (2 : ZMod 4))], by decide⟩]

/-- The differential of the reduced complex of the unknot diagram with one negative crossing along
the list `kinkNegGen`: the `i`-th entry lists the non-zero coefficients of the differential of the
`i`-th state. -/
def kinkNegRows : Fin 3 → List (Fin 3 × ℤ) :=
  ![[(2, 1)], [], []]

/-- Cycles of the reduced complex of the unknot diagram with one negative crossing whose classes
form a basis of its homology, by their non-zero coefficients along `kinkNegGen`. -/
def kinkNegCycles : Fin 1 → List (Fin 3 × ℤ) :=
  ![[(1, 1)]]

/-- Functionals on the chains of the reduced complex of the unknot diagram with one negative
crossing which vanish on boundaries and are dual to `kinkNegCycles`: the `i`-th entry lists their
non-zero values at the `i`-th state. -/
def kinkNegDual : Fin 3 → List (Fin 1 × ℤ) :=
  ![[], [(0, 1)], []]

/-- A contraction of the reduced complex of the unknot diagram with one negative crossing onto the
span of `kinkNegCycles`: the homotopy applied before the differential. -/
def kinkNegHomotopy : Fin 3 → List (Fin 3 × ℤ) :=
  ![[], [], [(0, 1)]]

/-- A contraction of the reduced complex of the unknot diagram with one negative crossing onto the
span of `kinkNegCycles`: the homotopy applied after the differential. -/
def kinkNegHomotopy' : Fin 3 → List (Fin 3 × ℤ) :=
  ![[], [], [(0, 1)]]

set_option maxRecDepth 100000 in
/-- The unknot diagram with one negative crossing has 3 enhanced states whose marked circle is
labelled `1`. -/
theorem card_reducedState_kinkNeg :
    Fintype.card (ReducedState Example.kinkNeg kinkNegArc) = 3 := by
  decide +kernel

/-- The bidegrees of the cycles `kinkNegCycles` in the reduced homology of the unknot diagram with
one negative crossing. -/
def kinkNegDegree : Fin 1 → ℤ × ℤ :=
  ![(0, 0)]

set_option maxRecDepth 100000 in
/-- Value. The reduced Khovanov homology of the unknot diagram with one negative crossing is that
of the round circle, in every bidegree and over every ring: free of rank one in bidegree `(0, 0)`
and zero elsewhere. -/
theorem reducedHomology_kinkNeg (R : Type*) [CommRing R] (i j : ℤ) :
    Nonempty (reducedHomology R Example.kinkNeg Example.kinkNegOrientation kinkNegArc i j ≃ₗ[R]
      ({a : Fin 1 // kinkNegDegree a = (i, j)} → R)) :=
  reducedHomology_of_table R (by decide) _ _ kinkNegGen (by decide +kernel)
    card_reducedState_kinkNeg kinkNegRows (by decide +kernel) kinkNegCycles kinkNegDual
    kinkNegHomotopy kinkNegHomotopy' (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) kinkNegDegree (by decide +kernel) i j

/-- Value. The diagram of the unknot with one positive crossing has reduced Khovanov homology of
rank one in bidegree `(0, 0)` and zero in every other bidegree, as the round circle has. -/
theorem reducedHomology_kink_zero_zero (R : Type*) [CommRing R] :
    Nonempty (reducedHomology R Example.kink Example.kinkOrientation kinkArc 0 0 ≃ₗ[R] R) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, 0) →
        Subsingleton (reducedHomology R Example.kink Example.kinkOrientation kinkArc i j) :=
  ⟨nonempty_linearEquiv_of_unique (reducedHomology_kink R 0 0) 0 (by decide),
    fun i j h => subsingleton_of_forall_ne (reducedHomology_kink R i j) fun a => by
      fin_cases a
      exact fun h' => h h'.symm⟩

/-- Value. The diagram of the unknot with one negative crossing has reduced Khovanov homology of
rank one in bidegree `(0, 0)` and zero in every other bidegree, as the round circle has. -/
theorem reducedHomology_kinkNeg_zero_zero (R : Type*) [CommRing R] :
    Nonempty (reducedHomology R Example.kinkNeg Example.kinkNegOrientation kinkNegArc 0 0
        ≃ₗ[R] R) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, 0) →
        Subsingleton
          (reducedHomology R Example.kinkNeg Example.kinkNegOrientation kinkNegArc i j) :=
  ⟨nonempty_linearEquiv_of_unique (reducedHomology_kinkNeg R 0 0) 0 (by decide),
    fun i j h => subsingleton_of_forall_ne (reducedHomology_kinkNeg R i j) fun a => by
      fin_cases a
      exact fun h' => h h'.symm⟩

/-! ### The merge and the split in the reduced complex -/

set_option maxRecDepth 100000 in
/-- The list `kinkGen` contains every enhanced state of the one-crossing diagram whose marked
circle is labelled `1`, once. -/
theorem kinkGen_bijective : Function.Bijective kinkGen :=
  (Fintype.bijective_iff_injective_and_card kinkGen).2
    ⟨by decide +kernel, by rw [card_reducedState_kink, Fintype.card_fin]⟩

set_option maxRecDepth 100000 in
/-- The list `kinkNegGen` contains every enhanced state of the diagram with one negative crossing
whose marked circle is labelled `1`, once. -/
theorem kinkNegGen_bijective : Function.Bijective kinkNegGen :=
  (Fintype.bijective_iff_injective_and_card kinkNegGen).2
    ⟨by decide +kernel, by rw [card_reducedState_kinkNeg, Fintype.card_fin]⟩

/-- A reduced complex with three generators `g 0`, `g 1`, `g 2` in which the only non-zero
coefficient of the differential is that of `g 2` in the differential of `g 0`, and in which `g 1`
is the only generator of its bidegree `(i, j)`: the differential of `g 0` is `g 2`, and `g 1` is
a cycle whose class generates the reduced homology of bidegree `(i, j)`. -/
theorem cycleClass_of_table {D : PD} (o : D.Orientation) {p : D.Edge}
    (g : Fin 3 → ReducedState D p) (hg : Function.Bijective g)
    (h : ∀ a b, reducedIncidence D p (g a) (g b) = if a = 0 ∧ b = 2 then 1 else 0) (i j : ℤ)
    (hdeg : ∀ x : ReducedState D p, x.1.height = i + nNeg D o ∧
      x.1.qDegree - 1 = j - nPos D o + 2 * nNeg D o ↔ x = g 1) :
    reducedDifferential ℤ D p (Pi.single (g 0) 1) = Pi.single (g 2) 1 ∧
      ∃ h₁ : (Pi.single (g 1) 1 : ReducedState D p → ℤ) ∈
          LinearMap.ker (reducedDifferential ℤ D p) ⊓
            reducedPiece ℤ D p (i + nNeg D o) (j - nPos D o + 2 * nNeg D o),
        ∀ y, ∃ n : ℤ, y = n • cycleClass ℤ D o p i j ⟨_, h₁⟩ := by
  have hd : ∀ (c : ReducedState D p → ℤ) (b : Fin 3),
      reducedDifferential ℤ D p c (g b) = if b = 2 then c (g 0) else 0 := by
    intro c b
    rw [reducedDifferential_apply, ← hg.sum_comp]
    simp only [h, Fin.sum_univ_three]
    fin_cases b <;> simp
  have hs : ∀ a b : Fin 3,
      (Pi.single (g a) (1 : ℤ) : ReducedState D p → ℤ) (g b) = if b = a then 1 else 0 := by
    intro a b
    rw [Pi.single_apply]
    simp [hg.1.eq_iff]
  have ext : ∀ a b : ReducedState D p → ℤ, (∀ c, a (g c) = b (g c)) → a = b := by
    intro a b hab
    funext y
    obtain ⟨c, rfl⟩ := hg.2 y
    exact hab c
  have h0 : reducedDifferential ℤ D p (Pi.single (g 0) 1) = Pi.single (g 2) 1 :=
    ext _ _ fun b => by rw [hd, hs, hs]; fin_cases b <;> simp
  have h₁ : (Pi.single (g 1) 1 : ReducedState D p → ℤ) ∈
      LinearMap.ker (reducedDifferential ℤ D p) ⊓
        reducedPiece ℤ D p (i + nNeg D o) (j - nPos D o + 2 * nNeg D o) := by
    refine ⟨LinearMap.mem_ker.2 (ext _ _ fun b => by rw [hd, hs]; fin_cases b <;> simp),
      fun x hx => (hdeg x).2 ?_⟩
    by_contra hne
    exact hx (Pi.single_eq_of_ne hne _)
  refine ⟨h0, h₁, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := cycleClass_surjective ℤ D o p i j y
  have hz : z = z.1 (g 1) • (⟨_, h₁⟩ : ↥(LinearMap.ker (reducedDifferential ℤ D p) ⊓
      reducedPiece ℤ D p (i + nNeg D o) (j - nPos D o + 2 * nNeg D o))) := by
    refine Subtype.ext (funext fun x => ?_)
    by_cases hx : x = g 1
    · subst hx
      simp
    · have h0 : z.1 x = 0 := by
        by_contra hne
        exact hx ((hdeg x).1 (z.2.2 x hne))
      simp [h0, Pi.single_eq_of_ne hx]
  exact ⟨z.1 (g 1), by rw [← map_smul]; exact congrArg _ hz⟩

set_option maxRecDepth 100000 in
/-- The merge in the reduced complex.  The diagram of the unknot with one positive crossing has
two circles at the 0-smoothing, the marked one first, and one circle at the 1-smoothing.  The
differential sends `1 ⊗ 1` to `1`, and `1 ⊗ x` is a cycle, its image `x` being zero in
`V / ⟨x⟩`, whose class generates the reduced homology of bidegree `(0, 0)`. -/
theorem cycleClass_kink :
    reducedDifferential ℤ Example.kink kinkArc (Pi.single (kinkGen 0) 1) =
        Pi.single (kinkGen 2) 1 ∧
      ∃ h₁ : (Pi.single (kinkGen 1) 1 : ReducedState Example.kink kinkArc → ℤ) ∈
          LinearMap.ker (reducedDifferential ℤ Example.kink kinkArc) ⊓
            reducedPiece ℤ Example.kink kinkArc (0 + nNeg Example.kink Example.kinkOrientation)
              (0 - nPos Example.kink Example.kinkOrientation +
                2 * nNeg Example.kink Example.kinkOrientation),
        ∀ y : reducedHomology ℤ Example.kink Example.kinkOrientation kinkArc 0 0, ∃ n : ℤ,
          y = n • cycleClass ℤ Example.kink Example.kinkOrientation kinkArc 0 0 ⟨_, h₁⟩ :=
  cycleClass_of_table Example.kinkOrientation kinkGen kinkGen_bijective (by decide +kernel) 0 0
    (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The split in the reduced complex.  The diagram of the unknot with one negative crossing has
one circle at the 0-smoothing and two circles at the 1-smoothing, the marked one first.  The
differential sends `1` to `1 ⊗ x`: of the two terms of `Δ 1 = 1 ⊗ x + x ⊗ 1`, the one with the
marked circle labelled `x` is zero in the quotient.  And `1 ⊗ 1` is a cycle whose class generates
the reduced homology of bidegree `(0, 0)`. -/
theorem cycleClass_kinkNeg :
    reducedDifferential ℤ Example.kinkNeg kinkNegArc (Pi.single (kinkNegGen 0) 1) =
        Pi.single (kinkNegGen 2) 1 ∧
      ∃ h₁ : (Pi.single (kinkNegGen 1) 1 : ReducedState Example.kinkNeg kinkNegArc → ℤ) ∈
          LinearMap.ker (reducedDifferential ℤ Example.kinkNeg kinkNegArc) ⊓
            reducedPiece ℤ Example.kinkNeg kinkNegArc
              (0 + nNeg Example.kinkNeg Example.kinkNegOrientation)
              (0 - nPos Example.kinkNeg Example.kinkNegOrientation +
                2 * nNeg Example.kinkNeg Example.kinkNegOrientation),
        ∀ y : reducedHomology ℤ Example.kinkNeg Example.kinkNegOrientation kinkNegArc 0 0,
          ∃ n : ℤ, y = n •
            cycleClass ℤ Example.kinkNeg Example.kinkNegOrientation kinkNegArc 0 0 ⟨_, h₁⟩ :=
  cycleClass_of_table Example.kinkNegOrientation kinkNegGen kinkNegGen_bijective
    (by decide +kernel) 0 0 (by decide +kernel)

/-! ### The Hopf link -/

/-- The marked arc of the Hopf link diagram. -/
def hopfArc : Example.hopf.Edge :=
  Example.hopf.edgeOf ((0 : Fin 2), (0 : ZMod 4))

/-- The enhanced states of the Hopf link diagram whose marked circle is labelled `1`, listed by
height. -/
def hopfGen : Fin 6 → ReducedState Example.hopf hopfArc :=
  ![⟨gen Example.hopf ![false, false] [], by decide⟩,
    ⟨gen Example.hopf ![false, false] [((0 : Fin 2), (2 : ZMod 4))], by decide⟩,
    ⟨gen Example.hopf ![false, true] [], by decide⟩,
    ⟨gen Example.hopf ![true, false] [], by decide⟩,
    ⟨gen Example.hopf ![true, true] [], by decide⟩,
    ⟨gen Example.hopf ![true, true] [((0 : Fin 2), (1 : ZMod 4))], by decide⟩]

/-- The differential of the reduced complex of the Hopf link diagram along the list `hopfGen`: the
`i`-th entry lists the non-zero coefficients of the differential of the `i`-th state. -/
def hopfRows : Fin 6 → List (Fin 6 × ℤ) :=
  ![[(2, 1), (3, 1)], [], [(5, 1)], [(5, -1)], [], []]

/-- Cycles of the reduced complex of the Hopf link diagram whose classes form a basis of its
homology, by their non-zero coefficients along `hopfGen`. -/
def hopfCycles : Fin 2 → List (Fin 6 × ℤ) :=
  ![[(4, 1)], [(1, 1)]]

/-- Functionals on the chains of the reduced complex of the Hopf link diagram which vanish on
boundaries and are dual to `hopfCycles`: the `i`-th entry lists their non-zero values at the `i`-th
state. -/
def hopfDual : Fin 6 → List (Fin 2 × ℤ) :=
  ![[], [(1, 1)], [], [], [(0, 1)], []]

/-- A contraction of the reduced complex of the Hopf link diagram onto the span of `hopfCycles`:
the homotopy applied before the differential. -/
def hopfHomotopy : Fin 6 → List (Fin 6 × ℤ) :=
  ![[], [], [], [(0, 1)], [], [(2, 1)]]

/-- A contraction of the reduced complex of the Hopf link diagram onto the span of `hopfCycles`:
the homotopy applied after the differential. -/
def hopfHomotopy' : Fin 6 → List (Fin 6 × ℤ) :=
  ![[], [], [(0, 1)], [], [], [(2, 1)]]

set_option maxRecDepth 100000 in
/-- The Hopf link diagram has 6 enhanced states whose marked circle is labelled `1`. -/
theorem card_reducedState_hopf :
    Fintype.card (ReducedState Example.hopf hopfArc) = 6 := by
  decide +kernel

/-- The bidegrees of the cycles `hopfCycles` in the reduced homology of the Hopf link with two
positive crossings. -/
def hopfDegree : Fin 2 → ℤ × ℤ :=
  ![(2, 5), (0, 1)]

set_option maxRecDepth 100000 in
/-- Value. The reduced Khovanov homology of the Hopf link with two positive crossings is
`q + t²q⁵`: free of rank one in the bidegrees `(0, 1)` and `(2, 5)` and zero elsewhere, over every
ring. -/
theorem reducedHomology_hopf (R : Type*) [CommRing R] (i j : ℤ) :
    Nonempty (reducedHomology R Example.hopf Example.hopfOrientation hopfArc i j ≃ₗ[R]
      ({a : Fin 2 // hopfDegree a = (i, j)} → R)) :=
  reducedHomology_of_table R (by decide) _ _ hopfGen (by decide +kernel) card_reducedState_hopf
    hopfRows (by decide +kernel) hopfCycles hopfDual hopfHomotopy hopfHomotopy'
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hopfDegree
    (by decide +kernel) i j

/-- The bidegrees of the cycles `hopfCycles` in the reduced homology of the Hopf link with two
negative crossings. -/
def hopfNegDegree : Fin 2 → ℤ × ℤ :=
  ![(0, -1), (-2, -5)]

set_option maxRecDepth 100000 in
/-- Value. Reversing one component of the Hopf link makes both crossings negative, and the
reduced Khovanov homology becomes `q⁻¹ + t⁻²q⁻⁵`: free of rank one in the bidegrees `(0, -1)`
and `(-2, -5)` and zero elsewhere.  The complex is the same; only the shifts change. -/
theorem reducedHomology_hopfNeg (R : Type*) [CommRing R] (i j : ℤ) :
    Nonempty (reducedHomology R Example.hopf Example.hopfOrientationNeg hopfArc i j ≃ₗ[R]
      ({a : Fin 2 // hopfNegDegree a = (i, j)} → R)) :=
  reducedHomology_of_table R (by decide) _ _ hopfGen (by decide +kernel) card_reducedState_hopf
    hopfRows (by decide +kernel) hopfCycles hopfDual hopfHomotopy hopfHomotopy'
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hopfNegDegree
    (by decide +kernel) i j

/-! ### The Hopf link marked on its other component -/

/-- The marked arc of the Hopf link diagram marked on its other component. -/
def hopfOtherArc : Example.hopf.Edge :=
  Example.hopf.edgeOf ((0 : Fin 2), (1 : ZMod 4))

/-- The enhanced states of the Hopf link diagram marked on its other component whose marked circle
is labelled `1`, listed by height. -/
def hopfOtherGen : Fin 6 → ReducedState Example.hopf hopfOtherArc :=
  ![⟨gen Example.hopf ![false, false] [], by decide⟩,
    ⟨gen Example.hopf ![false, false] [((0 : Fin 2), (2 : ZMod 4))], by decide⟩,
    ⟨gen Example.hopf ![false, true] [], by decide⟩,
    ⟨gen Example.hopf ![true, false] [], by decide⟩,
    ⟨gen Example.hopf ![true, true] [], by decide⟩,
    ⟨gen Example.hopf ![true, true] [((0 : Fin 2), (0 : ZMod 4))], by decide⟩]

/-- The differential of the reduced complex of the Hopf link diagram marked on its other component
along the list `hopfOtherGen`: the `i`-th entry lists the non-zero coefficients of the differential
of the `i`-th state. -/
def hopfOtherRows : Fin 6 → List (Fin 6 × ℤ) :=
  ![[(2, 1), (3, 1)], [], [(5, 1)], [(5, -1)], [], []]

/-- Cycles of the reduced complex of the Hopf link diagram marked on its other component whose
classes form a basis of its homology, by their non-zero coefficients along `hopfOtherGen`. -/
def hopfOtherCycles : Fin 2 → List (Fin 6 × ℤ) :=
  ![[(4, 1)], [(1, 1)]]

/-- Functionals on the chains of the reduced complex of the Hopf link diagram marked on its other
component which vanish on boundaries and are dual to `hopfOtherCycles`: the `i`-th entry lists
their non-zero values at the `i`-th state. -/
def hopfOtherDual : Fin 6 → List (Fin 2 × ℤ) :=
  ![[], [(1, 1)], [], [], [(0, 1)], []]

/-- A contraction of the reduced complex of the Hopf link diagram marked on its other component
onto the span of `hopfOtherCycles`: the homotopy applied before the differential. -/
def hopfOtherHomotopy : Fin 6 → List (Fin 6 × ℤ) :=
  ![[], [], [], [(0, 1)], [], [(2, 1)]]

/-- A contraction of the reduced complex of the Hopf link diagram marked on its other component
onto the span of `hopfOtherCycles`: the homotopy applied after the differential. -/
def hopfOtherHomotopy' : Fin 6 → List (Fin 6 × ℤ) :=
  ![[], [], [(0, 1)], [], [], [(2, 1)]]

set_option maxRecDepth 100000 in
/-- The Hopf link diagram marked on its other component has 6 enhanced states whose marked circle
is labelled `1`. -/
theorem card_reducedState_hopfOther :
    Fintype.card (ReducedState Example.hopf hopfOtherArc) = 6 := by
  decide +kernel

/-- The bidegrees of the cycles `hopfOtherCycles` in the reduced homology of the Hopf link marked on
its other component. -/
def hopfOtherDegree : Fin 2 → ℤ × ℤ :=
  ![(2, 5), (0, 1)]

set_option maxRecDepth 100000 in
/-- Value. The reduced Khovanov homology of the Hopf link marked on its other component is
`q + t²q⁵` as well. -/
theorem reducedHomology_hopfOther (R : Type*) [CommRing R] (i j : ℤ) :
    Nonempty (reducedHomology R Example.hopf Example.hopfOrientation hopfOtherArc i j ≃ₗ[R]
      ({a : Fin 2 // hopfOtherDegree a = (i, j)} → R)) :=
  reducedHomology_of_table R (by decide) _ _ hopfOtherGen (by decide +kernel)
    card_reducedState_hopfOther hopfOtherRows (by decide +kernel) hopfOtherCycles hopfOtherDual
    hopfOtherHomotopy hopfOtherHomotopy' (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hopfOtherDegree (by decide +kernel) i j

set_option maxRecDepth 100000 in
/-- The two marked arcs `hopfArc` and `hopfOtherArc` of the Hopf link diagram, the arcs at the
ends `0` and `1` of its first crossing, lie on different components of the link. -/
theorem componentOf_hopfArc_ne :
    Example.hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) ≠
      Example.hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)) := by
  decide +kernel


/-- The reduced Khovanov homology of the Hopf link does not depend on the component that carries
the marked point, in any bidegree and over any ring. -/
theorem reducedHomology_hopf_marked (R : Type*) [CommRing R] (i j : ℤ) :
    Nonempty (reducedHomology R Example.hopf Example.hopfOrientation hopfArc i j ≃ₗ[R]
      reducedHomology R Example.hopf Example.hopfOrientation hopfOtherArc i j) := by
  obtain ⟨e⟩ := reducedHomology_hopf R i j
  obtain ⟨e'⟩ := reducedHomology_hopfOther R i j
  exact ⟨e.trans e'.symm⟩

/-! ### The trefoils -/

/-- The marked arc of the left-handed trefoil diagram. -/
def trefoilLeftArc : Example.trefoilLeft.Edge :=
  Example.trefoilLeft.edgeOf ((0 : Fin 3), (0 : ZMod 4))

/-- The enhanced states of the left-handed trefoil diagram whose marked circle is labelled `1`,
listed by height. -/
def trefoilLeftGen : Fin 15 → ReducedState Example.trefoilLeft trefoilLeftArc :=
  ![⟨gen Example.trefoilLeft ![false, false, false] [], by decide⟩,
    ⟨gen Example.trefoilLeft ![false, false, false] [((1 : Fin 3), (0 : ZMod 4))], by decide⟩,
    ⟨gen Example.trefoilLeft ![false, false, false] [((0 : Fin 3), (2 : ZMod 4))], by decide⟩,
    ⟨gen Example.trefoilLeft ![false, false, false] [((0 : Fin 3), (2 : ZMod 4)),
      ((1 : Fin 3), (0 : ZMod 4))], by decide⟩,
    ⟨gen Example.trefoilLeft ![false, false, true] [], by decide⟩,
    ⟨gen Example.trefoilLeft ![false, false, true] [((0 : Fin 3), (2 : ZMod 4))], by decide⟩,
    ⟨gen Example.trefoilLeft ![false, true, false] [], by decide⟩,
    ⟨gen Example.trefoilLeft ![false, true, false] [((0 : Fin 3), (2 : ZMod 4))], by decide⟩,
    ⟨gen Example.trefoilLeft ![true, false, false] [], by decide⟩,
    ⟨gen Example.trefoilLeft ![true, false, false] [((1 : Fin 3), (0 : ZMod 4))], by decide⟩,
    ⟨gen Example.trefoilLeft ![false, true, true] [], by decide⟩,
    ⟨gen Example.trefoilLeft ![true, false, true] [], by decide⟩,
    ⟨gen Example.trefoilLeft ![true, true, false] [], by decide⟩,
    ⟨gen Example.trefoilLeft ![true, true, true] [], by decide⟩,
    ⟨gen Example.trefoilLeft ![true, true, true] [((0 : Fin 3), (1 : ZMod 4))], by decide⟩]

/-- The differential of the reduced complex of the left-handed trefoil diagram along the list
`trefoilLeftGen`: the `i`-th entry lists the non-zero coefficients of the differential of the
`i`-th state. -/
def trefoilLeftRows : Fin 15 → List (Fin 15 × ℤ) :=
  ![[(4, 1), (6, 1), (8, 1)], [(5, 1), (9, 1)], [(5, 1), (7, 1)], [], [(10, 1), (11, 1)], [],
    [(10, -1), (12, 1)], [], [(11, -1), (12, -1)], [], [(14, 1)], [(14, -1)], [(14, 1)], [], []]

/-- Cycles of the reduced complex of the left-handed trefoil diagram whose classes form a basis of
its homology, by their non-zero coefficients along `trefoilLeftGen`. -/
def trefoilLeftCycles : Fin 3 → List (Fin 15 × ℤ) :=
  ![[(5, 1)], [(13, 1)], [(3, 1)]]

/-- Functionals on the chains of the reduced complex of the left-handed trefoil diagram which
vanish on boundaries and are dual to `trefoilLeftCycles`: the `i`-th entry lists their non-zero
values at the `i`-th state. -/
def trefoilLeftDual : Fin 15 → List (Fin 3 × ℤ) :=
  ![[], [], [], [(2, 1)], [], [(0, 1)], [], [(0, -1)], [], [(0, -1)], [], [], [], [(1, 1)], []]

/-- A contraction of the reduced complex of the left-handed trefoil diagram onto the span of
`trefoilLeftCycles`: the homotopy applied before the differential. -/
def trefoilLeftHomotopy : Fin 15 → List (Fin 15 × ℤ) :=
  ![[], [], [], [], [], [], [], [(2, 1)], [(0, 1)], [(1, 1)], [], [(4, 1)], [(6, 1)], [],
    [(10, 1)]]

/-- A contraction of the reduced complex of the left-handed trefoil diagram onto the span of
`trefoilLeftCycles`: the homotopy applied after the differential. -/
def trefoilLeftHomotopy' : Fin 15 → List (Fin 15 × ℤ) :=
  ![[], [], [], [], [(0, 1)], [(1, 1)], [], [(1, -1), (2, 1)], [], [], [(6, -1)], [(4, 1), (6, 1)],
    [], [], [(10, 1)]]

set_option maxRecDepth 100000 in
/-- The left-handed trefoil diagram has 15 enhanced states whose marked circle is labelled `1`. -/
theorem card_reducedState_trefoilLeft :
    Fintype.card (ReducedState Example.trefoilLeft trefoilLeftArc) = 15 := by
  decide +kernel

/-- The bidegrees of the cycles `trefoilLeftCycles` in the reduced homology of the left-handed
trefoil. -/
def trefoilLeftDegree : Fin 3 → ℤ × ℤ :=
  ![(-2, -6), (0, -2), (-3, -8)]

set_option maxRecDepth 100000 in
/-- Value. The reduced Khovanov homology of the left-handed trefoil is
`q⁻² + t⁻²q⁻⁶ + t⁻³q⁻⁸`: free of rank one in the bidegrees `(0, -2)`, `(-2, -6)` and `(-3, -8)`
and zero elsewhere, over every ring. -/
theorem reducedHomology_trefoilLeft (R : Type*) [CommRing R] (i j : ℤ) :
    Nonempty (reducedHomology R Example.trefoilLeft Example.trefoilLeftOrientation
        trefoilLeftArc i j ≃ₗ[R]
      ({a : Fin 3 // trefoilLeftDegree a = (i, j)} → R)) :=
  reducedHomology_of_table R (by decide) _ _ trefoilLeftGen (by decide +kernel)
    card_reducedState_trefoilLeft trefoilLeftRows (by decide +kernel) trefoilLeftCycles
    trefoilLeftDual trefoilLeftHomotopy trefoilLeftHomotopy' (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) trefoilLeftDegree (by decide +kernel) i j

/-- The marked arc of the right-handed trefoil diagram. -/
def trefoilRightArc : Example.trefoilRight.Edge :=
  Example.trefoilRight.edgeOf ((0 : Fin 3), (0 : ZMod 4))

/-- The enhanced states of the right-handed trefoil diagram whose marked circle is labelled `1`,
listed by height. -/
def trefoilRightGen : Fin 15 → ReducedState Example.trefoilRight trefoilRightArc :=
  ![⟨gen Example.trefoilRight ![false, false, false] [], by decide⟩,
    ⟨gen Example.trefoilRight ![false, false, false] [((0 : Fin 3), (1 : ZMod 4))], by decide⟩,
    ⟨gen Example.trefoilRight ![false, false, true] [], by decide⟩,
    ⟨gen Example.trefoilRight ![false, true, false] [], by decide⟩,
    ⟨gen Example.trefoilRight ![true, false, false] [], by decide⟩,
    ⟨gen Example.trefoilRight ![false, true, true] [], by decide⟩,
    ⟨gen Example.trefoilRight ![false, true, true] [((1 : Fin 3), (0 : ZMod 4))], by decide⟩,
    ⟨gen Example.trefoilRight ![true, false, true] [], by decide⟩,
    ⟨gen Example.trefoilRight ![true, false, true] [((0 : Fin 3), (2 : ZMod 4))], by decide⟩,
    ⟨gen Example.trefoilRight ![true, true, false] [], by decide⟩,
    ⟨gen Example.trefoilRight ![true, true, false] [((0 : Fin 3), (2 : ZMod 4))], by decide⟩,
    ⟨gen Example.trefoilRight ![true, true, true] [], by decide⟩,
    ⟨gen Example.trefoilRight ![true, true, true] [((1 : Fin 3), (0 : ZMod 4))], by decide⟩,
    ⟨gen Example.trefoilRight ![true, true, true] [((0 : Fin 3), (2 : ZMod 4))], by decide⟩,
    ⟨gen Example.trefoilRight ![true, true, true] [((0 : Fin 3), (2 : ZMod 4)),
      ((1 : Fin 3), (0 : ZMod 4))], by decide⟩]

/-- The differential of the reduced complex of the right-handed trefoil diagram along the list
`trefoilRightGen`: the `i`-th entry lists the non-zero coefficients of the differential of the
`i`-th state. -/
def trefoilRightRows : Fin 15 → List (Fin 15 × ℤ) :=
  ![[(2, 1), (3, 1), (4, 1)], [], [(6, 1), (8, 1)], [(6, -1), (10, 1)], [(8, -1), (10, -1)],
    [(13, 1)], [(14, 1)], [(12, -1)], [(14, -1)], [(12, 1), (13, 1)], [(14, 1)], [], [], [], []]

/-- Cycles of the reduced complex of the right-handed trefoil diagram whose classes form a basis of
its homology, by their non-zero coefficients along `trefoilRightGen`. -/
def trefoilRightCycles : Fin 3 → List (Fin 15 × ℤ) :=
  ![[(5, -1), (7, 1), (9, 1)], [(1, 1)], [(11, 1)]]

/-- Functionals on the chains of the reduced complex of the right-handed trefoil diagram which
vanish on boundaries and are dual to `trefoilRightCycles`: the `i`-th entry lists their non-zero
values at the `i`-th state. -/
def trefoilRightDual : Fin 15 → List (Fin 3 × ℤ) :=
  ![[], [(1, 1)], [], [], [], [], [], [], [], [(0, 1)], [], [(2, 1)], [], [], []]

/-- A contraction of the reduced complex of the right-handed trefoil diagram onto the span of
`trefoilRightCycles`: the homotopy applied before the differential. -/
def trefoilRightHomotopy : Fin 15 → List (Fin 15 × ℤ) :=
  ![[], [], [], [], [(0, 1)], [], [], [], [(2, 1)], [], [(3, 1)], [], [(7, -1)], [(5, 1)],
    [(6, 1)]]

/-- A contraction of the reduced complex of the right-handed trefoil diagram onto the span of
`trefoilRightCycles`: the homotopy applied after the differential. -/
def trefoilRightHomotopy' : Fin 15 → List (Fin 15 × ℤ) :=
  ![[], [], [(0, 1)], [], [], [], [(3, -1)], [], [(2, 1), (3, 1)], [], [], [], [(7, -1)], [(5, 1)],
    [(6, 1)]]

set_option maxRecDepth 100000 in
/-- The right-handed trefoil diagram has 15 enhanced states whose marked circle is labelled `1`. -/
theorem card_reducedState_trefoilRight :
    Fintype.card (ReducedState Example.trefoilRight trefoilRightArc) = 15 := by
  decide +kernel

/-- The bidegrees of the cycles `trefoilRightCycles` in the reduced homology of the right-handed
trefoil. -/
def trefoilRightDegree : Fin 3 → ℤ × ℤ :=
  ![(2, 6), (0, 2), (3, 8)]

set_option maxRecDepth 100000 in
/-- Value. The reduced Khovanov homology of the right-handed trefoil is `q² + t²q⁶ + t³q⁸`:
free of rank one in the bidegrees `(0, 2)`, `(2, 6)` and `(3, 8)` and zero elsewhere, over every
ring. -/
theorem reducedHomology_trefoilRight (R : Type*) [CommRing R] (i j : ℤ) :
    Nonempty (reducedHomology R Example.trefoilRight Example.trefoilRightOrientation
        trefoilRightArc i j ≃ₗ[R]
      ({a : Fin 3 // trefoilRightDegree a = (i, j)} → R)) :=
  reducedHomology_of_table R (by decide) _ _ trefoilRightGen (by decide +kernel)
    card_reducedState_trefoilRight trefoilRightRows (by decide +kernel) trefoilRightCycles
    trefoilRightDual trefoilRightHomotopy trefoilRightHomotopy' (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) trefoilRightDegree
    (by decide +kernel) i j

/-! ### The position of the marked point -/

/-- The half turn of the code of the trefoil that fixes the first crossing and exchanges the two
others is a symmetry of the diagram. -/
theorem isIsoVia_trefoilRight :
    Example.trefoilRight.IsIsoVia Example.trefoilRight
      (show Fin 3 ≃ Fin 3 from Equiv.swap 1 2) fun _ => 2 := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

/-- The rotation of the code of the trefoil that sends each crossing to the next one is a
symmetry of the diagram. -/
theorem isIsoVia_trefoilRight_rotate :
    Example.trefoilRight.IsIsoVia Example.trefoilRight
      (show Fin 3 ≃ Fin 3 from finRotate 3) fun _ => 0 := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

set_option maxRecDepth 100000 in
/-- The right-handed trefoil diagram has one component. -/
theorem numComponents_trefoilRight : Example.trefoilRight.numComponentsB = 1 := by
  decide +kernel

/-- A symmetry of the diagram of the right-handed trefoil carries the marked arc to a marked arc
with the same reduced Khovanov homology. -/
theorem reducedHomology_trefoilRight_edgeMap (R : Type*) [CommRing R]
    {e : Example.trefoilRight.Crossing ≃ Example.trefoilRight.Crossing}
    {r : Example.trefoilRight.Crossing → ZMod 4}
    (h : Example.trefoilRight.IsIsoVia Example.trefoilRight e r) (p : Example.trefoilRight.Edge)
    (i j : ℤ) :
    Nonempty (reducedHomology R Example.trefoilRight Example.trefoilRightOrientation
        (h.edgeMap p) i j ≃ₗ[R]
      reducedHomology R Example.trefoilRight Example.trefoilRightOrientation p i j) := by
  obtain ⟨e₁⟩ := reducedHomology_relabel R h (by decide) Example.trefoilRightOrientation p i j
  obtain ⟨e₂⟩ := reducedHomology_orientation R Example.trefoilRight numComponents_trefoilRight
    (h.mapOrientation Example.trefoilRightOrientation) Example.trefoilRightOrientation
    (h.edgeMap p) i j
  exact ⟨e₂.symm.trans e₁⟩

set_option maxRecDepth 100000 in
/-- Every arc of the trefoil diagram is the image of the arc `trefoilRightArc` under a symmetry of
the diagram: a rotation, or the half turn followed by a rotation. -/
theorem trefoilRight_arcs (p : Example.trefoilRight.Edge) :
    p = trefoilRightArc ∨ p = isIsoVia_trefoilRight_rotate.edgeMap trefoilRightArc ∨
      p = isIsoVia_trefoilRight_rotate.edgeMap
        (isIsoVia_trefoilRight_rotate.edgeMap trefoilRightArc) ∨
      p = isIsoVia_trefoilRight.edgeMap trefoilRightArc ∨
      p = isIsoVia_trefoilRight_rotate.edgeMap (isIsoVia_trefoilRight.edgeMap trefoilRightArc) ∨
      p = isIsoVia_trefoilRight_rotate.edgeMap (isIsoVia_trefoilRight_rotate.edgeMap
        (isIsoVia_trefoilRight.edgeMap trefoilRightArc)) := by
  revert p
  decide +kernel

/-- The position of the marked point on the knot does not matter: the reduced Khovanov homology of
the right-handed trefoil is the same for every marked arc, in every bidegree and over every
ring. -/
theorem reducedHomology_trefoilRight_arc (R : Type*) [CommRing R]
    (p : Example.trefoilRight.Edge) (i j : ℤ) :
    Nonempty (reducedHomology R Example.trefoilRight Example.trefoilRightOrientation p i j ≃ₗ[R]
      reducedHomology R Example.trefoilRight Example.trefoilRightOrientation
        trefoilRightArc i j) := by
  obtain ⟨a⟩ := reducedHomology_trefoilRight_edgeMap R isIsoVia_trefoilRight trefoilRightArc i j
  have hρ := fun q => reducedHomology_trefoilRight_edgeMap R isIsoVia_trefoilRight_rotate q i j
  rcases trefoilRight_arcs p with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨LinearEquiv.refl _ _⟩
  · exact hρ _
  · obtain ⟨b⟩ := hρ (isIsoVia_trefoilRight_rotate.edgeMap trefoilRightArc)
    obtain ⟨c⟩ := hρ trefoilRightArc
    exact ⟨b.trans c⟩
  · exact ⟨a⟩
  · obtain ⟨b⟩ := hρ (isIsoVia_trefoilRight.edgeMap trefoilRightArc)
    exact ⟨b.trans a⟩
  · obtain ⟨b⟩ := hρ (isIsoVia_trefoilRight_rotate.edgeMap
      (isIsoVia_trefoilRight.edgeMap trefoilRightArc))
    obtain ⟨c⟩ := hρ (isIsoVia_trefoilRight.edgeMap trefoilRightArc)
    exact ⟨b.trans (c.trans a)⟩

/-! ### The marked component -/

/-- **Modulo 2 the marked point does not matter.**  For a planar diagram and a commutative ring
in which `2 = 0`, the reduced Khovanov homology is the same module for any two marked arcs, on
one component or on two, in every bidegree.  Over the integers it depends on the marked
component: see `not_nonempty_reducedHomology_trefoilRightCircle_addEquiv`. -/
theorem reducedHomology_marked (R : Type*) [CommRing R] (h2 : (2 : R) = 0) {D : PD}
    (hD : D.IsPlanar) (o : D.Orientation) (p q : D.Edge) (i j : ℤ) :
    Nonempty (reducedHomology R D o p i j ≃ₗ[R] reducedHomology R D o q i j) :=
  nonempty_subquotient_marked_linearEquiv_of_two_eq_zero h2 hD p q
    (reducedDifferential R D p) (fun _ _ => rfl) (reducedDifferential R D q) (fun _ _ => rfl)
    _ _ _ (reducedPiece R D p _ _) (reducedPiece R D p _ _) (reducedPiece R D q _ _)
    (reducedPiece R D q _ _) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl)

/-- With coefficients in `ℤ / 2` the reduced Khovanov homology of a planar diagram does not
depend on the marked arc, in any bidegree. -/
theorem reducedHomology_marked_zmod_two {D : PD} (hD : D.IsPlanar) (o : D.Orientation)
    (p q : D.Edge) (i j : ℤ) :
    Nonempty (reducedHomology (ZMod 2) D o p i j ≃ₗ[ZMod 2] reducedHomology (ZMod 2) D o q i j) :=
  reducedHomology_marked (ZMod 2) (by decide) hD o p q i j

/-- The enhanced state of `D` with the state `s` in which the circles through the darts of the
list `l` and the components without crossings of the list `m` are labelled `x`, and all other
circles are labelled `1`. -/
def genLoop (D : PD) (s : D.State) (l : List D.Dart) (m : List (Fin D.loops)) : EnhancedState D :=
  ⟨s, fun C => (l.any fun d => C == D.dartCircle s d) || m.any fun i => C == D.loopCircle s i⟩

/-- **Torsion from a table.**  Let `g` list the enhanced states of a diagram whose marked circle is
labelled `1`, and let `T` be the table of the reduced differential along the list.  If for every
state `a` of height `i + n₋` and degree `j - n₊ + 2 n₋` the row `W a` is a combination of states
one step lower, of the same degree, whose differential is `n` times the state `a`, then `n` kills
the reduced homology of bidegree `(i, j)`. -/
theorem smul_reducedHomology_of_table (R : Type*) [CommRing R] {D : PD} (o : D.Orientation)
    (p : D.Edge) {N : ℕ} (g : Fin N → ReducedState D p) (hg : Function.Injective g)
    (hN : Fintype.card (ReducedState D p) = N) (T : Fin N → List (Fin N × ℤ))
    (hT : ∀ a b, reducedIncidence D p (g a) (g b) = HomologyCertificate.rowEntry (T a) b)
    (n : ℤ) (W : Fin N → List (Fin N × ℤ)) (i j : ℤ)
    (hW : ∀ a, stateDegree (g a) = (i + nNeg D o, j - nPos D o + 2 * nNeg D o) →
      (∀ b, HomologyCertificate.rowMul (W a) T b = if a = b then n else 0) ∧
        ∀ m, HomologyCertificate.rowEntry (W a) m ≠ 0 →
          stateDegree (g m) = (i + nNeg D o - 1, j - nPos D o + 2 * nNeg D o))
    (x : reducedHomology R D o p i j) : (n : R) • x = 0 := by
  classical
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2 ⟨hg, by rw [hN, Fintype.card_fin]⟩
  let e : Fin N ≃ ReducedState D p := Equiv.ofBijective g hbij
  have he : ∀ a, e a = g a := fun _ => rfl
  obtain ⟨z, rfl⟩ := cycleClass_surjective R D o p i j x
  rw [← map_smul, cycleClass_eq_zero_iff]
  have hz : ∀ a, z.1 (g a) ≠ 0 →
      stateDegree (g a) = (i + nNeg D o, j - nPos D o + 2 * nNeg D o) := fun a ha =>
    (mem_reducedPiece_iff R D p _ _ z.1).1 z.2.2 (g a) ha
  refine ⟨fun u => ∑ a, z.1 (g a) * ((HomologyCertificate.rowEntry (W a) (e.symm u) : ℤ) : R),
    (mem_reducedPiece_iff R D p _ _ _).2 fun u hu => ?_, funext fun t => ?_⟩
  · obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    have h1 : z.1 (g a) ≠ 0 := left_ne_zero_of_mul ha
    have h2 : HomologyCertificate.rowEntry (W a) (e.symm u) ≠ 0 := fun h =>
      right_ne_zero_of_mul ha (by rw [h, Int.cast_zero])
    have h3 := ((hW a (hz a h1)).2 (e.symm u) h2)
    rwa [← he, Equiv.apply_symm_apply] at h3
  · obtain ⟨b, rfl⟩ := hbij.2 t
    rw [reducedDifferential_apply, ← hbij.sum_comp]
    have h1 : ∀ m, (∑ a, z.1 (g a) *
        ((HomologyCertificate.rowEntry (W a) (e.symm (g m)) : ℤ) : R)) *
          ((reducedIncidence D p (g m) (g b) : ℤ) : R) =
        ∑ a, z.1 (g a) * ((HomologyCertificate.rowEntry (W a) m *
          HomologyCertificate.rowEntry (T m) b : ℤ) : R) := fun m => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← he m, Equiv.symm_apply_apply, he, hT, Int.cast_mul, mul_assoc]
    rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_comm]
    have h2 : ∀ a, ∑ m, z.1 (g a) * ((HomologyCertificate.rowEntry (W a) m *
        HomologyCertificate.rowEntry (T m) b : ℤ) : R) =
        if a = b then z.1 (g a) * (n : R) else 0 := fun a => by
      rw [← Finset.mul_sum, ← Int.cast_sum,
        HomologyCertificate.sum_rowEntry_mul (W a) fun k => HomologyCertificate.rowEntry (T k) b]
      by_cases h0 : z.1 (g a) = 0
      · rw [h0, zero_mul, zero_mul, ite_self]
      · have h3 := (hW a (hz a h0)).1 b
        rw [show (List.map (fun e : Fin N × ℤ => e.2 * HomologyCertificate.rowEntry (T e.1) b)
          (W a)).sum = HomologyCertificate.rowMul (W a) T b from rfl, h3]
        split_ifs <;> simp
    rw [Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_ite_eq' Finset.univ b,
      if_pos (Finset.mem_univ b)]
    show z.1 (g b) * (n : R) = (n : R) * z.1 (g b)
    exact mul_comm _ _

/-- The standard diagram of the right-handed trefoil beside a round circle: a diagram of the split
link of the trefoil and the unknot. -/
def trefoilRightCircle : PD :=
  { Example.trefoilRight with loops := 1 }

/-- An orientation of the diagram of the trefoil beside a circle. -/
def trefoilRightCircleOrientation : trefoilRightCircle.Orientation :=
  ⟨Example.trefoilRightOrientation.out, Example.trefoilRightOrientation.out_edge,
    Example.trefoilRightOrientation.out_opp, fun _ => false⟩

/-- An arc of the trefoil in the diagram of the trefoil beside a circle. -/
def trefoilRightCircleArc : trefoilRightCircle.Edge :=
  trefoilRightCircle.edgeOf ((0 : Fin 3), (0 : ZMod 4))

/-- The enhanced states of the trefoil beside a circle whose marked circle, on the trefoil, is
labelled `1`: the states of `trefoilRightGen`, each with the circle labelled `1` and then `x`. -/
def trefoilRightCircleGen : Fin 30 → ReducedState trefoilRightCircle trefoilRightCircleArc :=
  ![⟨genLoop trefoilRightCircle ![false, false, false] [] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, false, false] [] [⟨0, by decide⟩], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, false, false] [((0 : Fin 3), (1 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, false, false]
      [((0 : Fin 3), (1 : ZMod 4))] [⟨0, by decide⟩], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, false, true] [] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, false, true] [] [⟨0, by decide⟩], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, true, false] [] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, true, false] [] [⟨0, by decide⟩], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, false, false] [] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, false, false] [] [⟨0, by decide⟩], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, true, true] [] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, true, true] [] [⟨0, by decide⟩], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, true, true] [((1 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, true, true]
      [((1 : Fin 3), (0 : ZMod 4))] [⟨0, by decide⟩], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, false, true] [] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, false, true] [] [⟨0, by decide⟩], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, false, true] [((0 : Fin 3), (2 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, false, true]
      [((0 : Fin 3), (2 : ZMod 4))] [⟨0, by decide⟩], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, false] [] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, false] [] [⟨0, by decide⟩], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, false] [((0 : Fin 3), (2 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, false]
      [((0 : Fin 3), (2 : ZMod 4))] [⟨0, by decide⟩], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, true] [] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, true] [] [⟨0, by decide⟩], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, true] [((1 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, true]
      [((1 : Fin 3), (0 : ZMod 4))] [⟨0, by decide⟩], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, true] [((0 : Fin 3), (2 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, true]
      [((0 : Fin 3), (2 : ZMod 4))] [⟨0, by decide⟩], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, true]
      [((0 : Fin 3), (2 : ZMod 4)), ((1 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, true]
      [((0 : Fin 3), (2 : ZMod 4)), ((1 : Fin 3), (0 : ZMod 4))] [⟨0, by decide⟩], by decide⟩]

/-- The differential of the reduced complex of the trefoil beside a circle, marked on the trefoil,
along the list `trefoilRightCircleGen`. -/
def trefoilRightCircleRows : Fin 30 → List (Fin 30 × ℤ) :=
  ![[(4, 1), (6, 1), (8, 1)], [(5, 1), (7, 1), (9, 1)], [], [], [(12, 1), (16, 1)],
    [(13, 1), (17, 1)], [(12, -1), (20, 1)], [(13, -1), (21, 1)], [(16, -1), (20, -1)],
    [(17, -1), (21, -1)], [(26, 1)], [(27, 1)], [(28, 1)], [(29, 1)], [(24, -1)], [(25, -1)],
    [(28, -1)], [(29, -1)], [(24, 1), (26, 1)], [(25, 1), (27, 1)], [(28, 1)], [(29, 1)], [], [],
    [], [], [], [], [], []]

/-- Cycles of the reduced complex of the trefoil beside a circle, marked on the trefoil, whose
classes form a basis of its homology. -/
def trefoilRightCircleCycles : Fin 6 → List (Fin 30 × ℤ) :=
  ![[(10, -1), (14, 1), (18, 1)], [(11, -1), (15, 1), (19, 1)], [(2, 1)], [(3, 1)], [(22, 1)],
    [(23, 1)]]

/-- Functionals on the chains of the reduced complex of the trefoil beside a circle, marked on the
trefoil, which vanish on boundaries and are dual to `trefoilRightCircleCycles`. -/
def trefoilRightCircleDual : Fin 30 → List (Fin 6 × ℤ) :=
  ![[], [], [(2, 1)], [(3, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(0, 1)],
    [(1, 1)], [], [], [(4, 1)], [(5, 1)], [], [], [], [], [], []]

/-- A contraction of the reduced complex of the trefoil beside a circle, marked on the trefoil,
onto the span of `trefoilRightCircleCycles`: the homotopy applied before the differential. -/
def trefoilRightCircleHomotopy : Fin 30 → List (Fin 30 × ℤ) :=
  ![[], [], [], [], [], [], [], [], [(0, 1)], [(1, 1)], [], [], [], [], [], [], [(4, 1)], [(5, 1)],
    [], [], [(6, 1)], [(7, 1)], [], [], [(14, -1)], [(15, -1)], [(10, 1)], [(11, 1)], [(12, 1)],
    [(13, 1)]]

/-- A contraction of the reduced complex of the trefoil beside a circle, marked on the trefoil,
onto the span of `trefoilRightCircleCycles`: the homotopy applied after the differential. -/
def trefoilRightCircleHomotopy' : Fin 30 → List (Fin 30 × ℤ) :=
  ![[], [], [], [], [(0, 1)], [(1, 1)], [], [], [], [], [], [], [(6, -1)], [(7, -1)], [], [],
    [(4, 1), (6, 1)], [(5, 1), (7, 1)], [], [], [], [], [], [], [(14, -1)], [(15, -1)], [(10, 1)],
    [(11, 1)], [(12, 1)], [(13, 1)]]

set_option maxRecDepth 100000 in
/-- The trefoil beside a circle has 30 enhanced states in which a circle through the trefoil is
labelled `1`. -/
theorem card_reducedState_trefoilRightCircle :
    Fintype.card (ReducedState trefoilRightCircle trefoilRightCircleArc) = 30 := by
  decide +kernel

/-- The bidegrees of the cycles `trefoilRightCircleCycles`. -/
def trefoilRightCircleDegree : Fin 6 → ℤ × ℤ :=
  ![(2, 7), (2, 5), (0, 3), (0, 1), (3, 9), (3, 7)]

set_option maxRecDepth 100000 in
/-- Value. The reduced Khovanov homology of the split link of the right-handed trefoil and the
unknot, marked on the trefoil, is `(q² + t²q⁶ + t³q⁸)(q + q⁻¹)`, the reduced homology of the
trefoil tensored with the space `V` of the circle: free of rank one in the bidegrees `(0, 1)`,
`(0, 3)`, `(2, 5)`, `(2, 7)`, `(3, 7)`, `(3, 9)` and zero elsewhere, over every ring. -/
theorem reducedHomology_trefoilRightCircle (R : Type*) [CommRing R] (i j : ℤ) :
    Nonempty (reducedHomology R trefoilRightCircle trefoilRightCircleOrientation
        trefoilRightCircleArc i j ≃ₗ[R]
      ({a : Fin 6 // trefoilRightCircleDegree a = (i, j)} → R)) :=
  reducedHomology_of_table R (by decide) _ _ trefoilRightCircleGen (by decide +kernel)
    card_reducedState_trefoilRightCircle trefoilRightCircleRows (by decide +kernel)
    trefoilRightCircleCycles trefoilRightCircleDual trefoilRightCircleHomotopy
    trefoilRightCircleHomotopy' (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) trefoilRightCircleDegree (by decide +kernel) i j

/-- The arc of the diagram of the trefoil beside a circle that is the circle. -/
def trefoilRightCircleLoopArc : trefoilRightCircle.Edge :=
  loopArc trefoilRightCircle ⟨0, by decide⟩

/-- The enhanced states of the trefoil beside a circle in which the circle beside the trefoil,
now the marked one, is labelled `1`: all enhanced states of the trefoil, listed by height. -/
def trefoilRightCircleLoopGen :
    Fin 30 → ReducedState trefoilRightCircle trefoilRightCircleLoopArc :=
  ![⟨genLoop trefoilRightCircle ![false, false, false] [] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, false, false] [((0 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, false, false] [((0 : Fin 3), (1 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, false, false]
      [((0 : Fin 3), (1 : ZMod 4)), ((0 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, false, true] [] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, false, true] [((0 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, true, false] [] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, true, false] [((0 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, false, false] [] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, false, false] [((0 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, true, true] [] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, true, true] [((1 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, true, true] [((0 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![false, true, true]
      [((0 : Fin 3), (0 : ZMod 4)), ((1 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, false, true] [] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, false, true] [((0 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, false, true] [((0 : Fin 3), (2 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, false, true]
      [((0 : Fin 3), (2 : ZMod 4)), ((0 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, false] [] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, false] [((0 : Fin 3), (2 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, false] [((0 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, false]
      [((0 : Fin 3), (0 : ZMod 4)), ((0 : Fin 3), (2 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, true] [] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, true] [((1 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, true] [((0 : Fin 3), (2 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, true]
      [((0 : Fin 3), (2 : ZMod 4)), ((1 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, true] [((0 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, true]
      [((0 : Fin 3), (0 : ZMod 4)), ((1 : Fin 3), (0 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, true]
      [((0 : Fin 3), (0 : ZMod 4)), ((0 : Fin 3), (2 : ZMod 4))] [], by decide⟩,
    ⟨genLoop trefoilRightCircle ![true, true, true]
      [((0 : Fin 3), (0 : ZMod 4)), ((0 : Fin 3), (2 : ZMod 4)), ((1 : Fin 3), (0 : ZMod 4))]
      [], by decide⟩]

/-- The differential of the reduced complex of the trefoil beside a circle, marked on the circle,
along the list `trefoilRightCircleLoopGen`: the Khovanov differential of the trefoil. -/
def trefoilRightCircleLoopRows : Fin 30 → List (Fin 30 × ℤ) :=
  ![[(4, 1), (6, 1), (8, 1)], [(5, 1), (7, 1), (9, 1)], [(5, 1), (7, 1), (9, 1)], [],
    [(11, 1), (12, 1), (15, 1), (16, 1)], [(13, 1), (17, 1)],
    [(11, -1), (12, -1), (19, 1), (20, 1)], [(13, -1), (21, 1)],
    [(15, -1), (16, -1), (19, -1), (20, -1)], [(17, -1), (21, -1)], [(24, 1), (26, 1)],
    [(25, 1), (27, 1)], [(28, 1)], [(29, 1)], [(23, -1), (26, -1)], [(27, -1)],
    [(25, -1), (28, -1)], [(29, -1)], [(23, 1), (24, 1)], [(25, 1)], [(27, 1), (28, 1)], [(29, 1)],
    [], [], [], [], [], [], [], []]

/-- For each of the three states of height `3` and degree `4` of the trefoil, a chain of height
`2` whose differential is twice this state. -/
def trefoilRightCircleLoopHalf : Fin 30 → List (Fin 30 × ℤ) :=
  ![[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [(10, -1), (14, -1), (18, 1)], [(10, 1), (14, 1), (18, 1)], [], [(10, 1), (14, -1), (18, -1)],
    [], [], []]

set_option maxRecDepth 100000 in
/-- The trefoil beside a circle has 30 enhanced states in which the circle beside the trefoil is
labelled `1`. -/
theorem card_reducedState_trefoilRightCircle_loop :
    Fintype.card (ReducedState trefoilRightCircle trefoilRightCircleLoopArc) = 30 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The list `trefoilRightCircleLoopGen` has no repetition. -/
theorem trefoilRightCircleLoopGen_injective : Function.Injective trefoilRightCircleLoopGen := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The table `trefoilRightCircleLoopRows` is the reduced differential along the list
`trefoilRightCircleLoopGen`. -/
theorem reducedIncidence_trefoilRightCircleLoopGen (a b : Fin 30) :
    reducedIncidence trefoilRightCircle trefoilRightCircleLoopArc (trefoilRightCircleLoopGen a)
        (trefoilRightCircleLoopGen b) =
      HomologyCertificate.rowEntry (trefoilRightCircleLoopRows a) b := by
  revert a b
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value. Marked on the circle, the reduced Khovanov homology of the split link of the
right-handed trefoil and the unknot is the Khovanov homology of the trefoil, whose group of
bidegree `(3, 7)` is of order two over the integers: over every ring this group is killed
by `2`. -/
theorem two_smul_reducedHomology_trefoilRightCircle_loop (R : Type*) [CommRing R]
    (x : reducedHomology R trefoilRightCircle trefoilRightCircleOrientation
      trefoilRightCircleLoopArc 3 7) : (2 : R) • x = 0 := by
  have h := smul_reducedHomology_of_table R trefoilRightCircleOrientation
    trefoilRightCircleLoopArc trefoilRightCircleLoopGen trefoilRightCircleLoopGen_injective
    card_reducedState_trefoilRightCircle_loop trefoilRightCircleLoopRows
    reducedIncidence_trefoilRightCircleLoopGen 2 trefoilRightCircleLoopHalf 3 7
    (by decide +kernel) x
  rwa [Int.cast_ofNat] at h

/-- Where `2` is invertible, as over the rationals, the reduced Khovanov homology of the split
link of the right-handed trefoil and the unknot marked on the unknot vanishes in bidegree `(3, 7)`;
marked on the trefoil it is free of rank one there. -/
theorem subsingleton_reducedHomology_trefoilRightCircle_loop (R : Type*) [CommRing R]
    (h2 : IsUnit (2 : R)) :
    Subsingleton (reducedHomology R trefoilRightCircle trefoilRightCircleOrientation
      trefoilRightCircleLoopArc 3 7) := by
  obtain ⟨u, hu⟩ := h2
  have h : ∀ z : reducedHomology R trefoilRightCircle trefoilRightCircleOrientation
      trefoilRightCircleLoopArc 3 7, z = 0 := fun z => by
    have h1 := two_smul_reducedHomology_trefoilRightCircle_loop R z
    rw [← hu] at h1
    have h3 := congrArg (fun w => ((u⁻¹ : Rˣ) : R) • w) h1
    simpa [smul_smul] using h3
  exact ⟨fun x y => by rw [h x, h y]⟩

/-- **The reduced homology depends on the marked component.**  For the split link of the
right-handed trefoil and the unknot, the reduced Khovanov homology over the integers in bidegree
`(3, 7)` is infinite cyclic when the marked point is on the trefoil, and is killed by `2` when it
is on the unknot: the two groups are not isomorphic. -/
theorem not_nonempty_reducedHomology_trefoilRightCircle_addEquiv :
    ¬ Nonempty (reducedHomology ℤ trefoilRightCircle trefoilRightCircleOrientation
        trefoilRightCircleArc 3 7 ≃+
      reducedHomology ℤ trefoilRightCircle trefoilRightCircleOrientation
        trefoilRightCircleLoopArc 3 7) := by
  rintro ⟨f⟩
  obtain ⟨e⟩ := nonempty_linearEquiv_of_unique
    (reducedHomology_trefoilRightCircle ℤ 3 7) 5 (by decide)
  have h := two_smul_reducedHomology_trefoilRightCircle_loop ℤ (f (e.symm 1))
  have h0 : f (e.symm 1 + e.symm 1) = 0 := by
    rw [map_add, ← two_smul ℤ (f (e.symm 1))]
    exact h
  have h1 := congrArg e ((map_eq_zero_iff f f.injective).1 h0)
  rw [map_add, LinearEquiv.apply_symm_apply, map_zero] at h1
  exact absurd h1 (by decide)

/-- Cycles modulo `2` of the reduced complex of the trefoil beside a circle, marked on the circle,
whose classes form a basis of its homology with coefficients in a ring where `2 = 0`. -/
def trefoilRightCircleLoopCycles : Fin 6 → List (Fin 30 × ℤ) :=
  ![[(10, 1), (14, 1), (18, 1)], [(11, 1), (15, 1), (19, 1)], [(1, 1), (2, 1)], [(3, 1)], [(22, 1)],
    [(23, 1)]]

/-- Functionals on the chains of the reduced complex of the trefoil beside a circle, marked on the
circle, which vanish modulo `2` on boundaries and are dual to `trefoilRightCircleLoopCycles`. -/
def trefoilRightCircleLoopDual : Fin 30 → List (Fin 6 × ℤ) :=
  ![[], [], [(2, 1)], [(3, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(0, 1)],
    [(1, 1)], [(1, 1)], [], [(4, 1)], [(5, 1)], [(5, 1)], [], [(5, 1)], [], [], []]

/-- A contraction modulo `2` of the reduced complex of the trefoil beside a circle, marked on the
circle, onto the span of `trefoilRightCircleLoopCycles`: the homotopy, applied before or after the
differential. -/
def trefoilRightCircleLoopHomotopy : Fin 30 → List (Fin 30 × ℤ) :=
  ![[], [], [], [], [], [], [], [], [(0, 1)], [(1, 1)], [], [], [], [], [], [], [(4, 1)], [(5, 1)],
    [], [], [(6, 1)], [(7, 1)], [], [], [(10, 1), (14, 1)], [(11, 1), (15, 1)], [(14, 1)],
    [(15, 1)], [(12, 1)], [(13, 1)]]

set_option maxRecDepth 100000 in
/-- Value. With coefficients in a ring where `2 = 0`, the reduced Khovanov homology of the split
link of the right-handed trefoil and the unknot marked on the unknot, the Khovanov homology of the
trefoil, is free of rank one in the bidegrees `(0, 1)`, `(0, 3)`, `(2, 5)`, `(2, 7)`, `(3, 7)`,
`(3, 9)` and zero elsewhere. -/
theorem reducedHomology_trefoilRightCircle_loop (R : Type*) [CommRing R] (h2 : (2 : R) = 0)
    (i j : ℤ) :
    Nonempty (reducedHomology R trefoilRightCircle trefoilRightCircleOrientation
        trefoilRightCircleLoopArc i j ≃ₗ[R]
      ({a : Fin 6 // trefoilRightCircleDegree a = (i, j)} → R)) :=
  reducedHomology_of_table_mod R 2 (by rw [Int.cast_ofNat]; exact h2) (by decide) _ _
    trefoilRightCircleLoopGen trefoilRightCircleLoopGen_injective
    card_reducedState_trefoilRightCircle_loop trefoilRightCircleLoopRows
    reducedIncidence_trefoilRightCircleLoopGen trefoilRightCircleLoopCycles
    trefoilRightCircleLoopDual trefoilRightCircleLoopHomotopy trefoilRightCircleLoopHomotopy
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    trefoilRightCircleDegree (by decide +kernel) i j

/-- **With coefficients modulo `2` the marked component does not matter.**  Over a ring where
`2 = 0` the reduced Khovanov homology of the split link of the right-handed trefoil and the unknot
is the same for the marked point on the trefoil and on the unknot, in every bidegree. -/
theorem reducedHomology_trefoilRightCircle_marked (R : Type*) [CommRing R] (h2 : (2 : R) = 0)
    (i j : ℤ) :
    Nonempty (reducedHomology R trefoilRightCircle trefoilRightCircleOrientation
        trefoilRightCircleArc i j ≃ₗ[R]
      reducedHomology R trefoilRightCircle trefoilRightCircleOrientation
        trefoilRightCircleLoopArc i j) := by
  obtain ⟨e⟩ := reducedHomology_trefoilRightCircle R i j
  obtain ⟨e'⟩ := reducedHomology_trefoilRightCircle_loop R h2 i j
  exact ⟨e.trans e'.symm⟩

/-- With coefficients in `ℤ / 2` the reduced Khovanov homology of the split link of the
right-handed trefoil and the unknot does not depend on the marked component, in any bidegree. -/
theorem reducedHomology_trefoilRightCircle_marked_zmod_two (i j : ℤ) :
    Nonempty (reducedHomology (ZMod 2) trefoilRightCircle trefoilRightCircleOrientation
        trefoilRightCircleArc i j ≃ₗ[ZMod 2]
      reducedHomology (ZMod 2) trefoilRightCircle trefoilRightCircleOrientation
        trefoilRightCircleLoopArc i j) :=
  reducedHomology_trefoilRightCircle_marked (ZMod 2) (by decide) i j

/-! ### The mirror image -/

/-- Value. The reduced Khovanov homology of the right-handed trefoil is free of rank one in the
bidegrees `(0, 2)`, `(2, 6)` and `(3, 8)`, and zero in every other bidegree. -/
theorem reducedHomology_trefoilRight_values (R : Type*) [CommRing R] :
    Nonempty (reducedHomology R Example.trefoilRight Example.trefoilRightOrientation
        trefoilRightArc 0 2 ≃ₗ[R] R) ∧
      Nonempty (reducedHomology R Example.trefoilRight Example.trefoilRightOrientation
        trefoilRightArc 2 6 ≃ₗ[R] R) ∧
      Nonempty (reducedHomology R Example.trefoilRight Example.trefoilRightOrientation
        trefoilRightArc 3 8 ≃ₗ[R] R) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, 2) → (i, j) ≠ (2, 6) → (i, j) ≠ (3, 8) →
        Subsingleton (reducedHomology R Example.trefoilRight Example.trefoilRightOrientation
          trefoilRightArc i j) :=
  ⟨nonempty_linearEquiv_of_unique (reducedHomology_trefoilRight R 0 2) 1 (by decide),
    nonempty_linearEquiv_of_unique (reducedHomology_trefoilRight R 2 6) 0 (by decide),
    nonempty_linearEquiv_of_unique (reducedHomology_trefoilRight R 3 8) 2 (by decide),
    fun i j h₁ h₂ h₃ => subsingleton_of_forall_ne (reducedHomology_trefoilRight R i j) fun a => by
      fin_cases a
      · exact fun h' => h₂ h'.symm
      · exact fun h' => h₁ h'.symm
      · exact fun h' => h₃ h'.symm⟩

/-- Value. The reduced Khovanov homology of the left-handed trefoil is free of rank one in the
bidegrees `(0, -2)`, `(-2, -6)` and `(-3, -8)`, and zero in every other bidegree. -/
theorem reducedHomology_trefoilLeft_values (R : Type*) [CommRing R] :
    Nonempty (reducedHomology R Example.trefoilLeft Example.trefoilLeftOrientation
        trefoilLeftArc 0 (-2) ≃ₗ[R] R) ∧
      Nonempty (reducedHomology R Example.trefoilLeft Example.trefoilLeftOrientation
        trefoilLeftArc (-2) (-6) ≃ₗ[R] R) ∧
      Nonempty (reducedHomology R Example.trefoilLeft Example.trefoilLeftOrientation
        trefoilLeftArc (-3) (-8) ≃ₗ[R] R) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, -2) → (i, j) ≠ (-2, -6) → (i, j) ≠ (-3, -8) →
        Subsingleton (reducedHomology R Example.trefoilLeft Example.trefoilLeftOrientation
          trefoilLeftArc i j) :=
  ⟨nonempty_linearEquiv_of_unique (reducedHomology_trefoilLeft R 0 (-2)) 1 (by decide),
    nonempty_linearEquiv_of_unique (reducedHomology_trefoilLeft R (-2) (-6)) 0 (by decide),
    nonempty_linearEquiv_of_unique (reducedHomology_trefoilLeft R (-3) (-8)) 2 (by decide),
    fun i j h₁ h₂ h₃ => subsingleton_of_forall_ne (reducedHomology_trefoilLeft R i j) fun a => by
      fin_cases a
      · exact fun h' => h₂ h'.symm
      · exact fun h' => h₁ h'.symm
      · exact fun h' => h₃ h'.symm⟩

/-- The left-handed trefoil diagram is the mirror image of the right-handed one: the same code
with the over and under strands exchanged at every crossing. -/
theorem mirror_trefoilRight : Example.trefoilRight.mirror = Example.trefoilLeft := by
  unfold PD.mirror Example.trefoilRight Example.trefoilLeft
  congr 1
  funext d
  revert d
  decide

/-- The mirror image.  The reduced Khovanov homology of the left-handed trefoil in bidegree
`(-i, -j)` is that of the right-handed trefoil, its mirror image, in bidegree `(i, j)`: both are
free, so this is the symmetry of the source over every ring. -/
theorem reducedHomology_trefoilLeft_neg (R : Type*) [CommRing R] (i j : ℤ) :
    Nonempty (reducedHomology R Example.trefoilLeft Example.trefoilLeftOrientation
        trefoilLeftArc (-i) (-j) ≃ₗ[R]
      reducedHomology R Example.trefoilRight Example.trefoilRightOrientation
        trefoilRightArc i j) := by
  obtain ⟨e⟩ := reducedHomology_trefoilLeft R (-i) (-j)
  obtain ⟨e'⟩ := reducedHomology_trefoilRight R i j
  have h : ∀ a, trefoilLeftDegree a = (-i, -j) ↔ trefoilRightDegree a = (i, j) := by
    have h' : ∀ a, trefoilLeftDegree a =
        (-(trefoilRightDegree a).1, -(trefoilRightDegree a).2) := by decide
    intro a
    rw [h' a, Prod.ext_iff, Prod.ext_iff]
    exact and_congr neg_inj neg_inj
  exact ⟨e.trans ((LinearEquiv.funCongrLeft R R (Equiv.subtypeEquivRight h)).symm.trans e'.symm)⟩

/-- The gradings tell a knot from its mirror image: in bidegree `(3, 8)` the reduced Khovanov
homology of the right-handed trefoil is free of rank one and that of the left-handed trefoil is
zero. -/
theorem reducedHomology_trefoil_three_eight (R : Type*) [CommRing R] :
    Nonempty (reducedHomology R Example.trefoilRight Example.trefoilRightOrientation
        trefoilRightArc 3 8 ≃ₗ[R] R) ∧
      Subsingleton (reducedHomology R Example.trefoilLeft Example.trefoilLeftOrientation
        trefoilLeftArc 3 8) :=
  ⟨(reducedHomology_trefoilRight_values R).2.2.1,
    (reducedHomology_trefoilLeft_values R).2.2.2 3 8 (by decide) (by decide) (by decide)⟩

/-! ### The sum over all bidegrees -/

/-- The sum over all bidegrees is the homology of the whole reduced complex.  For a planar diagram
the direct sum of the groups `Khr^{i,j}` over all bidegrees is the module of the cycles of the
reduced complex modulo its boundaries: the reduced Khovanov homology without its gradings. -/
theorem directSum_reducedHomology_linearEquiv (R : Type*) [CommRing R] {D : PD}
    (hD : D.IsPlanar) (o : D.Orientation) (p : D.Edge) :
    Nonempty ((⨁ q : ℤ × ℤ, reducedHomology R D o p q.1 q.2) ≃ₗ[R]
      (↥(LinearMap.ker (reducedDifferential R D p)) ⧸
        (LinearMap.range (reducedDifferential R D p)).submoduleOf
          (LinearMap.ker (reducedDifferential R D p)))) := by
  classical
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun b => (b.1 + 1, b.2), fun b => (b.1 - 1, b.2), fun b => by simp, fun b => by simp⟩
  let t : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun q => (q.1 + nNeg D o, q.2 - nPos D o + 2 * nNeg D o),
      fun b => (b.1 - nNeg D o, b.2 + nPos D o - 2 * nNeg D o),
      fun q => Prod.ext (by simp) (by simp only; ring),
      fun b => Prod.ext (by simp) (by simp only; ring)⟩
  have hP : ∀ (b : ℤ × ℤ) (f : ReducedState D p → R),
      f ∈ reducedPiece R D p b.1 b.2 ↔ ∀ x, f x ≠ 0 → stateDegree x = b :=
    fun b f => mem_reducedPiece_iff R D p b.1 b.2 f
  have hd : ∀ b : ℤ × ℤ, ∀ f ∈ reducedPiece R D p b.1 b.2,
      reducedDifferential R D p f ∈ reducedPiece R D p (e b).1 (e b).2 :=
    fun b f hf => reducedDifferential_mem R hD p b.1 b.2 f hf
  exact ⟨(DirectSum.lequivCongrLeft R t.symm).symm.trans
    (DegreeTotal.piecesEquiv (P := fun b : ℤ × ℤ => reducedPiece R D p b.1 b.2) hP hd)⟩

/-- The sum over all bidegrees of the reduced Khovanov homology of the round circle is free of
rank one. -/
theorem directSum_reducedHomology_unknot (R : Type*) [CommRing R]
    (o : Example.unknot.Orientation) :
    Nonempty ((⨁ q : ℤ × ℤ, reducedHomology R Example.unknot o unknotArc q.1 q.2) ≃ₗ[R]
      (Fin 1 → R)) :=
  HomologyCertificate.nonempty_directSum_linearEquiv unknotDegree _
    fun q => reducedHomology_unknot R o q.1 q.2

/-- The sum over all bidegrees of the reduced Khovanov homology of two disjoint circles is free
of rank two. -/
theorem directSum_reducedHomology_unlinkTwo (R : Type*) [CommRing R]
    (o : (Example.unlink 2).Orientation) :
    Nonempty ((⨁ q : ℤ × ℤ, reducedHomology R (Example.unlink 2) o unlinkTwoArc q.1 q.2) ≃ₗ[R]
      (Fin 2 → R)) :=
  HomologyCertificate.nonempty_directSum_linearEquiv unlinkTwoDegree _
    fun q => reducedHomology_unlinkTwo R o q.1 q.2

/-- The sum over all bidegrees of the reduced Khovanov homology of the unknot diagram with one
positive crossing is free of rank one. -/
theorem directSum_reducedHomology_kink (R : Type*) [CommRing R] :
    Nonempty ((⨁ q : ℤ × ℤ,
      reducedHomology R Example.kink Example.kinkOrientation kinkArc q.1 q.2) ≃ₗ[R]
      (Fin 1 → R)) :=
  HomologyCertificate.nonempty_directSum_linearEquiv kinkDegree _
    fun q => reducedHomology_kink R q.1 q.2

/-- The sum over all bidegrees of the reduced Khovanov homology of the unknot diagram with one
negative crossing is free of rank one. -/
theorem directSum_reducedHomology_kinkNeg (R : Type*) [CommRing R] :
    Nonempty ((⨁ q : ℤ × ℤ,
      reducedHomology R Example.kinkNeg Example.kinkNegOrientation kinkNegArc q.1 q.2) ≃ₗ[R]
      (Fin 1 → R)) :=
  HomologyCertificate.nonempty_directSum_linearEquiv kinkNegDegree _
    fun q => reducedHomology_kinkNeg R q.1 q.2

/-- The sum over all bidegrees of the reduced Khovanov homology of the Hopf link is free of rank
two. -/
theorem directSum_reducedHomology_hopf (R : Type*) [CommRing R] :
    Nonempty ((⨁ q : ℤ × ℤ,
      reducedHomology R Example.hopf Example.hopfOrientation hopfArc q.1 q.2) ≃ₗ[R]
      (Fin 2 → R)) :=
  HomologyCertificate.nonempty_directSum_linearEquiv hopfDegree _
    fun q => reducedHomology_hopf R q.1 q.2

/-- The sum over all bidegrees of the reduced Khovanov homology of the left-handed trefoil is
free of rank three. -/
theorem directSum_reducedHomology_trefoilLeft (R : Type*) [CommRing R] :
    Nonempty ((⨁ q : ℤ × ℤ, reducedHomology R Example.trefoilLeft
      Example.trefoilLeftOrientation trefoilLeftArc q.1 q.2) ≃ₗ[R] (Fin 3 → R)) :=
  HomologyCertificate.nonempty_directSum_linearEquiv trefoilLeftDegree _
    fun q => reducedHomology_trefoilLeft R q.1 q.2

/-- The sum over all bidegrees of the reduced Khovanov homology of the right-handed trefoil is
free of rank three. -/
theorem directSum_reducedHomology_trefoilRight (R : Type*) [CommRing R] :
    Nonempty ((⨁ q : ℤ × ℤ, reducedHomology R Example.trefoilRight
      Example.trefoilRightOrientation trefoilRightArc q.1 q.2) ≃ₗ[R] (Fin 3 → R)) :=
  HomologyCertificate.nonempty_directSum_linearEquiv trefoilRightDegree _
    fun q => reducedHomology_trefoilRight R q.1 q.2

/-! ### Infinite cyclic reduced homology: diagrams of the unknot, and diagrams of other links -/

/-- The reduced Khovanov homology of the round circle with integer coefficients, summed over all
bidegrees, is infinite cyclic. -/
theorem reducedHomology_unknot_int (o : Example.unknot.Orientation) :
    Nonempty ((⨁ q : ℤ × ℤ, reducedHomology ℤ Example.unknot o unknotArc q.1 q.2) ≃+ ℤ) :=
  nonempty_addEquiv_int (directSum_reducedHomology_unknot ℤ o)

/-- The reduced Khovanov homology of the unknot diagram with one positive crossing, with integer
coefficients, summed over all bidegrees, is infinite cyclic. -/
theorem reducedHomology_kink_int :
    Nonempty ((⨁ q : ℤ × ℤ,
      reducedHomology ℤ Example.kink Example.kinkOrientation kinkArc q.1 q.2) ≃+ ℤ) :=
  nonempty_addEquiv_int (directSum_reducedHomology_kink ℤ)

/-- The reduced Khovanov homology of the unknot diagram with one negative crossing, with integer
coefficients, summed over all bidegrees, is infinite cyclic. -/
theorem reducedHomology_kinkNeg_int :
    Nonempty ((⨁ q : ℤ × ℤ,
      reducedHomology ℤ Example.kinkNeg Example.kinkNegOrientation kinkNegArc q.1 q.2) ≃+ ℤ) :=
  nonempty_addEquiv_int (directSum_reducedHomology_kinkNeg ℤ)

/-- The reduced Khovanov homology of the left-handed trefoil with integer coefficients, summed
over all bidegrees, is not infinite cyclic. -/
theorem reducedHomology_trefoilLeft_not_int :
    ¬ Nonempty ((⨁ q : ℤ × ℤ, reducedHomology ℤ Example.trefoilLeft
      Example.trefoilLeftOrientation trefoilLeftArc q.1 q.2) ≃+ ℤ) :=
  not_nonempty_addEquiv_int (by decide) (directSum_reducedHomology_trefoilLeft ℤ)

/-- The reduced Khovanov homology of the right-handed trefoil with integer coefficients, summed
over all bidegrees, is not infinite cyclic. -/
theorem reducedHomology_trefoilRight_not_int :
    ¬ Nonempty ((⨁ q : ℤ × ℤ, reducedHomology ℤ Example.trefoilRight
      Example.trefoilRightOrientation trefoilRightArc q.1 q.2) ≃+ ℤ) :=
  not_nonempty_addEquiv_int (by decide) (directSum_reducedHomology_trefoilRight ℤ)

/-- The reduced Khovanov homology of the Hopf link with integer coefficients, summed over all
bidegrees, is not infinite cyclic. -/
theorem reducedHomology_hopf_not_int :
    ¬ Nonempty ((⨁ q : ℤ × ℤ,
      reducedHomology ℤ Example.hopf Example.hopfOrientation hopfArc q.1 q.2) ≃+ ℤ) :=
  not_nonempty_addEquiv_int (by decide) (directSum_reducedHomology_hopf ℤ)

/-- The reduced Khovanov homology of two disjoint circles with integer coefficients, summed over
all bidegrees, is not infinite cyclic. -/
theorem reducedHomology_unlinkTwo_not_int (o : (Example.unlink 2).Orientation) :
    ¬ Nonempty ((⨁ q : ℤ × ℤ,
      reducedHomology ℤ (Example.unlink 2) o unlinkTwoArc q.1 q.2) ≃+ ℤ) :=
  not_nonempty_addEquiv_int (by decide) (directSum_reducedHomology_unlinkTwo ℤ o)

end ReducedSanity

end KhovanovB
