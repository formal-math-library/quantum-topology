/-
Tests for planar algebras, plain and oriented, given by one definition with a flag.
-/
import Canon.BarNatan.DiagramAlgebra
import Canon.BarNatan.PlanarAlgebra.Sanity

/-!
# Tests for planar algebras, plain and oriented

* With the flag `false` the notion is that of `BarNatan.PlanarAlgebraB`, with the flag `true`
  that of `BarNatan.OrientedPlanarAlgebra`: in both cases the structures correspond one to one,
  with the same operations.
* Examples of both kinds: products in a commutative monoid; the formal complexes of cobordisms,
  a planar algebra; the oriented tangles, an oriented planar algebra.
* Consequences of the two laws, and the source's form of associativity with one diagram placed
  into one hole.
* What the operations may depend on: the regions of a diagram, not only its wiring diagram; in
  the oriented case the directions of the closed arcs; and only radial diagrams have to act as
  identities.
* A planar algebra regarded as an oriented one, in exactly one way.
* Families of operations that are not planar algebras: the zero operations, for which the law of
  the radial diagrams fails, and the products weighted by the closed arcs, for which
  associativity fails.
-/

namespace BarNatan.DiagramAlgebraSanity

open BarNatan ArcDiagram

universe u

/-! ### The two kinds -/

/-- With the flag `false` the notion is that of `BarNatan.PlanarAlgebraB`: the two structures on
given sets correspond one to one, with the same operations. -/
def plainEquiv (P : ℕ → Type u) : PlanarAlgebraOf false P ≃ PlanarAlgebraB P where
  toFun A := ⟨A.op, A.op_radial, A.op_subst⟩
  invFun A := ⟨A.op, A.op_radial, A.op_subst⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correspondence keeps the operations. -/
theorem plainEquiv_op {P : ℕ → Type u} (A : PlanarAlgebraOf false P) {d : ℕ} {ks : Fin d → ℕ}
    {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k) (x : ∀ i, P (ks i)) :
    (plainEquiv P A).op D x = A.op D x :=
  rfl

/-- With the flag `true` the notion is that of `BarNatan.OrientedPlanarAlgebra`: the two
structures on given sets correspond one to one, with the same operations. -/
def orientedEquiv (P : List Bool → Type u) : PlanarAlgebraOf true P ≃ OrientedPlanarAlgebra P where
  toFun A := ⟨A.op, A.op_radial, A.op_subst⟩
  invFun A := ⟨A.op, A.op_radial, A.op_subst⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correspondence keeps the operations. -/
theorem orientedEquiv_op {P : List Bool → Type u} (A : PlanarAlgebraOf true P) {d : ℕ}
    {ss : Fin d → List Bool} {s : List Bool} (D : OrientedPlanarArcDiagram (Fin d) ss s)
    (x : ∀ i, P (ss i)) : (orientedEquiv P A).op D x = A.op D x :=
  rfl

/-- The diagrams of a plain planar algebra are the planar arc diagrams, a circle carrying its
number of marked points; those of an oriented one are the oriented planar arc diagrams, a circle
carrying its string, whose length is the number of marked points. -/
theorem diagramOf_eq {d : ℕ} (ks : Fin d → ℕ) (k : ℕ) (ss : Fin d → List Bool) (s : List Bool) :
    DiagramOf false ks k = PlanarArcDiagram (Fin d) ks k ∧
      DiagramOf true ss s = OrientedPlanarArcDiagram (Fin d) ss s ∧
      BoundaryWord.points (oriented := false) k = k ∧
      BoundaryWord.points (oriented := true) s = s.length :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Examples -/

/-- In a commutative monoid, the product of the inputs is an operation for every diagram, and
these operations form a planar algebra of either kind. -/
def prodAlgebra (oriented : Bool) (M : Type) [CommMonoid M] :
    PlanarAlgebraOf oriented fun _ => M where
  op _ x := ∏ i, x i
  op_radial _ _ _ x := Fintype.prod_unique _
  op_subst _ _ _ _ _ _ x := by
    rw [← Fintype.prod_sigma']
    exact Fintype.prod_equiv finSigmaFinEquiv.symm _ _ fun _ => rfl

/-- The operations of the planar algebra of products: the disk with two holes and no arcs
multiplies its two inputs, whether its circles carry numbers or strings. -/
theorem prodAlgebra_op_twoHoles :
    (prodAlgebra false ℕ).op (PlanarArcDiagram.mk PlanarArcDiagramSanity.twoHoles) ![2, 3] = 6 ∧
      (prodAlgebra true ℕ).op (OrientedPlanarArcDiagram.mk PlanarAlgebraSanity.orientedTwoHoles)
        ![2, 3] = 6 :=
  ⟨by decide, by decide⟩

/-- The formal complexes over the additive closures of the categories `Cob3l k`, up to
isomorphism, form a planar algebra, in which a planar arc diagram sends the classes of complexes
`Ω i` to the class of the complex that it builds from the `Ω i`. -/
theorem exists_kom_op :
    ∃ A : PlanarAlgebraOf false fun k : ℕ =>
        Quotient (CategoryTheory.isIsomorphicSetoid (Kom (CategoryTheory.Mat_ (Cob3l k)))),
      ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (Ω : ∀ i, Kom (CategoryTheory.Mat_ (Cob3l (ks i)))),
        A.op D (fun i => Quotient.mk _ (Ω i)) = Quotient.mk _ (D.complexOp Ω) := by
  obtain ⟨A, hA⟩ := PlanarAlgebraSanity.exists_kom_op
  exact ⟨(plainEquiv _).symm A, hA⟩

/-- The oriented tangles form an oriented planar algebra, in which the oriented planar arc
diagram with a record `D` sends the tangles drawn by diagrams `T i` to the tangle drawn by the
diagram obtained by placing the `T i` into the holes of `D`, whichever way its regions and its
closed curves are numbered. -/
theorem exists_orientedTangle_op : ∃ C : PlanarAlgebraOf true OrientedTangle,
    ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
      (D : OrientedPlanarArcCode (Fin d) ss s) (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ}
      (J : D.PieceRegion T → Fin m) (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
      (hJ : D.IsRegionGluing T J),
      C.op (OrientedPlanarArcDiagram.mk D) (fun i => OrientedTangle.mk (T i)) =
        OrientedTangle.mk (D.composite T J ν hJ) := by
  obtain ⟨C, hC⟩ := PlanarAlgebraSanity.exists_orientedTangle_op
  exact ⟨(orientedEquiv _).symm C, hC⟩

/-! ### Consequences of the laws -/

/-- In a planar algebra of either kind, placing radial diagrams into all holes of a diagram does
not change its operation. -/
theorem op_subst_radial {oriented : Bool} {P : BoundaryWord oriented → Type}
    (A : PlanarAlgebraOf oriented P) {d : ℕ} {ks : Fin d → BoundaryWord oriented}
    {k : BoundaryWord oriented} (D : DiagramOf oriented ks k)
    (R : ∀ i, DiagramOf oriented (fun _ : Fin 1 => ks i) (ks i))
    (hR : ∀ i, (R i).toArcDiagram = radial (ks i).points)
    (F : DiagramOf oriented (fun c : Fin (∑ _i : Fin d, 1) => ks (finSigmaFinEquiv.symm c).1) k)
    (h : D.IsSubst R F) (x : ∀ i, P (ks i)) :
    A.op F (fun c => x (finSigmaFinEquiv.symm c).1) = A.op D x := by
  rw [A.op_subst D R F h fun i _ => x i]
  congr 1
  funext i
  exact A.op_radial (ks i) (R i) (hR i) (x i)

/-- In a planar algebra the law of associativity applies to every family of planar arc diagrams:
there is exactly one result of placing them into the holes of a planar arc diagram, and its
operation is the operation of the diagram applied to the results of the operations of the
family. -/
theorem existsUnique_isSubst_op {P : ℕ → Type} (A : PlanarAlgebraOf false P) {d : ℕ}
    {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k) {e : Fin d → ℕ}
    {ls : ∀ i, Fin (e i) → ℕ} (E : ∀ i, PlanarArcDiagram (Fin (e i)) (ls i) (ks i)) :
    ∃! F : PlanarArcDiagram (Fin (∑ i, e i))
        (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k,
      D.IsSubst E finSigmaFinEquiv F ∧ ∀ x : ∀ i j, P (ls i j),
        A.op F (fun c => x (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
          A.op D fun i => A.op (E i) (x i) :=
  PlanarAlgebraSanity.existsUnique_isSubst_op (plainEquiv P A) D E

/-- The same in an oriented planar algebra, for every family of oriented planar arc diagrams. -/
theorem existsUnique_oriented_isSubst_op {P : List Bool → Type} (A : PlanarAlgebraOf true P)
    {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} (D : OrientedPlanarArcDiagram (Fin d) ss s)
    {e : Fin d → ℕ} {ts : ∀ i, Fin (e i) → List Bool}
    (E : ∀ i, OrientedPlanarArcDiagram (Fin (e i)) (ts i) (ss i)) :
    ∃! F : OrientedPlanarArcDiagram (Fin (∑ i, e i))
        (fun c => ts (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) s,
      D.IsSubst E finSigmaFinEquiv F ∧ ∀ x : ∀ i j, P (ts i j),
        A.op F (fun c => x (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
          A.op D fun i => A.op (E i) (x i) :=
  PlanarAlgebraSanity.existsUnique_oriented_isSubst_op (orientedEquiv P A) D E

/-- The source's form of associativity, with one diagram placed into one hole: the operation of
the disk with two holes and a closed arc round the first hole, which is the result of placing
the diagram `holeLoop 1` into the first hole of the disk with two holes, the second hole being
left as it is, is the operation of the disk with two holes applied to the result of the
operation of `holeLoop 1` on the first input and to the second input. -/
theorem op_twoHolesLoop {P : ℕ → Type} (A : PlanarAlgebraOf false P) (x : Fin 2 → P 0) :
    A.op (PlanarArcDiagram.mk (PlanarArcDiagramSanity.twoHolesLoop 1))
        (fun c => x (finSigmaFinEquiv.symm c).1) =
      A.op (PlanarArcDiagram.mk PlanarArcDiagramSanity.twoHoles)
        ![A.op (PlanarArcDiagram.mk (PlanarArcDiagramSanity.holeLoop 1)) fun _ => x 0, x 1] :=
  PlanarAlgebraSanity.op_twoHolesLoop (plainEquiv P A) x

/-- The same in an oriented planar algebra, for the counterclockwise closed arc round the first
of two holes. -/
theorem op_orientedTwoHolesLoop {P : List Bool → Type} (A : PlanarAlgebraOf true P)
    (x : Fin 2 → P []) :
    A.op (OrientedPlanarArcDiagram.mk PlanarAlgebraSanity.orientedTwoHolesLoop)
        (fun c => x (finSigmaFinEquiv.symm c).1) =
      A.op (OrientedPlanarArcDiagram.mk PlanarAlgebraSanity.orientedTwoHoles)
        ![A.op (OrientedPlanarArcDiagram.mk PlanarAlgebraSanity.orientedHoleLoop) fun _ => x 0,
          x 1] :=
  PlanarAlgebraSanity.op_orientedTwoHolesLoop (orientedEquiv P A) x

/-- In every planar algebra, the closed arc in a disk acts as the arc across a disk placed into
the hole of the diagram `closeUp 0`, which closes it up. -/
theorem op_circle_eq_op_closeUp_arc {P : ℕ → Type} (A : PlanarAlgebraOf false P)
    (x : ∀ (_ : Fin 1) (j : Fin 0), P j.elim0) :
    A.op (PlanarArcDiagram.mk PlanarAlgebraSanity.circle)
        (fun c => x (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
      A.op (PlanarArcDiagram.mk (PlanarArcDiagramSanity.closeUp 0))
        fun i => A.op (PlanarArcDiagram.mk PlanarArcDiagramSanity.arc) (x i) :=
  PlanarAlgebraSanity.op_circle_eq_op_closeUp_arc (plainEquiv P A) x

/-! ### What the operations may depend on -/

/-- Only the radial diagrams have to act as identities: there is a planar algebra in which a
diagram with one hole that is not radial, the closed arc round a hole, does not act as the
identity. -/
theorem exists_op_ne_of_one_hole :
    ∃ (P : ℕ → Type) (A : PlanarAlgebraOf false P) (D : PlanarArcDiagram (Fin 1) (fun _ => 0) 0)
      (x : P 0), A.op D (fun _ => x) ≠ x := by
  obtain ⟨P, A, D, x, h⟩ := PlanarAlgebraSanity.exists_op_ne_of_one_hole
  exact ⟨P, (plainEquiv P).symm A, D, x, h⟩

/-- The same for oriented planar algebras: an oriented diagram with one hole that is not radial
need not act as the identity. -/
theorem exists_oriented_op_ne_of_one_hole :
    ∃ (P : List Bool → Type) (A : PlanarAlgebraOf true P)
      (D : OrientedPlanarArcDiagram (Fin 1) (fun _ => []) []) (x : P []),
      A.op D (fun _ => x) ≠ x := by
  obtain ⟨P, A, D, x, h⟩ := PlanarAlgebraSanity.exists_oriented_op_ne_of_one_hole
  exact ⟨P, (orientedEquiv P).symm A, D, x, h⟩

/-- Planar algebras see the regions of the diagrams: there is a planar algebra in which two
planar arc diagrams with one wiring diagram, the arc across a disk with a hole on one side of it
and with the hole on the other side, have different operations. -/
theorem exists_op_ne_of_toArcDiagram_eq :
    ∃ (P : ℕ → Type) (A : PlanarAlgebraOf false P)
      (D D' : PlanarArcDiagram (Fin 1) (fun _ => 0) 2),
      D.toArcDiagram = D'.toArcDiagram ∧ A.op D ≠ A.op D' := by
  obtain ⟨P, A, D, D', h, hne⟩ := PlanarAlgebraSanity.exists_op_ne_of_toArcDiagram_eq
  exact ⟨P, (plainEquiv P).symm A, D, D', h, hne⟩

/-- Oriented planar algebras see the directions of the closed arcs: there is an oriented planar
algebra in which two oriented planar arc diagrams that are one diagram when the directions of
the closed arcs are forgotten, the counterclockwise and the clockwise closed arc in a disk, have
different operations. -/
theorem exists_op_ne_of_toPlanarArcDiagram_eq :
    ∃ (P : List Bool → Type) (A : PlanarAlgebraOf true P)
      (D D' : OrientedPlanarArcDiagram (Fin 0) (fun i => i.elim0) []),
      D.toPlanarArcDiagram = D'.toPlanarArcDiagram ∧ A.op D ≠ A.op D' := by
  obtain ⟨P, A, D, D', h, hne⟩ := PlanarAlgebraSanity.exists_op_ne_of_toPlanarArcDiagram_eq
  exact ⟨P, (orientedEquiv P).symm A, D, D', h, hne⟩

/-! ### A planar algebra regarded as an oriented planar algebra -/

/-- Every planar algebra can be regarded as an oriented planar algebra in exactly one way: there
is exactly one oriented planar algebra on the sets `P s.length` in which every oriented planar
arc diagram acts as the planar arc diagram that it becomes when the directions of its arcs are
forgotten. -/
theorem existsUnique_oriented_of_plain {P : ℕ → Type} (A : PlanarAlgebraOf false P) :
    ∃! A' : PlanarAlgebraOf true fun s => P s.length,
      ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
        (D : OrientedPlanarArcDiagram (Fin d) ss s) (x : ∀ i, P (ss i).length),
        A'.op D x = A.op D.toPlanarArcDiagram x := by
  obtain ⟨B, hB, huniq⟩ := PlanarAlgebraSanity.existsUnique_isOrientedForm (plainEquiv P A)
  refine ⟨(orientedEquiv _).symm B, fun D x => hB D x, fun A' h => ?_⟩
  have h' := huniq (orientedEquiv _ A') fun D x => h D x
  rw [← h']
  rfl

/-! ### Families of operations that are not planar algebras -/

/-- The operations that are constantly zero do not form a planar algebra: the radial diagrams
have to act as identities. -/
theorem not_exists_zero : ¬ ∃ A : PlanarAlgebraOf false fun _ => ℕ,
    ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k) (x : Fin d → ℕ),
      A.op D x = 0 := by
  rintro ⟨A, hA⟩
  exact PlanarAlgebraSanity.not_exists_zero ⟨plainEquiv _ A, hA⟩

/-- The operations that are constantly zero do not form an oriented planar algebra either. -/
theorem not_exists_orientedZero : ¬ ∃ A : PlanarAlgebraOf true fun _ => ℕ,
    ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
      (D : OrientedPlanarArcDiagram (Fin d) ss s) (x : Fin d → ℕ), A.op D x = 0 := by
  rintro ⟨A, hA⟩
  exact PlanarAlgebraSanity.not_exists_orientedZero ⟨orientedEquiv _ A, hA⟩

/-- Counting each closed arc of the diagram with the weight `2`, besides multiplying the inputs,
does not give a planar algebra: the closed arcs that appear when diagrams are placed into holes
are not counted by the pieces, so associativity fails. -/
theorem not_exists_loopWeight : ¬ ∃ A : PlanarAlgebraOf false fun _ => ℕ,
    ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k) (x : Fin d → ℕ),
      A.op D x = 2 ^ D.toArcDiagram.loops * ∏ i, x i := by
  rintro ⟨A, hA⟩
  exact PlanarAlgebraSanity.not_exists_loopWeight ⟨plainEquiv _ A, hA⟩

/-- The same weights do not give an oriented planar algebra. -/
theorem not_exists_orientedLoopWeight : ¬ ∃ A : PlanarAlgebraOf true fun _ => ℕ,
    ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
      (D : OrientedPlanarArcDiagram (Fin d) ss s) (x : Fin d → ℕ),
      A.op D x = 2 ^ D.toArcDiagram.loops * ∏ i, x i := by
  rintro ⟨A, hA⟩
  exact PlanarAlgebraSanity.not_exists_orientedLoopWeight ⟨orientedEquiv _ A, hA⟩

end BarNatan.DiagramAlgebraSanity
