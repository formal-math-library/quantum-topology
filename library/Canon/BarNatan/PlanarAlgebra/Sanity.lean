/-
Tests for planar algebras.
-/
import Canon.BarNatan.OrientedPlanarArcDiagram.Sanity
import Canon.BarNatan.PlanarArcDiagram.Sanity
import Canon.BarNatan.TangleAlgebra.Sanity
import Canon.BarNatan.PlanarAlgebra
import Canon.BarNatan.PlanarAlgebra.Witnesses.Colouring
import Canon.BarNatan.PlanarAlgebra.Witnesses.Visible
import Canon.Lemmas.BarNatan.OrientedSubstExists
import Canon.Lemmas.BarNatan.PlanarAlgebraLaws
import Canon.Lemmas.BarNatan.TangleAlgebra
import Canon.Lemmas.BarNatan.WiringAlgebra

namespace BarNatan.PlanarAlgebraSanity

open BarNatan ArcDiagram

/-! ### Diagrams used in the tests -/

/-- The disk without holes and without marked points with one closed arc, its empty set of holes
numbered as the holes of a diagram that is placed into the only hole of a diagram: the region `0`
borders the outer circle and the region `1` is the inside of the closed arc. -/
def circle : PlanarArcCode (Fin (∑ _i : Fin 1, 0))
    (fun c => Fin.elim0 (finSigmaFinEquiv.symm c).2) 0 :=
  .mk { pair := Sum.map id id, loops := 1,
        pair_ne := by
          rintro (q | y)
          · exact q.elim0
          · exact (finSigmaFinEquiv.symm y.1).2.elim0 } 2
    (Sum.elim Fin.elim0 fun y => (finSigmaFinEquiv.symm y.1).2.elim0) (fun _ => 0)
    (fun _ => s(0, 1))

/-- Placing the arc across a disk into the hole of the diagram `closeUp 0`, whose only arc joins
the two marked points of the hole, closes the arc up: the result is the disk with one closed
arc. -/
theorem isSubst_closeUp_arc :
    (PlanarArcDiagram.mk (PlanarArcDiagramSanity.closeUp 0)).IsSubst
      (fun _ => PlanarArcDiagram.mk PlanarArcDiagramSanity.arc) finSigmaFinEquiv
      (PlanarArcDiagram.mk circle) := by
  refine PlanarArcDiagram.isSubst_mk_iff.2 ⟨ArcDiagram.ext (by decide) (by decide),
    Sum.elim (fun a : Fin 2 => a) fun y : (_ : Fin 1) × Fin 2 => Fin.rev y.2, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The disk with two holes without marked points and no arc as an oriented diagram: all of its
circles carry the empty string. -/
def orientedTwoHoles : OrientedPlanarArcCode (Fin 2) (fun _ => []) [] :=
  .mk PlanarArcDiagramSanity.twoHoles (fun l => l.elim0) (fun l => l.elim0) (by decide)

/-- The disk with one hole and a closed arc round the hole, directed counterclockwise, so that
the region of the hole is on its left. -/
def orientedHoleLoop : OrientedPlanarArcCode (Fin 1) (fun _ => []) [] :=
  .mk (PlanarArcDiagramSanity.holeLoop 1) (fun _ => (1 : Fin 2))
    (fun _ => Sym2.mem_mk_right (0 : Fin 2) 1) (by decide)

/-- The disk with two holes and a closed arc round the first hole, its closed arc directed
counterclockwise, so that the region of the first hole is on its left. -/
def orientedTwoHolesLoop : OrientedPlanarArcCode (Fin (∑ _i : Fin 2, 1)) (fun _ => []) [] :=
  .mk (PlanarArcDiagramSanity.twoHolesLoop 1) (fun _ => (1 : Fin 2))
    (fun _ => Sym2.mem_mk_right (0 : Fin 2) 1) (by decide)

/-- Placing the oriented diagram `orientedHoleLoop`, a counterclockwise closed arc round a hole,
into the first hole of `orientedTwoHoles` and the radial diagram into the second one gives the
diagram `orientedTwoHolesLoop`. -/
theorem isSubst_orientedTwoHoles_holeLoop :
    (OrientedPlanarArcDiagram.mk orientedTwoHoles).IsSubst
      (fun i => OrientedPlanarArcDiagram.mk
        (![orientedHoleLoop, OrientedPlanarArcDiagramSanity.annulus] i))
      finSigmaFinEquiv (OrientedPlanarArcDiagram.mk orientedTwoHolesLoop) := by
  refine OrientedPlanarArcDiagram.isSubst_mk_iff.2 ⟨ArcDiagram.ext (by decide) (by decide),
    Sum.elim (fun _ => (0 : Fin 2)) fun y =>
      if y.1 = 0 then Fin.ofNat 2 (y.2 : ℕ) else (0 : Fin 2), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  · unfold OrientedPlanarArcCode.IsLeftGluing
    decide

/-! ### An example: products in a commutative monoid -/

/-- In a commutative monoid, the product of the inputs is an operation for every planar arc
diagram, and these operations form a planar algebra. -/
def prodAlgebra (M : Type) [CommMonoid M] : PlanarAlgebraB fun _ => M where
  op _ x := ∏ i, x i
  op_radial _ _ _ x := Fintype.prod_unique _
  op_subst _ _ _ _ _ _ x := by
    rw [← Fintype.prod_sigma']
    exact Fintype.prod_equiv finSigmaFinEquiv.symm _ _ fun _ => rfl

/-- The operations of the planar algebra of products. -/
theorem prodAlgebra_op (M : Type) [CommMonoid M] {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : PlanarArcDiagram (Fin d) ks k) (x : Fin d → M) :
    (prodAlgebra M).op D x = ∏ i, x i :=
  rfl

/-! ### An example: formal complexes of cobordisms -/

/-- The formal complexes over the additive closures of the categories `Cob3l k`, up to
isomorphism, form a planar algebra, in which a planar arc diagram sends the classes of complexes
`Ω i` to the class of the complex that it builds from the `Ω i`. -/
theorem exists_kom_op :
    ∃ A : PlanarAlgebraB fun k =>
        Quotient (CategoryTheory.isIsomorphicSetoid (Kom (CategoryTheory.Mat_ (Cob3l k)))),
      ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (Ω : ∀ i, Kom (CategoryTheory.Mat_ (Cob3l (ks i)))),
        A.op D (fun i => Quotient.mk _ (Ω i)) = Quotient.mk _ (D.complexOp Ω) :=
  ⟨komPlanarAlgebra, komPlanarAlgebra_op⟩

/-! ### Consequences of the laws -/

/-- In a planar algebra, placing radial diagrams into all holes of a diagram does not change its
operation. -/
theorem op_subst_radial {P : ℕ → Type} (A : PlanarAlgebraB P) {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : PlanarArcDiagram (Fin d) ks k)
    (R : ∀ i, PlanarArcDiagram (Fin 1) (fun _ => ks i) (ks i))
    (hR : ∀ i, (R i).toArcDiagram = radial (ks i))
    (F : PlanarArcDiagram (Fin (∑ _i : Fin d, 1)) (fun c => ks (finSigmaFinEquiv.symm c).1) k)
    (h : D.IsSubst R finSigmaFinEquiv F) (x : ∀ i, P (ks i)) :
    A.op F (fun c => x (finSigmaFinEquiv.symm c).1) = A.op D x := by
  rw [A.op_subst D R F h fun i _ => x i]
  congr 1
  funext i
  exact A.op_radial (ks i) (R i) (hR i) (x i)

/-- In a planar algebra, the operation of a diagram placed into the hole of a radial diagram is
the operation of the diagram. -/
theorem op_radial_subst {P : ℕ → Type} (A : PlanarAlgebraB P) {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : PlanarArcDiagram (Fin d) ks k) (R : PlanarArcDiagram (Fin 1) (fun _ => k) k)
    (hR : R.toArcDiagram = radial k)
    (F : PlanarArcDiagram (Fin (∑ _i : Fin 1, d)) (fun c => ks (finSigmaFinEquiv.symm c).2) k)
    (h : R.IsSubst (fun _ => D) finSigmaFinEquiv F) (x : ∀ i, P (ks i)) :
    A.op F (fun c => x (finSigmaFinEquiv.symm c).2) = A.op D x := by
  rw [A.op_subst R (fun _ => D) F h fun _ j => x j]
  exact A.op_radial k R hR _

/-- The source's form of associativity, with one diagram placed into one hole: the operation of
the disk with two holes and a closed arc round the first hole, which is the result of placing
the diagram `holeLoop 1` into the first hole of the disk with two holes, the second hole being
left as it is, is the operation of the disk with two holes applied to the result of the
operation of `holeLoop 1` on the first input and to the second input. -/
theorem op_twoHolesLoop {P : ℕ → Type} (A : PlanarAlgebraB P) (x : Fin 2 → P 0) :
    A.op (PlanarArcDiagram.mk (PlanarArcDiagramSanity.twoHolesLoop 1))
        (fun c => x (finSigmaFinEquiv.symm c).1) =
      A.op (PlanarArcDiagram.mk PlanarArcDiagramSanity.twoHoles)
        ![A.op (PlanarArcDiagram.mk (PlanarArcDiagramSanity.holeLoop 1)) fun _ => x 0, x 1] := by
  rw [A.op_subst _ _ _ ((PlanarArcDiagramSanity.isSubst_twoHoles_holeLoop_iff 1).2 rfl)
    fun i _ => x i]
  congr 1
  funext i
  fin_cases i
  · rfl
  · exact A.op_radial 0 (PlanarArcDiagram.mk PlanarArcDiagramSanity.radialZero) rfl (x 1)

/-- In a planar algebra the law of associativity applies to every family of planar arc diagrams:
there is exactly one result of placing them into the holes of a planar arc diagram, and its
operation is the operation of the diagram applied to the results of the operations of the
family. -/
theorem existsUnique_isSubst_op {P : ℕ → Type} (A : PlanarAlgebraB P) {d : ℕ} {ks : Fin d → ℕ}
    {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k) {e : Fin d → ℕ} {ls : ∀ i, Fin (e i) → ℕ}
    (E : ∀ i, PlanarArcDiagram (Fin (e i)) (ls i) (ks i)) :
    ∃! F : PlanarArcDiagram (Fin (∑ i, e i))
        (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k,
      D.IsSubst E finSigmaFinEquiv F ∧ ∀ x : ∀ i j, P (ls i j),
        A.op F (fun c => x (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
          A.op D fun i => A.op (E i) (x i) := by
  obtain ⟨F, hF⟩ := D.exists_isSubst E finSigmaFinEquiv
  exact ⟨F, ⟨hF, A.op_subst D E F hF⟩, fun F' hF' => hF'.1.unique hF⟩

/-- In a planar algebra that acts through the wiring diagrams, the result of placing diagrams
into the holes of a diagram acts as the composition of the wiring diagrams: its wiring diagram
is the composite one. -/
theorem toPlanarAlgebra_op_of_isSubst {P : ℕ → Type} (W : WiringAlgebra P) {d : ℕ}
    {ks : Fin d → ℕ} {k : ℕ} {D : PlanarArcDiagram (Fin d) ks k} {e : Fin d → ℕ}
    {ls : ∀ i, Fin (e i) → ℕ} {E : ∀ i, PlanarArcDiagram (Fin (e i)) (ls i) (ks i)}
    {F : PlanarArcDiagram (Fin (∑ i, e i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k}
    (h : D.IsSubst E finSigmaFinEquiv F)
    (hp : ((D.toArcDiagram.subst fun i => (E i).toArcDiagram).reindex finSigmaFinEquiv).IsDrawable)
    (x : ∀ c, P (ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2)) :
    W.toPlanarAlgebraB.op F x =
      W.op ((D.toArcDiagram.subst fun i => (E i).toArcDiagram).reindex finSigmaFinEquiv) hp x :=
  W.op_congr h.toArcDiagram_eq F.planar hp x

/-- In every planar algebra, the closed arc in a disk acts as the arc across a disk placed into
the hole of the diagram `closeUp 0`, which closes it up. -/
theorem op_circle_eq_op_closeUp_arc {P : ℕ → Type} (A : PlanarAlgebraB P)
    (x : ∀ (_ : Fin 1) (j : Fin 0), P j.elim0) :
    A.op (PlanarArcDiagram.mk circle)
        (fun c => x (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
      A.op (PlanarArcDiagram.mk (PlanarArcDiagramSanity.closeUp 0))
        fun i => A.op (PlanarArcDiagram.mk PlanarArcDiagramSanity.arc) (x i) :=
  A.op_subst _ _ _ isSubst_closeUp_arc x

/-- In a planar algebra, two records of one picture, which differ by the names of the regions,
have the same operation: they are one planar arc diagram. -/
theorem op_arcLoopRenamed {P : ℕ → Type} (A : PlanarAlgebraB P) (x : ∀ i : Fin 0, P i.elim0) :
    A.op (PlanarArcDiagram.mk (PlanarArcDiagramSanity.arcLoop 0)) x =
      A.op (PlanarArcDiagram.mk PlanarArcDiagramSanity.arcLoopRenamed) x := by
  rw [PlanarArcDiagramSanity.eq_arcLoopRenamed]

/-! ### Planar algebras that act through the wiring diagrams -/

/-- The operations of the planar algebra of formal complexes of cobordisms do not see the
regions: a closed arc on one side of an arc and on the other, which are different planar arc
diagrams with one wiring diagram, have the same operation. -/
theorem kom_op_arcLoop (x : ∀ i : Fin 0,
    Quotient (CategoryTheory.isIsomorphicSetoid (Kom (CategoryTheory.Mat_ (Cob3l i.elim0))))) :
    PlanarArcDiagram.mk (PlanarArcDiagramSanity.arcLoop 0) ≠
      PlanarArcDiagram.mk (PlanarArcDiagramSanity.arcLoop 1) ∧
    komPlanarAlgebra.op (PlanarArcDiagram.mk (PlanarArcDiagramSanity.arcLoop 0)) x =
      komPlanarAlgebra.op (PlanarArcDiagram.mk (PlanarArcDiagramSanity.arcLoop 1)) x :=
  ⟨PlanarArcDiagramSanity.ne_arcLoop.2, rfl⟩

/-! ### A planar algebra that sees the regions -/

/-- The record of a picture in a disk without marked points on its boundary whose only region at
the boundary contains a mark. -/
def marked : Visible 0 where
  rel _ _ := True
  mark _ := True
  equiv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  mark_congr _ _ _ := Iff.rfl
  base _ _ := trivial

/-- In the planar algebra `visibleAlgebra`, a mark placed into a hole that is not joined to the
rest is seen from the piece of the outer circle that borders the region of the hole, and from no
other piece: with the hole on the side of the arc where the piece from the marked point `0` to
the marked point `1` lies, the mark is seen from this piece, and with the hole on the other side
it is not. -/
theorem visibleAlgebra_op_arcHole :
    (visibleAlgebra.op (PlanarArcDiagram.mk (PlanarArcDiagramSanity.arcHole 0))
      fun _ => marked).mark (some 0) ∧
    ¬ (visibleAlgebra.op (PlanarArcDiagram.mk (PlanarArcDiagramSanity.arcHole 1))
      fun _ => marked).mark (some 0) := by
  refine ⟨⟨0, none, trivial, .rel _ _ (PlanarArcCode.VisibleStep.seam 0 none)⟩, ?_⟩
  rintro ⟨i, b, -, h⟩
  have h' : (0 : Fin 2) = 1 := PlanarArcCode.eq_of_eqvGen_of_const
    (Sum.elim id fun _ => 1 : Fin 2 ⊕ (Σ _ : Fin 1, Option (Fin 0)) → Fin 2) (by
      rintro _ _ (⟨i, a⟩ | ⟨i, a, b, -⟩)
      · cases a with
        | none => rfl
        | some p => exact p.elim0
      · rfl) h
  exact absurd h' (by decide)

/-- In the planar algebra `visibleAlgebra`, a closed arc round a hole hides the hole from the
outer circle, and a closed arc beside the hole does not: a mark placed into the hole is seen from
the outer circle in the second diagram and not in the first, although the two diagrams have the
same wiring diagram. -/
theorem visibleAlgebra_op_holeLoop :
    (visibleAlgebra.op (PlanarArcDiagram.mk (PlanarArcDiagramSanity.holeLoop 0))
      fun _ => marked).mark none ∧
    ¬ (visibleAlgebra.op (PlanarArcDiagram.mk (PlanarArcDiagramSanity.holeLoop 1))
      fun _ => marked).mark none := by
  refine ⟨⟨0, none, trivial, .rel _ _ (PlanarArcCode.VisibleStep.seam 0 none)⟩, ?_⟩
  rintro ⟨i, b, -, h⟩
  have h' : (0 : Fin 2) = 1 := PlanarArcCode.eq_of_eqvGen_of_const
    (Sum.elim id fun _ => 1 : Fin 2 ⊕ (Σ _ : Fin 1, Option (Fin 0)) → Fin 2) (by
      rintro _ _ (⟨i, a⟩ | ⟨i, a, b, -⟩)
      · cases a with
        | none => rfl
        | some p => exact p.elim0
      · rfl) h
  exact absurd h' (by decide)

/-- Planar algebras see the regions of the diagrams: there is a planar algebra in which two
planar arc diagrams with one wiring diagram, the arc across a disk with a hole on one side of it
and with the hole on the other side, have different operations. -/
theorem exists_op_ne_of_toArcDiagram_eq :
    ∃ (P : ℕ → Type) (A : PlanarAlgebraB P) (D D' : PlanarArcDiagram (Fin 1) (fun _ => 0) 2),
      D.toArcDiagram = D'.toArcDiagram ∧ A.op D ≠ A.op D' :=
  ⟨Visible, visibleAlgebra, PlanarArcDiagram.mk (PlanarArcDiagramSanity.arcHole 0),
    PlanarArcDiagram.mk (PlanarArcDiagramSanity.arcHole 1), rfl,
    fun h => visibleAlgebra_op_arcHole.2 (h ▸ visibleAlgebra_op_arcHole.1)⟩

/-- Only the radial diagrams have to act as identities: there is a planar algebra in which a
diagram with one hole that is not radial, the closed arc round a hole, does not act as the
identity. -/
theorem exists_op_ne_of_one_hole :
    ∃ (P : ℕ → Type) (A : PlanarAlgebraB P) (D : PlanarArcDiagram (Fin 1) (fun _ => 0) 0)
      (x : P 0), A.op D (fun _ => x) ≠ x :=
  ⟨Visible, visibleAlgebra, PlanarArcDiagram.mk (PlanarArcDiagramSanity.holeLoop 1), marked,
    fun h => visibleAlgebra_op_holeLoop.2
      ((congrArg (fun v : Visible 0 => v.mark none) h).mpr trivial)⟩

/-! ### A family of operations that is not a planar algebra -/

/-- Counting each closed arc of the diagram with the weight `2`, besides multiplying the inputs,
does not give a planar algebra: the closed arcs that appear when diagrams are placed into holes
are not counted by the pieces, so associativity fails. -/
theorem not_exists_loopWeight : ¬ ∃ A : PlanarAlgebraB fun _ => ℕ,
    ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k) (x : Fin d → ℕ),
      A.op D x = 2 ^ D.toArcDiagram.loops * ∏ i, x i := by
  rintro ⟨A, hA⟩
  have h := A.op_subst (PlanarArcDiagram.mk (PlanarArcDiagramSanity.closeUp 0))
    (fun _ => PlanarArcDiagram.mk PlanarArcDiagramSanity.arc) (PlanarArcDiagram.mk circle)
    isSubst_closeUp_arc fun _ j => j.elim0
  simp only [hA] at h
  exact absurd h (by decide)

/-- The operations that are constantly zero do not form a planar algebra: the radial diagrams
have to act as identities. -/
theorem not_exists_zero : ¬ ∃ A : PlanarAlgebraB fun _ => ℕ,
    ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k) (x : Fin d → ℕ),
      A.op D x = 0 := by
  rintro ⟨A, hA⟩
  have h := A.op_radial 0 (PlanarArcDiagram.mk PlanarArcDiagramSanity.radialZero) rfl 1
  rw [hA] at h
  exact absurd h (by decide)

/-! ### Oriented planar algebras -/

/-- The operations of the planar algebra of products, regarded as an oriented planar algebra. -/
theorem toOriented_prodAlgebra_op (M : Type) [CommMonoid M] {d : ℕ} {ss : Fin d → List Bool}
    {s : List Bool} (D : OrientedPlanarArcDiagram (Fin d) ss s) (x : Fin d → M) :
    (prodAlgebra M).toOriented.op D x = ∏ i, x i :=
  rfl

/-- The operations that are constantly zero do not form an oriented planar algebra: the radial
diagrams have to act as identities. -/
theorem not_exists_orientedZero : ¬ ∃ A : OrientedPlanarAlgebra fun _ => ℕ,
    ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
      (D : OrientedPlanarArcDiagram (Fin d) ss s) (x : Fin d → ℕ), A.op D x = 0 := by
  rintro ⟨A, hA⟩
  have h := A.op_radial [] (OrientedPlanarArcDiagram.mk OrientedPlanarArcDiagramSanity.annulus)
    rfl 1
  rw [hA] at h
  exact absurd h (by decide)

/-- Counting each closed arc of the diagram with the weight `2`, besides multiplying the inputs,
does not give an oriented planar algebra: associativity fails when the directed arc across a disk
is placed into the hole of the diagram `handle 0`, whose only arc leaves the hole and returns to
it. -/
theorem not_exists_orientedLoopWeight : ¬ ∃ A : OrientedPlanarAlgebra fun _ => ℕ,
    ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
      (D : OrientedPlanarArcDiagram (Fin d) ss s) (x : Fin d → ℕ),
      A.op D x = 2 ^ D.toArcDiagram.loops * ∏ i, x i := by
  rintro ⟨A, hA⟩
  have h := A.op_subst (OrientedPlanarArcDiagram.mk (TangleAlgebraSanity.handle 0))
    (ts := fun _ j => j.elim0) (fun _ => OrientedPlanarArcDiagram.mk TangleAlgebraSanity.cap)
    (OrientedPlanarArcDiagram.mk (TangleAlgebraSanity.circle false))
    TangleAlgebraSanity.isSubst_handle_cap fun _ j => j.elim0
  simp only [hA] at h
  exact absurd h (by decide)

/-- The oriented tangles form an oriented planar algebra, in which the oriented planar arc
diagram with a record `D` sends the tangles drawn by diagrams `T i` to the tangle drawn by the
diagram obtained by placing the `T i` into the holes of `D`, whichever way its regions and its
closed curves are numbered. -/
theorem exists_orientedTangle_op : ∃ C : OrientedPlanarAlgebra OrientedTangle,
    ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
      (D : OrientedPlanarArcCode (Fin d) ss s) (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ}
      (J : D.PieceRegion T → Fin m) (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
      (hJ : D.IsRegionGluing T J),
      C.op (OrientedPlanarArcDiagram.mk D) (fun i => OrientedTangle.mk (T i)) =
        OrientedTangle.mk (D.composite T J ν hJ) :=
  ⟨OrientedTangle.planarAlgebra, OrientedTangle.isPlanarAlgebra_planarAlgebra⟩

/-- Only the radial diagrams have to act as identities in an oriented planar algebra: there is an
oriented planar algebra in which an oriented diagram with one hole that is not radial, the closed
arc round a hole, does not act as the identity. -/
theorem exists_oriented_op_ne_of_one_hole :
    ∃ (P : List Bool → Type) (A : OrientedPlanarAlgebra P)
      (D : OrientedPlanarArcDiagram (Fin 1) (fun _ => []) []) (x : P []),
      A.op D (fun _ => x) ≠ x :=
  ⟨_, visibleAlgebra.toOriented, OrientedPlanarArcDiagram.mk orientedHoleLoop, marked,
    fun h => visibleAlgebra_op_holeLoop.2
      ((congrArg (fun v : Visible 0 => v.mark none) h).mpr trivial)⟩

/-- Oriented planar algebras see the directions of the closed arcs: there is an oriented planar
algebra in which two oriented planar arc diagrams that are one diagram when the directions of
the closed arcs are forgotten, the counterclockwise and the clockwise closed arc in a disk, have
different operations. -/
theorem exists_op_ne_of_toPlanarArcDiagram_eq :
    ∃ (P : List Bool → Type) (A : OrientedPlanarAlgebra P)
      (D D' : OrientedPlanarArcDiagram (Fin 0) (fun i => i.elim0) []),
      D.toPlanarArcDiagram = D'.toPlanarArcDiagram ∧ A.op D ≠ A.op D' :=
  ⟨_, colouringAlgebra _, _, _, colouringAlgebra_op_closedArc_ne⟩

/-- In an oriented planar algebra the law of associativity applies to every family of oriented
planar arc diagrams: there is exactly one result of placing them into the holes of an oriented
planar arc diagram, and its operation is the operation of the diagram applied to the results of
the operations of the family. -/
theorem existsUnique_oriented_isSubst_op {P : List Bool → Type} (A : OrientedPlanarAlgebra P)
    {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} (D : OrientedPlanarArcDiagram (Fin d) ss s)
    {e : Fin d → ℕ} {ts : ∀ i, Fin (e i) → List Bool}
    (E : ∀ i, OrientedPlanarArcDiagram (Fin (e i)) (ts i) (ss i)) :
    ∃! F : OrientedPlanarArcDiagram (Fin (∑ i, e i))
        (fun c => ts (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) s,
      D.IsSubst E finSigmaFinEquiv F ∧ ∀ x : ∀ i j, P (ts i j),
        A.op F (fun c => x (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
          A.op D fun i => A.op (E i) (x i) := by
  obtain ⟨F, hF⟩ := D.exists_isSubst E finSigmaFinEquiv
  exact ⟨F, ⟨hF, A.op_subst D E F hF⟩, fun F' hF' => hF'.1.unique hF⟩

/-- The source's form of associativity in an oriented planar algebra, with one diagram placed
into one hole: the operation of the result of placing `orientedHoleLoop` into the first hole of
`orientedTwoHoles`, the second hole being left as it is, is the operation of `orientedTwoHoles`
applied to the result of the operation of `orientedHoleLoop` on the first input and to the
second input. -/
theorem op_orientedTwoHolesLoop {P : List Bool → Type} (A : OrientedPlanarAlgebra P)
    (x : Fin 2 → P []) :
    A.op (OrientedPlanarArcDiagram.mk orientedTwoHolesLoop)
        (fun c => x (finSigmaFinEquiv.symm c).1) =
      A.op (OrientedPlanarArcDiagram.mk orientedTwoHoles)
        ![A.op (OrientedPlanarArcDiagram.mk orientedHoleLoop) fun _ => x 0, x 1] := by
  rw [A.op_subst _ _ _ isSubst_orientedTwoHoles_holeLoop fun i _ => x i]
  congr 1
  funext i
  fin_cases i
  · rfl
  · exact A.op_radial [] (OrientedPlanarArcDiagram.mk OrientedPlanarArcDiagramSanity.annulus)
      rfl (x 1)

/-- In every oriented planar algebra, the clockwise closed arc in a disk acts as the directed arc
across a disk placed into the hole of the diagram `handle 0`, which closes it up. -/
theorem op_circle_eq_op_handle_cap {P : List Bool → Type} (A : OrientedPlanarAlgebra P)
    (x : ∀ (_ : Fin 1) (j : Fin 0), P (Fin.elim0 j)) :
    A.op (OrientedPlanarArcDiagram.mk (TangleAlgebraSanity.circle false))
        (fun c => x (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) =
      A.op (OrientedPlanarArcDiagram.mk (TangleAlgebraSanity.handle 0))
        fun i => A.op (OrientedPlanarArcDiagram.mk TangleAlgebraSanity.cap) (x i) :=
  A.op_subst _ _ _ TangleAlgebraSanity.isSubst_handle_cap x

/-! ### A planar algebra regarded as an oriented planar algebra -/

/-- Every planar algebra can be regarded as an oriented planar algebra, in exactly one way. -/
theorem existsUnique_isOrientedForm {P : ℕ → Type} (A : PlanarAlgebraB P) :
    ∃! A' : OrientedPlanarAlgebra fun s => P s.length, A.IsOrientedForm A' := by
  refine ⟨A.toOriented, A.isOrientedForm_toOriented, fun A' h => ?_⟩
  obtain ⟨op, h1, h2⟩ := A'
  have hop : @op = @A.toOriented.op := by
    funext d ss s D x
    exact h D x
  subst hop
  rfl

/-- The planar algebra of products regarded as an oriented planar algebra: every oriented planar
arc diagram multiplies its inputs. -/
theorem isOrientedForm_prodAlgebra_op (M : Type) [CommMonoid M]
    {A' : OrientedPlanarAlgebra fun _ => M} (h : (prodAlgebra M).IsOrientedForm A') {d : ℕ}
    {ss : Fin d → List Bool} {s : List Bool} (D : OrientedPlanarArcDiagram (Fin d) ss s)
    (x : Fin d → M) : A'.op D x = ∏ i, x i :=
  h D x

/-- A planar algebra regarded as an oriented planar algebra does not see the directions of the
arcs: the two directions of a closed arc, which are different oriented planar arc diagrams, have
the same operation. -/
theorem isOrientedForm_op_circle {P : ℕ → Type} {A : PlanarAlgebraB P}
    {A' : OrientedPlanarAlgebra fun s => P s.length} (h : A.IsOrientedForm A')
    (x : ∀ c : Fin (∑ _i : Fin 1, 0),
      P (Fin.elim0 (finSigmaFinEquiv.symm c).2 : List Bool).length) :
    OrientedPlanarArcDiagram.mk (TangleAlgebraSanity.circle true) ≠
      OrientedPlanarArcDiagram.mk (TangleAlgebraSanity.circle false) ∧
    A'.op (OrientedPlanarArcDiagram.mk (TangleAlgebraSanity.circle true)) x =
      A'.op (OrientedPlanarArcDiagram.mk (TangleAlgebraSanity.circle false)) x :=
  ⟨TangleAlgebraSanity.circle_ne,
    (h (OrientedPlanarArcDiagram.mk (TangleAlgebraSanity.circle true)) x).trans
      (h (OrientedPlanarArcDiagram.mk (TangleAlgebraSanity.circle false)) x).symm⟩

/-- A planar algebra regarded as an oriented planar algebra still sees the regions: in the planar
algebra `visibleAlgebra` regarded as an oriented one, a mark placed into the hole of the diagram
with a closed arc round the hole is not seen from the outer circle. -/
theorem isOrientedForm_visibleAlgebra_op {A' : OrientedPlanarAlgebra fun s => Visible s.length}
    (h : visibleAlgebra.IsOrientedForm A') :
    ¬ (A'.op (OrientedPlanarArcDiagram.mk orientedHoleLoop) fun _ => marked).mark none := by
  rw [h]
  exact visibleAlgebra_op_holeLoop.2

/-- In an additive commutative monoid, the sum of the inputs is an operation for every planar arc
diagram, and these operations form a planar algebra. -/
def sumAlgebra (M : Type) [AddCommMonoid M] : PlanarAlgebraB fun _ => M where
  op _ x := ∑ i, x i
  op_radial _ _ _ x := Fintype.sum_unique _
  op_subst _ _ _ _ _ _ x := by
    rw [← Fintype.sum_sigma']
    exact Fintype.sum_equiv finSigmaFinEquiv.symm _ _ fun _ => rfl

/-- An oriented planar algebra on the sets of a planar algebra need not be that planar algebra
regarded as an oriented one: on the natural numbers, the sums regarded as an oriented planar
algebra are not the products regarded as an oriented planar algebra, since the diagram with two
holes and no arcs adds in the one and multiplies in the other. -/
theorem not_isOrientedForm_sumAlgebra :
    ¬ (prodAlgebra ℕ).IsOrientedForm (sumAlgebra ℕ).toOriented := by
  intro h
  have h2 := h (OrientedPlanarArcDiagram.mk orientedTwoHoles) ![2, 3]
  revert h2
  decide

/-- An oriented planar algebra in which two oriented planar arc diagrams that differ only by the
directions of their arcs have different operations is not a planar algebra regarded as an
oriented one. -/
theorem not_isOrientedForm_of_op_ne {P : ℕ → Type} {A : PlanarAlgebraB P}
    {A' : OrientedPlanarAlgebra fun s => P s.length} {d : ℕ} {ss : Fin d → List Bool}
    {s : List Bool} (D D' : OrientedPlanarArcDiagram (Fin d) ss s)
    (hD : D.toPlanarArcDiagram = D'.toPlanarArcDiagram) (hne : A'.op D ≠ A'.op D') :
    ¬ A.IsOrientedForm A' := by
  intro h
  apply hne
  funext x
  rw [h D x, h D' x, hD]

/-! ### Morphisms -/

/-- The identity maps form a morphism. -/
theorem isMorphism_id {P : List Bool → Type} (A : OrientedPlanarAlgebra P) :
    A.IsMorphism A fun _ x => x :=
  fun _ _ => rfl

/-- Morphisms compose. -/
theorem isMorphism_comp {P Q R : List Bool → Type} {A : OrientedPlanarAlgebra P}
    {B : OrientedPlanarAlgebra Q} {C : OrientedPlanarAlgebra R} {Φ : ∀ s, P s → Q s}
    {Ψ : ∀ s, Q s → R s} (hΦ : A.IsMorphism B Φ) (hΨ : B.IsMorphism C Ψ) :
    A.IsMorphism C fun s x => Ψ s (Φ s x) :=
  fun D x => (congrArg (Ψ _) (hΦ D x)).trans (hΨ D _)

/-- A homomorphism of commutative monoids gives a morphism between the planar algebras of
products. -/
theorem isMorphism_prodAlgebra {M N : Type} [CommMonoid M] [CommMonoid N] (f : M →* N) :
    (prodAlgebra M).toOriented.IsMorphism (prodAlgebra N).toOriented fun _ => f :=
  fun _ x => map_prod f x Finset.univ

/-- Adding one is not a morphism of the planar algebra of products of natural numbers to itself:
a diagram without holes gives the element `1`, which is not preserved. -/
theorem not_isMorphism_succ :
    ¬ (prodAlgebra ℕ).toOriented.IsMorphism (prodAlgebra ℕ).toOriented fun _ n => n + 1 := by
  intro h
  have h1 := h (OrientedPlanarArcDiagram.mk TangleAlgebraSanity.cap) fun i : Fin 0 => i.elim0
  revert h1
  decide

/-- A map between commutative monoids, taken for every string, is a morphism between the planar
algebras of products exactly when it preserves the unit and products: the diagram without holes
gives the unit, and the diagram with two holes and no arcs gives the product of two elements. -/
theorem isMorphism_prodAlgebra_iff {M N : Type} [CommMonoid M] [CommMonoid N] (f : M → N) :
    (prodAlgebra M).toOriented.IsMorphism (prodAlgebra N).toOriented (fun _ => f) ↔
      f 1 = 1 ∧ ∀ a b, f (a * b) = f a * f b := by
  constructor
  · intro h
    refine ⟨?_, fun a b => ?_⟩
    · exact h (OrientedPlanarArcDiagram.mk TangleAlgebraSanity.cap) fun i : Fin 0 => i.elim0
    · have h2 := h (OrientedPlanarArcDiagram.mk orientedTwoHoles) ![a, b]
      simpa [toOriented_prodAlgebra_op, Fin.prod_univ_two] using h2
  · rintro ⟨h1, hmul⟩
    exact isMorphism_prodAlgebra ⟨⟨f, h1⟩, hmul⟩

/-- The factorial preserves the unit of the natural numbers but is not a morphism of their planar
algebra of products: a morphism has to commute with the diagrams with several holes as well. -/
theorem not_isMorphism_factorial :
    ¬ (prodAlgebra ℕ).toOriented.IsMorphism (prodAlgebra ℕ).toOriented
      fun _ => Nat.factorial := by
  intro h
  have h2 := h (OrientedPlanarArcDiagram.mk orientedTwoHoles) ![2, 3]
  revert h2
  decide

/-- The weight of a string of in and out symbols: the number of its symbols in minus the number
of its symbols out. -/
def weight (s : List Bool) : ℤ := ∑ q : Fin s.length, if s.get q then 1 else -1

/-- In an oriented arc diagram, the weight of the string of the outer circle is the sum of the
weights of the strings of the holes: every arc starts at one marked point and stops at
another. -/
theorem weight_eq_sum {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : ArcDiagram (Fin d) (fun i => (ss i).length) s.length) (hD' : D.IsOrientedBy ss s) :
    weight s = ∑ i, weight (ss i) := by
  have key : ∑ x : ArcEnd (Fin d) (fun i => (ss i).length) s.length,
      (if isStart ss s x then (1 : ℤ) else -1) = 0 := by
    have h1 := Equiv.sum_comp D.pairPerm
      fun x : ArcEnd (Fin d) (fun i => (ss i).length) s.length =>
        if isStart ss s x then (1 : ℤ) else -1
    have h2 : ∀ x, (if isStart ss s (D.pairPerm x) then (1 : ℤ) else -1) =
        -(if isStart ss s x then (1 : ℤ) else -1) := by
      intro x
      have := hD' x
      change (if isStart ss s (D.pair x) then (1 : ℤ) else -1) = _
      rw [this]
      cases isStart ss s x <;> simp
    simp only [h2, Finset.sum_neg_distrib] at h1
    omega
  rw [Fintype.sum_sum_type, Fintype.sum_sigma] at key
  have h3 : ∀ i, ∑ p : Fin (ss i).length,
      (if isStart ss s (Sum.inr ⟨i, p⟩) then (1 : ℤ) else -1) = -weight (ss i) := by
    intro i
    rw [weight, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    change (if (!(ss i).get p) then (1 : ℤ) else -1) = _
    cases (ss i).get p <;> simp
  simp only [h3, Finset.sum_neg_distrib] at key
  have h4 : ∑ q : Fin s.length, (if isStart ss s (Sum.inl q) then (1 : ℤ) else -1) = weight s :=
    rfl
  rw [h4] at key
  omega

/-- A morphism that sees the directions: in the planar algebra of products of a commutative
group, multiplying the elements attached to the string `s` by `u ^ weight s` is a morphism. -/
theorem isMorphism_zpow_weight {G : Type} [CommGroup G] (u : G) :
    (prodAlgebra G).toOriented.IsMorphism (prodAlgebra G).toOriented
      fun s x => u ^ weight s * x := by
  intro d ss s D x
  change u ^ weight s * ∏ i, x i = ∏ i, (u ^ weight (ss i) * x i)
  rw [Finset.prod_mul_distrib, weight_eq_sum D.toArcDiagram D.oriented]
  exact congrArg (· * ∏ i, x i) (map_prod (zpowersHom G u)
    (fun i => Multiplicative.ofAdd (weight (ss i))) Finset.univ)

/-- Multiplying the elements attached to the string `s` by `2 ^ s.length`, without regard to the
directions, is not a morphism of the planar algebra of products of natural numbers: the directed
arc gives `1`, which goes to `4`. -/
theorem not_isMorphism_pow_length :
    ¬ (prodAlgebra ℕ).toOriented.IsMorphism (prodAlgebra ℕ).toOriented
      fun s n => 2 ^ s.length * n := by
  intro h
  have h1 := h (OrientedPlanarArcDiagram.mk TangleAlgebraSanity.cap) fun i : Fin 0 => i.elim0
  revert h1
  decide

/-- The class modulo homotopy of a class of formal complexes: isomorphic complexes are
isomorphic modulo homotopy. -/
noncomputable def homotopyClass (k : ℕ) :
    Quotient (CategoryTheory.isIsomorphicSetoid (Kom (CategoryTheory.Mat_ (Cob3l k)))) →
      Quotient (CategoryTheory.isIsomorphicSetoid (KomH (CategoryTheory.Mat_ (Cob3l k)))) :=
  Quotient.map (fun Ω => ⟨Ω⟩) fun _ _ h =>
    (KomH.nonempty_iso_iff _ _).2 (h.elim fun a => Kom.nonempty_homotopyEquiv_of_iso a)

/-- Passing to the classes modulo homotopy is a morphism from the planar algebra of formal
complexes of cobordisms to the planar algebra of formal complexes modulo homotopy, both regarded
as oriented planar algebras. -/
theorem isMorphism_homotopyClass :
    komPlanarAlgebra.toOriented.IsMorphism komHPlanarAlgebra.toOriented
      fun s => homotopyClass s.length := by
  intro d ss s D x
  obtain ⟨Ω, rfl⟩ : ∃ Ω : ∀ i, Kom (CategoryTheory.Mat_ (Cob3l (ss i).length)),
      x = fun i => Quotient.mk _ (Ω i) :=
    ⟨fun i => (x i).out, funext fun i => (Quotient.out_eq (x i)).symm⟩
  exact (congrArg (homotopyClass s.length)
    (komPlanarAlgebra_op D.toPlanarArcDiagram Ω)).trans
    (komHPlanarAlgebra_op D.toPlanarArcDiagram Ω).symm

end BarNatan.PlanarAlgebraSanity
