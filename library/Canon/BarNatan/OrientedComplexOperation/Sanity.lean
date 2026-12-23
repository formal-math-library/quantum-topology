/-
Tests of the operation of an oriented planar arc diagram on formal complexes.
-/
import Canon.BarNatan.OrientedComplexOperation
import Canon.BarNatan.ComplexOperation.Sanity
import Canon.BarNatan.OrientedPlanarArcDiagram.Sanity

/-!
# Tests of `BarNatan.OrientedPlanarArcDiagram.complexOp`

* The complex of an oriented diagram is that of the wiring diagram of any of its records, and it
  does not depend on the directions: the counterclockwise and the clockwise closed arc are
  different oriented diagrams that make the same complex.
* Chain objects: every summand is the smoothing obtained by placing the chosen smoothings into
  the input disks, the degrees adding up; the closed arcs of the diagram are closed curves of
  every summand, and the closed arc alone makes of no complexes the complex whose one summand is
  one closed curve, in degree `0`.
* The differential: on three complexes side by side the sign of the third differential is
  `(-1)` to the sum of the first two degrees.
* The radial diagram acts as the identity, the operations compose along the placing of oriented
  diagrams into input disks, and homotopy equivalences transfer.
-/

namespace BarNatan.OrientedComplexOperationSanity

open CategoryTheory BarNatan

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-! ### The directions play no role -/

/-- **The complex of an oriented planar arc diagram is the complex of the wiring diagram of any
of its records.** -/
theorem complexOp_mk (c : OrientedPlanarArcCode (Fin d) ss s)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ss i).length))) :
    (OrientedPlanarArcDiagram.mk c).complexOp Ω =
      c.toPlanarArcCode.toArcDiagram.complexOp c.toPlanarArcCode.planar Ω :=
  rfl

/-- Oriented diagrams that are the same diagram when the directions are forgotten make the same
complex of the same complexes. -/
theorem complexOp_eq_of_toPlanarArcDiagram_eq {D D' : OrientedPlanarArcDiagram (Fin d) ss s}
    (h : D.toPlanarArcDiagram = D'.toPlanarArcDiagram)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ss i).length))) : D.complexOp Ω = D'.complexOp Ω :=
  ComplexOperationSanity.complexOp_eq_of_toArcDiagram_eq (congrArg _ h) Ω

/-- **The counterclockwise and the clockwise closed arc**: two different oriented planar arc
diagrams that make the same complex. -/
theorem complexOp_circle (ss : Fin 0 → List Bool) :
    OrientedPlanarArcDiagram.mk (OrientedPlanarArcDiagramSanity.circle ss true) ≠
        OrientedPlanarArcDiagram.mk (OrientedPlanarArcDiagramSanity.circle ss false) ∧
      ∀ Ω : ∀ i, Kom (Mat_ (Cob3l (ss i).length)),
        (OrientedPlanarArcDiagram.mk (OrientedPlanarArcDiagramSanity.circle ss true)).complexOp Ω =
          (OrientedPlanarArcDiagram.mk
            (OrientedPlanarArcDiagramSanity.circle ss false)).complexOp Ω :=
  ⟨OrientedPlanarArcDiagramSanity.ne_circle ss, fun _ => rfl⟩

/-! ### Chain objects -/

/-- **The chain objects of the complex of an oriented planar arc diagram.**  Every summand of
the chain object in degree `r` chooses in each input disk `i` a degree and a summand of the
chain object of `Ω i` in that degree, a smoothing, the degrees adding up to `r`; the summand is
the smoothing obtained by placing the chosen smoothings into the input disks of the diagram. -/
theorem complexOp_X (D : OrientedPlanarArcDiagram (Fin d) ss s)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ss i).length))) (r : ℤ) (x : ((D.complexOp Ω).obj.X r).ι) :
    ∑ i, ((x.1 i).1 : ℤ) = r ∧ ((D.complexOp Ω).obj.X r).X x =
      Cob3l.of (D.toArcDiagram.smoothing fun i =>
        (((Ω i).obj.X (x.1 i).1).X (x.1 i).2).smoothing) :=
  ⟨x.2, rfl⟩

/-- **The closed arcs of an oriented planar arc diagram are closed curves of every summand** of
every chain object of its complexes. -/
theorem loops_le_card_loop (D : OrientedPlanarArcDiagram (Fin d) ss s)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ss i).length))) (r : ℤ) (x : ((D.complexOp Ω).obj.X r).ι) :
    D.toArcDiagram.loops ≤ Fintype.card (((D.complexOp Ω).obj.X r).X x).smoothing.Loop :=
  ComplexOperationSanity.loops_le_card_loop D.toPlanarArcDiagram Ω r x

/-- Nothing is placed into a disk without input disks and without arc ends: no closed curve is
made of arcs joined along seams. -/
theorem isEmpty_substLoop (ss : Fin 0 → List Bool)
    (G : ArcDiagram (Fin 0) (fun i => (ss i).length) 0)
    (E : ∀ i : Fin 0, ArcDiagram (Fin 0) (fun j => j.elim0) (ss i).length) :
    IsEmpty (G.SubstLoop E) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨q, -⟩ := c
  induction q using Quotient.inductionOn with
  | _ z =>
    rcases z with (q | ⟨i, -⟩) | ⟨i, -⟩
    · exact q.elim0
    · exact i.elim0
    · exact i.elim0

/-- **Without input disks and arc ends the closed curves of every summand are the closed arcs of
the diagram.**  A diagram in a disk without input disks is applied to no complexes; every summand
of the complex that it makes has exactly as many closed curves as the diagram has closed arcs. -/
theorem card_loop_complexOp (ss : Fin 0 → List Bool)
    (D : OrientedPlanarArcDiagram (Fin 0) ss [])
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ss i).length))) (r : ℤ) (x : ((D.complexOp Ω).obj.X r).ι) :
    Fintype.card (((D.complexOp Ω).obj.X r).X x).smoothing.Loop = D.toArcDiagram.loops := by
  have e : (((D.complexOp Ω).obj.X r).X x).smoothing.Loop ≃ Fin D.toArcDiagram.loops :=
    { toFun := fun y => Sum.elim id (fun z => Sum.elim (fun a => a.1.elim0)
        (fun c => ((isEmpty_substLoop ss _ _).false c).elim) z) y
      invFun := Sum.inl
      left_inv := by
        rintro (a | ⟨i, -⟩ | c)
        · rfl
        · exact i.elim0
        · exact ((isEmpty_substLoop ss _ _).false c).elim
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

/-- **The closed arc alone.**  The closed arc in a disk without input disks, with either
direction, makes of no complexes a complex all of whose summands are one closed curve. -/
theorem card_loop_complexOp_circle (ss : Fin 0 → List Bool) (inside : Bool)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ss i).length))) (r : ℤ)
    (x : (((OrientedPlanarArcDiagram.mk
      (OrientedPlanarArcDiagramSanity.circle ss inside)).complexOp Ω).obj.X r).ι) :
    Fintype.card ((((OrientedPlanarArcDiagram.mk
      (OrientedPlanarArcDiagramSanity.circle ss inside)).complexOp Ω).obj.X r).X x).smoothing.Loop
        = 1 :=
  card_loop_complexOp ss _ Ω r x

/-- The closed arc alone makes of no complexes a complex that is not zero in degree `0`: its
chain object there has a summand. -/
theorem nonempty_complexOp_circle (ss : Fin 0 → List Bool) (inside : Bool)
    (Ω : ∀ i, Kom (Mat_ (Cob3l (ss i).length))) :
    Nonempty (((OrientedPlanarArcDiagram.mk
      (OrientedPlanarArcDiagramSanity.circle ss inside)).complexOp Ω).obj.X 0).ι :=
  ⟨⟨fun i => i.elim0, rfl⟩⟩

/-! ### The differential: the sign counts all earlier input disks -/

/-- The diagram with three input disks and no arc, which has no arc to direct. -/
def threeHoles : OrientedPlanarArcCode (Fin 3) (fun _ => []) [] :=
  .mk ComplexOperationSanity.threeHoles Fin.elim0 (fun l => l.elim0)

/-- **Three input disks: the sign counts all earlier ones.**  The diagram `threeHoles` places
three complexes side by side, each with the smoothing `O` in the degrees `0` and `1` and the
differential `w i` times the identity.  From tridegree `(1, 0, 0)` to tridegree `(1, 0, 1)` the
entry of the differential is minus the differential of the third complex: the sign is `(-1)` to
the sum `1 + 0` of the first two degrees. -/
theorem complexOp_threeHoles_d_third (O : Smoothing 0) (w : Fin 3 → ℤ) :
    (((OrientedPlanarArcDiagram.mk threeHoles).complexOp
        fun i => ComplexOperationSanity.scalarKom O (w i)).obj.d 1 (1 + 1) :
      Mat_.Hom (operationObj
          (ComplexOperationSanity.triple.coblOp ComplexOperationSanity.triple_isDrawable)
          (fun i => (ComplexOperationSanity.scalarKom O (w i)).obj)
          (fun i => nonzeroDegrees (ComplexOperationSanity.scalarKom O (w i))) 1)
        (operationObj
          (ComplexOperationSanity.triple.coblOp ComplexOperationSanity.triple_isDrawable)
          (fun i => (ComplexOperationSanity.scalarKom O (w i)).obj)
          (fun i => nonzeroDegrees (ComplexOperationSanity.scalarKom O (w i))) (1 + 1)))
      (ComplexOperationSanity.scalarSummand O w ![1, 0, 0] 1 (by decide) (by decide))
      (ComplexOperationSanity.scalarSummand O w ![1, 0, 1] (1 + 1) (by decide) (by decide)) =
      (-w 2) • 𝟙 (Cob3l.of (ComplexOperationSanity.triple.smoothing fun _ => O)) :=
  ComplexOperationSanity.complexOp_threeHoles_d_third O w

/-- **Three input disks: the degrees.**  The complex that the diagram `threeHoles` makes of
three complexes with the smoothing `O` in the degrees `0` and `1` is zero exactly outside the
degrees `0`, …, `3`. -/
theorem isZero_complexOp_threeHoles_X_iff (O : Smoothing 0) (w : Fin 3 → ℤ) (n : ℤ) :
    Limits.IsZero (((OrientedPlanarArcDiagram.mk threeHoles).complexOp
      fun i => ComplexOperationSanity.scalarKom O (w i)).obj.X n) ↔ n < 0 ∨ 3 < n :=
  ComplexOperationSanity.isZero_complexOp_threeHoles_X_iff O w n

/-! ### The unit, the composition and homotopy equivalences -/

/-- **The radial diagram acts as the identity**: an oriented planar arc diagram with one input
disk whose arc ends are joined to those of the outer boundary by radial arcs sends every formal
complex to an isomorphic one. -/
theorem complexOp_radial (D : OrientedPlanarArcDiagram (Fin 1) (fun _ => s) s)
    (h : D.toArcDiagram = ArcDiagram.radial s.length) (Ω : Kom (Mat_ (Cob3l s.length))) :
    Nonempty (D.complexOp (fun _ => Ω) ≅ Ω) :=
  ComplexOperationSanity.complexOp_radial D.toPlanarArcDiagram h Ω

/-- **The operations compose.**  When the oriented planar arc diagram `F` is the result of
placing the oriented diagrams `E i` into the input disks of `D`, the complex that `F` makes of
formal complexes is isomorphic to the complex obtained by letting first the diagrams `E i` act
and then `D`. -/
theorem complexOp_subst (D : OrientedPlanarArcDiagram (Fin d) ss s) {n : Fin d → ℕ}
    {ts : ∀ i, Fin (n i) → List Bool}
    (E : ∀ i, OrientedPlanarArcDiagram (Fin (n i)) (ts i) (ss i))
    (F : OrientedPlanarArcDiagram (Fin (∑ i, n i))
      (fun c => ts (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) s)
    (h : D.IsSubst E finSigmaFinEquiv F) (Ω : ∀ i j, Kom (Mat_ (Cob3l (ts i j).length))) :
    Nonempty (F.complexOp (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
      D.complexOp fun i => (E i).complexOp (Ω i)) :=
  ComplexOperationSanity.complexOp_subst D.toPlanarArcDiagram
    (fun i => (E i).toPlanarArcDiagram) F.toPlanarArcDiagram h.toPlanarArcDiagram_isSubst Ω

/-- **Homotopy equivalences transfer.**  An oriented planar arc diagram sends families of formal
complexes that are homotopy equivalent input by input to homotopy equivalent formal complexes. -/
theorem complexOp_homotopyEquiv (D : OrientedPlanarArcDiagram (Fin d) ss s)
    {Ω Ω' : ∀ i, Kom (Mat_ (Cob3l (ss i).length))}
    (e : ∀ i, HomotopyEquiv (Ω i).obj (Ω' i).obj) :
    Nonempty (HomotopyEquiv (D.complexOp Ω).obj (D.complexOp Ω').obj) :=
  ComplexOperationSanity.complexOp_homotopyEquiv D.toPlanarArcDiagram e

end BarNatan.OrientedComplexOperationSanity
