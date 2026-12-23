import Canon.BarNatan.DottedOperation
import Canon.BarNatan.ComplexOperation.Sanity
import Canon.BarNatan.DotlOperation.Sanity
import Canon.BarNatan.DottedPlanar.Sanity
import Canon.BarNatan.PlanarComposition.Sanity
import Canon.Lemmas.BarNatan.ComplexOperation
import Canon.Lemmas.BarNatan.DottedBracketOperation
import Canon.Lemmas.BarNatan.DottedInvariance
import Canon.Lemmas.BarNatan.DottedPlanarAlgebra
import Canon.Lemmas.BarNatan.DottedPlanarFunctor
import Canon.Lemmas.BarNatan.DottedPlanarLaws
import Canon.Lemmas.BarNatan.DottedPlanarMap
import Canon.Lemmas.BarNatan.SlotAdditive

/-!
# Tests for the operation of a planar arc diagram on complexes of dotted cobordisms

* The functor `BarNatan.ArcDiagram.shiftedDotOp` of a planar arc diagram on the dotted
  cobordisms of degree `0`: it places smoothings into the holes and adds the shifts; on the
  classes of dotted cobordisms it is the class of the glued dotted cobordism, whose degree is
  the sum of the degrees; forgetting the shifts gives the operation
  `BarNatan.ArcDiagram.dotlMap` on `Cob³•/l`; it is `R`-linear in each hole and not additive in
  the family as a whole.
* A dotted curtain along a strand through two holes: the dot stays on the glued curtain, and
  the shifts add.
* For the complex `BarNatan.ArcDiagram.dottedComplexOp` of a planar wiring diagram: the chain
  objects are the smoothings obtained by placing smoothings into the holes, with the sum of the
  shifts; the differential is the prescribed one, the signed sum of the diagram applied to one
  differential and identities; homotopy equivalences in the holes give a homotopy equivalence.
* For planar arc diagrams up to planar isotopy, `BarNatan.PlanarArcDiagram.dottedComplexOp`:
  the complex is that of the wiring diagram of any record of the diagram; its chain objects,
  with the closed arcs of the diagram among their closed curves, and its differential;
  morphisms in the holes induce a morphism, functorially and compatibly with homotopies; the
  unit law: the radial diagram gives back the complex in its hole, up to isomorphism; the
  operations compose; so they are the operations of a planar algebra on the classes of formal
  complexes modulo homotopy.
* Two crossings in the two holes of the diagram of the Hopf link: every chain object, with its
  shift, and the square of saddles with its one minus sign.
* The Khovanov complex over dotted cobordisms of a tangle diagram composed of tangle diagrams
  in the holes of a planar arc diagram is the complex that the diagram makes of the Khovanov
  complexes of the pieces; on the classes modulo homotopy, the Khovanov complex is a morphism
  of planar algebras from the oriented tangles.
-/

namespace BarNatan

namespace DottedOperationSanity

open CategoryTheory ComplexOperationSanity

variable {R : Type} [CommRing R]

/-! ### The functor of a planar arc diagram on dotted cobordisms of degree `0` -/

section Functor

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- The class of a dotted cobordism of degree `m - m'` from `O` to `O'`, as a morphism of degree
`0` from `O{m}` to `O'{m'}`. -/
noncomputable def dotHom {O O' : Smoothing k} (m m' : ℤ) (C : DottedCobordism O O')
    (hC : C.deg = m - m') : ShiftedDotted.of R O m ⟶ ShiftedDotted.of R O' m' :=
  ShiftedDotted.homMk R (Cob3Dotl.homMk R C)
    (show Cob3Dotl.homMk R C ∈ Cob3Dotl.homogeneous R O O' (m - m') from
      hC ▸ Cob3Dotl.homMk_mem_homogeneous C)

/-- **Objects.**  The operation of a planar arc diagram places the smoothings into its holes and
adds their shifts. -/
theorem shiftedDotOp_obj (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (O : ∀ i, Smoothing (ks i)) (m : ι → ℤ) :
    (D.shiftedDotOp (R := R) hD).obj (fun i => ShiftedDotted.of R (O i) (m i)) =
      ShiftedDotted.of R (D.smoothing O) (∑ i, m i) :=
  rfl

/-- **Degrees add.**  The dotted cobordism glued from dotted cobordisms of the degrees
`m i - m' i` has degree `∑ i, m i - ∑ i, m' i`, every dot counting `-2`. -/
theorem deg_dotMap_sub (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {O O' : ∀ i, Smoothing (ks i)} (m m' : ι → ℤ) (C : ∀ i, DottedCobordism (O i) (O' i))
    (hC : ∀ i, (C i).deg = m i - m' i) : (D.dotMap C).deg = ∑ i, m i - ∑ i, m' i := by
  rw [D.deg_dotMap hD C, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => hC i

/-- **Morphisms.**  The operation of a planar arc diagram sends the classes of dotted cobordisms
of degree `0` between shifted smoothings, one in each hole, to the class of the dotted cobordism
glued from them, between the glued smoothings with the sums of the shifts. -/
theorem shiftedDotOp_map_dotHom (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {O O' : ∀ i, Smoothing (ks i)} (m m' : ι → ℤ) (C : ∀ i, DottedCobordism (O i) (O' i))
    (hC : ∀ i, (C i).deg = m i - m' i) :
    (D.shiftedDotOp (R := R) hD).map
        ((fun i => dotHom (m i) (m' i) (C i) (hC i) :
          ∀ i, ShiftedDotted.of R (O i) (m i) ⟶ ShiftedDotted.of R (O' i) (m' i)) :
        (fun i => ShiftedDotted.of R (O i) (m i)) ⟶ fun i => ShiftedDotted.of R (O' i) (m' i)) =
      dotHom (∑ i, m i) (∑ i, m' i) (D.dotMap C) (deg_dotMap_sub D hD m m' C hC) :=
  WideSubcategory.hom_ext _ (D.dotlMap_homMk R hD C)

/-- **Forgetting the shifts** turns the operation on the dotted cobordisms of degree `0` into
the operation of the diagram on the morphisms of `Cob³•/l`. -/
theorem forget_map_shiftedDotOp (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, ShiftedDotted R (ks i)} (f : ∀ i, X i ⟶ Y i) :
    (ShiftedDotted.forget R k).map ((D.shiftedDotOp hD).map (f : X ⟶ Y)) =
      D.dotlMap R hD fun i => (ShiftedDotted.forget R (ks i)).map (f i) :=
  rfl

/-- The operation is additive in the morphism placed into one hole. -/
theorem isSlotAdditive_shiftedDotOp (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    IsSlotAdditive (D.shiftedDotOp (R := R) hD) :=
  D.isSlotAdditive_shiftedDotOp R hD

/-- The operation is `R`-linear in the morphism placed into one hole. -/
theorem shiftedDotOp_map_update_smul (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, ShiftedDotted R (ks i)} (f : ∀ i, X i ⟶ Y i) (i : ι) (a : R) (g : X i ⟶ Y i) :
    (D.shiftedDotOp hD).map (Function.update f i (a • g) : X ⟶ Y) =
      a • (D.shiftedDotOp hD).map (Function.update f i g : X ⟶ Y) := by
  have key : ∀ u : X i ⟶ Y i, (fun j => (Function.update f i u j).hom) =
      Function.update (fun j => (f j).hom) i u.hom := fun u =>
    funext fun j => Function.apply_update (fun j (u : X j ⟶ Y j) => u.hom) f i u j
  refine WideSubcategory.hom_ext _ ?_
  change D.dotlMap R hD (fun j => (Function.update f i (a • g) j).hom) =
    a • D.dotlMap R hD (fun j => (Function.update f i g j).hom)
  rw [key, key]
  exact D.dotlMap_update_smul R hD (X := fun j => (X j).obj.obj) (Y := fun j => (Y j).obj.obj)
    (fun j => (f j).hom) i a g.hom

/-- The operation is not additive in the family as a whole: multiplying the morphism in every
hole by `2` multiplies the result by `2` for each hole. -/
theorem shiftedDotOp_map_two_zsmul (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, ShiftedDotted R (ks i)} (f : ∀ i, X i ⟶ Y i) :
    (D.shiftedDotOp hD).map ((fun i => (2 : ℤ) • f i : ∀ i, X i ⟶ Y i) : X ⟶ Y) =
      (2 : ℤ) ^ Fintype.card ι • (D.shiftedDotOp hD).map (f : X ⟶ Y) := by
  have h := (isSlotAdditive_shiftedDotOp D hD).map_zsmul (fun _ => (2 : ℤ)) f
  rw [Finset.prod_const, Finset.card_univ] at h
  exact h

/-- **The radial diagram.**  The operation of the radial diagram, a disk with one concentric hole
joined to the outer boundary by `k` radial arcs, is naturally isomorphic to the identity: it
gives back the smoothing in its hole with the same shift, up to the names of its loops. -/
theorem shiftedDotOp_radial :
    Nonempty ((ArcDiagram.radial k).shiftedDotOp (R := R) (ArcDiagram.isDrawable_radial k) ≅
      Pi.eval (fun _ : Fin 1 => ShiftedDotted R k) default) :=
  ⟨ArcDiagram.shiftedDotOpRadialIso R (ArcDiagram.isDrawable_radial k)⟩

end Functor

/-! ### Dotted curtains along a strand -/

section Strand

open PlanarCompositionSanity DottedPlanarSanity

/-- The degrees of the curtain with one dot, from the arc shifted by `a` to the arc shifted by
`a + 2`, and of the curtain without dots of the arc shifted by `b`, are the differences of the
shifts. -/
theorem deg_dottedCurtain_sub (a b : ℤ) (i : Fin 2) :
    (dottedCurtain (![1, 0] i)).deg = ![a, b] i - ![a + 2, b] i := by
  have h := deg_dottedCurtain
  fin_cases i
  · exact h.1.trans (by simp)
  · exact h.2.trans (by simp)

/-- **A dot in one hole.**  The strand sends the curtain with one dot, from the arc shifted by
`a` to the arc shifted by `a + 2`, and the curtain without dots of the arc shifted by `b` to the
class of the glued dotted cobordism, from the glued smoothing shifted by `a + b` to the glued
smoothing shifted by `a + 2 + b`; the glued surface is the curtain over the strand with one dot
and the cylinder over the closed arc without dot. -/
theorem shiftedDotOp_strand (a b : ℤ) :
    (strand.shiftedDotOp (R := R) strand_isDrawable).map
        ((fun i => dotHom (![a, b] i) (![a + 2, b] i) (dottedCurtain (![1, 0] i))
            (deg_dottedCurtain_sub a b i) :
          ∀ i, ShiftedDotted.of R arc (![a, b] i) ⟶ ShiftedDotted.of R arc (![a + 2, b] i)) :
        (fun i => ShiftedDotted.of R arc (![a, b] i)) ⟶
          fun i => ShiftedDotted.of R arc (![a + 2, b] i)) =
      dotHom (∑ i, ![a, b] i) (∑ i, ![a + 2, b] i)
        (strand.dotMap fun i => dottedCurtain (![1, 0] i))
        (deg_dotMap_sub strand strand_isDrawable _ _ _ (deg_dottedCurtain_sub a b)) ∧
      (∑ i, ![a, b] i = a + b ∧ ∑ i, ![a + 2, b] i = a + 2 + b) ∧
      (∀ q : Fin 2, (strand.dotMap fun i => dottedCurtain (![1, 0] i)).dots (Sum.inl q) = 1) ∧
      (strand.dotMap fun i => dottedCurtain (![1, 0] i)).dots
        (Sum.inr (Sum.inl (Sum.inl (0 : Fin 1)))) = 0 :=
  ⟨shiftedDotOp_map_dotHom strand strand_isDrawable _ _ _ (deg_dottedCurtain_sub a b),
    ⟨by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two]⟩, by decide +kernel,
    by decide +kernel⟩

end Strand

/-! ### The complex of a planar wiring diagram -/

section Complex

variable {k d : ℕ} {ks : Fin d → ℕ}

/-- **The chain objects of the operation of a planar arc diagram.**  Every summand of the chain
object in degree `r` chooses in each hole `i` a degree and a summand of the chain object of
`Ω i` in that degree, a shifted smoothing, the degrees adding up to `r`; the summand is the
smoothing obtained by placing the chosen smoothings into the holes of the diagram, shifted by
the sum of their shifts. -/
theorem arcDiagram_dottedComplexOp_X (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) (r : ℤ)
    (x : ((D.dottedComplexOp hD Ω).obj.X r).ι) :
    ∑ i, ((x.1 i).1 : ℤ) = r ∧ ((D.dottedComplexOp hD Ω).obj.X r).X x =
      ShiftedDotted.of R
        (D.smoothing fun i =>
          Cob3Dotl.smoothing R (((Ω i).obj.X (x.1 i).1).X (x.1 i).2).obj.obj)
        (∑ i, (((Ω i).obj.X (x.1 i).1).X (x.1 i).2).obj.shift) :=
  ⟨x.2, rfl⟩

/-- **The differential of the operation of a planar arc diagram is the prescribed one**: its
entries are the signed sums, over the holes, of the diagram applied to one differential and to
identities.  The default of the construction for functors is not used, the operation of the
diagram on dotted cobordisms being additive in each hole. -/
theorem arcDiagram_dottedComplexOp_d_apply (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) (r : ℤ)
    (x : (operationObj (D.shiftedDotOp hD) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj (D.shiftedDotOp hD) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) (r + 1)).ι) :
    ((D.dottedComplexOp hD Ω).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.shiftedDotOp hD) (fun i => (Ω i).obj)
        (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj (D.shiftedDotOp hD) (fun i => (Ω i).obj)
          (fun i => nonzeroDegrees (Ω i)) (r + 1))) x y =
      operationEntry (D.shiftedDotOp hD) (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i))
        x.1 y.1 :=
  complexOperation_d_apply (isSlotAdditive_shiftedDotOp D hD) Ω r x y

/-- The differential of the operation of a planar arc diagram, when one hole moves: for two
summands that choose the same shifted smoothing in every hole other than `i`, the entry of the
differential is `(-1)` to the sum of the degrees chosen before `i`, times the diagram applied to
the entry of the differential of `Ω i` in the hole `i` and to identities in the other holes. -/
theorem arcDiagram_dottedComplexOp_d_apply_of_eq (D : ArcDiagram (Fin d) ks k)
    (hD : D.IsDrawable) (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) (r : ℤ)
    (x : (operationObj (D.shiftedDotOp hD) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj (D.shiftedDotOp hD) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) (r + 1)).ι)
    (i : Fin d) (h : ∀ l, l ≠ i → x.1 l = y.1 l) :
    ((D.dottedComplexOp hD Ω).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.shiftedDotOp hD) (fun i => (Ω i).obj)
        (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj (D.shiftedDotOp hD) (fun i => (Ω i).obj)
          (fun i => nonzeroDegrees (Ω i)) (r + 1))) x y =
      (-1 : ℤ) ^ (∑ l ∈ Finset.univ.filter (· < i), ((x.1 l).1 : ℤ)).natAbs •
        (D.shiftedDotOp hD).map ((fun l => if hl : l = i
          then (Ω l).obj.d (x.1 l).1 (y.1 l).1 (x.1 l).2 (y.1 l).2
          else eqToHom (by rw [h l hl]) :
          ∀ l, (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l) ⟶
            (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l)) :
          (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l)) ⟶
            (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l))) :=
  complexOperation_d_apply_of_eq (isSlotAdditive_shiftedDotOp D hD) Ω r x y i h

/-- The differential of the operation of a planar arc diagram has no entry between two summands
that choose different shifted smoothings in two holes. -/
theorem arcDiagram_dottedComplexOp_d_apply_eq_zero (D : ArcDiagram (Fin d) ks k)
    (hD : D.IsDrawable) (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) (r : ℤ)
    (x : (operationObj (D.shiftedDotOp hD) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj (D.shiftedDotOp hD) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) (r + 1)).ι)
    (i j : Fin d) (hij : i ≠ j) (hi : x.1 i ≠ y.1 i) (hj : x.1 j ≠ y.1 j) :
    ((D.dottedComplexOp hD Ω).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.shiftedDotOp hD) (fun i => (Ω i).obj)
        (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj (D.shiftedDotOp hD) (fun i => (Ω i).obj)
          (fun i => nonzeroDegrees (Ω i)) (r + 1))) x y = 0 :=
  complexOperation_d_apply_eq_zero (isSlotAdditive_shiftedDotOp D hD) Ω r x y i j hij hi hj

/-- **Homotopy equivalences transfer.**  The operation of a planar arc diagram sends families of
formal complexes of dotted cobordisms of degree `0` that are homotopy equivalent hole by hole to
homotopy equivalent formal complexes. -/
theorem arcDiagram_dottedComplexOp_homotopyEquiv (D : ArcDiagram (Fin d) ks k)
    (hD : D.IsDrawable) {Ω Ω' : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))}
    (e : ∀ i, HomotopyEquiv (Ω i).obj (Ω' i).obj) :
    Nonempty (HomotopyEquiv (D.dottedComplexOp hD Ω).obj (D.dottedComplexOp hD Ω').obj) :=
  nonempty_homotopyEquiv_complexOperation (isSlotAdditive_shiftedDotOp D hD) e

end Complex

/-! ### Planar arc diagrams up to planar isotopy -/

section PlanarArcDiagram

open PlanarArcDiagramSanity

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}

/-- **The complex of a planar arc diagram is the complex of the wiring diagram of any of its
records.** -/
theorem dottedComplexOp_mk (c : PlanarArcCode (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) :
    (PlanarArcDiagram.mk c).dottedComplexOp Ω = c.toArcDiagram.dottedComplexOp c.planar Ω :=
  rfl

/-- The complex of a wiring diagram does not depend on the proof that it is planar. -/
theorem arcDiagram_dottedComplexOp_congr {G G' : ArcDiagram (Fin d) ks k} (h : G = G')
    (hG : G.IsDrawable) (hG' : G'.IsDrawable) (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) :
    G.dottedComplexOp hG Ω = G'.dottedComplexOp hG' Ω := by
  subst h
  rfl

/-- Planar arc diagrams with the same wiring diagram make the same complex of the same
complexes: the regions of a diagram do not enter. -/
theorem dottedComplexOp_eq_of_toArcDiagram_eq {D D' : PlanarArcDiagram (Fin d) ks k}
    (h : D.toArcDiagram = D'.toArcDiagram) (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) :
    D.dottedComplexOp Ω = D'.dottedComplexOp Ω :=
  arcDiagram_dottedComplexOp_congr h D.planar D'.planar Ω

/-- **Every complex of a planar wiring diagram is the complex of a planar arc diagram**: a planar
wiring diagram is the wiring diagram of a planar arc diagram, and the two complexes agree. -/
theorem exists_dottedComplexOp_eq (G : ArcDiagram (Fin d) ks k) (hG : G.IsDrawable) :
    ∃ D : PlanarArcDiagram (Fin d) ks k, D.toArcDiagram = G ∧
      ∀ Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i))),
        D.dottedComplexOp Ω = G.dottedComplexOp hG Ω := by
  obtain ⟨D, rfl⟩ := hG.exists_planarArcDiagram
  exact ⟨D, rfl, fun Ω => rfl⟩

/-- A hole that is not joined to the rest, on one side of an arc and on the other: two different
planar arc diagrams that make the same complex of every complex. -/
theorem dottedComplexOp_arcHole :
    PlanarArcDiagram.mk (arcHole 0) ≠ PlanarArcDiagram.mk (arcHole 1) ∧
      ∀ Ω : Fin 1 → Kom (Mat_ (ShiftedDotted R 0)),
        (PlanarArcDiagram.mk (arcHole 0)).dottedComplexOp Ω =
          (PlanarArcDiagram.mk (arcHole 1)).dottedComplexOp Ω :=
  ⟨ne_arcHole.2, fun _ => rfl⟩

/-- **The chain objects of the complex of a planar arc diagram.**  Every summand of the chain
object in degree `r` chooses in each hole `i` a degree and a summand of the chain object of
`Ω i` in that degree, a shifted smoothing, the degrees adding up to `r`; the summand is the
smoothing obtained by placing the chosen smoothings into the holes of the diagram, shifted by
the sum of their shifts. -/
theorem dottedComplexOp_X (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) (r : ℤ)
    (x : ((D.dottedComplexOp Ω).obj.X r).ι) :
    ∑ i, ((x.1 i).1 : ℤ) = r ∧ ((D.dottedComplexOp Ω).obj.X r).X x =
      ShiftedDotted.of R
        (D.toArcDiagram.smoothing fun i =>
          Cob3Dotl.smoothing R (((Ω i).obj.X (x.1 i).1).X (x.1 i).2).obj.obj)
        (∑ i, (((Ω i).obj.X (x.1 i).1).X (x.1 i).2).obj.shift) :=
  ⟨x.2, rfl⟩

/-- **The degrees of the chain objects.**  The chain object in degree `r` has a summand only if
`r` is a sum of degrees, one for each hole `i`, in which the complex `Ω i` is not zero. -/
theorem exists_sum_eq_of_summand (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) (r : ℤ)
    (x : ((D.dottedComplexOp Ω).obj.X r).ι) :
    ∃ p : Fin d → ℤ, (∀ i, ¬ Limits.IsZero ((Ω i).obj.X (p i))) ∧ ∑ i, p i = r :=
  ⟨fun i => (x.1 i).1, fun i => (Set.Finite.mem_toFinset _).1 (x.1 i).1.2, x.2⟩

/-- **The closed arcs of a planar arc diagram are closed curves of every summand** of every
chain object of its complexes. -/
theorem loops_le_card_loop (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) (r : ℤ)
    (x : ((D.dottedComplexOp Ω).obj.X r).ι) :
    D.toArcDiagram.loops ≤
      Fintype.card (Cob3Dotl.smoothing R (((D.dottedComplexOp Ω).obj.X r).X x).obj.obj).Loop := by
  exact (Fintype.card_fin _).symm.trans_le
    (Fintype.card_le_of_injective (Sum.inl : Fin D.toArcDiagram.loops → _) Sum.inl_injective)

/-- **The differential of the complex of a planar arc diagram, when one hole moves**: for two
summands that choose the same shifted smoothing in every hole other than `i`, the entry of the
differential is `(-1)` to the sum of the degrees chosen before `i`, times the diagram applied to
the entry of the differential of `Ω i` in the hole `i` and to identities in the other holes. -/
theorem dottedComplexOp_d_apply_of_eq (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) (r : ℤ)
    (x : (operationObj (D.toArcDiagram.shiftedDotOp D.planar) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj (D.toArcDiagram.shiftedDotOp D.planar) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) (r + 1)).ι)
    (i : Fin d) (h : ∀ l, l ≠ i → x.1 l = y.1 l) :
    ((D.dottedComplexOp Ω).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.toArcDiagram.shiftedDotOp D.planar) (fun i => (Ω i).obj)
        (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj (D.toArcDiagram.shiftedDotOp D.planar) (fun i => (Ω i).obj)
          (fun i => nonzeroDegrees (Ω i)) (r + 1))) x y =
      (-1 : ℤ) ^ (∑ l ∈ Finset.univ.filter (· < i), ((x.1 l).1 : ℤ)).natAbs •
        (D.toArcDiagram.shiftedDotOp D.planar).map ((fun l => if hl : l = i
          then (Ω l).obj.d (x.1 l).1 (y.1 l).1 (x.1 l).2 (y.1 l).2
          else eqToHom (by rw [h l hl]) :
          ∀ l, (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l) ⟶
            (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l)) :
          (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l)) ⟶
            (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l))) :=
  arcDiagram_dottedComplexOp_d_apply_of_eq D.toArcDiagram D.planar Ω r x y i h

/-- The differential of the complex of a planar arc diagram has no entry between two summands
that choose different shifted smoothings in two holes. -/
theorem dottedComplexOp_d_apply_eq_zero (D : PlanarArcDiagram (Fin d) ks k)
    (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))) (r : ℤ)
    (x : (operationObj (D.toArcDiagram.shiftedDotOp D.planar) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj (D.toArcDiagram.shiftedDotOp D.planar) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) (r + 1)).ι)
    (i j : Fin d) (hij : i ≠ j) (hi : x.1 i ≠ y.1 i) (hj : x.1 j ≠ y.1 j) :
    ((D.dottedComplexOp Ω).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.toArcDiagram.shiftedDotOp D.planar) (fun i => (Ω i).obj)
        (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj (D.toArcDiagram.shiftedDotOp D.planar) (fun i => (Ω i).obj)
          (fun i => nonzeroDegrees (Ω i)) (r + 1))) x y = 0 :=
  arcDiagram_dottedComplexOp_d_apply_eq_zero D.toArcDiagram D.planar Ω r x y i j hij hi hj

/-- **Homotopy equivalences transfer**: a planar arc diagram makes homotopy equivalent complexes
of families of formal complexes that are homotopy equivalent hole by hole, so its operation is
defined on the classes of formal complexes modulo homotopy. -/
theorem dottedComplexOp_homotopyEquiv (D : PlanarArcDiagram (Fin d) ks k)
    {Ω Ω' : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))}
    (e : ∀ i, HomotopyEquiv (Ω i).obj (Ω' i).obj) :
    Nonempty (HomotopyEquiv (D.dottedComplexOp Ω).obj (D.dottedComplexOp Ω').obj) :=
  arcDiagram_dottedComplexOp_homotopyEquiv D.toArcDiagram D.planar e

/-- The morphism between the values of the operation of a planar arc diagram induced by a family
of morphisms `Ψ i : Ω i ⟶ Ω' i` of formal complexes of dotted cobordisms, one in every hole. -/
noncomputable def dottedComplexOpMap (D : PlanarArcDiagram (Fin d) ks k)
    {Ω Ω' : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))} (Ψ : ∀ i, Ω i ⟶ Ω' i) :
    D.dottedComplexOp Ω ⟶ D.dottedComplexOp Ω' :=
  complexOperationMap (isSlotAdditive_shiftedDotOp D.toArcDiagram D.planar) Ψ

/-- **Morphisms transfer.**  The entry in degree `r` of the induced morphism between two
summands is the diagram applied to the family of the entries of the `Ψ i` between the summands
chosen in the holes, where `homFamily f p q` is the component `f.f p` of a chain map `f` if
`p = q`, and zero otherwise. -/
theorem dottedComplexOpMap_apply (D : PlanarArcDiagram (Fin d) ks k)
    {Ω Ω' : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))} (Ψ : ∀ i, Ω i ⟶ Ω' i) (r : ℤ)
    (x : (operationObj (D.toArcDiagram.shiftedDotOp D.planar) (fun i => (Ω i).obj)
      (fun i => nonzeroDegrees (Ω i)) r).ι)
    (y : (operationObj (D.toArcDiagram.shiftedDotOp D.planar) (fun i => (Ω' i).obj)
      (fun i => nonzeroDegrees (Ω' i)) r).ι) :
    ((dottedComplexOpMap D Ψ).hom.f r :
      Mat_.Hom (operationObj (D.toArcDiagram.shiftedDotOp D.planar) (fun i => (Ω i).obj)
        (fun i => nonzeroDegrees (Ω i)) r)
        (operationObj (D.toArcDiagram.shiftedDotOp D.planar) (fun i => (Ω' i).obj)
          (fun i => nonzeroDegrees (Ω' i)) r)) x y =
      (D.toArcDiagram.shiftedDotOp D.planar).map
        ((fun i => homFamily (Ψ i).hom (x.1 i).1 (y.1 i).1 (x.1 i).2 (y.1 i).2 :
          ∀ i, (flatObj (Ω i).obj (nonzeroDegrees (Ω i))).X (x.1 i) ⟶
            (flatObj (Ω' i).obj (nonzeroDegrees (Ω' i))).X (y.1 i)) :
          (fun i => (flatObj (Ω i).obj (nonzeroDegrees (Ω i))).X (x.1 i)) ⟶
            (fun i => (flatObj (Ω' i).obj (nonzeroDegrees (Ω' i))).X (y.1 i))) :=
  rfl

/-- The induced morphisms are compatible with identities and with composition: the operation of
a planar arc diagram is a functor on families of formal complexes of dotted cobordisms. -/
theorem dottedComplexOpMap_id_comp (D : PlanarArcDiagram (Fin d) ks k)
    {Ω Ω' Ω'' : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))} (Ψ : ∀ i, Ω i ⟶ Ω' i)
    (Ψ' : ∀ i, Ω' i ⟶ Ω'' i) :
    dottedComplexOpMap D (fun i => 𝟙 (Ω i)) = 𝟙 (D.dottedComplexOp Ω) ∧
      dottedComplexOpMap D (fun i => Ψ i ≫ Ψ' i) =
        dottedComplexOpMap D Ψ ≫ dottedComplexOpMap D Ψ' :=
  ⟨complexOperationMap_id _ Ω, complexOperationMap_comp _ Ψ Ψ'⟩

/-- **Homotopies transfer.**  Families of morphisms that are homotopic hole by hole induce
homotopic morphisms between the values of the operation. -/
theorem dottedComplexOpMap_homotopic (D : PlanarArcDiagram (Fin d) ks k)
    {Ω Ω' : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))} (Ψ Φ : ∀ i, Ω i ⟶ Ω' i)
    (h : ∀ i, Kom.homotopic (Mat_ (ShiftedDotted R (ks i))) (Ψ i) (Φ i)) :
    Kom.homotopic (Mat_ (ShiftedDotted R k)) (dottedComplexOpMap D Ψ)
      (dottedComplexOpMap D Φ) :=
  complexOperationMap_homotopic _ Ψ Φ h

/-- **The unit law.**  A planar arc diagram whose wiring diagram is the radial diagram, a disk
with one concentric hole joined to the outer boundary by `k` radial arcs, sends every formal
complex over the dotted cobordisms of degree `0` to an isomorphic complex. -/
theorem dottedComplexOp_radial {k : ℕ} (D : PlanarArcDiagram (Fin 1) (fun _ => k) k)
    (hD : D.toArcDiagram = ArcDiagram.radial k) (Ω : Kom (Mat_ (ShiftedDotted R k))) :
    Nonempty (D.dottedComplexOp (fun _ => Ω) ≅ Ω) :=
  PlanarArcDiagram.nonempty_dottedComplexOp_radial_iso R D hD Ω

/-- **The operations compose.**  When the planar arc diagram `F` is the result of placing the
planar arc diagrams `E i` into the holes of `D`, the complex that `F` makes of formal complexes
of dotted cobordisms is isomorphic to the complex obtained by letting first the diagrams `E i`
act and then `D`. -/
theorem dottedComplexOp_subst (D : PlanarArcDiagram (Fin d) ks k) {n : Fin d → ℕ}
    {ls : ∀ i, Fin (n i) → ℕ} (E : ∀ i, PlanarArcDiagram (Fin (n i)) (ls i) (ks i))
    (F : PlanarArcDiagram (Fin (∑ i, n i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k)
    (h : D.IsSubst E finSigmaFinEquiv F) (Ω : ∀ i j, Kom (Mat_ (ShiftedDotted R (ls i j)))) :
    Nonempty (F.dottedComplexOp
        (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
      D.dottedComplexOp fun i => (E i).dottedComplexOp (Ω i)) :=
  PlanarArcDiagram.nonempty_dottedComplexOp_subst_iso R D E F h Ω

/-- **Placing diagrams into holes always has a result, and the operations compose along it.** -/
theorem exists_isSubst_dottedComplexOp (D : PlanarArcDiagram (Fin d) ks k) {n : Fin d → ℕ}
    {ls : ∀ i, Fin (n i) → ℕ} (E : ∀ i, PlanarArcDiagram (Fin (n i)) (ls i) (ks i))
    (Ω : ∀ i j, Kom (Mat_ (ShiftedDotted R (ls i j)))) :
    ∃ F : PlanarArcDiagram (Fin (∑ i, n i))
        (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k,
      D.IsSubst E finSigmaFinEquiv F ∧
      Nonempty (F.dottedComplexOp
          (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
        D.dottedComplexOp fun i => (E i).dottedComplexOp (Ω i)) := by
  obtain ⟨F, hF⟩ := D.exists_isSubst E finSigmaFinEquiv
  exact ⟨F, hF, dottedComplexOp_subst D E F hF Ω⟩

/-- **A planar algebra on the classes.**  The operations of the planar arc diagrams on formal
complexes of dotted cobordisms are the operations of a planar algebra on the isomorphism
classes of the formal complexes modulo homotopy: they respect homotopy equivalence, the radial
diagrams act as identities and the operations compose. -/
theorem exists_planarAlgebraB_op_eq (R : Type) [CommRing R] :
    ∃ B : PlanarAlgebraB fun k =>
        Quotient (isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R k)))),
      ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))),
        B.op D (fun i => Quotient.mk _ ⟨Ω i⟩) = Quotient.mk _ ⟨D.dottedComplexOp Ω⟩ :=
  ⟨dottedKomHPlanarAlgebra R, fun D Ω => dottedKomHPlanarAlgebra_op R D Ω⟩

end PlanarArcDiagram

/-! ### Two crossings in a diagram -/

section Crossings

variable (R : Type) [CommRing R] [Nontrivial R]

/-- The saddle of a crossing has degree `-1`. -/
theorem deg_crossingCob (ov : Bool) :
    (DottedCobordism.ofCobordism (crossingCob ov false true)).deg = -1 := by
  cases ov <;> decide +kernel

omit [Nontrivial R] in
/-- The saddle is of degree `0` from the `0`-smoothing to the `1`-smoothing shifted by `1`. -/
theorem crossingComplex_d_mem_shiftedHom (ov : Bool) (r : ℤ)
    (a : ((DotlOperationSanity.crossingComplex R ov).X r).ι)
    (b : ((DotlOperationSanity.crossingComplex R ov).X (r + 1)).ι) :
    (DotlOperationSanity.crossingComplex R ov).d r (r + 1) a b ∈ Cob3Dotl.shiftedHom R
      ⟨((DotlOperationSanity.crossingComplex R ov).X r).X a, r⟩
      ⟨((DotlOperationSanity.crossingComplex R ov).X (r + 1)).X b, r + 1⟩ := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  have h1 := Bool.toNat_le b
  obtain rfl : a = false := by
    cases a
    · rfl
    · simp_all
      omega
  obtain rfl : b = true := by cases b <;> simp_all
  change (if r + 1 = r + 1 then
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism (crossingCob ov false true)) else 0) ∈
    Cob3Dotl.homogeneous R (crossingSmoothing ov false) (crossingSmoothing ov true) (r - (r + 1))
  rw [if_pos rfl, show r - (r + 1) = -1 by ring, ← deg_crossingCob ov]
  exact Cob3Dotl.homMk_mem_homogeneous _

/-- The complex of a crossing with its gradings: the `0`-smoothing in degree `0` with shift `0`,
the `1`-smoothing in degree `1` with shift `1`, joined by the saddle. -/
noncomputable def crossingKom (ov : Bool) : Kom (Mat_ (ShiftedDotted R 4)) :=
  ⟨ShiftedDotted.shiftComplex R (DotlOperationSanity.crossingComplex R ov) id
      (crossingComplex_d_mem_shiftedHom R ov), 0, 1, fun n hn => by
    have hempty : IsEmpty ((ShiftedDotted.shiftComplex R (DotlOperationSanity.crossingComplex R ov)
        id (crossingComplex_d_mem_shiftedHom R ov)).X n).ι := by
      refine ⟨fun b => ?_⟩
      have h1 := b.2
      have h3 := Bool.toNat_le b.1
      omega
    rw [Limits.IsZero.iff_id_eq_zero]
    ext i
    exact isEmptyElim i⟩

/-- The complex of a crossing is nonzero in the degrees of its smoothings. -/
theorem toNat_mem_nonzeroDegrees (ov b : Bool) :
    (b.toNat : ℤ) ∈ nonzeroDegrees (crossingKom R ov) := by
  unfold nonzeroDegrees
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  intro hz
  have h := (Limits.IsZero.iff_id_eq_zero _).1 hz
  have h1 := congrFun (congrFun h ⟨b, rfl⟩) ⟨b, rfl⟩
  have h2 := Mat_.id_apply_self ((crossingKom R ov).obj.X b.toNat) ⟨b, rfl⟩
  exact DotlOperationSanity.id_ne_zero_four R _
    (congrArg (ShiftedDotted.forget R 4).map (h2.symm.trans h1))

/-- The smoothing `b` as a summand of the complex of a crossing. -/
noncomputable def crossingSummand (ov b : Bool) :
    (flatObj (crossingKom R ov).obj (nonzeroDegrees (crossingKom R ov))).ι :=
  ⟨⟨b.toNat, toNat_mem_nonzeroDegrees R ov b⟩, ⟨b, rfl⟩⟩

variable {d k : ℕ}

/-- The summand of the state `a`. -/
noncomputable def stateSummand (D : PlanarArcDiagram (Fin d) (fun _ => 4) k)
    (o a : Fin d → Bool) (r : ℤ) (hr : ∑ i, ((a i).toNat : ℤ) = r) :
    (operationObj (D.toArcDiagram.shiftedDotOp D.planar) (fun i => (crossingKom R (o i)).obj)
      (fun i => nonzeroDegrees (crossingKom R (o i))) r).ι :=
  ⟨fun i => crossingSummand R (o i) (a i), hr⟩

/-- **The chain objects of crossings in a diagram**: their summands are the states, the state
`a` in the degree `r` equal to its number of `1`-smoothings, as the glued smoothing with its
shift `r`. -/
theorem dottedComplexOp_crossing_X (D : PlanarArcDiagram (Fin d) (fun _ => 4) k)
    (o : Fin d → Bool) (r : ℤ) :
    (∀ a hr, ((D.dottedComplexOp fun i => crossingKom R (o i)).obj.X r).X
        (stateSummand R D o a r hr) =
      ShiftedDotted.of R (D.toArcDiagram.smoothing fun i => crossingSmoothing (o i) (a i)) r) ∧
    ∀ x : (operationObj (D.toArcDiagram.shiftedDotOp D.planar)
        (fun i => (crossingKom R (o i)).obj) (fun i => nonzeroDegrees (crossingKom R (o i))) r).ι,
      ∃ a hr, x = stateSummand R D o a r hr := by
  refine ⟨fun a hr => ?_, fun x => ?_⟩
  · exact ((dottedComplexOp_X D _ r (stateSummand R D o a r hr)).2).trans
      (congrArg (ShiftedDotted.of R _) hr)
  · have key : ∀ i, x.1 i = crossingSummand R (o i) (x.1 i).2.1 := fun i => by
      obtain ⟨⟨p, hp⟩, ⟨b, hb⟩⟩ := x.1 i
      change p = (b.toNat : ℤ) at hb
      subst hb
      rfl
    exact ⟨fun i => (x.1 i).2.1,
      (Finset.sum_congr rfl fun i _ => (x.1 i).2.2.symm).trans x.2, Subtype.ext (funext key)⟩

/-- **The cube of saddles with its signs**: between states that differ only in the hole `i` the
entry is `(-1)^m` times the glued saddle, `m` being the number of `1`-smoothings before `i`. -/
theorem dottedComplexOp_crossing_d (D : PlanarArcDiagram (Fin d) (fun _ => 4) k)
    (o a a' : Fin d → Bool) (r : ℤ) (hr : ∑ i, ((a i).toNat : ℤ) = r)
    (hr' : ∑ i, ((a' i).toNat : ℤ) = r + 1) (i : Fin d) (hi : a i = false) (hi' : a' i = true)
    (h : ∀ l, l ≠ i → a l = a' l) :
    (((D.dottedComplexOp fun i => crossingKom R (o i)).obj.d r (r + 1) :
      Mat_.Hom (operationObj (D.toArcDiagram.shiftedDotOp D.planar)
          (fun i => (crossingKom R (o i)).obj) (fun i => nonzeroDegrees (crossingKom R (o i))) r)
        (operationObj (D.toArcDiagram.shiftedDotOp D.planar) (fun i => (crossingKom R (o i)).obj)
          (fun i => nonzeroDegrees (crossingKom R (o i))) (r + 1)))
        (stateSummand R D o a r hr) (stateSummand R D o a' (r + 1) hr')).hom =
      (-1 : ℤ) ^ (∑ l ∈ Finset.univ.filter (· < i), (a l).toNat) •
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism
          (D.toArcDiagram.map fun l => crossingCob (o l) (a l) (a' l))) := by
  have hsign : (∑ l ∈ Finset.univ.filter (· < i),
      (((stateSummand R D o a r hr).1 l).1 : ℤ)).natAbs =
      ∑ l ∈ Finset.univ.filter (· < i), (a l).toNat := by
    have h1 : ∑ l ∈ Finset.univ.filter (· < i), (((stateSummand R D o a r hr).1 l).1 : ℤ) =
        ((∑ l ∈ Finset.univ.filter (· < i), (a l).toNat : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      rfl
    rw [h1, Int.natAbs_natCast]
  refine (congrArg (ShiftedDotted.forget R k).map (dottedComplexOp_d_apply_of_eq D _ r _ _ i
    (fun l hl => congrArg (crossingSummand R (o l)) (h l hl)))).trans ?_
  rw [hsign]
  refine ((ShiftedDotted.forget R k).map_zsmul).trans ?_
  refine congrArg _ (Eq.trans (congrArg (D.toArcDiagram.dotlMap R D.planar) ?_)
    ((D.toArcDiagram.dotlMap_homMk R D.planar fun l =>
      DottedCobordism.ofCobordism (crossingCob (o l) (a l) (a' l))).trans
      (congrArg (Cob3Dotl.homMk R) (DottedPlanarSanity.dotMap_ofCobordism D.toArcDiagram
        fun l => crossingCob (o l) (a l) (a' l)))))
  funext l
  by_cases hl : l = i
  · subst hl
    refine (congrArg InducedWideCategory.Hom.hom (dif_pos rfl)).trans ?_
    have hd : ((a' l).toNat : ℤ) = ((a l).toNat : ℤ) + 1 := by rw [hi, hi']; rfl
    have aux : ∀ (r r' : ℤ) (_ : r' = r + 1)
        (x : ((DotlOperationSanity.crossingComplex R (o l)).X r).ι)
        (y : ((DotlOperationSanity.crossingComplex R (o l)).X r').ι),
        ((crossingKom R (o l)).obj.d r r' x y).hom =
          Cob3Dotl.homMk R (DottedCobordism.ofCobordism (crossingCob (o l) x.1 y.1)) := by
      rintro r _ rfl x y
      exact (ShiftedDotted.shiftComplex_d R _ _ (crossingComplex_d_mem_shiftedHom R (o l)) r x
        y).trans (if_pos rfl)
    exact aux _ _ hd ⟨a l, rfl⟩ ⟨a' l, rfl⟩
  · refine (congrArg InducedWideCategory.Hom.hom (dif_neg hl)).trans ?_
    have hid : ∀ ov b : Bool, crossingCob ov b b = Cobordism.id (crossingSmoothing ov b) := by
      decide
    have aux : ∀ (b b' : Bool) (_ : b = b')
        (e : ShiftedDotted.of R (crossingSmoothing (o l) b) (b.toNat : ℤ) =
          ShiftedDotted.of R (crossingSmoothing (o l) b') (b'.toNat : ℤ)),
        (eqToHom e).hom =
          Cob3Dotl.homMk R (DottedCobordism.ofCobordism (crossingCob (o l) b b')) := by
      rintro b _ rfl e
      rw [eqToHom_refl, hid]
      exact (Cob3Dotl.homMk_id R _).symm
    exact aux _ _ (h l hl) _

open DotlOperationSanity (hopf) in
/-- **The Hopf diagram with two crossings**: one smoothing with shift `0` in degree `0`, two
with shift `1` in degree `1`, one with shift `2` in degree `2`; of the four glued saddles
exactly the one at the second crossing after the `1`-smoothing of the first has the sign
`(-1)^{r₁} = -1`, and that entry is neither zero nor plus its saddle. -/
theorem dottedComplexOp_hopf (o : Fin 2 → Bool) :
    let C : Kom (Mat_ (ShiftedDotted ℚ 0)) := hopf.dottedComplexOp fun i => crossingKom ℚ (o i)
    let d := fun r => (C.obj.d r (r + 1) :
      Mat_.Hom (operationObj (hopf.toArcDiagram.shiftedDotOp hopf.planar)
          (fun i => (crossingKom ℚ (o i)).obj) (fun i => nonzeroDegrees (crossingKom ℚ (o i))) r)
        (operationObj (hopf.toArcDiagram.shiftedDotOp hopf.planar)
          (fun i => (crossingKom ℚ (o i)).obj)
          (fun i => nonzeroDegrees (crossingKom ℚ (o i))) (r + 1)))
    let s := stateSummand ℚ hopf o
    let S := fun a : Fin 2 → Bool =>
      hopf.toArcDiagram.smoothing fun l => crossingSmoothing (o l) (a l)
    let σ := fun a a' : Fin 2 → Bool => Cob3Dotl.homMk ℚ (DottedCobordism.ofCobordism
      (hopf.toArcDiagram.map fun l => crossingCob (o l) (a l) (a' l)))
    ((C.obj.X 0).X (s ![false, false] 0 rfl) = ShiftedDotted.of ℚ (S ![false, false]) 0 ∧
      (C.obj.X 1).X (s ![true, false] 1 rfl) = ShiftedDotted.of ℚ (S ![true, false]) 1 ∧
      (C.obj.X 1).X (s ![false, true] 1 rfl) = ShiftedDotted.of ℚ (S ![false, true]) 1 ∧
      (C.obj.X 2).X (s ![true, true] 2 rfl) = ShiftedDotted.of ℚ (S ![true, true]) 2) ∧
    (d 0 (s ![false, false] 0 rfl) (s ![true, false] (0 + 1) rfl)).hom =
        σ ![false, false] ![true, false] ∧
      (d 0 (s ![false, false] 0 rfl) (s ![false, true] (0 + 1) rfl)).hom =
        σ ![false, false] ![false, true] ∧
      (d 1 (s ![false, true] 1 rfl) (s ![true, true] (1 + 1) rfl)).hom =
        σ ![false, true] ![true, true] ∧
      (d 1 (s ![true, false] 1 rfl) (s ![true, true] (1 + 1) rfl)).hom =
        -σ ![true, false] ![true, true] ∧
      σ ![true, false] ![true, true] ≠ 0 ∧
      σ ![true, false] ![true, true] ≠ -σ ![true, false] ![true, true] := by
  intro C d s S σ
  have hX := fun r a hr => (dottedComplexOp_crossing_X ℚ hopf o r).1 a hr
  refine ⟨⟨hX 0 _ rfl, hX 1 _ rfl, hX 1 _ rfl, hX 2 _ rfl⟩, ?_, ?_, ?_, ?_,
    (DotlOperationSanity.dotlComplexOp_hopf_d o).2.2.2.2⟩
  · refine (dottedComplexOp_crossing_d ℚ hopf o _ _ 0 rfl rfl 0 rfl rfl (by decide)).trans ?_
    rw [sum_toNat_lt_zero, pow_zero, one_smul]
  · refine (dottedComplexOp_crossing_d ℚ hopf o _ _ 0 rfl rfl 1 rfl rfl (by decide)).trans ?_
    rw [sum_toNat_lt_one]
    exact one_smul _ _
  · refine (dottedComplexOp_crossing_d ℚ hopf o _ _ 1 rfl rfl 0 rfl rfl (by decide)).trans ?_
    rw [sum_toNat_lt_zero, pow_zero, one_smul]
  · refine (dottedComplexOp_crossing_d ℚ hopf o _ _ 1 rfl rfl 1 rfl rfl (by decide)).trans ?_
    rw [sum_toNat_lt_one]
    exact neg_one_smul _ _

end Crossings

/-! ### The Khovanov complex of a composite diagram -/

section Bracket

/-- **The Khovanov complex of a composite tangle diagram.**  Let `D` be an oriented planar arc
diagram and `T i` oriented tangle diagrams, one for each hole, whose ends are those of the
holes.  The Khovanov complex over the dotted cobordisms of the diagram obtained by placing the
`T i` into the holes of `D` is isomorphic, with its gradings, to the complex that `D` makes of
the Khovanov complexes of the `T i`: the homological degrees and the grading shifts add, and
the differential is the signed sum of the differentials of the pieces. -/
theorem dottedComplexOp_khovanovComplex {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : PlanarArcDiagram (Fin d) (fun i => (ss i).length) s.length)
    (hO : D.toArcDiagram.IsOrientedBy ss s) (T : ∀ i, OrientedTangleDiagram (ss i))
    (lo : LinearOrder (D.toArcDiagram.wireActOriented D.planar hO T).Crossing)
    (so : LinearOrder (D.toArcDiagram.wireActOriented D.planar hO T).State)
    (lo' : ∀ i, LinearOrder (T i).Crossing) (so' : ∀ i, LinearOrder (T i).State) :
    Nonempty (dottedKhovanovComplex R (D.toArcDiagram.wireActOriented D.planar hO T) lo so ≅
      D.dottedComplexOp fun i => dottedKhovanovComplex R (T i) (lo' i) (so' i)) :=
  D.toArcDiagram.nonempty_dottedKhovanovComplex_wireActOriented_iso R D.planar hO T lo so lo' so'

/-- **The Khovanov complex is a morphism of planar algebras.**  Let `B` be the planar algebra
of the isomorphism classes of the formal complexes of dotted cobordisms modulo homotopy, with
the operations induced by those of the planar arc diagrams.  There is a map `Φ` from the
oriented tangles to these classes that sends the tangle of every diagram to the class of its
Khovanov complex over dotted cobordisms, for all orders of the crossings and of the states, and
`Φ` is a morphism from the oriented planar algebra `C` of the oriented tangles to `B` regarded
as an oriented planar algebra, `B'`: up to homotopy equivalences of degree `0`, the complex of
a tangle composed in a planar arc diagram is the complex that the diagram makes of the
complexes of the pieces. -/
theorem exists_isMorphism_dottedKhovanovComplex (R : Type) [CommRing R] :
    ∃ (B : PlanarAlgebraB fun k =>
        Quotient (isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R k)))))
      (Φ : ∀ s, OrientedTangle s →
        Quotient (isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R s.length)))))
      (C : OrientedPlanarAlgebra OrientedTangle)
      (B' : OrientedPlanarAlgebra fun s =>
        Quotient (isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R s.length))))),
      (∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (Ω : ∀ i, Kom (Mat_ (ShiftedDotted R (ks i)))),
        B.op D (fun i => Quotient.mk _ ⟨Ω i⟩) = Quotient.mk _ ⟨D.dottedComplexOp Ω⟩) ∧
      (∀ (s : List Bool) (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
        (so : LinearOrder T.State),
        Φ s (Quot.mk _ T) = Quotient.mk _ ⟨dottedKhovanovComplex R T lo so⟩) ∧
      OrientedTangle.IsPlanarAlgebra C ∧ B.IsOrientedForm B' ∧ C.IsMorphism B' Φ :=
  exists_planarAlgebra_morphism_dottedKhovanovComplex R

end Bracket

end DottedOperationSanity

end BarNatan
