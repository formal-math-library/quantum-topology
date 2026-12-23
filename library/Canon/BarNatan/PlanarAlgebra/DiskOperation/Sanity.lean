/-
Tests for the operation of a drawn planar arc diagram on formal complexes of embedded cobordisms.
-/
import Canon.BarNatan.ComplexOperation.Sanity
import Canon.Lemmas.BarNatan.DiskCob3.PlanarFunctors

/-!
# Tests for the operation of a planar arc diagram on complexes of embedded cobordisms

* The result of placing smoothings into the holes of a drawing: in every hole the smoothing of that
  hole, and outside the holes the arcs.
* Cobordisms are placed into the cylinders over the holes, and the operation is additive in every
  hole.
* The chain objects and the differentials of the complex `D(Ω₁, …, Ω_d)`, with their signs.
* Radial diagrams act as identities, the operation of a diagram with diagrams placed into its holes
  is the composite of the operations, and homotopy equivalent complexes go to homotopy equivalent
  complexes.  The drawing does not matter.
-/

namespace BarNatan.DiskOperationSanity

open CategoryTheory Metric

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {D : PlanarArcDiagram (Fin d) ks k} (P P' : D.Drawing)

/-! ### Smoothings and cobordisms -/

section Cobordisms

variable {S S' : ∀ i, DiskCob3l (circlePoints (ks i))}

/-- Every hole of the result has the smoothing that was placed into it. -/
theorem coord_mem_curve_iff (i : Fin d) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    P.coord i w ∈ (P.coblOp.obj S).smoothing.curve ↔ w ∈ (S i).smoothing.curve := by
  obtain ⟨r, hr, h⟩ := ArcPicture.exists_radial fun i => (S i).smoothing
  exact ArcPicture.coord_mem_actCurve P.isCollared
    (ArcPicture.fits_of_radial (fun i => (S i).smoothing.subset_closedBall) hr h) hw

/-- Outside the holes the result consists of the arcs of the drawing. -/
theorem mem_curve_iff {z : ℂ} (hz : ∀ i, z ∉ closedBall (P.centre i) (P.radius i)) :
    z ∈ (P.coblOp.obj S).smoothing.curve ↔ z ∈ ⋃₀ P.arcs := by
  obtain ⟨r, hr, h⟩ := ArcPicture.exists_radial fun i => (S i).smoothing
  exact ArcPicture.mem_actCurve_of_notMem
    (ArcPicture.fits_of_radial (fun i => (S i).smoothing.subset_closedBall) hr h) hz

/-- A family of cobordisms is placed into the cylinders over the holes. -/
theorem exists_map_homMk {C : Fin d → Set (ℂ × ℝ)}
    (hC : ∀ i, DiskCob3.IsCobordism (S i).smoothing (S' i).smoothing (C i)) :
    ∃ h, P.coblOp.map (fun i => DiskCob3l.homMk (C i) (hC i)) =
      DiskCob3l.homMk (P.actSurface C) h := by
  refine ⟨ArcPicture.isCobordism_actSurface P.isCollared hC, ?_⟩
  refine (multiLift_map_embedding _ _ (ArcPicture.killsRel_act P.isCollared)
    (fun i => (S i).smoothing) (fun i => (S' i).smoothing)
    fun i => DiskCob3.homMk (C i) (hC i)).trans ?_
  exact congrArg (DiskCob3l.proj _).map (ArcPicture.placeMap_homMk P.isCollared hC)

/-- The operation is additive in every hole. -/
theorem map_update_add (f : ∀ i, S i ⟶ S' i) (i : Fin d) (g h : S i ⟶ S' i) :
    P.coblOp.map (Function.update f i (g + h) : S ⟶ S') =
      P.coblOp.map (Function.update f i g : S ⟶ S') +
        P.coblOp.map (Function.update f i h : S ⟶ S') :=
  P.isSlotAdditive_coblOp S S' f i g h

end Cobordisms

/-! ### Complexes -/

section Complexes

variable (Ω Ω' : ∀ i, DiskKob (ks i))

/-- The chain object of degree `r` that the operation prescribes. -/
noncomputable abbrev chainObject (r : ℤ) : Mat_ (DiskCob3l (circlePoints k)) :=
  operationObj P.coblOp (fun i => (Ω i).obj) (fun i => nonzeroDegrees (Ω i)) r

/-- A summand of the chain object in degree `r` is a degree and a summand for every hole, and the
sum of the degrees is `r`.  It is the drawing with the chosen smoothings in its holes. -/
theorem complexOp_X (r : ℤ) (x : ((P.complexOp Ω).obj.X r).ι) :
    ∑ i, ((x.1 i).1 : ℤ) = r ∧ ((P.complexOp Ω).obj.X r).X x =
      P.coblOp.obj fun i => ((Ω i).obj.X (x.1 i).1).X (x.1 i).2 :=
  ⟨x.2, rfl⟩

/-- **The differential when one hole moves**: between summands that choose the same smoothings in
all holes but `i`, it is the differential of `Ω i` placed into the hole `i`, with identities in the
other holes, and with the sign given by the degrees of the holes before `i`. -/
theorem complexOp_d_apply_of_eq (r : ℤ) (x : (chainObject P Ω r).ι)
    (y : (chainObject P Ω (r + 1)).ι) (i : Fin d) (h : ∀ l, l ≠ i → x.1 l = y.1 l) :
    ((P.complexOp Ω).obj.d r (r + 1) : Mat_.Hom (chainObject P Ω r) (chainObject P Ω (r + 1))) x y =
      (-1 : ℤ) ^ (∑ l ∈ Finset.univ.filter (· < i), ((x.1 l).1 : ℤ)).natAbs •
        P.coblOp.map ((fun l => if hl : l = i
          then (Ω l).obj.d (x.1 l).1 (y.1 l).1 (x.1 l).2 (y.1 l).2
          else eqToHom (by rw [h l hl]) :
          ∀ l, (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l) ⟶
            (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l)) :
          (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (x.1 l)) ⟶
            (fun l => (flatObj (Ω l).obj (nonzeroDegrees (Ω l))).X (y.1 l))) :=
  ComplexOperationSanity.complexOperation_d_apply_of_eq P.isSlotAdditive_coblOp Ω r x y i h

/-- The differential has no entry between summands that choose different smoothings in two holes. -/
theorem complexOp_d_apply_eq_zero (r : ℤ) (x : (chainObject P Ω r).ι)
    (y : (chainObject P Ω (r + 1)).ι) (i j : Fin d) (hij : i ≠ j) (hi : x.1 i ≠ y.1 i)
    (hj : x.1 j ≠ y.1 j) :
    ((P.complexOp Ω).obj.d r (r + 1) :
      Mat_.Hom (chainObject P Ω r) (chainObject P Ω (r + 1))) x y = 0 :=
  ComplexOperationSanity.complexOperation_d_apply_eq_zero P.isSlotAdditive_coblOp Ω r x y i j hij
    hi hj

/-- Two drawings of a planar arc diagram give isomorphic complexes. -/
theorem complexOp_drawing : Nonempty (P.complexOp Ω ≅ P'.complexOp Ω) :=
  Quotient.exact ((P.kom_op Ω).symm.trans (P'.kom_op Ω))

/-- Radial diagrams act as identities. -/
theorem complexOp_radial {D : PlanarArcDiagram (Fin 1) (fun _ => k) k}
    (hD : D.toArcDiagram = ArcDiagram.radial k) (P : D.Drawing) (Ω : DiskKob k) :
    Nonempty (P.complexOp (fun _ => Ω) ≅ Ω) :=
  Quotient.exact ((P.kom_op fun _ => Ω).symm.trans
    (diskFunctors.kom.op_radial k D hD (Quotient.mk _ Ω)))

/-- The operation of a diagram with diagrams placed into its holes is the composite of the
operations. -/
theorem complexOp_subst {n : Fin d → ℕ} {ls : ∀ i, Fin (n i) → ℕ}
    {E : ∀ i, PlanarArcDiagram (Fin (n i)) (ls i) (ks i)}
    {F : PlanarArcDiagram (Fin (∑ i, n i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k}
    (h : D.IsSubst E finSigmaFinEquiv F) (Q : ∀ i, (E i).Drawing) (R : F.Drawing)
    (Ω : ∀ i j, DiskKob (ls i j)) :
    Nonempty (R.complexOp (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
      P.complexOp fun i => (Q i).complexOp (Ω i)) := by
  refine Quotient.exact ((R.kom_op _).symm.trans
    ((diskFunctors.kom.op_subst D E F h fun i j => Quotient.mk _ (Ω i j)).trans ?_))
  refine Eq.trans ?_ (P.kom_op _)
  exact congrArg (diskFunctors.kom.op D) (funext fun i => (Q i).kom_op (Ω i))

/-- Complexes that are homotopy equivalent hole by hole give homotopy equivalent complexes. -/
theorem complexOp_homotopyEquiv (e : ∀ i, HomotopyEquiv (Ω i).obj (Ω' i).obj) :
    Nonempty (HomotopyEquiv (P.complexOp Ω).obj (P.complexOp Ω').obj) :=
  nonempty_homotopyEquiv_complexOperation P.isSlotAdditive_coblOp e

end Complexes

end BarNatan.DiskOperationSanity
