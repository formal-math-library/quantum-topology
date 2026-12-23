/-
Module categories at a marked point and the functor that inserts their objects in a surface.
-/
import Canon.FactorizationHomology.Coefficient
import Canon.FactorizationHomology.MarkedPointSurface
import Canon.FactorizationHomology.MarkedSurface
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding
import Canon.Lemmas.FactorizationHomology.MarkedLoop
import Canon.Lemmas.FactorizationHomology.SingleHom
import Canon.PrTensor.MonodromyCells

/-!
# Braided module categories at a marked point

A functor from marked discs gives the marked plane a category `M` on which the category
`A` of the plane acts by putting discs beside the marked point, and the loop of a disc around
the point makes `M` a braided module category over `A`.  Extended to marked surfaces, it sends
an embedding of the marked plane in a marked surface to the functor that inserts objects of
`M` there.

## Main definitions

* `FactorizationHomology.MarkedPointSurface.ofChart e`: a surface with the centre of a chart
  marked.
* `FactorizationHomology.Mkd2Op.forgetMarks`: the map that forgets the marked points.
* `FactorizationHomology.Mkd2Op.unmarkedDiscs`: the inclusion of discs in marked discs.
* `FactorizationHomology.Mfld2Op.centreLoop`: the loop of a disc around the centre.
* `FactorizationHomology.Mfld2Op.centreTurn`: the counterclockwise full turn around the centre.
* `FactorizationHomology.Mkd2Op.IsMulBesideLifts`: the two triangles that multiply discs beside
  the marked plane and forget it.
* `FactorizationHomology.IsMarkedPointModuleOf H A M E`: the map `H` on marked discs gives the
  marked plane the braided module category `(M, E)`.
* `FactorizationHomology.IsMarkedFactorizationHomologyOf 𝔾 A θ M E φ`: factorization homology
  with coefficients in `(A, θ)` and `(M, E, φ)`.
* `FactorizationHomology.IsPointPushforward 𝔾 e D i`: `i` is the functor `i_{x*}` from `M` to
  the category `D` of the surface marked at the centre `x` of `e`.
-/

universe u w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

namespace MarkedPointSurface

/-- The surface `S` with one marked point, the centre of the chart `e`.  Every surface with exactly
one marked point is of this form: `Checks.MarkedSurface.exists_eq_ofChart`.

See more: bzbj-quantum-character-varieties p.30
Convention: the marked point is given by an oriented chart centred at it. -/
def ofChart {S : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S) :
    MarkedPointSurface.{u} :=
  ⟨S, {Surface.Hom.toContinuousMap e (ModelDisk.ofPlane 0)}, fun p hp => by
    obtain rfl := Finset.mem_singleton.1 hp
    exact fun h => ModelDisk.not_isBoundaryPoint_orthant_empty (ModelDisk.ofPlane.{u} 0)
      ((Surface.Hom.isBoundaryPoint_iff e _).1 h)⟩

/-- The chart, as an embedding of the marked plane. -/
def chartHom {S : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S) :
    markedPlane.{u} ⟶ ofChart e :=
  ⟨e, fun p => by
    refine Finset.mem_singleton.trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩
      (Finset.mem_singleton (a := ModelDisk.ofPlane.{u} 0) (b := p)).symm)
    · exact Surface.Hom.injective e h
    · exact congrArg _ h⟩

/-- The functor that forgets the marked points. -/
def forgetMarksFunctor : MarkedPointSurface.{u} ⥤ Surface.{u} false where
  obj X := X.surface
  map f := f.1

/-- The morphism of one-member families of an embedding of marked surfaces. -/
def singleHom {X Y : MarkedPointSurface.{u}} (f : X ⟶ Y) :
    (Fam.singleObj forget.{u} continuous_comp.{u} X) ⟶ Fam.singleObj _ _ Y :=
  Fam.Hom.ofIndexed (fun _ => 0) (fun _ => f)
    (fun _ => Surface.injective_forget_false_map f.1) fun _ _ h => absurd h Mfld2Op.fin_one_not_lt

theorem coversMarks_chartHom {S : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S) :
    CoversMarks (singleHom (chartHom e)) := fun j q hq => by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact ⟨0, chartHom e, rfl, ⟨ModelDisk.ofPlane 0, (Finset.mem_singleton.1 hq).symm⟩⟩

end MarkedPointSurface

namespace Mkd2Op

open MarkedPointSurface

/-- The map from the ∞-category of marked surfaces to that of surfaces that forgets the
marked points.  It keeps the maps to pointed finite sets:
`FactorizationHomology.Mkd2Op.forgetMarks_comp_proj`.

See more: bzbj-quantum-character-varieties p.13 -/
def forgetMarks : (Mkd2Op.{u}).1 ⟶ (Mfld2Op.{u} false).1 :=
  coveringSubcomplex.ι ≫
    OperadicNerve.nerveMap (U' := Surface.forget.{u} false)
      (hC' := Surface.continuous_comp.{u} false) (hC := MarkedPointSurface.continuous_comp.{u})
      forgetMarksFunctor continuous_val

/-- The 2-simplex `x` of marked surfaces lies over the 2-simplex `y` of surfaces with the members
of each of its families all planes: every family has a first one, marked at the origin, and no
other point is marked. A simplex has at most one such lift, and a simplex between non-empty families
of planes has one exactly when its maps send the origin of the first plane to the origin of the
first plane: `FactorizationHomology.Mkd2Op.exists_isFirstMarkedLift_planes_iff`.

See more: standard notion (a lift of a simplex of surfaces to marked surfaces along the map that forgets the marks, with all members planes and every vertex having a first member, marked at its origin) -/
def IsFirstMarkedLift (x : (Mkd2Op.{u}).1 _⦋2⦌) (y : (Mfld2Op.{u} false).1 _⦋2⦌) : Prop :=
  forgetMarks.app _ x = y ∧
    (∀ (v : ⦋0⦌ ⟶ ⦋2⦌) (i : Fin (family ((OperadicNerve _ _).map v.op x.1)).1),
      (family ((OperadicNerve _ _).map v.op x.1)).2 i = if i.val = 0 then markedPlane else plane) ∧
    ∀ v : ⦋0⦌ ⟶ ⦋2⦌, 0 < (family ((OperadicNerve _ _).map v.op x.1)).1

/-- The 2-simplex `x` of marked surfaces lies over the 2-simplex `y` of surfaces with all members
planes, the family at each of the first `n` vertices having a first member, and this one marked
at the origin; no other point is marked.  A simplex has at most one such lift:
`FactorizationHomology.Mkd2Op.IsFirstMarkedLiftUpTo.unique`.  With the plane marked at all three
vertices these are the lifts with the first plane marked:
`FactorizationHomology.Mkd2Op.isFirstMarkedLiftUpTo_three_iff`.  For `n = 1` and `n = 2` a simplex
of planes has such a lift exactly when the first plane is forgotten on the way to the vertex of
number `n` and keeps its origin before:
`FactorizationHomology.Mkd2Op.exists_isFirstMarkedLiftUpTo_one_iff` and
`FactorizationHomology.Mkd2Op.exists_isFirstMarkedLiftUpTo_two_iff`.

See more: standard notion (a lift of a simplex of surfaces to marked surfaces along the map that forgets the marks, with a first plane marked at its origin at each vertex before the one where it is forgotten) -/
def IsFirstMarkedLiftUpTo (n : ℕ) (x : (Mkd2Op.{u}).1 _⦋2⦌)
    (y : (Mfld2Op.{u} false).1 _⦋2⦌) : Prop :=
  forgetMarks.app _ x = y ∧
    (∀ (v : ⦋0⦌ ⟶ ⦋2⦌) (i : Fin (family ((OperadicNerve _ _).map v.op x.1)).1),
      (family ((OperadicNerve _ _).map v.op x.1)).2 i =
        if i.val = 0 ∧ (v.toOrderHom 0).val < n then markedPlane else plane) ∧
    ∀ v : ⦋0⦌ ⟶ ⦋2⦌, (v.toOrderHom 0).val < n →
      0 < (family ((OperadicNerve _ _).map v.op x.1)).1

/-- The edge of marked surfaces given by a chart of a surface, as the embedding of the marked
plane in the surface marked at the centre of the chart. The identity chart of the plane gives the
degenerate edge of the marked plane, by `FactorizationHomology.Mkd2Op.chartEdge_id`.

See more: bzbj-quantum-character-varieties p.31 -/
def chartEdge {S : Surface.{u} false} (e : Surface.plane.{u} false ⟶ S) :
    (Mkd2Op.{u}).1 _⦋1⦌ :=
  ⟨OperadicNerve.edge (singleHom (chartHom e)), edge_mem _ (coversMarks_chartHom e)⟩

/-- A disjoint union of planes is, with no point marked, a union of marked discs. -/
theorem isDiskUnion_unmarked {S : Surface.{u} false} (h : S.IsDiskUnion false) :
    MarkedPointSurface.IsDiskUnion (MarkedPointSurface.unmarked S) := by
  obtain ⟨n, σ, φ, hσ, -, hdisjoint, hcover⟩ := h
  exact ⟨n, fun a => MarkedPointSurface.unmarked (Surface.disk false (σ a)),
    fun a => unmarkedFunctor.map (φ a), fun a => Or.inl (congrArg
      (fun τ => MarkedPointSurface.unmarked (Surface.disk false τ))
      (Finset.mem_singleton.1 (hσ a))), hdisjoint, hcover⟩

/-- The inclusion of discs in marked discs: the discs without marked point. -/
def unmarkedDiscs : (Disk2Op.{u} false false).toSSet ⟶ (Disk2MkdOp.{u}).toSSet :=
  CategoryTheory.Subfunctor.lift ((Disk2Op.{u} false false).ι ≫ Mkd2Op.unmarked)
    (fun _ _ ⟨x, h⟩ => h ▸ fun v i => isDiskUnion_unmarked (x.2 v i))

theorem unmarkedDiscs_ι :
    unmarkedDiscs.{u} ≫ (Disk2MkdOp.{u}).ι = (Disk2Op.{u} false false).ι ≫ Mkd2Op.unmarked :=
  rfl

end Mkd2Op

namespace Mfld2Op

open IncreasingMap Surface

/-- The loop of a disc around the centre of the plane, at the time `t`: it starts from the
embedding that attaches a disc to the plane on the side `x = +∞`, shrinks both to the squares
of side `2` about `0` and `(4, 0)`, moves the second by translations once clockwise around
the first and goes back; the origin of the first plane stays at the origin. Seen from the centre,
the disc moves as in two half-turns of discs run backwards:
`FactorizationHomology.Mfld2Op.centreLoop_eq_double_braidIsotopy_reversed`. Every balanced braided
module category `(M, E)` over a field comes from a functor on marked discs that sends this loop to
`E`: `FactorizationHomology.exists_forall_isMarkedPointModuleOf_iff`.

See more: bzbj-quantum-character-varieties p.16
Convention: discs act from the right of the centre; with the counterclockwise half-turn as braiding, the monodromy of a braided module category is the clockwise loop, in three equal stages on `[0, 1]`; `t` is any real, and for `t ≤ 0` and `t ≥ 1` the value is by default the attaching embedding. -/
def centreLoop (t : ℝ) :
    withDisk (Surface.plane.{u} false) ⟶ single (Surface.plane.{u} false) :=
  rectHom _ _ _ _ (separated_loop t)

theorem continuous_centreLoop : Continuous fun t : unitInterval => centreLoop.{u} t := by
  unfold centreLoop rectHom
  refine Fam.Hom.continuous_ofIndexed (X := withDisk (Surface.plane false))
    (Y := single (Surface.plane false)) (fun _ => 0)
    (fun t : unitInterval => rectComponent (mix (LoopTime.shrink t) squeeze bounded)
      (mix (LoopTime.shrink t) IncreasingMap.id bounded)
      ((mix (LoopTime.shrink t) beyond (boxAround 4)).comp
        (translate (4 * Real.cos (LoopTime.angle t) - 4)))
      ((mix (LoopTime.shrink t) IncreasingMap.id bounded).comp
        (translate (-(4 * Real.sin (LoopTime.angle t)))))) _ _ fun i => ?_
  have hs : Continuous fun t : unitInterval => LoopTime.shrink t :=
    LoopTime.continuous_shrink.comp continuous_subtype_val
  have ha : Continuous fun q : unitInterval × ℝ => LoopTime.angle q.1 :=
    LoopTime.continuous_angle.comp (continuous_subtype_val.comp continuous_fst)
  have hm : ∀ a b : IncreasingMap,
      Continuous fun q : unitInterval × ℝ => mix (LoopTime.shrink (q.1 : ℝ)) a b q.2 :=
    fun a b => (continuous_mix a b).comp ((hs.comp continuous_fst).prodMk continuous_snd)
  fin_cases i
  · exact continuous_planeProd _ _ (hm _ _) (hm _ _)
  · refine continuous_planeProd _ _ ?_ ?_
    · exact (hm _ _).add (((Real.continuous_cos.comp ha).const_mul 4).sub continuous_const)
    · exact (hm _ _).add ((Real.continuous_sin.comp ha).const_mul 4).neg

theorem centreLoop_eq_attachHom {t : ℝ} (hs : LoopTime.shrink t = 0)
    (hc : Real.cos (LoopTime.angle t) = 1) (hn : Real.sin (LoopTime.angle t) = 0) :
    centreLoop.{u} t = attachHom (𝟙 (Surface.plane.{u} false)) isProperAtEnd_id := by
  unfold centreLoop rectHom
  refine Fam.Hom.ofIndexed_congr _ (fun i => ?_) _ _
    (fun _ => injective_forget_false_map _)
    (pushComponent₂_ne (𝟙 _) isProperAtEnd_id squeeze fixesNonpos_squeeze beyond squeeze_lt_beyond)
  fin_cases i
  · refine Eq.symm ((push_id_collar squeeze fixesNonpos_squeeze).trans ?_)
    rw [hs, mix_zero, mix_zero]
    rfl
  · refine Eq.symm ((Category.comp_id _).trans ?_)
    change planeProd beyond IncreasingMap.id = planeProd _ _
    congr 1 <;> ext x <;> simp [hs, hc, hn]

theorem centreLoop_zero :
    centreLoop.{u} 0 = attachHom (𝟙 (Surface.plane.{u} false)) isProperAtEnd_id :=
  centreLoop_eq_attachHom (LoopTime.shrink_of_le le_rfl)
    (by simp [LoopTime.angle_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)])
    (by simp [LoopTime.angle_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)])

theorem centreLoop_one :
    centreLoop.{u} 1 = attachHom (𝟙 (Surface.plane.{u} false)) isProperAtEnd_id :=
  centreLoop_eq_attachHom (LoopTime.shrink_of_ge le_rfl)
    (by simp [LoopTime.angle_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1)])
    (by simp [LoopTime.angle_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1)])

/-- The full turn of the plane around its origin in the positive sense, at the time `t`: the
rotation by the angle `2πt`, counterclockwise. It turns a disc beside the origin, and the plane
itself, as the full turn of discs does: `FactorizationHomology.Mfld2Op.centreTurn_frames`.

See more: bzbj-quantum-character-varieties p.20
Convention: the positive sense is counterclockwise for the standard orientation of the plane; `t` is any real, the loop having period `1`. -/
def centreTurn (t : ℝ) : single (Surface.plane.{u} false) ⟶ single (Surface.plane.{u} false) :=
  Mfld2Op.singleHom (Surface.planeRot (2 * Real.pi * t))

end Mfld2Op

open Mfld2Op in
/-- The 2-simplices `x` and `y` of marked surfaces go round the square of forgetting a marked
plane and multiplying two planes beside it: `x` multiplies and then forgets, `y` forgets and
then multiplies.  They lie over these triangles of surfaces, and the plane is marked until it is
forgotten.  There is exactly one such pair:
`FactorizationHomology.Mkd2Op.existsUnique_isMulBesideLifts`.

See more: standard notion (the two triangles of marked surfaces of the square that forgets a marked plane and multiplies two planes beside it) -/
def Mkd2Op.IsMulBesideLifts (x y : (Mkd2Op.{w + 1}).1 _⦋2⦌) : Prop :=
  Mkd2Op.IsFirstMarkedLiftUpTo 2 x
      (OperadicNerve.triangle (attachMulHom _) (Fam.memberHom (withDisk (Surface.plane false)) 1)
        (Path.refl _)) ∧
    Mkd2Op.IsFirstMarkedLiftUpTo 1 y
      (OperadicNerve.triangle (forgetFirstHom (Surface.plane false))
        Disk2Op.mulMap.toHom (Path.refl _))

variable {k : Type w} [CommRing k]

/-- Next to the marked plane `H` multiplies two discs by the tensor product of `A`: forgetting
the marked plane commutes strictly with that multiplication.  So no automorphism of the tensor
product comes between the multiplication beside the marked plane and that of discs.

The two triangles are unique, so the choice of them does not matter:
`FactorizationHomology.sendsMulBesideMarkedToTensor_iff_forall`.  A symmetric monoidal `H` satisfies
this, up to natural equivalence, exactly when its value at the marked plane is `M` and it sends the
multiplication of two discs to a functor isomorphic to the tensor product of `A`:
`FactorizationHomology.exists_sendsMulBesideMarkedToTensor_iff`. -/
def SendsMulBesideMarkedToTensor
    (H : (Disk2MkdOp.{w + 1}).toSSet ⟶ PrTensor.PrOp.{w} k)
    (A M : CategoryTheory.Pr.{w, w, w+1} k) [MonoidalCategory A.carrier] : Prop :=
  ∃ x y : (Disk2MkdOp.{w + 1}).toSSet _⦋2⦌, Mkd2Op.IsMulBesideLifts x.1 y.1 ∧
    PrTensor.PrOp.IsTensorBeside A M (H.app _ x) (H.app _ y)

/-- The six simplices are lifts, with the first plane marked, of the standard cells of the discs
beside the centre and of the loop of a disc around it. -/
def AreMarkedPlaneCells (tensor left assoc unit₂ unit loop : (Mkd2Op.{w + 1}).1 _⦋2⦌) : Prop :=
  Mkd2Op.IsFirstMarkedLift tensor (OperadicNerve.triangle (Mfld2Op.attachMulHom _)
    (Mfld2Op.attachHom _ Surface.isProperAtEnd_id) (Path.refl _)) ∧
  Mkd2Op.IsFirstMarkedLift left (OperadicNerve.triangle
    (Mfld2Op.attachLeftHom _ Surface.isProperAtEnd_id)
    (Mfld2Op.attachHom _ Surface.isProperAtEnd_id) (Path.refl _)) ∧
  Mkd2Op.IsFirstMarkedLift assoc
    (OperadicNerve.homotopy (Mfld2Op.attachAssocPath _ Surface.isProperAtEnd_id)) ∧
  Mkd2Op.IsFirstMarkedLift unit₂ (OperadicNerve.triangle (Mfld2Op.besideDiskHom _)
    (Mfld2Op.attachHom _ Surface.isProperAtEnd_id) (Path.refl _)) ∧
  Mkd2Op.IsFirstMarkedLift unit
    (OperadicNerve.homotopy (Mfld2Op.attachUnitPath _ Surface.isProperAtEnd_id)) ∧
  ∃ γ : Path (Mfld2Op.attachHom _ Surface.isProperAtEnd_id)
      (Mfld2Op.attachHom _ Surface.isProperAtEnd_id),
    (∀ t, γ t = Mfld2Op.centreLoop t) ∧
      Mkd2Op.IsFirstMarkedLift loop (OperadicNerve.homotopy γ)

/-- `H` sends the cells of the discs beside the marked plane to the action of `A` on `M` with
its associator and unitor, and the loop of a disc around the centre to the monodromy `E`. -/
def SendsMarkedCellsTo (H : (Disk2MkdOp.{w + 1}).toSSet ⟶ PrTensor.PrOp.{w} k)
    (A M : CategoryTheory.Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
    (E : TensorCat.BraidedModuleCategory A.carrier M.carrier) : Prop :=
  ∃ (tensor left assoc unit₂ unit loop : (Disk2MkdOp.{w + 1}).toSSet _⦋2⦌),
    AreMarkedPlaneCells tensor.1 left.1 assoc.1 unit₂.1 unit.1 loop.1 ∧
    PrTensor.PrOp.CarriesRightAction A M (H.app _ tensor) (H.app _ left) (H.app _ assoc)
      (H.app _ unit₂) (H.app _ unit) ∧
    PrTensor.PrOp.IsMonodromyCell A M E (H.app _ loop)

/-- The 2-simplex of marked surfaces lifts, with the plane marked at its origin, the
counterclockwise full turn run backwards: the clockwise full turn of the marked plane. -/
def IsClockwiseTurnCell (turn : (Mkd2Op.{w + 1}).1 _⦋2⦌) : Prop :=
  ∃ γ : Path (𝟙 (Mfld2Op.single (Surface.plane.{w + 1} false))) (𝟙 _),
    (∀ t, γ t = Mfld2Op.centreTurn (1 - t)) ∧
      Mkd2Op.IsFirstMarkedLift turn (OperadicNerve.homotopy γ)

/-- `𝔾` sends the clockwise full turn of the marked plane to the automorphism `φ` of the
identity of `M`. -/
def SendsTurnTo (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k)
    (M : CategoryTheory.Pr.{w, w, w+1} k) (φ : 𝟭 M.carrier ≅ 𝟭 M.carrier) : Prop :=
  ∃ turn, IsClockwiseTurnCell turn ∧
    𝔾.app _ turn = PrTensor.PrOp.homotopy (PrTensor.PrOp.Fam.twistCell M φ)

/-- The map `H` from marked discs gives the marked plane the braided module category `(M, E)` over
`A`.  Over a field every balanced braided module category comes from such a map, and the map
determines `E`: `FactorizationHomology.exists_forall_isMarkedPointModuleOf_iff`.  On the simplices
over the standard embeddings and isotopies that attach discs to the plane on the side `x = +∞`, with
the first plane marked, `H` is the right action of `A` on `M` with its associator and unitor, two
discs beside the marked point being multiplied by the tensor product of `A`; and it sends the
isotopy that starts from the attaching embedding and moves the disc by translations once clockwise
around the marked point to the automorphisms `E_{m,a}` of `m ⊙ᵣ a`.  On discs without marked point
`H` is the algebra of `A`, with some twist, and on marked and unmarked discs together it is a
symmetric monoidal functor, as the data of a module over the algebra of discs are.  That the values
are the functors themselves is no restriction: a symmetric monoidal map whose values on a part with
these simplices are equivalent to them, over finite pointed sets, is equivalent to such an `H`
(`FactorizationHomology.exists_isMarkedPointModuleOf`).

Convention: a predicate on a map of categories of operators; discs act from the right; with the counterclockwise half-turn as braiding, (3.1) makes the monodromy `E` the clockwise loop; values of `H` on standard embeddings are the functors themselves, not isomorphic ones. 

See more: bzbj-quantum-character-varieties p.13 ; bzbj-quantum-character-varieties p.16 -/
def IsMarkedPointModuleOf (H : (Disk2MkdOp.{w + 1}).toSSet ⟶ PrTensor.PrOp.{w} k)
    (A M : CategoryTheory.Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
    (E : TensorCat.BraidedModuleCategory A.carrier M.carrier) : Prop :=
  SendsMarkedCellsTo H A M E ∧
    SendsMulBesideMarkedToTensor H A M ∧
    (∃ θ, IsDiskAlgebraOf (Mkd2Op.unmarkedDiscs ≫ H) A θ) ∧
    IsSymMonFunctor ((Disk2MkdOp.{w + 1}).ι ≫ (Mkd2Op.{w + 1}).2) (PrTensor.PrOp.proj k) H

/-- The map `𝔾` is factorization homology of marked surfaces with coefficients in the pair of
the balanced braided category `(A, θ)` and the balanced braided module category `(M, E, φ)`:
it is a factorization homology of marked surfaces, its restriction to discs without marked point
is the algebra `(A, θ)`, its restriction to marked discs gives `(M, E)`, and it sends the full turn
of the marked disc to `φ`.  Such a `𝔾` exists exactly for balanced coefficients, by
`FactorizationHomology.exists_isMarkedFactorizationHomologyOf_iff`, and its values on marked discs
determine the others up to equivalence, by
`FactorizationHomology.IsMarkedFactorizationHomologyOf.exists_isInvertibleEdge`.  For rigid abelian
`A` the coefficients determine the value at a closed connected surface with one marked point:
`FactorizationHomology.IsMarkedFactorizationHomologyOf.exists_equivalence`. Tensor product and
action are linear and cocontinuous in each variable.  With `θ` in the place of `θ⁻¹` the coherence
(3.6) holds exactly when `θ²` acts trivially on `M`
(`FactorizationHomology.IsMarkedFactorizationHomologyOf.coherence_twist_iff`).

See more: bzbj-quantum-character-varieties p.13 ; bzbj-quantum-character-varieties p.20
Convention: `φ` is the value on the full turn `R` of the marked disc in the sense of `E`'s loop, clockwise by (3.1), while `θ` is the counterclockwise turn, so the coherence of these data has `θ⁻¹` (`E.IsBalancedBy θ φ`); read with `θ` in place of `θ⁻¹`, (3.6) forces `(σσ)² = 1` (proved), so that reading fails. -/
def IsMarkedFactorizationHomologyOf (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k)
    (A : CategoryTheory.Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
    (M : CategoryTheory.Pr.{w, w, w+1} k) [MonoidalRightAction A.carrier M.carrier]
    (E : TensorCat.BraidedModuleCategory A.carrier M.carrier) (φ : 𝟭 M.carrier ≅ 𝟭 M.carrier) :
    Prop :=
  IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrTensor.PrOp.proj k) 𝔾 ∧
    IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ Mkd2Op.unmarked ≫ 𝔾) A θ ∧
    IsMarkedPointModuleOf ((Disk2MkdOp.{w + 1}).ι ≫ 𝔾) A M E ∧
    SendsTurnTo 𝔾 M φ

/-- The functor `i` from `M` to `D` is the pushforward `i_{x*}` to the surface marked at the
centre `x` of the chart `e`: it is the image under `𝔾` of that chart, as an embedding of the
marked plane; so `D` is the value of `𝔾` on the marked surface and `M` on the marked plane.  Up to
isomorphism it depends on `x` alone, and for the plane marked at the origin it is the identity of
`M`: `FactorizationHomology.IsPointPushforward.nonempty_iso_of_map_origin_eq` and
`FactorizationHomology.IsMarkedFactorizationHomologyOf.exists_isPointPushforward_iso_id`.

See more: bzbj-quantum-character-varieties p.31
Convention: `𝔾` on the embedding is the functor itself, not an isomorphic one. -/
def IsPointPushforward (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k)
    {S : Surface.{w + 1} false} (e : Surface.plane.{w + 1} false ⟶ S)
    (M D : CategoryTheory.Pr.{w, w, w+1} k) (i : M.carrier ⥤ D.carrier) : Prop :=
  ∃ hi, 𝔾.app _ (Mkd2Op.chartEdge e) =
    PrTensor.PrOp.edge (PrTensor.PrOp.Fam.Hom.ofFunctor i hi)

end FactorizationHomology
