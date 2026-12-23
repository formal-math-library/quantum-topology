import Canon.Bordism.Higher.FramedPoint
import Canon.CobordismProgram.FreeBoundary
import Canon.CobordismSingularities.Evaluation
import Canon.CobordismSingularities.Link
import Canon.Lemmas.Bordism.Higher.FramedPoint

/-!
# Values at the cone on one link

For a link `Y` of codimension `i + 1` a symmetric monoidal functor out of the bordisms of
`Y`-manifolds restricts to the framed bordisms and has a value at the cone on `Y`, an arrow out of
the unit in the `i`-fold looping whose target is the value of the restriction at `Y`.

## Main definitions

* `CobordismSingularities.Link.pairs Y C`: the pairs of a framed theory and such an arrow.
* `CobordismSingularities.Link.evalPairs Y C`: restriction together with the value at the cone.
* `CobordismSingularities.halfIntervalEnd n`: the point at the end of the half-interval, as a
  link of codimension `1`.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

variable {n : ℕ}

namespace Link

variable {i : Fin n} (Y : Link n i)

/-- The manifold as a closed morphism has trivial boundary in the looped directions: nothing of
it lies over their intervals. -/
theorem isTrivialOn_object :
    (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn (A := PBordFrGamma n n)
      Y.object := by
  rintro l φ ⟨d, hd, a, ha⟩
  have empty : ∀ β, ∀ z ∈ Y.object.1.2 β,
      z.1.1.2 ∉ boxFamily fun d => (Y.object.1.1 d).reindex (φ d).toOrderHom := by
    rintro β _ ⟨w, hw, rfl⟩ hbox
    rw [Fin.fin_one_eq_zero β] at hw
    have h := hbox d
    simp only [moveBody] at h
    rw [(Y.closed w hw d hd).1, show Y.object.1.1 d = linkIntervals n i.val d from
      congrFun Y.intervals_eq d, show linkIntervals n i.val d = endIntervals _ from if_pos hd] at h
    exact SingularityDatum.half_notMem_reindex_endIntervals _
      (fun q => (ha q).trans (ha 0).symm) _ h
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  ext z
  refine iff_of_false (fun hz => ?_) fun hz => empty β z hz.1 hz.2
  obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hz
  obtain ⟨-, hz'⟩ := Set.mem_iUnion.1 hβ'
  exact empty β' z hz'.1 hz'.2

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The space of pairs `(Z₀, η)` of a symmetric monoidal functor `Z₀` out of the framed bordisms
into `C` and a 1-morphism `η` from the unit to `Z₀ (Y)` in the `i`-fold looping of `C`: the
homotopy fibre product of the space of functors and the space of arrows out of the unit over the
space of objects of the looping.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: the framed case: the frames over the one point form one free O(n−k)-orbit, so an equivariant family is one arrow η and nothing is left out; a point is Z₀, η and a path from Z₀ (Y) to the target of η; the homotopy type is the intended one when C has Kan levels. -/
noncomputable def pairs : SSet.{0} :=
  hoPullback (loopObjectsEval i Y.object Y.isTrivialOn_object C) (loopTarget i C)

/-- The target of the cone on `Y` is `Y` included among the framed bordisms. -/
theorem target_cone :
    ((Y.datum.bord.obj (1 : ℕ)).map (targetHom i).op).app _ (Y.datum.cone Y.singularLabel) =
      ((Y.frInclusion.app (1 : ℕ)).app (op (morphismIndex n i.val))).app _ Y.object := by
  refine (Y.datum.target_cone Y.singularLabel).trans ?_
  rw [Y.linkObject_eq]
  rfl

/-- The square of restriction and the value at the cone commutes. -/
theorem evalPairs_condition :
    (symmMonoidalFun.precomp Y.frInclusion C).app (op (zeroIndex n)) ≫
        loopObjectsEval i Y.object Y.isTrivialOn_object C =
      loopUnitArrowsEval i (Y.datum.cone Y.singularLabel)
          (Y.datum.isTrivialOn_cone Y.singularLabel) C ≫ loopTarget i C := by
  have hq' : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn (A := Y.datum.bord)
      (((Y.frInclusion.app (1 : ℕ)).app (op (morphismIndex n i.val))).app _ Y.object) := by
    rw [← Y.target_cone]
    exact (Y.datum.isTrivialOn_cone Y.singularLabel).target
  refine (loopObjectsEval_map Y.frInclusion i Y.object Y.isTrivialOn_object
    hq' C).trans (Eq.trans ?_ (loopUnitArrowsEval_comp_loopTarget i (Y.datum.cone Y.singularLabel)
      (Y.datum.isTrivialOn_cone Y.singularLabel) C).symm)
  congr 1
  exact Y.target_cone.symm

/-- The comparison map from the functors of Theorem 4.3.11, for the datum of one link, to the
data (1) and (2) there.  It sends a symmetric monoidal functor `Z` out of the bordisms of
`Y`-manifolds to its restriction to the framed bordisms together with its value at the cone on
`Y`, with a constant path: the target of the cone is `Y`, so the values agree strictly.  That it
is a weak equivalence when `C` has duals is what the theorem claims, and no part of this
definition.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: the map by which Z gives its data; that it is an equivalence for C with duals and Kan levels is the theorem, stated apart, and the map exists for any Γ-object C; the framed case, so no equivariance. -/
noncomputable def evalPairs : (symmMonoidalFun Y.datum.bord C).core ⟶ Y.pairs C :=
  hoPullback.lift (a := (symmMonoidalFun.precomp Y.frInclusion C).app (op (zeroIndex n)))
    (b := loopUnitArrowsEval i (Y.datum.cone Y.singularLabel)
      (Y.datum.isTrivialOn_cone Y.singularLabel) C)
    (Y.evalPairs_condition C)

end Link

/-- The framed cube of times at `0` in `ℝ^∞` over the intervals of links of codimension `1`, with
the frame of the half-interval. -/
noncomputable def halfIntervalEndSimplex (n : ℕ) :
    StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) 0 (n + 1) (n + 1)
      (fun d => (morphismIndex (n + 1) (0 : Fin (n + 1)).val d).len) 0 :=
  StrSimplex.box (linkIntervals (n + 1) (0 : Fin (n + 1)).val) PUnit.unit
    ((WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.trans
      (CobordismProgram.halfIntervalFrame n).repr.symm.toLinearEquiv)

/-- The cube as a framed bordism. -/
noncomputable def halfIntervalEndCell (n : ℕ) :
    (((PBordFrGamma (n + 1) (n + 1)).obj (1 : ℕ)).obj
      (op (morphismIndex (n + 1) (0 : Fin (n + 1)).val))) _⦋0⦌ :=
  ⟨(linkIntervals (n + 1) (0 : Fin (n + 1)).val, fun _ => (halfIntervalEndSimplex n).graphInf),
    ⟨0, fun _ => ⟨halfIntervalEndSimplex n, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The framed point at the end of the standard half-interval, as a link of codimension `1`: the
cube `[3/4, 1] × [0, 1]^n` of times, in `ℝ^0`, with the frame of the half-interval, whose
last vector is the direction `0`, the radial one.

See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: the end has the frame (∂₁, …, ∂ₙ, ∂₀) of `CobordismProgram.halfInterval`, so that along the singular stratum, the free boundary, the framing is a framing of it followed by the inward, radial direction. -/
noncomputable def halfIntervalEnd (n : ℕ) : Link (n + 1) 0 where
  cell := halfIntervalEndCell n
  intervals_eq := rfl
  closed _ _ _ hd := absurd hd (Nat.not_lt_zero _)
  cylinder z hz t _ hbox := by
    obtain ⟨h1, -, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ z).1 hz
    exact (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨h1, hbox, h3, h4⟩

end CobordismSingularities
