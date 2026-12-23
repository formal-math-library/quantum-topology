import Canon.Bordism.Higher.BoundaryTheory.Sanity
import Canon.Bordism.Higher.ColouredBoundary.Sanity
import Canon.Bordism.Higher.DBrane.Sanity
import Canon.Bordism.Higher.FramedBoundary
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.HigherCat.SymmMonoidalFunctor.Sanity
import Canon.HigherCat.TrivialTheory.Sanity
import Canon.Lemmas.Bordism.Higher.ConstFunctorSpace
import Canon.Lemmas.Bordism.Higher.FramedCircleClosed
import Canon.Lemmas.Bordism.Higher.FramedShiftInclusion
import Canon.Lemmas.Bordism.Higher.NonemptyTheory
import Canon.Lemmas.HigherCat.DiscreteNerveComplete

/-!
# Tests for boundary theories of a framed field theory

The framed bordisms with boundary theory.

* At a point of the coloured boundary the framing sends the tangent vectors of the coloured
  boundary, and no others, to the vectors of `ℝ^(n+1)` with last coordinate `0`, and the vectors
  that point into the bordism, and no others, to the vectors with positive last coordinate: a
  tangent vector that the framing sends to one of the first `n` basis vectors is tangent to the
  coloured boundary, and one that it sends to the last basis vector points inward.
* The map to the bordisms with coloured boundary is injective, and its image consists of the
  bordisms that are framed in this way along the hyperplane.  The inclusion of the framed
  bordisms, followed by it, is the inclusion among the bordisms with coloured boundary; the
  inclusion is injective, its image consists of bordisms with empty coloured boundary, and it
  is a bijection on the empty tuples.
* Example: the upper half of the framed line `v = t - 1/2`, which is framed by the height.  It
  is a framed one-dimensional bordism with boundary theory from the empty manifold to a point,
  whose coloured boundary is the point at the height `1/2`; there the frame vector points into
  the half-line.  It is not in the image of the inclusion.
* Non-example: the right half of the framed circle.  It is a bordism with coloured boundary,
  but at its upper end point the frame vector points out of the arc: the two end points of an
  arc cannot both be coloured.

Boundary theories.

* Every symmetric monoidal functor on the framed bordisms with boundary theory is a boundary
  theory for its restriction, and for every framed field theory that its restriction is; the
  identity functor is a boundary theory for the inclusion.  For a target whose cells have only
  constant paths, a boundary theory for `Z` has at the framed bordisms values equivalent to
  those of `Z`, in particular, in dimension `3`, at the point.
* The tautological boundary theory, the identity functor, has the value `p` at every bordism
  `p`: at the half of the framed line, at a bordism with a point of the coloured boundary
  where the frame vector points inward, and at no bordism whose graph is the half of the framed
  circle.  At a bordism with non-empty coloured boundary its value is one that its framed
  field theory, the inclusion, has at no framed bordism.
* A boundary condition on all bordisms with coloured boundary and a framing
  (`HigherBord.IsDBrane`) restricts to a boundary theory for the same framed field theory.
* The constant functors at two elements of a set, with values in the discrete space on it, are
  a boundary theory and its framed field theory exactly when the two elements agree: in
  dimension `3`, the source's case, the functor constant at `true` is a boundary theory for the
  functor constant at `true` and not for the functor constant at `false`.
* The relation is up to equivalence: with values in the interval `Δ[1]`, the functor constant
  at one end is a boundary theory for the functor constant at the other end, which is not its
  restriction.
* The equivalence is that of symmetric monoidal functors, which need not be a path in the
  space of functors: with values in the category with two isomorphic objects, regarded through
  its nerve as a simplicial space with discrete levels, the functor constant at one object is a
  boundary theory for the functor constant at the other object, while the restriction and the
  framed field theory lie in different path components of the space of functors.
* The setting of the source, a symmetric monoidal complete fold Segal space as target.  Every
  such target has a framed field theory with a boundary theory, the trivial framed field theory
  at a unit object with the trivial boundary theory, whose value is the unit object also at
  the objects with coloured boundary.  When the cells of the target have only constant paths,
  a boundary theory for `Z` takes at every object of the framed bordisms a value in the path
  component of the value of `Z`; this rests on completeness and fails for the category with
  two isomorphic objects.  With values in a commutative monoid, or in a partially ordered
  commutative monoid, the two values are equal; in dimension `3` a boundary theory for the
  trivial framed field theory takes the value `0` at the point.

* A boundary theory of the source's kind that is not constant, with no direction and with
  values in a commutative monoid: for an idempotent element `c`, the functor that sends the
  compact framed manifolds with coloured boundary that are not empty to `c` and the empty one
  to `0` is a boundary theory for the framed field theory that does the same on the closed
  framed manifolds, and for no other of these theories, in particular not for the trivial
  theory; for the framed curves, with values in the extended natural numbers and `c = ⊤`, both
  are proved outright, the closed framed circle telling the theories apart.  The closed framed
  manifolds are included on the side of the hyperplane where the manifolds with coloured
  boundary lie: along the shift by any positive amount this boundary theory restricts to its
  framed field theory, along a shift to the other side it restricts to the trivial theory.

The targets of the tests with constant functors are `Γ`-objects that are constant in the
direction of Segal's category, not symmetric monoidal categories: the relation does not use
the Segal condition.
-/

namespace HigherBord.FramedBoundarySanity

open CategoryTheory Opposite Bundle Simplicial HigherCat HigherCat.NUpleSimplicialSpace

/-! ### The framed bordisms with boundary theory -/

section Simplices

variable {n d m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- At a point of the coloured boundary of a framed bordism with boundary theory, the tangent
vectors of the coloured boundary, those whose first coordinate in `ℝ^∞` is `0`, are the vectors
that the framing sends to the span of the first `n` basis vectors of `ℝ^(n+1)`. -/
theorem lastCoord_eq_zero_iff (p : (((PBordFrBdryGamma n d).obj m).obj K).obj L) (β : Fin m)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d L.unop.len}
    (hz : z ∈ p.1.1.2 β) (h0 : z.1.1.1 0 = 0) :
    GraphInf.lastCoord z = 0 ↔ z.1.2.1 0 = 0 := by
  rw [← sign_eq_zero_iff, p.2 β z hz h0, sign_eq_zero_iff]

/-- At a point of the coloured boundary of a framed bordism with boundary theory, the tangent
vectors that point into the bordism, those whose first coordinate in `ℝ^∞` is positive, are the
vectors whose image under the framing has a positive last coordinate. -/
theorem lastCoord_pos_iff (p : (((PBordFrBdryGamma n d).obj m).obj K).obj L) (β : Fin m)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d L.unop.len}
    (hz : z ∈ p.1.1.2 β) (h0 : z.1.1.1 0 = 0) :
    0 < GraphInf.lastCoord z ↔ 0 < z.1.2.1 0 := by
  rw [← sign_eq_one_iff, p.2 β z hz h0, sign_eq_one_iff]

/-- The first `n` vectors of the frame are tangent to the coloured boundary: a tangent vector at
a point of the coloured boundary that the framing sends to the basis vector `e_j` of `ℝ^(n+1)`
with `j < n` has first coordinate `0` in `ℝ^∞`. -/
theorem eq_zero_of_frame_castSucc (p : (((PBordFrBdryGamma n d).obj m).obj K).obj L) (β : Fin m)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d L.unop.len}
    (hz : z ∈ p.1.1.2 β) (h0 : z.1.1.1 0 = 0) (j : Fin n)
    (hv : (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) =
      EuclideanSpace.single j.castSucc (1 : ℝ)) : z.1.2.1 0 = 0 := by
  refine (lastCoord_eq_zero_iff p β hz h0).1 ?_
  show (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) (Fin.last n) = 0
  rw [hv]
  simp [(Fin.castSucc_lt_last j).ne']

/-- The last vector of the frame points inward: a tangent vector at a point of the coloured
boundary that the framing sends to the last basis vector of `ℝ^(n+1)` has a positive first
coordinate in `ℝ^∞`. -/
theorem pos_of_frame_last (p : (((PBordFrBdryGamma n d).obj m).obj K).obj L) (β : Fin m)
    {z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d L.unop.len}
    (hz : z ∈ p.1.1.2 β) (h0 : z.1.1.1 0 = 0)
    (hv : (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) =
      EuclideanSpace.single (Fin.last n) (1 : ℝ)) : 0 < z.1.2.1 0 := by
  refine (lastCoord_pos_iff p β hz h0).1 ?_
  show 0 < (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) (Fin.last n)
  rw [hv]
  simp

/-- The map to the bordisms with coloured boundary takes the underlying tuple. -/
theorem forget_app (p : (((PBordFrBdryGamma n d).obj m).obj K).obj L) :
    (((PBordFrBdryGamma.forget n d).app m).app K).app L p = p.1 :=
  rfl

/-- The map to the bordisms with coloured boundary is injective on every level: the framed
bordisms with boundary theory are a part of the bordisms with coloured boundary and the
structure of a framing. -/
theorem forget_injective :
    Function.Injective fun p : (((PBordFrBdryGamma n d).obj m).obj K).obj L =>
      (((PBordFrBdryGamma.forget n d).app m).app K).app L p :=
  fun _ _ h => Subtype.ext h

/-- A tuple of bordisms with coloured boundary and the structure of a framing is a tuple of
framed bordisms with boundary theory exactly when all its graphs are framed along the
hyperplane with the last frame vector pointing inward. -/
theorem exists_forget_eq_iff
    (p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d).obj m).obj K).obj L) :
    (∃ p' : (((PBordFrBdryGamma n d).obj m).obj K).obj L,
        (((PBordFrBdryGamma.forget n d).app m).app K).app L p' = p) ↔
      ∀ β (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d L.unop.len),
        z ∈ p.1.2 β → z.1.1.1 0 = 0 →
          (GraphInf.lastCoord z = 0 ↔ z.1.2.1 0 = 0) ∧
            (0 < GraphInf.lastCoord z ↔ 0 < z.1.2.1 0) := by
  constructor
  · rintro ⟨p', rfl⟩ β z hz h0
    exact ⟨lastCoord_eq_zero_iff p' β hz h0, lastCoord_pos_iff p' β hz h0⟩
  · intro h
    refine ⟨⟨p, fun β z hz h0 => ?_⟩, rfl⟩
    obtain ⟨h1, h2⟩ := h β z hz h0
    rcases lt_trichotomy (z.1.2.1 0) 0 with hlt | heq | hgt
    · have h3 : GraphInf.lastCoord z < 0 := by
        rcases lt_trichotomy (GraphInf.lastCoord z) 0 with h4 | h4 | h4
        · exact h4
        · exact absurd (h1.1 h4) hlt.ne
        · exact absurd (h2.1 h4) (not_lt.2 hlt.le)
      rw [sign_neg h3, sign_neg hlt]
    · rw [heq, h1.2 heq]
    · rw [sign_pos (h2.2 hgt), sign_pos hgt]

/-- The inclusion of the framed bordisms among the framed bordisms with boundary theory,
followed by the map to the bordisms with coloured boundary, is the inclusion of the bordisms
with the structure of a framing among the bordisms with coloured boundary. -/
theorem inclusion_comp_forget (n d : ℕ) :
    PBordFrBdryGamma.inclusion n d ≫ PBordFrBdryGamma.forget n d =
      PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d :=
  rfl

/-- The inclusion of the framed bordisms among the framed bordisms with boundary theory is
injective on every level. -/
theorem inclusion_injective :
    Function.Injective fun q : (((PBordFrGamma (n + 1) d).obj m).obj K).obj L =>
      (((PBordFrBdryGamma.inclusion n d).app m).app K).app L q :=
  fun _ _ h => ColouredBoundarySanity.inclusion_injective (congrArg Subtype.val h)

/-- An included framed bordism has empty coloured boundary. -/
theorem colouredBoundary_inclusion (q : (((PBordFrGamma (n + 1) d).obj m).obj K).obj L)
    (β : Fin m) :
    StableBdryTuple.colouredBoundary
      ((((PBordFrBdryGamma.inclusion n d).app m).app K).app L q).1 β = ∅ :=
  ColouredBoundarySanity.colouredBoundary_inclusion q β

/-- At `⟨0⟩` the inclusion is a bijection: the empty tuple has no coloured boundary. -/
theorem bijective_inclusion_zero :
    Function.Bijective fun q : (((PBordFrGamma (n + 1) d).obj (0 : ℕ)).obj K).obj L =>
      (((PBordFrBdryGamma.inclusion n d).app (0 : ℕ)).app K).app L q := by
  refine ⟨inclusion_injective, fun p => ?_⟩
  obtain ⟨q, hq⟩ := ColouredBoundarySanity.bijective_inclusion_zero.2 p.1
  exact ⟨q, Subtype.ext hq⟩

end Simplices

/-! ### Example: the half of a framed line -/

/-- The framed line `v = t - 1/2` crosses the hyperplane of `ℝ^∞` transversally, at the height
`1/2`, which lies between its two intervals. -/
theorem isTransverse_tilted :
    GraphInf.IsTransverse (fun _ : Fin 1 => cupIntervals)
      (StrSimplex.tilted (1 / 2)).graphInf := by
  refine ⟨fun z hz _ => ?_, fun i j z hz h0 h1 h2 => ?_⟩
  · obtain ⟨z', hz', hpt, h1⟩ := StrSimplex.exists_mem_graphInf_tilted_ne hz
    exact ⟨z', hz', hpt, by rw [h1]; exact one_ne_zero⟩
  · exfalso
    have hh := StrSimplex.height_of_mem_graphInf_tilted hz h0
    rw [Fin.fin_one_eq_zero i] at h1 h2
    rw [cupIntervals_a, hh] at h1
    rw [cupIntervals_b, hh] at h2
    fin_cases j
    · have h2' : (1 / 2 : ℝ) ≤ 1 / 4 := h2
      linarith
    · have h1' : (3 / 4 : ℝ) ≤ 1 / 2 := h1
      linarith

/-- The upper half of the framed line `v = t - 1/2` is a framed one-dimensional bordism with
boundary theory: there is a `1`-morphism of the framed bordisms with boundary theory, with the
intervals of the line, whose graph is the part of the graph of the line over the half-space.
Its coloured boundary is the point at the height `1/2`, and there the vector `(1, 1)`, whose
coordinates in `ℝ^∞` are `(1, 0, …)` and which the framing sends to the basis vector of `ℝ^1`,
points into the half-line: the frame vector points inward at the coloured boundary.  The
half-line is a bordism from the empty manifold to a point. -/
theorem exists_half_tilted :
    ∃ p : (((PBordFrBdryGamma 0 1).obj (1 : ℕ)).obj
        (op fun _ : Fin 1 => SimplexCategory.mk 1)) _⦋0⦌,
      p.1.1.1 = (fun _ => cupIntervals) ∧
        p.1.1.2 0 = (PBordStrGamma.tilted (1 / 2)).1.2 0 ∩ {z | 0 ≤ z.1.1.1 0} ∧
        GraphInf.support (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
            (StableBdryTuple.colouredBoundary p.1 0) = {(planePoint 0 (1 / 2)).toInf} ∧
        ∃ z ∈ StableBdryTuple.colouredBoundary p.1 0,
          z.1.2.1 0 = 1 ∧ z.1.2.1 1 = 0 ∧ GraphInf.lastCoord z = 1 := by
  have h0 : ((planePoint 0 (1 / 2)).toInf).1 0 = 0 :=
    extendZero_one_zero (planePoint 0 (1 / 2)).1
  have hx : planePoint 0 (1 / 2) ∈ tiltedSet (1 / 2) :=
    ⟨(sub_self (1 / 2 : ℝ)).symm, by show (0 : ℝ) < 1 / 2; norm_num,
      by show (1 / 2 : ℝ) < 1; norm_num⟩
  refine ⟨⟨⟨(fun _ => cupIntervals, fun _ => (StrSimplex.tilted (1 / 2)).graphInf ∩
    GraphInf.halfSpace (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0),
    PBordStrGamma.tilted (1 / 2), rfl, fun _ => isTransverse_tilted, fun _ => rfl⟩, ?_⟩,
    rfl, rfl, ?_, ?_⟩
  · rintro β z ⟨hz, -⟩ -
    obtain ⟨x, u, -, hu, rfl⟩ := (StrSimplex.mem_graphInf_tilted (1 / 2) z).1 hz
    show SignType.sign (u.2 0) = SignType.sign (extendZero 1 u.1 0)
    rw [extendZero_one_zero, hu]
  · ext y
    constructor
    · rintro ⟨z, ⟨⟨hz, -⟩, hz0⟩, rfl⟩
      have hheight := StrSimplex.height_of_mem_graphInf_tilted hz hz0
      obtain ⟨x, u, -, -, rfl⟩ := (StrSimplex.mem_graphInf_tilted (1 / 2) z).1 hz
      have hx0 : x.1 0 = 0 := (extendZero_one_zero x.1).symm.trans hz0
      show x.toInf ∈ _
      rw [eq_planePoint x, hx0, show x.2.1 0 = 1 / 2 from hheight]
      rfl
    · rintro rfl
      exact ⟨_, ⟨⟨StrSimplex.zero_mem_graphInf_tilted (by norm_num) (by norm_num), h0.ge⟩,
        h0⟩, rfl⟩
  · exact ⟨(((planePoint 0 (1 / 2)).toInf, (extendZero 1 (fun _ => 1), fun _ => 1)),
      ⟨PUnit.unit, tiltedFraming (fun _ => 1, fun _ => 1)⟩),
      ⟨⟨(StrSimplex.mem_graphInf_tilted (1 / 2) _).2
        ⟨planePoint 0 (1 / 2), (fun _ => 1, fun _ => 1), hx, rfl, rfl⟩, h0.ge⟩, h0⟩,
      extendZero_one_zero (fun _ => (1 : ℝ)), by simp [extendZero], rfl⟩

/-- A framed bordism with boundary theory that has a point on the hyperplane, such as the half
of the framed line, is not in the image of the inclusion of the framed bordisms. -/
theorem inclusion_ne_of_mem {n d m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (p : (((PBordFrBdryGamma n d).obj m).obj K).obj L) (β : Fin m)
    (h : (StableBdryTuple.colouredBoundary p.1 β).Nonempty)
    (q : (((PBordFrGamma (n + 1) d).obj m).obj K).obj L) :
    (((PBordFrBdryGamma.inclusion n d).app m).app K).app L q ≠ p := by
  rintro rfl
  rw [colouredBoundary_inclusion q β] at h
  exact Set.not_nonempty_empty h

/-! ### Non-example: the half of the framed circle -/

/-- The right half of the framed circle is a bordism with coloured boundary
(`ColouredBoundarySanity.exists_half_circle`) but not a framed bordism with boundary theory: at
its upper end point, at the height `5/8`, the framing sends the vector `(1, 0)`, which points
into the arc, to `-8`, so the frame vector points out of the arc. -/
theorem not_exists_half_circle :
    ¬ ∃ p : (((PBordFrBdryGamma 0 1).obj (1 : ℕ)).obj
        (op fun _ : Fin 1 => SimplexCategory.mk 1)) _⦋0⦌,
      p.1.1.2 0 = PBordStrGamma.circle.1.2 0 ∩ {z | 0 ≤ z.1.1.1 0} := by
  rintro ⟨p, hG⟩
  have h0 : ((planePoint 0 (5 / 8)).toInf).1 0 = 0 :=
    extendZero_one_zero (planePoint 0 (5 / 8)).1
  have hmem : (((planePoint 0 (5 / 8)).toInf, (extendZero 1 (fun _ => (1 : ℝ)),
      (0 : Fin 1 → ℝ))), (⟨PUnit.unit, circleFraming (planePoint 0 (5 / 8)) (fun _ => 1, 0)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ∈ p.1.1.2 0 := by
    rw [hG]
    refine ⟨(StrSimplex.mem_graphInf_circle _).2
      ⟨planePoint 0 (5 / 8), (fun _ => 1, 0), ?_, ?_, rfl⟩, h0.ge⟩
    · show (0 : ℝ) ^ 2 + (5 / 8 - 1 / 2) ^ 2 = 1 / 64
      norm_num
    · show (0 : ℝ) * 1 + (5 / 8 - 1 / 2) * 0 = 0
      norm_num
  have hs := (lastCoord_pos_iff p 0 hmem h0).2
    (by
      show (0 : ℝ) < extendZero 1 (fun _ => (1 : ℝ)) 0
      rw [extendZero_one_zero]
      exact one_pos)
  have h1 : circleFraming (planePoint 0 (5 / 8)) (fun _ => 1, 0) (Fin.last 0) = -8 := by
    rw [circleFraming_apply]
    show 64 * ((0 : ℝ) * 0 - (5 / 8 - 1 / 2) * 1) = -8
    norm_num
  have hs' : (0 : ℝ) < circleFraming (planePoint 0 (5 / 8)) (fun _ => 1, 0) (Fin.last 0) := hs
  rw [h1] at hs'
  norm_num at hs'

/-! ### Boundary theories -/

section Relation

variable {n d : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}

/-- Every symmetric monoidal functor on the framed bordisms with boundary theory is a boundary
theory for its restriction to the framed bordisms. -/
theorem isFramedBoundaryTheory_objMap_precomp
    (Zb : (symmMonoidalFun (PBordFrBdryGamma n d) B).Obj) :
    IsFramedBoundaryTheory Zb
      (objMap (symmMonoidalFun.precomp (PBordFrBdryGamma.inclusion n d) B) Zb) :=
  IsEquivalentObj.refl _ _

/-- A symmetric monoidal functor on the framed bordisms with boundary theory whose restriction
to the framed bordisms is `Z` itself is a boundary theory for `Z`. -/
theorem isFramedBoundaryTheory_of_eq {Zb : (symmMonoidalFun (PBordFrBdryGamma n d) B).Obj}
    {Z : (symmMonoidalFun (PBordFrGamma (n + 1) d) B).Obj}
    (h : objMap (symmMonoidalFun.precomp (PBordFrBdryGamma.inclusion n d) B) Zb = Z) :
    IsFramedBoundaryTheory Zb Z :=
  h ▸ isFramedBoundaryTheory_objMap_precomp Zb

/-- The framed field theory of a boundary theory is equivalent to the restriction of the
boundary theory: the relation read from the side of the field theory. -/
theorem IsFramedBoundaryTheory.isEquivalentObj_objMap_precomp
    {Zb : (symmMonoidalFun (PBordFrBdryGamma n d) B).Obj}
    {Z : (symmMonoidalFun (PBordFrGamma (n + 1) d) B).Obj} (h : IsFramedBoundaryTheory Zb Z) :
    IsEquivalentObj (symmMonoidalFun (PBordFrGamma (n + 1) d) B) Z
      (objMap (symmMonoidalFun.precomp (PBordFrBdryGamma.inclusion n d) B) Zb) :=
  IsEquivalentObj.symm h

/-- The functor of a natural transformation `G` on the framed bordisms with boundary theory is
a boundary theory for the functor of the composite of the inclusion and `G`. -/
theorem isFramedBoundaryTheory_ofNatTrans (G : PBordFrBdryGamma n d ⟶ B) :
    IsFramedBoundaryTheory (symmMonoidalFun.ofNatTrans G)
      (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.inclusion n d ≫ G)) :=
  isFramedBoundaryTheory_of_eq (BoundaryTheorySanity.objMap_precomp_ofNatTrans _ G)

/-- **The tautological boundary theory**: with values in the framed bordisms with boundary
theory themselves, the identity functor is a boundary theory for the inclusion of the framed
bordisms. -/
theorem isFramedBoundaryTheory_id :
    IsFramedBoundaryTheory (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrBdryGamma n d)))
      (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.inclusion n d)) := by
  have h := isFramedBoundaryTheory_ofNatTrans (𝟙 (PBordFrBdryGamma n d))
  rwa [Category.comp_id] at h

/-- Values at objects. For a target whose cells have only constant paths, a boundary theory for
`Z` takes at an object `x` of the framed bordisms, regarded as a framed bordism with boundary
theory and empty coloured boundary, a value equivalent to the value of `Z` at `x`. -/
theorem IsFramedBoundaryTheory.isEquivalentObj_evalObj
    (hB : ∀ k, HasConstantPaths ((B.obj (1 : ℕ)).obj k))
    {Zb : (symmMonoidalFun (PBordFrBdryGamma n d) B).Obj}
    {Z : (symmMonoidalFun (PBordFrGamma (n + 1) d) B).Obj} (h : IsFramedBoundaryTheory Zb Z)
    (x : NUpleSimplicialSpace.Obj ((PBordFrGamma (n + 1) d).obj (1 : ℕ))) :
    IsEquivalentObj (B.obj (1 : ℕ))
      ((symmMonoidalFun.evalObj B
        (objMap ((PBordFrBdryGamma.inclusion n d).app (1 : ℕ)) x)).app (op ⦋0⦌) Zb)
      ((symmMonoidalFun.evalObj B x).app (op ⦋0⦌) Z) := by
  have h1 := DBraneSanity.isEquivalentObj_evalObj_of_hasConstantPaths hB h x
  rwa [BoundaryTheorySanity.evalObj_objMap_precomp] at h1

/-- A boundary condition on all the bordisms with coloured boundary and the structure of a
framing (`HigherBord.IsDBrane`), where the framing is not constrained along the coloured
boundary, restricts to a boundary theory on the framed bordisms with boundary theory, for the
same framed field theory. -/
theorem isFramedBoundaryTheory_of_isDBrane
    {Zb : (symmMonoidalFun (PBordStrBdryGamma (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d) B).Obj}
    {Z : (symmMonoidalFun (PBordFrGamma (n + 1) d) B).Obj} (h : IsDBrane Zb Z) :
    IsFramedBoundaryTheory
      (objMap (symmMonoidalFun.precomp (PBordFrBdryGamma.forget n d) B) Zb) Z := by
  have h1 : objMap (symmMonoidalFun.precomp (PBordStrBdryGamma.inclusion
        (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d) B) Zb =
      objMap (symmMonoidalFun.precomp (PBordFrBdryGamma.inclusion n d) B)
        (objMap (symmMonoidalFun.precomp (PBordFrBdryGamma.forget n d) B) Zb) := by
    have h2 := congrArg (fun f => objMap f Zb)
      (BoundaryTheorySanity.precomp_comp (PBordFrBdryGamma.inclusion n d)
        (PBordFrBdryGamma.forget n d) B)
    rw [inclusion_comp_forget] at h2
    exact h2
  unfold IsFramedBoundaryTheory
  rw [← h1]
  exact h.2

end Relation

/-! ### The values of the tautological boundary theory -/

/-- **Example: the half of a framed line.**  The tautological boundary theory of dimension one,
the identity functor, which is a boundary theory for the inclusion of the framed bordisms, has
a value at a bordism with coloured boundary: its value at the upper half `p` of the framed line
`v = t - 1/2`, whose graph is the part over the half-space of the graph of the line, is `p`. -/
theorem isFramedBoundaryTheory_id_half_tilted :
    IsFramedBoundaryTheory (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrBdryGamma 0 1)))
        (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.inclusion 0 1)) ∧
      ∃ p : (((PBordFrBdryGamma 0 1).obj (1 : ℕ)).obj
          (op fun _ : Fin 1 => SimplexCategory.mk 1)) _⦋0⦌,
        p.1.1.2 0 = (PBordStrGamma.tilted (1 / 2)).1.2 0 ∩ {z | 0 ≤ z.1.1.1 0} ∧
        (symmMonoidalFun.evalAt (PBordFrBdryGamma 0 1) _ p).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrBdryGamma 0 1))) = p := by
  obtain ⟨p, -, h2, -⟩ := exists_half_tilted
  exact ⟨isFramedBoundaryTheory_id, p, h2, MonoidalFunSanity.evalAt_ofNatTrans_id _ _ p⟩

/-- **The frame along the coloured boundary.**  The tautological boundary theory of dimension
one has a value at a bordism `p` with a point of the coloured boundary at which the frame
vector points inward: a tangent vector there whose coordinates in `ℝ^∞` are `(1, 0, …)`, so
that it points into the bordism, is sent by the framing to the basis vector of `ℝ^1`. -/
theorem isFramedBoundaryTheory_id_inward :
    IsFramedBoundaryTheory (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrBdryGamma 0 1)))
        (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.inclusion 0 1)) ∧
      ∃ p : (((PBordFrBdryGamma 0 1).obj (1 : ℕ)).obj
          (op fun _ : Fin 1 => SimplexCategory.mk 1)) _⦋0⦌,
        (∃ z ∈ StableBdryTuple.colouredBoundary p.1 0,
          z.1.2.1 0 = 1 ∧ z.1.2.1 1 = 0 ∧ GraphInf.lastCoord z = 1) ∧
        (symmMonoidalFun.evalAt (PBordFrBdryGamma 0 1) _ p).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrBdryGamma 0 1))) = p := by
  obtain ⟨p, -, -, -, h4⟩ := exists_half_tilted
  exact ⟨isFramedBoundaryTheory_id, p, h4, MonoidalFunSanity.evalAt_ofNatTrans_id _ _ p⟩

/-- **A boundary theory has more values than its framed field theory.**  The tautological
boundary theory has at a bordism `p` with non-empty coloured boundary, of any multi-index, the
value `p`, and the framed field theory for which it is a boundary theory, the inclusion, has
this value at no framed bordism. -/
theorem isFramedBoundaryTheory_id_evalAt_ne {n d : ℕ} (k : (Fin d → SimplexCategory)ᵒᵖ)
    (p : (((PBordFrBdryGamma n d).obj (1 : ℕ)).obj k) _⦋0⦌)
    (hp : (StableBdryTuple.colouredBoundary p.1 0).Nonempty) :
    IsFramedBoundaryTheory (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrBdryGamma n d)))
        (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.inclusion n d)) ∧
      (symmMonoidalFun.evalAt (PBordFrBdryGamma n d) k p).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrBdryGamma n d))) = p ∧
      ∀ q, (symmMonoidalFun.evalAt (PBordFrBdryGamma n d) k q).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.inclusion n d)) ≠ p :=
  ⟨isFramedBoundaryTheory_id, MonoidalFunSanity.evalAt_ofNatTrans_id _ _ p, fun q h =>
    inclusion_ne_of_mem p 0 hp q
      ((MonoidalFunSanity.evalAt_ofNatTrans (PBordFrBdryGamma.inclusion n d) _ q).symm.trans h)⟩

/-- **Non-example: the half of the framed circle.**  No value of the tautological boundary
theory of dimension one has as its graph the right half of the framed circle: this half is a
bordism with coloured boundary, but at its upper end point the frame vector points out of the
arc, so it is not among the bordisms at which a boundary theory is evaluated. -/
theorem isFramedBoundaryTheory_id_not_half_circle :
    IsFramedBoundaryTheory (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrBdryGamma 0 1)))
        (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.inclusion 0 1)) ∧
      ¬ ∃ p, ((symmMonoidalFun.evalAt (PBordFrBdryGamma 0 1)
          (op fun _ : Fin 1 => SimplexCategory.mk 1) p).app (op ⦋0⦌)
            (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrBdryGamma 0 1)))).1.1.2 0 =
        PBordStrGamma.circle.1.2 0 ∩ {z | 0 ≤ z.1.1.1 0} :=
  ⟨isFramedBoundaryTheory_id, fun ⟨p, hp⟩ => not_exists_half_circle
    ⟨p, (congrArg (fun t : (((PBordFrBdryGamma 0 1).obj (1 : ℕ)).obj
        (op fun _ : Fin 1 => SimplexCategory.mk 1)) _⦋0⦌ => t.1.1.2 0)
      (MonoidalFunSanity.evalAt_ofNatTrans_id _ _ p)).symm.trans hp⟩⟩

/-! ### Constant functors and the source's dimension -/

section Constant

variable {n d : ℕ}

/-- With values in the discrete space on a set `S`, constant in all directions, the functor on
the framed bordisms with boundary theory that is constant at `s` is a boundary theory for the
framed field theory that is constant at `s'` exactly when `s = s'`: the values at the empty
bordism tell them apart. -/
theorem isFramedBoundaryTheory_constObj_discrete_iff {S : Type} (s s' : S) :
    IsFramedBoundaryTheory
        (symmMonoidalFun.constObj (PBordFrBdryGamma n d) (K := discrete.obj S) s)
        (symmMonoidalFun.constObj (PBordFrGamma (n + 1) d) (K := discrete.obj S) s') ↔
      s = s' := by
  constructor
  · intro h
    have h1 := IsFramedBoundaryTheory.isEquivalentObj_evalObj
      (B := constSSetGamma d (discrete.obj S)) (fun _ => hasConstantPaths_discrete S) h
      (PBordStrGamma.emptyObj (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d)
    have e1 := BoundaryTheorySanity.evalObj_constObj (PBordFrBdryGamma n d)
      (K := discrete.obj S) s (objMap ((PBordFrBdryGamma.inclusion n d).app (1 : ℕ))
        (PBordStrGamma.emptyObj (EuclideanSpace ℝ (Fin (n + 1)))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d))
    have e2 := BoundaryTheorySanity.evalObj_constObj (PBordFrGamma (n + 1) d)
      (K := discrete.obj S) s' (PBordStrGamma.emptyObj (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d)
    exact eq_of_isEquivalentObj_const_discrete
      ((congrArg₂ (IsEquivalentObj ((constSSetGamma d (discrete.obj S)).obj (1 : ℕ))) e1 e2).mp
        h1)
  · rintro rfl
    exact isFramedBoundaryTheory_of_eq (B := constSSetGamma d (discrete.obj S))
      (BoundaryTheorySanity.objMap_precomp_constObj (PBordFrBdryGamma.inclusion n d)
        (K := discrete.obj S) s)

/-- Example, in the source's dimension: for the `3`-framed bordisms in three directions and the
discrete space of the truth values, the functor on the framed bordisms with boundary theory
that is constant at `true` is a boundary theory for the framed field theory that is constant
at `true`. -/
theorem isFramedBoundaryTheory_constObj_three :
    IsFramedBoundaryTheory
      (symmMonoidalFun.constObj (PBordFrBdryGamma 2 3) (K := discrete.obj Bool) true)
      (symmMonoidalFun.constObj (PBordFrGamma 3 3) (K := discrete.obj Bool) true) :=
  (isFramedBoundaryTheory_constObj_discrete_iff true true).2 rfl

/-- Non-example, in the source's dimension: the functor on the framed bordisms with boundary
theory that is constant at `true` is no boundary theory for the framed field theory that is
constant at `false`. -/
theorem not_isFramedBoundaryTheory_constObj_three :
    ¬ IsFramedBoundaryTheory
      (symmMonoidalFun.constObj (PBordFrBdryGamma 2 3) (K := discrete.obj Bool) true)
      (symmMonoidalFun.constObj (PBordFrGamma 3 3) (K := discrete.obj Bool) false) :=
  fun h => Bool.noConfusion ((isFramedBoundaryTheory_constObj_discrete_iff true false).1 h)

/-- In the source's dimension and for a target whose cells have only constant paths, a boundary
theory for a `3`-framed field theory `Z` takes at the point, regarded as a framed bordism with
boundary theory, a value equivalent to the value of `Z` at the point. -/
theorem IsFramedBoundaryTheory.isEquivalentObj_evalPoint
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hB : ∀ k, HasConstantPaths ((B.obj (1 : ℕ)).obj k))
    {Zb : (symmMonoidalFun (PBordFrBdryGamma 2 3) B).Obj}
    {Z : (symmMonoidalFun (PBordFrGamma 3 3) B).Obj} (h : IsFramedBoundaryTheory Zb Z) :
    IsEquivalentObj (B.obj (1 : ℕ))
      ((symmMonoidalFun.evalObj B
        (objMap ((PBordFrBdryGamma.inclusion 2 3).app (1 : ℕ)) (PBordFrGamma.point 3))).app
        (op ⦋0⦌) Zb)
      ((symmMonoidalFun.evalObj B (PBordFrGamma.point 3)).app (op ⦋0⦌) Z) :=
  IsFramedBoundaryTheory.isEquivalentObj_evalObj hB h (PBordFrGamma.point 3)

/-- Up to equivalence. For a simplicial set `K` with an edge from `v` to `v'`, the functor on
the framed bordisms with boundary theory that is constant at `v` is a boundary theory for the
framed field theory that is constant at `v'`: its restriction, the framed field theory constant
at `v`, is joined to it by an edge of the space of framed field theories. -/
theorem isFramedBoundaryTheory_constObj_of_edge {K : SSet.{0}} {v v' : K _⦋0⦌}
    (e : SSet.Edge v v') :
    IsFramedBoundaryTheory (symmMonoidalFun.constObj (PBordFrBdryGamma n d) v)
      (symmMonoidalFun.constObj (PBordFrGamma (n + 1) d) v') := by
  unfold IsFramedBoundaryTheory
  rw [BoundaryTheorySanity.objMap_precomp_constObj]
  exact isEquivalentObj_of_edge _ (symmMonoidalFun.constEdge _ e)

/-- The restriction of a boundary theory need not be the framed field theory on the nose. For
the `3`-framed bordisms and the interval `Δ[1]`, the functor on the framed bordisms with
boundary theory that is constant at the vertex `0` is a boundary theory for the framed field
theory that is constant at the vertex `1`. -/
theorem isFramedBoundaryTheory_constObj_interval :
    IsFramedBoundaryTheory
      (symmMonoidalFun.constObj (PBordFrBdryGamma 2 3) (K := (Δ[1] : SSet.{0}))
        (SSet.stdSimplex.obj₀Equiv.symm 0))
      (symmMonoidalFun.constObj (PBordFrGamma 3 3) (K := (Δ[1] : SSet.{0}))
        (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
  obtain ⟨e⟩ := (stdSimplex_nonempty_edge_iff (n := 1) 0 1).2 (by decide)
  exact isFramedBoundaryTheory_constObj_of_edge e

/-- In the example of the interval the restriction of the boundary theory is not its framed
field theory: the restriction is constant at the vertex `0` and the framed field theory at the
vertex `1`, and they differ at the empty bordism. -/
theorem objMap_precomp_constObj_interval_ne :
    objMap (symmMonoidalFun.precomp (PBordFrBdryGamma.inclusion 2 3)
        (constSSetGamma 3 (Δ[1] : SSet.{0})))
      (symmMonoidalFun.constObj (PBordFrBdryGamma 2 3) (SSet.stdSimplex.obj₀Equiv.symm 0)) ≠
      symmMonoidalFun.constObj (PBordFrGamma 3 3) (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  rw [BoundaryTheorySanity.objMap_precomp_constObj]
  intro h
  have h1 := symmMonoidalFun.constObj_injective
    (PBordStrGamma.emptyObj (EuclideanSpace ℝ (Fin 3))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 3) h
  exact absurd (SSet.stdSimplex.obj₀Equiv.symm.injective h1) (by decide)

end Constant

/-! ### Equivalence of functors and paths of functors -/

section Equivalence

/-- The restriction of the functor that is constant at an object `x` of a 1-uple simplicial
space is the framed field theory that is constant at `x`. -/
theorem objMap_precomp_constObjTrans (n : ℕ) (N : NUpleSimplicialSpace.{0} 1) (x : N.Obj) :
    objMap (symmMonoidalFun.precomp (PBordFrBdryGamma.inclusion n 1)
        ((Functor.const SegalGamma).obj N))
      (symmMonoidalFun.ofNatTrans (constObjTrans (PBordFrBdryGamma n 1) N x)) =
      symmMonoidalFun.ofNatTrans (constObjTrans (PBordFrGamma (n + 1) 1) N x) :=
  BoundaryTheorySanity.objMap_precomp_ofNatTrans _ _

/-- Equivalent objects give a boundary theory. For a 1-uple simplicial space `N`, with values
in the `Γ`-object that is constant at `N`, the functor on the framed bordisms with boundary
theory that is constant at an object `x` is a boundary theory for the framed field theory that
is constant at `y` as soon as `x` and `y` are equivalent objects of `N`. -/
theorem isFramedBoundaryTheory_constObjTrans_of_isEquivalentObj (n : ℕ)
    (N : NUpleSimplicialSpace.{0} 1) {x y : N.Obj} (h : IsEquivalentObj N x y) :
    IsFramedBoundaryTheory
      (symmMonoidalFun.ofNatTrans (constObjTrans (PBordFrBdryGamma n 1) N x))
      (symmMonoidalFun.ofNatTrans (constObjTrans (PBordFrGamma (n + 1) 1) N y)) := by
  unfold IsFramedBoundaryTheory
  rw [objMap_precomp_constObjTrans, ← symmMonoidalFun.objMap_constFunctorMap,
    ← symmMonoidalFun.objMap_constFunctorMap]
  exact IsEquivalentObj.map _ h

/-- Equivalence of functors, not a path of functors. For the framed one-dimensional bordisms,
with values in the category with two objects `true` and `false` and exactly one morphism
between any two of them, regarded through its nerve as a simplicial space with discrete levels
and constant in the direction of Segal's category, the functor on the framed bordisms with
boundary theory that is constant at `true` is a boundary theory for the framed field theory
that is constant at `false`: the two objects are isomorphic. -/
theorem isFramedBoundaryTheory_constObjTrans_codiscrete :
    IsFramedBoundaryTheory
      (symmMonoidalFun.ofNatTrans (constObjTrans (PBordFrBdryGamma 0 1)
        (discreteSpace.obj (nerve (Codiscrete Bool))) (nerveEquiv.symm ⟨true⟩)))
      (symmMonoidalFun.ofNatTrans (constObjTrans (PBordFrGamma 1 1)
        (discreteSpace.obj (nerve (Codiscrete Bool))) (nerveEquiv.symm ⟨false⟩))) :=
  isFramedBoundaryTheory_constObjTrans_of_isEquivalentObj 0 _
    ((isEquivalentObj_nerve_iff _ _).2 ⟨Codiscrete.iso _ _⟩)

/-- The restriction of a boundary theory need not lie in the path component of its framed
field theory in the space of symmetric monoidal functors: in the example of the category with
two isomorphic objects the values at the empty bordism of the restriction and of the framed
field theory are two points of a discrete space. -/
theorem not_π₀_mk_objMap_precomp_eq_of_isFramedBoundaryTheory :
    ¬ ∀ (Zb : (symmMonoidalFun (PBordFrBdryGamma 0 1)
          ((Functor.const SegalGamma).obj (discreteSpace.obj (nerve (Codiscrete Bool))))).Obj)
        (Z : (symmMonoidalFun (PBordFrGamma 1 1)
          ((Functor.const SegalGamma).obj (discreteSpace.obj (nerve (Codiscrete Bool))))).Obj),
        IsFramedBoundaryTheory Zb Z →
          SSet.π₀.mk (X := (symmMonoidalFun _ _).core)
              (objMap (symmMonoidalFun.precomp (PBordFrBdryGamma.inclusion 0 1) _) Zb) =
            SSet.π₀.mk Z :=
  fun h => symmMonoidalFun.π₀_mk_ofNatTrans_constObjTrans_codiscrete_ne _
    (PBordStrGamma.emptyObj (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1)
    ((congrArg SSet.π₀.mk (objMap_precomp_constObjTrans 0 _ _)).symm.trans
      (h _ _ isFramedBoundaryTheory_constObjTrans_codiscrete))

end Equivalence

/-! ### The setting of the source: a symmetric monoidal complete fold Segal space as target -/

section Complete

variable {n d : ℕ}

/-- Values, in the setting of the source.  Let the target `B` be a symmetric monoidal complete
d-fold Segal space whose cells have only constant paths, such as a commutative monoid or a
partially ordered commutative monoid.  A boundary theory for `Z` takes at every object `x` of
the framed bordisms a value in the path component of the value of `Z` at `x`: the two values
are equivalent objects, and in a complete fold Segal space equivalent objects lie in one path
component of the space of objects.  Of the hypothesis on `B`, the completeness of the value
`B⟨1⟩` is what the proof uses. -/
theorem IsFramedBoundaryTheory.π₀_mk_evalObj_eq_of_isSymmetricMonoidalComplete
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d} (hB : IsSymmetricMonoidalComplete B)
    (hc : ∀ k, HasConstantPaths ((B.obj (1 : ℕ)).obj k))
    {Zb : (symmMonoidalFun (PBordFrBdryGamma n d) B).Obj}
    {Z : (symmMonoidalFun (PBordFrGamma (n + 1) d) B).Obj} (h : IsFramedBoundaryTheory Zb Z)
    (x : NUpleSimplicialSpace.Obj ((PBordFrGamma (n + 1) d).obj (1 : ℕ))) :
    SSet.π₀.mk (X := (B.obj (1 : ℕ)).core) ((symmMonoidalFun.evalObj B
        (objMap ((PBordFrBdryGamma.inclusion n d).app (1 : ℕ)) x)).app (op ⦋0⦌) Zb) =
      SSet.π₀.mk ((symmMonoidalFun.evalObj B x).app (op ⦋0⦌) Z) :=
  (isEquivalentObj_iff_of_isCompleteNFoldSegal (hB.2 _) _ _).1
    (IsFramedBoundaryTheory.isEquivalentObj_evalObj hc h x)

/-- **The trivial boundary theory of the trivial framed field theory**, for every target `B`
and every object `u` of `B⟨0⟩`: the functor on the framed bordisms with boundary theory that
is constant at the unit cells of `u` is a boundary theory for the framed field theory that is
constant at the unit cells of `u`. -/
theorem isFramedBoundaryTheory_unitObj (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d)
    (u : (B.obj (0 : ℕ)).Obj) :
    IsFramedBoundaryTheory (symmMonoidalFun.unitObj (PBordFrBdryGamma n d) B u)
      (symmMonoidalFun.unitObj (PBordFrGamma (n + 1) d) B u) := by
  have h := isFramedBoundaryTheory_ofNatTrans (unitTransFrom (PBordFrBdryGamma n d) B u)
  rwa [comp_unitTransFrom] at h

variable (n) in
/-- Every symmetric monoidal complete d-fold Segal space `B` is the target of a framed field
theory with a boundary theory.  The space `B⟨0⟩` is weakly contractible, so that it has an
object `u`, and the trivial framed field theory and the trivial boundary theory at `u` take at
every object, also at the objects with non-empty coloured boundary, the unit object of `B`
that is the image of `u` in `B⟨1⟩`. -/
theorem exists_isFramedBoundaryTheory_of_isSymmetricMonoidalComplete
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d} (hB : IsSymmetricMonoidalComplete B) :
    ∃ (u : (B.obj (0 : ℕ)).Obj) (Zb : (symmMonoidalFun (PBordFrBdryGamma n d) B).Obj)
      (Z : (symmMonoidalFun (PBordFrGamma (n + 1) d) B).Obj), IsFramedBoundaryTheory Zb Z ∧
        (∀ p, (symmMonoidalFun.evalObj B p).app (op ⦋0⦌) Zb = gammaBase B u (1 : ℕ)) ∧
        ∀ x, (symmMonoidalFun.evalObj B x).app (op ⦋0⦌) Z = gammaBase B u (1 : ℕ) := by
  have hw := GammaCompleteSanity.isWeakEquivalence_obj_zero_to_stdSimplex_zero hB
    (op (zeroIndex d)) (SSet.stdSimplex.isTerminalObj₀.from _)
  obtain ⟨c, -⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨u, -⟩ := SSet.π₀.mk_surjective c
  exact ⟨u, _, _, isFramedBoundaryTheory_unitObj B u, TrivialTheorySanity.evalObj_unitObj _ B u,
    TrivialTheorySanity.evalObj_unitObj _ B u⟩

/-- **Example, in the setting of the source.**  A commutative monoid `M`, as a symmetric
monoidal d-fold category with only identity morphisms, is a symmetric monoidal complete d-fold
Segal space.  With values in it the trivial functor on the framed bordisms with boundary
theory is a boundary theory for the trivial framed field theory, and it takes the value `0` at
every object, with or without coloured boundary. -/
theorem isFramedBoundaryTheory_unitObj_monoidGamma (M : Type) [AddCommMonoid M] :
    IsSymmetricMonoidalComplete (monoidGamma d M) ∧
      IsFramedBoundaryTheory
        (symmMonoidalFun.unitObj (PBordFrBdryGamma n d) (monoidGamma d M)
          fun i : Fin 0 => i.elim0)
        (symmMonoidalFun.unitObj (PBordFrGamma (n + 1) d) (monoidGamma d M)
          fun i : Fin 0 => i.elim0) ∧
      ∀ p, (symmMonoidalFun.evalObj (monoidGamma d M) p).app (op ⦋0⦌)
        (symmMonoidalFun.unitObj (PBordFrBdryGamma n d) (monoidGamma d M)
          fun i : Fin 0 => i.elim0) = fun _ : Fin 1 => (0 : M) :=
  ⟨GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma d M,
    isFramedBoundaryTheory_unitObj _ _,
    fun p => TrivialTheorySanity.evalObj_eq_zero_of_isTrivialTheory_monoidGamma M
      (TrivialTheorySanity.isTrivialTheory_unitObj _ _ _) p⟩

/-- With values in a commutative monoid `M`, a boundary theory for `Z` takes at every object
`x` of the framed bordisms the value of `Z` at `x`: the two values are equal elements of `M`.
This rests on the completeness of the target; for the category with two isomorphic objects,
which is not complete, the two values may be different objects
(`not_π₀_mk_evalObj_eq_of_isFramedBoundaryTheory_codiscrete`). -/
theorem IsFramedBoundaryTheory.evalObj_eq_of_monoidGamma (M : Type) [AddCommMonoid M]
    {Zb : (symmMonoidalFun (PBordFrBdryGamma n d) (monoidGamma d M)).Obj}
    {Z : (symmMonoidalFun (PBordFrGamma (n + 1) d) (monoidGamma d M)).Obj}
    (h : IsFramedBoundaryTheory Zb Z)
    (x : NUpleSimplicialSpace.Obj ((PBordFrGamma (n + 1) d).obj (1 : ℕ))) :
    (symmMonoidalFun.evalObj (monoidGamma d M)
        (objMap ((PBordFrBdryGamma.inclusion n d).app (1 : ℕ)) x)).app (op ⦋0⦌) Zb =
      (symmMonoidalFun.evalObj (monoidGamma d M) x).app (op ⦋0⦌) Z :=
  (π₀DiscreteEquiv_mk _).symm.trans ((congrArg (π₀DiscreteEquiv (Fin 1 → M))
    (IsFramedBoundaryTheory.π₀_mk_evalObj_eq_of_isSymmetricMonoidalComplete
      (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma d M)
      (fun _ => hasConstantPaths_discrete _) h x)).trans (π₀DiscreteEquiv_mk _))

/-- In the source's dimension, with values in a commutative monoid `M`: a boundary theory for
a `3`-framed field theory `Z` takes at the point, regarded as a framed bordism with boundary
theory, the value of `Z` at the point, and a boundary theory for the trivial framed field
theory takes the value `0` there. -/
theorem IsFramedBoundaryTheory.evalObj_point_eq_of_monoidGamma (M : Type) [AddCommMonoid M]
    {Zb : (symmMonoidalFun (PBordFrBdryGamma 2 3) (monoidGamma 3 M)).Obj} :
    (∀ Z : (symmMonoidalFun (PBordFrGamma 3 3) (monoidGamma 3 M)).Obj,
      IsFramedBoundaryTheory Zb Z →
        (symmMonoidalFun.evalObj (monoidGamma 3 M)
          (objMap ((PBordFrBdryGamma.inclusion 2 3).app (1 : ℕ)) (PBordFrGamma.point 3))).app
          (op ⦋0⦌) Zb =
        (symmMonoidalFun.evalObj (monoidGamma 3 M) (PBordFrGamma.point 3)).app (op ⦋0⦌) Z) ∧
    (IsFramedBoundaryTheory Zb
        (symmMonoidalFun.unitObj (PBordFrGamma 3 3) (monoidGamma 3 M) fun i : Fin 0 => i.elim0) →
      (symmMonoidalFun.evalObj (monoidGamma 3 M)
        (objMap ((PBordFrBdryGamma.inclusion 2 3).app (1 : ℕ)) (PBordFrGamma.point 3))).app
        (op ⦋0⦌) Zb = fun _ : Fin 1 => (0 : M)) :=
  ⟨fun _ h => IsFramedBoundaryTheory.evalObj_eq_of_monoidGamma M h _, fun h =>
    (IsFramedBoundaryTheory.evalObj_eq_of_monoidGamma M h _).trans
      (TrivialTheorySanity.evalObj_eq_zero_of_isTrivialTheory_monoidGamma M
        (TrivialTheorySanity.isTrivialTheory_unitObj _ _ _) _)⟩

/-- A target of the source's kind whose morphisms need not be identities.  A partially ordered
commutative monoid `M`, as a symmetric monoidal category with a morphism from `a` to `b`
exactly when `a ≤ b`, is a symmetric monoidal complete Segal space: the antisymmetry of the
order is its completeness.  With values in it, a boundary theory for `Z` takes at every object
`x` of the framed bordisms the value of `Z` at `x`.  An instance is the monoid of natural
numbers under addition with its usual order. -/
theorem isSymmetricMonoidalComplete_orderedGamma_and_evalObj_eq (M : Type) [CommMonoid M]
    [PartialOrder M] [MulLeftMono M] :
    IsSymmetricMonoidalComplete (orderedGamma M) ∧
      ∀ (Zb : (symmMonoidalFun (PBordFrBdryGamma n 1) (orderedGamma M)).Obj)
        (Z : (symmMonoidalFun (PBordFrGamma (n + 1) 1) (orderedGamma M)).Obj),
        IsFramedBoundaryTheory Zb Z → ∀ x,
          (symmMonoidalFun.evalObj (orderedGamma M)
              (objMap ((PBordFrBdryGamma.inclusion n 1).app (1 : ℕ)) x)).app (op ⦋0⦌) Zb =
            (symmMonoidalFun.evalObj (orderedGamma M) x).app (op ⦋0⦌) Z := by
  have hB : IsSymmetricMonoidalComplete (orderedGamma M) :=
    (GammaCompleteSanity.isSymmetricMonoidalComplete_orderedGamma_iff M).2 fun _ _ => le_antisymm
  exact ⟨hB, fun _ _ h x => (π₀DiscreteEquiv_mk _).symm.trans ((congrArg (π₀DiscreteEquiv _)
    (IsFramedBoundaryTheory.π₀_mk_evalObj_eq_of_isSymmetricMonoidalComplete hB
      (fun _ => hasConstantPaths_discrete _) h x)).trans (π₀DiscreteEquiv_mk _))⟩

/-- Completeness is used.  The category with two objects `true` and `false` and exactly one
morphism between any two of them, regarded through its nerve as a simplicial space with
discrete levels, is a Segal space with only constant paths in its cells that is not complete.
With values in it, constant in the direction of Segal's category, the values of a boundary
theory and of its framed field theory at an object of the framed bordisms need not lie in one
path component: for the functor constant at `true` and the framed field theory constant at
`false` they are two points of a discrete space. -/
theorem not_π₀_mk_evalObj_eq_of_isFramedBoundaryTheory_codiscrete :
    IsNFoldSegal (discreteSpace.obj (nerve (Codiscrete Bool))) ∧
      ¬ IsCompleteNFoldSegal (discreteSpace.obj (nerve (Codiscrete Bool))) ∧
      (∀ k, HasConstantPaths ((discreteSpace.obj (nerve (Codiscrete Bool))).obj k)) ∧
      ¬ ∀ (Zb : (symmMonoidalFun (PBordFrBdryGamma 0 1)
            ((Functor.const SegalGamma).obj (discreteSpace.obj (nerve (Codiscrete Bool))))).Obj)
          (Z : (symmMonoidalFun (PBordFrGamma 1 1)
            ((Functor.const SegalGamma).obj (discreteSpace.obj (nerve (Codiscrete Bool))))).Obj),
          IsFramedBoundaryTheory Zb Z → ∀ x,
            SSet.π₀.mk (X := (discreteSpace.obj (nerve (Codiscrete Bool))).core)
                ((symmMonoidalFun.evalObj _
                  (objMap ((PBordFrBdryGamma.inclusion 0 1).app (1 : ℕ)) x)).app (op ⦋0⦌) Zb) =
              SSet.π₀.mk ((symmMonoidalFun.evalObj _ x).app (op ⦋0⦌) Z) := by
  refine ⟨discreteSpace.isNFoldSegal_nerve _, fun h => not_forall_isIso_eq_eqToHom_codiscrete_bool
    ((discreteSpace.isCompleteNFoldSegal_nerve_iff _).1 h),
    fun _ => hasConstantPaths_discrete _, fun h => ?_⟩
  have h1 : SSet.π₀.mk (X := discrete.obj ((nerve (Codiscrete Bool)) _⦋0⦌))
        (nerveEquiv.symm ⟨true⟩) =
      SSet.π₀.mk (X := discrete.obj ((nerve (Codiscrete Bool)) _⦋0⦌))
        (nerveEquiv.symm ⟨false⟩) :=
    (congrArg SSet.π₀.mk (DBraneSanity.evalObj_ofNatTrans_constObjTrans _
      (discreteSpace.obj (nerve (Codiscrete Bool))) _ _)).symm.trans
      ((h _ _ isFramedBoundaryTheory_constObjTrans_codiscrete
        (PBordStrGamma.emptyObj (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1)).trans
        (congrArg SSet.π₀.mk (DBraneSanity.evalObj_ofNatTrans_constObjTrans _
          (discreteSpace.obj (nerve (Codiscrete Bool))) _ _)))
  exact Bool.noConfusion (congrArg Codiscrete.as (nerveEquiv.symm.injective
    ((π₀DiscreteEquiv_mk _).symm.trans
      ((congrArg (π₀DiscreteEquiv _) h1).trans (π₀DiscreteEquiv_mk _)))))

end Complete

/-! ### The setting of the source: the theory that tells whether a closed manifold is empty -/

section Nonempty

variable {n : ℕ} {M : Type} [AddCommMonoid M]

/-- **A boundary theory in the setting of the source that is not constant.**  With no direction
the framed bordisms are the closed framed manifolds of dimension `n + 1` and the framed bordisms
with boundary theory are the compact framed manifolds with coloured boundary.  The target is a
commutative monoid `M`, the symmetric monoidal complete Segal space `monoidGamma 0 M` of the
tests above, and `c` is an idempotent element of `M`.  The functor that sends a manifold with
coloured boundary to `c` when it is not empty and to `0` when it is empty is a boundary theory
for the framed field theory that does the same on the closed manifolds. -/
theorem isFramedBoundaryTheory_nonemptyTrans (c : M) (hc : c + c = c) :
    (gammaConst 0).obj (AddCommMonCat.of M) = monoidGamma 0 M ∧
      IsSymmetricMonoidalComplete ((gammaConst 0).obj (AddCommMonCat.of M)) ∧
      IsFramedBoundaryTheory
        (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.forget n 0 ≫
          PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc))
        (symmMonoidalFun.ofNatTrans (A := PBordFrGamma (n + 1) 0)
          (PBordStrGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc)) := by
  refine ⟨rfl, SymmMonoidalFunctorSanity.isSymmetricMonoidalComplete_gammaConst 0 M,
    isFramedBoundaryTheory_of_eq ((BoundaryTheorySanity.objMap_precomp_ofNatTrans _ _).trans
      (congrArg symmMonoidalFun.ofNatTrans ?_))⟩
  ext m K L p : 8
  exact StableStrTuple.nonemptyTuple_toBdry c p

open Classical in
/-- **The values of this boundary theory**: it sends a compact framed manifold with coloured
boundary to `c` when it is not empty and to `0` when it is empty, whether its coloured boundary
is empty or not. -/
theorem isFramedBoundaryTheory_nonemptyTrans_evalObj (c : M) (hc : c + c = c) :
    IsFramedBoundaryTheory
        (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.forget n 0 ≫
          PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc))
        (symmMonoidalFun.ofNatTrans (A := PBordFrGamma (n + 1) 0)
          (PBordStrGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc)) ∧
      ∀ p : NUpleSimplicialSpace.Obj ((PBordFrBdryGamma n 0).obj (1 : ℕ)),
        (symmMonoidalFun.evalObj _ p).app (op ⦋0⦌)
            (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.forget n 0 ≫
              PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
                (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc)) =
          fun _ : Fin 1 => if (p.1.1.2 0).Nonempty then c else 0 := by
  refine ⟨(isFramedBoundaryTheory_nonemptyTrans c hc).2.2, fun p => ?_⟩
  refine (MonoidalFunSanity.evalObj_ofNatTrans _ p).trans (funext fun j => ?_)
  rw [Subsingleton.elim j 0]
  rfl

open Classical in
/-- **The framed field theory of this boundary theory** sends a closed framed manifold to `c`
when it is not empty and to `0` when it is empty. -/
theorem isFramedBoundaryTheory_nonemptyTrans_evalObj_closed (c : M) (hc : c + c = c) :
    IsFramedBoundaryTheory
        (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.forget n 0 ≫
          PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc))
        (symmMonoidalFun.ofNatTrans (A := PBordFrGamma (n + 1) 0)
          (PBordStrGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc)) ∧
      ∀ x : NUpleSimplicialSpace.Obj ((PBordFrGamma (n + 1) 0).obj (1 : ℕ)),
        (symmMonoidalFun.evalObj _ x).app (op ⦋0⦌)
            (symmMonoidalFun.ofNatTrans (A := PBordFrGamma (n + 1) 0)
              (PBordStrGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
                (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc)) =
          fun _ : Fin 1 => if (x.1.2 0).Nonempty then c else 0 := by
  refine ⟨(isFramedBoundaryTheory_nonemptyTrans c hc).2.2, fun x => ?_⟩
  refine (MonoidalFunSanity.evalObj_ofNatTrans (A := PBordFrGamma (n + 1) 0) _ x).trans
    (funext fun j => ?_)
  rw [Subsingleton.elim j 0]
  rfl

/-- **The boundary theory determines the framed field theory.**  For idempotent elements `c`
and `c'` of a commutative monoid and a closed framed manifold `x` that is not empty, the functor
on the framed manifolds with coloured boundary given by `c` is a boundary theory for the framed
field theory given by `c'` exactly when `c = c'`: the values at `x` tell the two apart. -/
theorem isFramedBoundaryTheory_nonemptyTrans_iff (c c' : M) (hc : c + c = c)
    (hc' : c' + c' = c')
    (x : NUpleSimplicialSpace.Obj ((PBordFrGamma (n + 1) 0).obj (1 : ℕ)))
    (hx : (x.1.2 0).Nonempty) :
    IsFramedBoundaryTheory
        (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.forget n 0 ≫
          PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc))
        (symmMonoidalFun.ofNatTrans (A := PBordFrGamma (n + 1) 0)
          (PBordStrGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c' hc')) ↔
      c = c' := by
  constructor
  · intro h
    have h1 := eq_of_isEquivalentObj_const_discrete (n := 0) (S := Fin 1 → M)
      (IsFramedBoundaryTheory.isEquivalentObj_evalObj
        (fun _ => hasConstantPaths_discrete _) h x)
    have v1 := MonoidalFunSanity.evalObj_ofNatTrans (PBordFrBdryGamma.forget n 0 ≫
      PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc)
      (objMap ((PBordFrBdryGamma.inclusion n 0).app (1 : ℕ)) x)
    have v2 := MonoidalFunSanity.evalObj_ofNatTrans (A := PBordFrGamma (n + 1) 0)
      (PBordStrGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c' hc') x
    have h4 : nonemptyTuple c (StableStrTuple.toBdry x).1.2 0 = c :=
      if_pos (Set.image_nonempty.2 hx)
    have h5 : nonemptyTuple c' x.1.2 0 = c' := if_pos hx
    exact h4.symm.trans ((congrFun (v1.symm.trans (h1.trans v2)) 0).trans h5)
  · rintro rfl
    exact (isFramedBoundaryTheory_nonemptyTrans c hc).2.2

/-- **A boundary theory of one theory is none of the trivial theory.**  With values in a
commutative monoid the functor of the zero map is the trivial framed field theory, constant at
the unit object `0`.  For an idempotent element `c ≠ 0` and a closed framed manifold `x` that
is not empty, the functor on the framed manifolds with coloured boundary given by `c` is no
boundary theory for the trivial framed field theory. -/
theorem not_isFramedBoundaryTheory_nonemptyTrans_zeroTrans (c : M) (hc : c + c = c)
    (hc0 : c ≠ 0) (x : NUpleSimplicialSpace.Obj ((PBordFrGamma (n + 1) 0).obj (1 : ℕ)))
    (hx : (x.1.2 0).Nonempty) :
    symmMonoidalFun.ofNatTrans (gammaMonoid.zeroTrans (PBordFrGamma (n + 1) 0)
          ((Functor.const _).obj (AddCommMonCat.of M))) =
        symmMonoidalFun.unitObj (PBordFrGamma (n + 1) 0) (monoidGamma 0 M)
          (fun i : Fin 0 => i.elim0) ∧
      ¬ IsFramedBoundaryTheory
        (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.forget n 0 ≫
          PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc))
        (symmMonoidalFun.ofNatTrans (gammaMonoid.zeroTrans (PBordFrGamma (n + 1) 0)
          ((Functor.const _).obj (AddCommMonCat.of M)))) := by
  refine ⟨(TrivialTheorySanity.existsUnique_isTrivialTheory_monoidGamma _ M).unique
    (TrivialTheorySanity.isTrivialTheory_zeroTrans _ _)
    (TrivialTheorySanity.isTrivialTheory_unitObj _ _ _), fun h => hc0 ?_⟩
  refine (isFramedBoundaryTheory_nonemptyTrans_iff c 0 hc (add_zero 0) x hx).1 ?_
  exact (congrArg (fun G => IsFramedBoundaryTheory
    (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.forget n 0 ≫
      PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc))
    (symmMonoidalFun.ofNatTrans (A := PBordFrGamma (n + 1) 0) G))
    (PBordStrGamma.nonemptyTrans_zero (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (M := M))).mpr h

/-- **The side of the hyperplane matters, the amount of the shift does not.**  For an idempotent
element `c ≠ 0` and a closed framed manifold `x` that is not empty, the boundary theory given
by `c` is a boundary theory for its restriction along the map that shifts the closed framed
manifolds by `a ≠ 0` exactly when `a` is positive: along every positive shift, not only the
shift by `1` of the inclusion, it restricts to the framed field theory given by `c`, and along
a negative shift, which moves the closed manifolds out of the half-space, it restricts to the
trivial theory. -/
theorem isFramedBoundaryTheory_objMap_precomp_inclusionAt_iff (c : M) (hc : c + c = c)
    (hc0 : c ≠ 0) (x : NUpleSimplicialSpace.Obj ((PBordFrGamma (n + 1) 0).obj (1 : ℕ)))
    (hx : (x.1.2 0).Nonempty) {a : ℝ} (ha : a ≠ 0) :
    IsFramedBoundaryTheory
        (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.forget n 0 ≫
          PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc))
        (objMap (symmMonoidalFun.precomp (PBordFrBdryGamma.inclusionAt n 0 a ha) _)
          (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.forget n 0 ≫
            PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
              (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc))) ↔
      0 < a := by
  have key : objMap (symmMonoidalFun.precomp (PBordFrBdryGamma.inclusionAt n 0 a ha) _)
        (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.forget n 0 ≫
          PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc)) =
      symmMonoidalFun.ofNatTrans (A := PBordFrGamma (n + 1) 0)
        (PBordStrBdryGamma.inclusionAt (EuclideanSpace ℝ (Fin (n + 1)))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0 a ha ≫
        PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc) :=
    symmMonoidalFun.objMap_precomp_ofNatTrans _ _
  have step : ∀ {G G' : PBordFrGamma (n + 1) 0 ⟶ (gammaConst 0).obj (AddCommMonCat.of M)},
      G = G' → (IsFramedBoundaryTheory
          (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.forget n 0 ≫
            PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
              (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc))
          (symmMonoidalFun.ofNatTrans G) ↔
        IsFramedBoundaryTheory
          (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.forget n 0 ≫
            PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin (n + 1)))
              (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) c hc))
          (symmMonoidalFun.ofNatTrans G')) := fun h => by rw [h]
  rw [key]
  constructor
  · intro h
    by_contra hneg
    have ha' : a < 0 := lt_of_le_of_ne (not_lt.1 hneg) ha
    exact (not_isFramedBoundaryTheory_nonemptyTrans_zeroTrans c hc hc0 x hx).2
      ((step (PBordStrBdryGamma.inclusionAt_comp_nonemptyTrans_of_neg _ _ _ c hc ha')).1 h)
  · intro hpos
    exact (step (PBordStrBdryGamma.inclusionAt_comp_nonemptyTrans_of_pos _ _ _ c hc hpos)).2
      (isFramedBoundaryTheory_nonemptyTrans c hc).2.2

end Nonempty

/-- **Example: framed curves and the extended natural numbers.**  On the framed manifolds of
dimension one, with values in the extended natural numbers under addition, a symmetric
monoidal complete Segal space, the functor on the compact framed curves with coloured boundary
that sends a curve to `⊤` when it is not empty and to `0` when it is empty is a boundary theory
for the framed field theory that does the same on the closed framed curves, whose value at the
closed framed circle is `⊤`. -/
theorem isFramedBoundaryTheory_nonemptyTrans_top :
    IsSymmetricMonoidalComplete ((gammaConst 0).obj (AddCommMonCat.of ℕ∞)) ∧
      IsFramedBoundaryTheory
        (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.forget 0 0 ≫
          PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 (⊤ : ℕ∞) (top_add ⊤)))
        (symmMonoidalFun.ofNatTrans (A := PBordFrGamma 1 0)
          (PBordStrGamma.nonemptyTrans (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 (⊤ : ℕ∞) (top_add ⊤))) ∧
      (symmMonoidalFun.evalObj _ PBordFrGamma.closedCircle).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (A := PBordFrGamma 1 0)
            (PBordStrGamma.nonemptyTrans (EuclideanSpace ℝ (Fin 1))
              (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 (⊤ : ℕ∞) (top_add ⊤))) =
        fun _ : Fin 1 => (⊤ : ℕ∞) :=
  ⟨(isFramedBoundaryTheory_nonemptyTrans (n := 0) ⊤ (top_add ⊤)).2.1,
    (isFramedBoundaryTheory_nonemptyTrans ⊤ (top_add ⊤)).2.2,
    ((isFramedBoundaryTheory_nonemptyTrans_evalObj_closed (n := 0) ⊤ (top_add ⊤)).2
      PBordFrGamma.closedCircle).trans
      (funext fun _ => if_pos PBordFrGamma.closedCircle_nonempty)⟩

/-- **Non-example: framed curves and the trivial theory.**  With values in the extended natural
numbers, the functor on the compact framed curves with coloured boundary that sends a curve to
`⊤` when it is not empty is no boundary theory for the trivial framed field theory, the functor
of the zero map: at the closed framed circle the one has the value `⊤` and the other the value
`0`. -/
theorem not_isFramedBoundaryTheory_nonemptyTrans_top_zeroTrans :
    ¬ IsFramedBoundaryTheory
        (symmMonoidalFun.ofNatTrans (PBordFrBdryGamma.forget 0 0 ≫
          PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 (⊤ : ℕ∞) (top_add ⊤)))
        (symmMonoidalFun.ofNatTrans (gammaMonoid.zeroTrans (PBordFrGamma 1 0)
          ((Functor.const _).obj (AddCommMonCat.of ℕ∞)))) :=
  (not_isFramedBoundaryTheory_nonemptyTrans_zeroTrans (n := 0) ⊤ (top_add ⊤) ENat.top_ne_zero
    PBordFrGamma.closedCircle PBordFrGamma.closedCircle_nonempty).2

end HigherBord.FramedBoundarySanity
