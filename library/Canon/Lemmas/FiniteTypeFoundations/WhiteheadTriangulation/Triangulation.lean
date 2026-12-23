/-
Admissible data on the Whitehead link group from the four tetrahedra of the octahedron.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Existence
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Separation
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.VertexMap
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.Flattening
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.Lift
import Canon.Lemmas.Hyperbolic.CuspidalLifts
import Mathlib.Analysis.Convex.Topology

/-!
# A triangulation of the compactified complement of the Whitehead link

The lifts of the four tetrahedra of the octahedron descend to a homeomorphism of the glued space
with the cusp compactification of the orbit space of the Whitehead link group, and the parabolic
fixed points at their vertices idealize it.

## Main definitions and results

* `FiniteTypeFoundations.Whitehead.octHomeo`: the homeomorphism.
* `FiniteTypeFoundations.Whitehead.octData`: the admissible data, with the shapes in `octShape`.
-/

noncomputable section

open Matrix Complex Set Topology
open Hyperbolic hiding translation
open Hyperbolic.Picard Hyperbolic.Whitehead
open Hyperbolic.IsBorromeanStructure (kleinCoord idealOctahedron idealOctahedronFace)
open scoped MatrixGroups OnePoint

namespace FiniteTypeFoundations.Whitehead

/-! ### Vertices -/

/-- The cusp of a vertex of a tetrahedron. -/
theorem vertexCls_octVertex : ∀ t i, vertexCls (octVertex t i) = vertexClass i := by
  decide

/-- The gluing keeps the two kinds of vertices. -/
theorem vertexClass_partner : ∀ t i, ∀ j : Fin 3,
    vertexClass ((octPartner (t, i)).2.succAbove j) = vertexClass (i.succAbove j) := by
  decide

/-- The centre of a cusp as a parabolic fixed point. -/
def centreCusp (i : Fin 2) :
    {p : OnePoint ℂ // IsParabolicFixedPoint Hyperbolic.Whitehead.group p} :=
  ⟨moebiusAtInfinity (cuspChart i) ∞, by
    have h := isCuspCoordinates.isParabolicFixedPoint_centre isOriented_model
      (A := 1) (by rw [map_one]; exact model.Γ.one_mem) i
    rwa [one_mul] at h⟩

/-- A vertex of the octahedron lies over the centre of its cusp. -/
theorem mk_vertexCusp (v : Fin 6) :
    CuspCompactification.mk (CuspidalHalfSpace.ofCusp (vertexCusp v)) =
      CuspCompactification.mk (CuspidalHalfSpace.ofCusp (centreCusp (vertexCls v))) := by
  obtain ⟨A, hA, e⟩ := exists_vertex_eq v
  refine ((CuspCompactification.mk_eq_mk_iff isOriented_model).2 ⟨A, hA, ?_⟩).symm
  refine congrArg Sum.inr (Subtype.ext ?_)
  show moebiusAtInfinity A (moebiusAtInfinity (cuspChart (vertexCls v)) ∞) = (vertexCusp v).1
  rw [← moebiusAtInfinity_mul]
  exact e

/-- The two centres lie over different points. -/
theorem eq_of_mk_centreCusp_eq {i j : Fin 2}
    (h : CuspCompactification.mk (CuspidalHalfSpace.ofCusp (centreCusp i)) =
      CuspCompactification.mk (CuspidalHalfSpace.ofCusp (centreCusp j))) : i = j := by
  obtain ⟨A, hA, e⟩ := (CuspCompactification.mk_eq_mk_iff isOriented_model).1 h
  refine (isCuspCoordinates.eq_of_centre_eq (A := A) hA ?_).1
  rw [moebiusAtInfinity_mul]
  exact congrArg Subtype.val (Sum.inr_injective e)

/-! ### Inner points -/

/-- The point of the octahedron with given Klein coordinates. -/
def octCoordPoint (k : Fin 3 → ℝ) (hk : ∑ j, k j ^ 2 < 1) (hk' : ∑ j, |k j| ≤ 1) :
    ↥idealOctahedron :=
  ⟨kleinInv k hk, by
    show ∑ j, |kleinCoord (kleinInv k hk) j| ≤ 1
    rw [kleinCoord_kleinInv]
    exact hk'⟩

/-- The Klein coordinates of a point of the octahedron are those of one of its points. -/
def octahedronPoint (a : ↥idealOctahedron) : Octahedron :=
  ⟨kleinCoord a, a.2⟩

/-- Glued points of the octahedron are one point of the glued space. -/
theorem octPoint_eq_of_eqvGen {a b : ↥idealOctahedron}
    (h : Relation.EqvGen IsWhiteheadStructure.Gluing a b) :
    octPoint (octahedronPoint a) = octPoint (octahedronPoint b) := by
  induction h with
  | rel a b h =>
    obtain ⟨ε, hε, hb⟩ := h
    refine octPoint_eq_of_rule ε ?_ hb
    have := hε.2
    rwa [Fin.sum_univ_three] at this
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- Two points of the octahedron lie over one point exactly when they are glued. -/
theorem mk_place_eq_iff (a b : ↥idealOctahedron) :
    CuspCompactification.mk (Γ := Hyperbolic.Whitehead.group)
        (CuspidalHalfSpace.ofPoint (place a)) =
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint (place b)) ↔
      Relation.EqvGen IsWhiteheadStructure.Gluing a b :=
  (CuspCompactification.equivalence_orbitRel.quot_mk_eq_iff _ _).trans
    (exists_mem_group_iff_eqvGen a b)

/-- The two sides of a triangle have one point of the octahedron or glued ones. -/
theorem kleinPoint_side (t i : Fin 4) (x y : stdSimplex ℝ (Fin 4)) (hx : x.1 i = 0)
    (hy : ∀ j : Fin 3, y.1 ((octPartner (t, i)).2.succAbove j) = x.1 (i.succAbove j)) :
    kleinPoint (octPartner (t, i)).1 y.1 = kleinPoint t x.1 ∨
      ∃ ε : Fin 3 → ℤˣ, ((ε 0 : ℤ) : ℝ) * kleinPoint t x.1 0 +
          ((ε 1 : ℤ) : ℝ) * kleinPoint t x.1 1 + ((ε 2 : ℤ) : ℝ) * kleinPoint t x.1 2 = 1 ∧
        kleinPoint (octPartner (t, i)).1 y.1 = faceRule ε (kleinPoint t x.1) := by
  by_cases hi : i.val < 2
  · obtain ⟨i, rfl⟩ : ∃ i' : Fin 2, Fin.castLE (by norm_num) i' = i := ⟨⟨i.val, hi⟩, rfl⟩
    refine Or.inr ⟨outerSign t i, ?_, kleinPoint_partner t i x y hx hy⟩
    have hs := x.2.2
    simp only [Fin.sum_univ_four] at hs
    fin_cases t <;> fin_cases i <;> simp at hx <;> simp [outerSign, kleinPoint] <;> linarith
  · refine Or.inl ?_
    have hs := x.2.2
    have hs' := y.2.2
    simp only [Fin.sum_univ_four] at hs hs'
    have e0 := hy 0
    have e1 := hy 1
    have e2 := hy 2
    fin_cases t <;> fin_cases i <;> simp at hi <;>
      simp [octPartner, Fin.succAbove] at hx e0 e1 e2 <;>
      funext j <;> fin_cases j <;> simp [octPartner, kleinPoint] <;> linarith

/-- The image of a vertex in the compactification. -/
theorem mk_octLiftFun_vertex (t i : Fin 4) :
    CuspCompactification.mk (octLiftFun t (stdSimplex.vertex i)) =
      CuspCompactification.mk (CuspidalHalfSpace.ofCusp (centreCusp (vertexClass i))) := by
  rw [octLiftFun_vertex, mk_vertexCusp, vertexCls_octVertex]

/-- A point next to a vertex on a glued triangle is that vertex. -/
theorem eq_vertex_of_step {i i' : Fin 4} {x y : stdSimplex ℝ (Fin 4)} {j : Fin 3}
    (hy : ∀ l : Fin 3, y.1 (i'.succAbove l) = x.1 (i.succAbove l))
    (hx : x = stdSimplex.vertex (i.succAbove j)) : y = stdSimplex.vertex (i'.succAbove j) := by
  have h : ∀ l, y.1 (i'.succAbove l) = if l = j then 1 else 0 := fun l => by
    rw [hy l, hx]
    simp [Pi.single_apply, Fin.succAbove_right_injective.eq_iff]
  have h0 : y.1 i' = 0 := by
    have := y.2.2
    rw [Fin.sum_univ_succAbove _ i', Finset.sum_congr rfl fun l _ => h l] at this
    simpa using this
  refine Subtype.ext (funext fun c => ?_)
  refine Fin.succAboveCases i' ?_ (fun l => ?_) c
  · simp [h0, (Fin.succAbove_ne i' j).symm]
  · simp [h, Pi.single_apply, Fin.succAbove_right_injective.eq_iff]

/-- **Glued points lie over one point.** -/
theorem mk_octLiftFun_eq_of_glueStep (a b : Fin 4 × stdSimplex ℝ (Fin 4))
    (h : octGluing.GlueStep a b) :
    CuspCompactification.mk (octLiftFun a.1 a.2) = CuspCompactification.mk (octLiftFun b.1 b.2) := by
  obtain ⟨t, x⟩ := a
  obtain ⟨t', y⟩ := b
  obtain ⟨i, hx, ht, hy⟩ := h
  change x.1 i = 0 at hx
  change t' = (octPartner (t, i)).1 at ht
  change ∀ j : Fin 3, y.1 ((octPartner (t, i)).2.succAbove j) = x.1 (i.succAbove j) at hy
  subst ht
  show CuspCompactification.mk (octLiftFun t x) = CuspCompactification.mk (octLiftFun _ y)
  by_cases hv : ∀ c, x ≠ stdSimplex.vertex c
  · have hyv : ∀ c, y ≠ stdSimplex.vertex c := by
      intro c hc
      rcases Fin.eq_self_or_eq_succAbove (octPartner (t, i)).2 c with hc' | ⟨j, hc'⟩
      · have h0 : ∀ j, x.1 (i.succAbove j) = 0 := fun j => by
          rw [← hy j, hc, hc']
          simp
        have := x.2.2
        rw [Fin.sum_univ_succAbove _ i, hx, Finset.sum_congr rfl fun j _ => h0 j] at this
        simp at this
      · exact hv (i.succAbove j)
          (eq_vertex_of_step (fun l => (hy l).symm) (hc.trans (congrArg stdSimplex.vertex hc')))
    have hlt := sum_sq_kleinPoint_lt t hv
    have hlt' := sum_sq_kleinPoint_lt (octPartner (t, i)).1 hyv
    rw [octLiftFun_of_lt t x hlt, octLiftFun_of_lt _ y hlt']
    refine (mk_place_eq_iff (octCoordPoint _ hlt (sum_abs_kleinPoint_le t x.2))
      (octCoordPoint _ hlt' (sum_abs_kleinPoint_le _ y.2))).2 ?_
    rcases kleinPoint_side t i x y hx hy with e | ⟨ε, hε, e⟩
    · rw [show octCoordPoint _ hlt' (sum_abs_kleinPoint_le _ y.2) =
          octCoordPoint _ hlt (sum_abs_kleinPoint_le t x.2) from
        Subtype.ext (kleinCoord_injective (by
          simp only [octCoordPoint, kleinCoord_kleinInv]; exact e))]
      exact Relation.EqvGen.refl _
    · refine Relation.EqvGen.rel _ _ (gluing_of_kleinCoord ε ?_ ?_ ?_ ?_) <;>
        simp only [octCoordPoint, kleinCoord_kleinInv]
      · exact hε
      all_goals rw [e]; simp [faceRule]
  · push Not at hv
    obtain ⟨c, hc⟩ := hv
    rcases Fin.eq_self_or_eq_succAbove i c with hc' | ⟨j, hc'⟩
    · rw [hc, hc'] at hx
      simp at hx
    · rw [hc, eq_vertex_of_step hy (hc.trans (congrArg stdSimplex.vertex hc')),
        mk_octLiftFun_vertex, mk_octLiftFun_vertex, hc', vertexClass_partner]

/-- **The map of the glued space to the compactification.** -/
def octMap : octGluing.Space → CuspCompactification Hyperbolic.Whitehead.group :=
  Quot.lift (fun a => CuspCompactification.mk (octLiftFun a.1 a.2)) mk_octLiftFun_eq_of_glueStep

/-- Its value on the point of a tetrahedron. -/
theorem octMap_toSpace (t : Fin 4) (x : stdSimplex ℝ (Fin 4)) :
    octMap (octGluing.toSpace t x) = CuspCompactification.mk (octLiftFun t x) :=
  rfl

/-- It is continuous. -/
theorem continuous_octMap : Continuous octMap :=
  continuous_quot_lift _ (continuous_prod_of_discrete_left.2 fun t =>
    CuspCompactification.continuous_mk.comp (continuous_octLiftFun t))

/-- A point that is not a vertex lies over a point of hyperbolic space. -/
theorem exists_octMap_eq_mk_ofPoint (t : Fin 4) {x : stdSimplex ℝ (Fin 4)}
    (hx : ∀ i, x ≠ stdSimplex.vertex i) :
    ∃ a : ↥idealOctahedron, octGluing.toSpace t x = octPoint (octahedronPoint a) ∧
      octMap (octGluing.toSpace t x) = CuspCompactification.mk (CuspidalHalfSpace.ofPoint (place a)) := by
  have hlt := sum_sq_kleinPoint_lt t hx
  refine ⟨octCoordPoint _ hlt (sum_abs_kleinPoint_le t x.2), toSpace_eq_octPoint t x _ ?_, ?_⟩
  · exact kleinCoord_kleinInv hlt
  · rw [octMap_toSpace, octLiftFun_of_lt t x hlt]
    rfl

/-- The points of the glued space are the two vertices and the points of the octahedron. -/
theorem cases_space (z : octGluing.Space) :
    (∃ i : Fin 2, z = octGluing.toSpace 0 (stdSimplex.vertex (![0, 2] i)) ∧
      octMap z = CuspCompactification.mk (CuspidalHalfSpace.ofCusp (centreCusp i))) ∨
    ∃ a : ↥idealOctahedron, z = octPoint (octahedronPoint a) ∧
      octMap z = CuspCompactification.mk (CuspidalHalfSpace.ofPoint (place a)) := by
  induction z using Quot.ind with
  | mk a =>
    obtain ⟨t, x⟩ := a
    change (∃ i : Fin 2, octGluing.toSpace t x = _ ∧ octMap (octGluing.toSpace t x) = _) ∨
      ∃ a : ↥idealOctahedron, octGluing.toSpace t x = _ ∧ octMap (octGluing.toSpace t x) = _
    by_cases hx : ∀ i, x ≠ stdSimplex.vertex i
    · exact Or.inr (exists_octMap_eq_mk_ofPoint t hx)
    · push Not at hx
      obtain ⟨i, rfl⟩ := hx
      exact Or.inl ⟨vertexClass i, toSpace_vertex t i, mk_octLiftFun_vertex t i⟩

/-- Points of hyperbolic space and cusps lie over different points. -/
theorem mk_ofCusp_ne_mk_ofPoint (p : {p : OnePoint ℂ // IsParabolicFixedPoint Hyperbolic.Whitehead.group p})
    (x : UpperHalfSpace) :
    CuspCompactification.mk (CuspidalHalfSpace.ofCusp p) ≠
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint x) := fun h =>
  (CuspCompactification.equivalence_orbitRel.quot_mk_eq_iff _ _).1 h

/-- **It is injective.** -/
theorem injective_octMap : Function.Injective octMap := by
  intro z w h
  rcases cases_space z with ⟨i, rfl, hi⟩ | ⟨a, rfl, ha⟩ <;>
    rcases cases_space w with ⟨j, rfl, hj⟩ | ⟨b, rfl, hb⟩
  · rw [eq_of_mk_centreCusp_eq (hi.symm.trans (h.trans hj))]
  · exact absurd (hi.symm.trans (h.trans hb)) (mk_ofCusp_ne_mk_ofPoint _ _)
  · exact absurd (ha.symm.trans (h.trans hj)).symm (mk_ofCusp_ne_mk_ofPoint _ _)
  · exact octPoint_eq_of_eqvGen ((mk_place_eq_iff a b).1 (ha.symm.trans (h.trans hb)))

/-- The Klein coordinates of the point with given coordinates in its tetrahedron. -/
theorem kleinPoint_octBary (k : Fin 3 → ℝ) : kleinPoint (octTet k) (octBary k) = k := by
  by_cases h0 : 0 ≤ k 0 <;> by_cases h1 : 0 ≤ k 1 <;> funext j <;> fin_cases j <;>
    simp [octTet, octBary, kleinPoint, barycentric, h0, h1, abs_of_nonneg] <;>
    first
    | ring1
    | rw [abs_of_nonpos (le_of_not_ge h0), neg_neg]
    | rw [abs_of_nonpos (le_of_not_ge h1), neg_neg]

/-- **It is surjective.** -/
theorem surjective_octMap : Function.Surjective octMap := by
  intro c
  induction c using Quot.ind with
  | mk z =>
    rcases z with p | q
    · obtain ⟨γ, hγ, a, e⟩ := exists_mem_group_apply_eq_place p
      have hk : ∑ j, |kleinCoord (a : UpperHalfSpace) j| ≤ 1 := a.2
      have hlt : ∑ j, kleinPoint (octTet (kleinCoord (a : UpperHalfSpace)))
          (octBary (kleinCoord (a : UpperHalfSpace))) j ^ 2 < 1 := by
        rw [kleinPoint_octBary]
        exact sum_sq_kleinCoord_lt_one _
      refine ⟨octGluing.toSpace (octTet (kleinCoord (a : UpperHalfSpace))) ⟨_, octBary_mem hk⟩, ?_⟩
      have hpt : kleinInv _ hlt = (a : UpperHalfSpace) :=
        kleinCoord_injective ((kleinCoord_kleinInv hlt).trans (kleinPoint_octBary _))
      rw [octMap_toSpace, octLiftFun_of_lt _ ⟨_, octBary_mem hk⟩ hlt, hpt]
      exact ((CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff p (place a)).2 ⟨γ, hγ, e⟩).symm
    · obtain ⟨A, i, hA, e⟩ := isCuspCoordinates.exists_centre_eq isOriented_model q.2
      refine ⟨octGluing.toSpace 0 (stdSimplex.vertex (![0, 2] i)), ?_⟩
      rw [octMap_toSpace, mk_octLiftFun_vertex,
        show vertexClass (![0, 2] i) = i by fin_cases i <;> rfl]
      refine (CuspCompactification.mk_eq_mk_iff isOriented_model).2 ⟨A, hA, ?_⟩
      refine congrArg Sum.inr (Subtype.ext ?_)
      show moebiusAtInfinity A (moebiusAtInfinity (cuspChart i) ∞) = q.1
      rw [← moebiusAtInfinity_mul]
      exact e

/-- **The glued space is the cusp compactification.** -/
def octHomeo : octGluing.Space ≃ₜ CuspCompactification Hyperbolic.Whitehead.group :=
  haveI : T2Space (CuspCompactification Hyperbolic.Whitehead.group) :=
    isCuspCoordinates.t2Space_cuspCompactification isOriented_model
  haveI : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
  haveI : CompactSpace octGluing.Space :=
    inferInstanceAs (CompactSpace (Quot octGluing.GlueStep))
  continuous_octMap.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨injective_octMap, surjective_octMap⟩)

/-- Its value on the point of a tetrahedron. -/
theorem octHomeo_toSpace (t : Fin 4) (x : stdSimplex ℝ (Fin 4)) :
    octHomeo (octGluing.toSpace t x) = CuspCompactification.mk (octLift t x) :=
  rfl

/-! ### The idealization -/

/-- A group that acts freely has an equivariant assignment of points at infinity. -/
theorem exists_equivariant_point {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hΓ : Γ ≤ moebius.range) (hfree : ∀ γ ∈ Γ, ∀ p : UpperHalfSpace, γ p = p → γ = 1) :
    ∃ ψ : UpperHalfSpace → OnePoint ℂ, ∀ g : SL(2, ℂ), moebius g ∈ Γ → ∀ x,
      ψ (moebius g x) = moebiusAtInfinity g (ψ x) := by
  classical
  let r : UpperHalfSpace → UpperHalfSpace := fun x =>
    (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace) x).out
  have hr : ∀ x, ∃ A : SL(2, ℂ), moebius A ∈ Γ ∧ moebius A (r x) = x := fun x => by
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1
      ((MulAction.orbitRel Γ UpperHalfSpace).iseqv.symm
        (Quotient.mk_out (s := MulAction.orbitRel Γ UpperHalfSpace) x)))
    obtain ⟨A, hA⟩ := MonoidHom.mem_range.1 (hΓ γ.2)
    exact ⟨A, hA ▸ γ.2, by rw [hA]; exact hγ⟩
  choose A hA hAr using hr
  refine ⟨fun x => moebiusAtInfinity (A x) ∞, fun g hg x => ?_⟩
  have e : r (moebius g x) = r x :=
    congrArg Quotient.out
      (Quotient.sound (s := MulAction.orbitRel Γ UpperHalfSpace) ⟨⟨moebius g, hg⟩, rfl⟩)
  have hm : moebius (A (moebius g x)) = moebius (g * A x) := by
    rw [map_mul]
    refine inv_mul_eq_one.1 (hfree _ (Γ.mul_mem (Γ.inv_mem (hA (moebius g x)))
      (Γ.mul_mem hg (hA x))) (r x) ?_)
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hAr x]
    have hy : moebius (A (moebius g x)) (r x) = moebius g x := by rw [← e]; exact hAr _
    generalize A (moebius g x) = B at hy ⊢
    rw [← hy]
    exact IsometryEquiv.inv_apply_self _ _
  show moebiusAtInfinity (A (moebius g x)) ∞ = _
  rw [SiteCells.moebiusAtInfinity_eq_of_moebius_eq hm, moebiusAtInfinity_mul]

/-- The six vertices of the placed octahedron. -/
def vertexPoint : Fin 6 → OnePoint ℂ :=
  ![((1 + I : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ((I : ℂ) : OnePoint ℂ),
    ((1 : ℂ) : OnePoint ℂ), ∞, (((1 + I) / 2 : ℂ) : OnePoint ℂ)]

/-- The parabolic fixed point of a vertex is this point. -/
theorem vertexCusp_val (v : Fin 6) : (vertexCusp v).1 = vertexPoint v := by
  show moebiusAtInfinity (toSL (vertexMat v)) ∞ = _
  classical
  rw [moebiusAtInfinity, OnePoint.smul_infty_eq_ite]
  simp only [Matrix.SpecialLinearGroup.toGL]
  fin_cases v <;>
    simp [toSL_apply, (vertexMat_column _).1, (vertexMat_column _).2, vertexPoint,
      GaussianInt.toComplex_def', Complex.ext_iff, normSq_apply]
  norm_num

/-- The six vertices are distinct. -/
theorem injective_vertexPoint : Function.Injective vertexPoint := by
  intro v w h
  fin_cases v <;> fin_cases w <;>
    first
    | rfl
    | (simp [vertexPoint, Complex.ext_iff] at h)

/-- The four vertices of a tetrahedron are four vertices of the octahedron. -/
theorem injective_octVertex : ∀ t, Function.Injective (octVertex t) := by
  decide

/-- The assignment of points at infinity to the points over the vertices; there are none. -/
def octPointMap : UpperHalfSpace → OnePoint ℂ :=
  (exists_equivariant_point (Γ := Hyperbolic.Whitehead.group) isOriented_model model.free).choose

/-- It is equivariant. -/
theorem octPointMap_smul (g : SL(2, ℂ)) (hg : moebius g ∈ Hyperbolic.Whitehead.group)
    (x : UpperHalfSpace) : octPointMap (moebius g x) = moebiusAtInfinity g (octPointMap x) :=
  (exists_equivariant_point (Γ := Hyperbolic.Whitehead.group) isOriented_model
    model.free).choose_spec g hg x

/-- The points at infinity of the corners of a lift are the vertices of the octahedron. -/
theorem idealPoint_octLift (t i : Fin 4) :
    CuspidalHalfSpace.idealPoint octPointMap (octLift t (stdSimplex.vertex i)) =
      vertexPoint (octVertex t i) := by
  rw [← vertexCusp_val]
  show CuspidalHalfSpace.idealPoint _ (octLiftFun t (stdSimplex.vertex i)) = _
  rw [octLiftFun_vertex]
  rfl

/-- **The idealization of the homeomorphism.** -/
def octIdealization : IdealizationData Hyperbolic.Whitehead.group octGluing octHomeo :=
  IdealizationData.ofVertexMap (S := model) isOriented_model octLift
    (fun t x => (octHomeo_toSpace t x).symm)
    (fun t x hx => ⟨_, (octLiftFun_of_lt t x (sum_sq_kleinPoint_lt t hx)).symm⟩)
    (fun _ => octPointMap) (fun g hg _ x => octPointMap_smul g hg x)
    fun t i j h => injective_octVertex t (injective_vertexPoint
      ((idealPoint_octLift t i).symm.trans (h.trans (idealPoint_octLift t j))))

/-- Its points at infinity. -/
theorem point_octIdealization (t i : Fin 4) :
    octIdealization.point t i = vertexPoint (octVertex t i) :=
  idealPoint_octLift t i

/-- **Admissible data of the Whitehead link group.** -/
def octData : AdmissibleData Hyperbolic.Whitehead.group :=
  ⟨octGluing, octHomeo, octIdealization⟩

/-- **The shapes are `i, -i, -i, i`.** -/
theorem shape_octData (t : Fin 4) : (octData.idealization.shape t).1 = octShape t := by
  show PreBloch.crossRatio (octIdealization.point t 0) (octIdealization.point t 1)
    (octIdealization.point t 2) (octIdealization.point t 3) = _
  simp only [point_octIdealization]
  fin_cases t <;>
    simp [octVertex, vertexPoint, octShape, PreBloch.crossRatio, PreBloch.det, PreBloch.coord,
      Complex.ext_iff, Complex.div_re, Complex.div_im, normSq_apply] <;>
    norm_num

/-- Signs of an orientation of this gluing are `octSign` or its negative. -/
theorem eq_or_eq_neg_of_isOrientation {ε : Fin 4 → ℤ} (h : octGluing.IsOrientation ε) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ t, ε t = d * octSign t := by
  have h₁ := h.2 ((0 : Fin 4), (3 : Fin 4))
  have h₂ := h.2 ((1 : Fin 4), (2 : Fin 4))
  have h₃ := h.2 ((0 : Fin 4), (2 : Fin 4))
  simp [octPartner] at h₁ h₂ h₃
  refine ⟨ε 0, h.1 0, fun t => ?_⟩
  fin_cases t <;> simp [octSign] <;> linarith

end FiniteTypeFoundations.Whitehead

end
