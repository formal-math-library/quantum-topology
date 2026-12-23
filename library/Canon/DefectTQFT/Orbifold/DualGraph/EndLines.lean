/-
The lines of a foam at the ends of a triangulated bordism.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Triangles
import Canon.Lemmas.FurtherTheory.DualBall.Triangulation
import Canon.Lemmas.Triangulation.CoordinateDeriv

/-!
# The lines of a foam at the ends of a triangulated bordism

The line dual to a triangle of an end runs inside the tetrahedron at this triangle.  The sign of the
triangle says in which direction, and the coordinates of the tetrahedron how it is framed.

## Main results

* `DefectTQFT.mem_legFaces_out_iff`, `DefectTQFT.mem_legFaces_in_iff`: the direction of the line.
* `DefectTQFT.mfderiv_coordinates_end`: the direction from the lowest to the highest vertex of the
  triangle, in the coordinates of the tetrahedron.
* `FurtherTheory.DualBall.exists_face_eq_iff`: an outer triangle of the triangulated ball.
-/

noncomputable section

namespace DefectTQFT

open BordismB Set FurtherTheory SpecialOrbifoldDatum
open scoped Manifold Topology

section Direction

variable {X Y : ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'} {s : t.toTriangulation.Simplex 3}
  {i : Fin 4}

/-- The side of the coupon of a tetrahedron at which the line of a face is attached, by the sign
that the tetrahedron induces on this face. -/
theorem mem_legFaces_iff (σ : ℤˣ) (top : Bool) (i : Fin 4) :
    i ∈ legFaces σ top ↔ (-1) ^ (i : ℕ) * σ = if top then -1 else 1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> revert top i <;> decide

/-- The sign that the only tetrahedron at a triangle induces on it. -/
theorem incidence_eq_of_forall {F : t.toTriangulation.Simplex 2}
    (hs : ∀ s' j, s'.face j = F ↔ s' = s ∧ j = i) :
    incidence t.sign F = (((-1) ^ (i : ℕ) * t.sign s : ℤˣ) : ℤ) := by
  have h (s' : t.toTriangulation.Simplex 3) (j : Fin 4) :
      s'.1.erase (s'.vertex j) = F.1 ↔ s' = s ∧ j = i := Subtype.ext_iff.symm.trans (hs s' j)
  simp only [incidence, h]
  rw [Finset.sum_eq_single s (fun s' _ hne => by simp [hne]) (by simp)]
  simp

/-- The line of a triangle of the outgoing end leaves the top of the coupon at this triangle exactly
when the triangle is negative. -/
theorem mem_legFaces_out_iff {r : τ'.toTriangulation.Simplex 2}
    (hs : ∀ s' j, (s'.face j).1 = r.1.image t.outVertex ↔ s' = s ∧ j = i) :
    i ∈ legFaces (t.sign s) true ↔ τ'.sign r = -1 := by
  have h := (incidence_eq_of_forall (F := (isSubtriangulation_out t).simplex r)
    fun s' j => Subtype.ext_iff.trans (hs s' j)).symm.trans (incidence_out t r)
  rw [mem_legFaces_iff, Units.ext h, if_pos rfl]

/-- The line of a triangle of the incoming end reaches the bottom of the coupon at this triangle
exactly when the triangle is negative. -/
theorem mem_legFaces_in_iff {r : τ.toTriangulation.Simplex 2}
    (hs : ∀ s' j, (s'.face j).1 = r.1.image t.inVertex ↔ s' = s ∧ j = i) :
    i ∈ legFaces (t.sign s) false ↔ τ.sign r = -1 := by
  have h := (incidence_eq_of_forall (F := (isSubtriangulation_in t).simplex r)
    fun s' j => Subtype.ext_iff.trans (hs s' j)).symm.trans (incidence_in t r)
  rw [mem_legFaces_iff, Units.ext (h.trans (Units.val_neg _).symm), if_neg Bool.false_ne_true,
    neg_eq_iff_eq_neg]

end Direction

variable {S : ClosedOrientedManifold 2} {τ : OrderedTriangulation S}

/-- At the barycentre of a triangle `a < b < c` the velocity of the line through it in the direction
from `a` to `c` changes the coordinates of these two vertices alone. -/
theorem hasMFDerivAt_coordinates_triangleLine (r : τ.toTriangulation.Simplex 2) :
    ∃ D, HasMFDerivAt (𝓡 2) 𝓘(ℝ, Fin τ.toTriangulation.numVertices → ℝ)
        (coordinates τ.toTriangulation) (triangleLine r 0) D ∧
      D (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine r) 0 1) =
        Pi.single (r.vertex 2) 1 - Pi.single (r.vertex 0) 1 ∧
      τ.toTriangulation.simplex r.1 ∈ 𝓝 (triangleLine r 0) := by
  have hc := coordinates_triangleLine r (u := 0) (by norm_num)
  have hpos : ∀ v ∈ r.1, 0 < coordinates τ.toTriangulation (triangleLine r 0) v := fun v hv => by
    obtain ⟨j, rfl⟩ : ∃ j, r.vertex j = v := by
      simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using hv
    rw [hc]
    fin_cases j <;> simp [r.vertex.injective.eq_iff]
  have hx : triangleLine r 0 ∈ τ.toTriangulation.simplex r.1 :=
    ⟨_, AbstractSimplicialComplex.map_mem_closedFace r.vertex
      (fun j => Finset.orderEmbOfFin_mem _ _ j) _, rfl⟩
  have hcard : r.1.card = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 := by
    rw [r.2.2, finrank_euclideanSpace_fin]
  have hd := FieldTheoryResults.Orbifold.hasMFDerivAt_coordinates τ.isOfClass r.2.1 hcard hx hpos
  have hl : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine r) 0 _ :=
    (by_contra fun h => mfderiv_triangleLine_ne_zero τ.isOfClass r (by
      rw [mfderiv_zero_of_not_mdifferentiableAt h]; rfl) :
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine r) 0).hasMFDerivAt
  refine ⟨_, hd, ?_, FieldTheoryResults.Orbifold.simplex_mem_nhds τ.isOfClass r.2.1 hcard hx hpos⟩
  let w : Fin τ.toTriangulation.numVertices → ℝ :=
    Pi.single (r.vertex 2) 1 - Pi.single (r.vertex 0) 1
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin τ.toTriangulation.numVertices → ℝ)
      (coordinates τ.toTriangulation ∘ triangleLine r) 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w) := by
    refine HasFDerivAt.hasMFDerivAt ?_
    refine (((hasFDerivAt_id (0 : ℝ)).smul_const w).const_add
      (coordinates τ.toTriangulation (triangleLine r 0))).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (show (-1 / 3 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 3 by norm_num)] with u hu
    rw [hc, Function.comp_apply, coordinates_triangleLine r hu]
    ext v
    simp only [w, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, id]
    split_ifs <;> ring
  exact (DFunLike.congr_fun (hasMFDerivAt_unique (hd.comp (0 : ℝ) hl) h) (1 : ℝ)).trans
    (one_smul ℝ w)

/-- In the coordinates of a tetrahedron on a triangle of an end, the direction from the lowest
vertex of this triangle to the highest. -/
theorem mfderiv_coordinates_end {Z : Type} [TopologicalSpace Z] {T : TriangulationB Z}
    {j : C(S.carrier, Z)} {ι : Fin τ.toTriangulation.numVertices → Fin T.numVertices}
    (h : IsSubtriangulation τ.toTriangulation T j ι) {r : τ.toTriangulation.Simplex 2}
    {s : T.Simplex 3} {i : Fin 4} (hs : s.face i = h.simplex r) (k : Fin 4) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => coordinates T (j x) (s.vertex k)) (triangleLine r 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine r) 0 1) =
      (Pi.single (i.succAbove 2) 1 - Pi.single (i.succAbove 0) 1 : Fin 4 → ℝ) k := by
  obtain ⟨D, hD, hv, hr⟩ := hasMFDerivAt_coordinates_triangleLine r
  have hc {Y : Type} [TopologicalSpace Y] {T : TriangulationB Y} (f : T.Simplex 2) (q) :
      coordinates T (f.toSingular q) = (stdSimplex.map f.vertex q : Fin T.numVertices → ℝ) :=
    congrArg Subtype.val (T.toHomeomorph.symm_apply_apply _)
  have hq : ∀ x ∈ τ.toTriangulation.simplex r.1,
      (∀ l, coordinates T (j x) ((h.simplex r).vertex l) =
        coordinates τ.toTriangulation x (r.vertex l)) ∧
      ∀ v ∉ (h.simplex r).1, coordinates T (j x) v = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨q, hq⟩ := r.mem_range_toSingular hy
    rw [← hq, ← h.toSingular_simplex, hc, hc]
    exact ⟨fun l => (map_vertex_apply _ q l).trans (map_vertex_apply _ q l).symm,
      fun v => map_vertex_apply_of_notMem _ q⟩
  have key (L : (Fin τ.toTriangulation.numVertices → ℝ) →L[ℝ] ℝ)
      (hL : ∀ x ∈ τ.toTriangulation.simplex r.1,
        coordinates T (j x) (s.vertex k) = L (coordinates τ.toTriangulation x)) :
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => coordinates T (j x) (s.vertex k)) (triangleLine r 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine r) 0 1) =
          L (Pi.single (r.vertex 2) 1 - Pi.single (r.vertex 0) 1) := by
    have h1 := (L.hasFDerivAt.hasMFDerivAt.comp (triangleLine r 0) hD).congr_of_eventuallyEq
      (Filter.eventually_of_mem hr hL)
    exact (DFunLike.congr_fun h1.mfderiv _).trans (congrArg L hv)
  obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove i k
  · refine (key 0 fun x hx => (hq x hx).2 _ ?_).trans ?_
    · rw [← hs]
      exact Finset.notMem_erase _ _
    · simp [(Fin.succAbove_ne _ _).symm]
      rfl
  · refine (key (.proj (r.vertex l)) fun x hx => ?_).trans ?_
    · rw [← s.face_vertex, hs]
      exact (hq x hx).1 l
    · simp [Pi.single_apply, r.vertex.injective.eq_iff, Fin.succAbove_right_injective.eq_iff]
      rfl

end DefectTQFT

namespace FurtherTheory.DualBall

open BordismB DefectTQFT

/-- The triangle `2 < 3 < 4` of the sphere around the triangulated ball is the face `0` of the
tetrahedron `1 < 2 < 3 < 4`, and a face of no other one. -/
theorem exists_face_eq_iff (B : CGP.UnitBall.Model) :
    ∃ s : (triangulation B).toTriangulation.Simplex 3, ∀ s' j, (s'.face j).1 =
      (TriangulationB.simplexBoundaryB.facet 0 :
        SphereModel.surface.toTriangulation.Simplex 2).1.image (triangulation B).outVertex ↔
          s' = s ∧ j = 0 := by
  refine ⟨⟨Finset.univ.erase (0 : Fin 5), (by decide : (Finset.univ.erase (0 : Fin 5)).Nonempty ∧
    ¬ Finset.univ.erase 1 ⊆ Finset.univ.erase (0 : Fin 5)),
    (by decide : (Finset.univ.erase (0 : Fin 5)).card = 4)⟩, fun s' j => ?_⟩
  obtain ⟨k, hk⟩ := AbstractSimplicialComplex.exists_eq_erase_of_card (n := 3) s'.2.2
  have hk1 : k ≠ 1 := fun h => s'.2.1.2 (hk ▸ h ▸ subset_rfl)
  have hv : s'.vertex j = k.succAbove j := by
    obtain ⟨s, h1, h2⟩ := s'
    subst hk
    exact AbstractSimplicialComplex.orderEmbOfFin_erase_univ (n := 3) _ h2 j
  have h1 : (s'.face j).1 = (Finset.univ.erase k).erase (k.succAbove j) := by
    rw [← hv, ← hk]
    rfl
  rw [Subtype.ext_iff, h1, hk]
  exact (by decide : ∀ (k : Fin 5) (j : Fin 4), k ≠ 1 →
    ((Finset.univ.erase k).erase (k.succAbove j) =
      (Finset.univ.erase (0 : Fin 4)).image (1 : Fin 5).succAbove ↔
        Finset.univ.erase k = Finset.univ.erase 0 ∧ j = 0)) k j hk1

end FurtherTheory.DualBall

end
