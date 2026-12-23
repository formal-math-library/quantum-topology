/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.ExtendedHQFT
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Colours
import Canon.DGGPR.Proofs.Universal.SurfaceIso
import Canon.Lemmas.HQFT.StateSum.Relative.NegativeTriangles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The decorated surface of a mark

The barycentre of every triangle of a mark becomes a marked point, framed by half the vector from
its last to its first vertex, positive when the increasing order of the vertices is positive, and
coloured by the degrees of the edges.

## Main definitions

* `DefectTQFT.SurgeryHQFT.markPoint`: the marked point of a triangle.
* `DefectTQFT.SurgeryHQFT.markSurface`: the decorated surface of a mark.

## Main results

* `DefectTQFT.SurgeryHQFT.image_markPoints_of_iso`: isomorphisms of marks carry marked points to
  marked points.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open AbstractSimplicialComplex
open scoped Manifold ContDiff Topology

universe w' v u v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

section Point

/-- The segment through the barycentre of a triangle towards its first vertex, away from its
last one. -/
def segment (s : ℝ) : stdSimplex ℝ (Fin 3) :=
  ⟨![(1 + Real.sin (3 * s / 2)) / 3, 1 / 3, (1 - Real.sin (3 * s / 2)) / 3],
    fun i => by
      have h₁ := Real.neg_one_le_sin (3 * s / 2)
      have h₂ := Real.sin_le_one (3 * s / 2)
      fin_cases i <;> simp <;> linarith,
    by simp [Fin.sum_univ_three]; ring⟩

theorem segment_zero (i : Fin 3) : segment 0 i = 1 / 3 := by
  show ![_, _, _] i = _
  fin_cases i <;> simp

/-- The velocity of the segment at the barycentre: half the first basis vector less half the
last one. -/
theorem hasDerivAt_segment :
    HasDerivAt (fun s => (segment s : Fin 3 → ℝ)) ![1 / 2, 0, -(1 / 2)] 0 := by
  have h : HasDerivAt (fun s : ℝ => Real.sin (3 * s / 2)) (3 / 2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 3).div_const 2).sin
  refine hasDerivAt_pi.2 fun i => ?_
  show HasDerivAt (fun s => ![(1 + Real.sin (3 * s / 2)) / 3, 1 / 3,
    (1 - Real.sin (3 * s / 2)) / 3] i) _ 0
  fin_cases i
  · exact ((h.const_add 1).div_const 3).congr_deriv (by norm_num)
  · exact (hasDerivAt_const (0 : ℝ) (1 / 3 : ℝ))
  · exact ((h.const_sub 1).div_const 3).congr_deriv (by norm_num)

variable {X : Type v'} [TopologicalSpace X] {x : X} {M N L : XManifold.{0} X x 2}
  (m : Mark x M) {t : m.T.Simplex 2}

/-- The curve in a marked surface through the barycentre of a triangle. -/
def triangleCurve (t : m.T.Simplex 2) (s : ℝ) : M.M :=
  t.toSingular (segment s)

/-- The curve of a triangle has at the barycentre a derivative which is not zero. -/
theorem mdifferentiableAt_triangleCurve (t : m.T.Simplex 2) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (triangleCurve m t) 0 ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleCurve m t) 0 (1 : ℝ) ≠ 0 := by
  classical
  obtain ⟨g, hg, hgc, hinj⟩ := m.isOfClass.2 t.1 t.2.1
  let A : (Fin 3 → ℝ) →L[ℝ] (Fin m.T.numVertices → ℝ) :=
    LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ t.vertex)
  let c : ℝ → (Fin m.T.numVertices → ℝ) := fun s => A (segment s : Fin 3 → ℝ)
  have hmem : ∀ s, c s ∈ closedFace t.1 := fun s =>
    map_mem_closedFace t.vertex (Finset.orderEmbOfFin_mem _ _) (segment s)
  have hcurve : triangleCurve m t = g ∘ c := funext fun s => (hg ⟨c s, _⟩ (hmem s)).symm
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin m.T.numVertices → ℝ) c 0
      (ContinuousLinearMap.toSpanSingleton ℝ (A ![1 / 2, 0, -(1 / 2)])) :=
    ((A.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hasDerivAt_segment).hasFDerivAt.hasMFDerivAt
  obtain ⟨L, hL⟩ : ∃ L, HasMFDerivWithinAt 𝓘(ℝ, Fin m.T.numVertices → ℝ) (𝓡 2) g
      (closedFace t.1) (c 0) L :=
    ⟨_, ((hgc (c 0) (hmem 0)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt⟩
  have hcomp := hL.comp (0 : ℝ) hc.hasMFDerivWithinAt (s := Set.univ) fun s _ => hmem s
  rw [hasMFDerivWithinAt_univ, ← hcurve] at hcomp
  refine ⟨hcomp.mdifferentiableAt, fun h0 => ?_⟩
  rw [hcomp.mfderiv] at h0
  change L ((1 : ℝ) • A ![1 / 2, 0, -(1 / 2)]) = 0 at h0
  rw [one_smul] at h0
  have hA : ∀ v i, A v i = ∑ a with t.vertex a = i, v a := fun v i =>
    FunOnFinite.linearMap_apply_apply _ _ _ _ _
  have hsum : ∑ i, A ![1 / 2, 0, -(1 / 2)] i = 0 := by
    simp_rw [hA]
    rw [Finset.sum_fiberwise]
    simp [Fin.sum_univ_three]
  have hz := hinj _ (hmem 0) L hL _ (fun i hi => (hA _ i).trans (Finset.sum_eq_zero fun a ha =>
    absurd (Finset.orderEmbOfFin_mem _ _ a) ((Finset.mem_filter.1 ha).2 ▸ hi))) hsum h0
  have h := congrFun hz (t.vertex 0)
  rw [hA] at h
  simp [Finset.sum_filter, t.vertex.injective.eq_iff] at h

/-- A map that carries a mark to part of another carries curves of triangles to curves of
triangles. -/
theorem comp_triangleCurve {m : Mark x M} {m' : Mark x N} {j : M.M → N.M}
    {g : Fin m.T.numVertices → Fin m'.T.numVertices}
    (happly : ∀ (y : m.T.complex.stdRealization) (y' : m'.T.complex.stdRealization),
      (∀ v, (y' : Fin m'.T.numVertices → ℝ) (g v) = (y : Fin m.T.numVertices → ℝ) v) →
        m'.T.toHomeomorph y' = j (m.T.toHomeomorph y))
    (hg : Function.Injective g) {t : m.T.Simplex 2} {t' : m'.T.Simplex 2}
    (hv : ∀ a, g (t.vertex a) = t'.vertex a) :
    triangleCurve m' t' = j ∘ triangleCurve m t := funext fun s => by
  classical
  refine happly _ _ fun v => ?_
  show (stdSimplex.map t'.vertex (segment s) : Fin m'.T.numVertices → ℝ) (g v) =
    (stdSimplex.map t.vertex (segment s) : Fin m.T.numVertices → ℝ) v
  rw [stdSimplex.map_coe, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_congr (Finset.filter_congr fun a _ => by rw [← hv a, hg.eq_iff])
    fun _ _ => rfl

end Point

section Mark

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
  (c : ∀ g, (γ.component g).FullSubcategory) {M N L : XManifold.{0} X x 2}

/-- The holonomies of the edges of a triangle multiply. -/
theorem deg_triangle (m : Mark x M) (t : m.T.Simplex 2) :
    m.deg φ (t.vertex 2) (t.vertex 0) =
      m.deg φ (t.vertex 1) (t.vertex 0) * m.deg φ (t.vertex 2) (t.vertex 1) := by
  refine edgeDegree_trans φ m.T M.charMap m.path ?_
  refine (m.T.complex.isRelLowerSet_faces t.2.1).2 ?_ (Finset.insert_nonempty _ _)
  simp [Finset.insert_subset_iff, TriangulationB.Simplex.vertex, Finset.orderEmbOfFin_mem]

open Classical in
/-- The marked point of a triangle of a mark. -/
def markPoint (m : Mark x M) (t : m.T.Simplex 2) :
    MarkedPoint (γ.component 1).FullSubcategory (toClosedSurface M) where
  pt := triangleCurve m t 0
  positive := decide (⇑t.vertex ∉ m.negativeTriangles)
  vec := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleCurve m t) 0 (1 : ℝ)
  vec_ne_zero := (mdifferentiableAt_triangleCurve m t).2
  colour := triangleColour c (m.deg φ (t.vertex 1) (t.vertex 0))
    (m.deg φ (t.vertex 2) (t.vertex 1)) (m.deg φ (t.vertex 2) (t.vertex 0)) (deg_triangle φ m t)

/-- The barycentres of different triangles are different. -/
theorem injective_triangleCurve_zero (m : Mark x M) :
    Function.Injective fun t => triangleCurve m t 0 := by
  classical
  intro t t' h
  have h' := m.T.toHomeomorph.injective h
  have hy : (stdSimplex.map t.vertex (segment 0) : Fin m.T.numVertices → ℝ) =
      stdSimplex.map t'.vertex (segment 0) :=
    congrArg (fun y : m.T.complex.stdRealization => (y : Fin m.T.numVertices → ℝ)) h'
  refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [t.2.2, t'.2.2]))
  obtain ⟨a, rfl⟩ : v ∈ Set.range t.vertex := by
    rw [TriangulationB.Simplex.vertex, Finset.range_orderEmbOfFin]; exact hv
  by_contra hv'
  have h0 : (stdSimplex.map t.vertex (segment 0) : Fin m.T.numVertices → ℝ) (t.vertex a) =
      1 / 3 := by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_eq_single a (fun b hb hba => absurd (t.vertex.injective (Finset.mem_filter.1 hb).2)
        hba) (fun ha => absurd (by simp) ha)]
    exact segment_zero a
  rw [hy] at h0
  have h1 := (map_mem_closedFace t'.vertex (Finset.orderEmbOfFin_mem _ _) (segment 0)).2 _ hv'
  rw [h1] at h0
  norm_num at h0

/-- The marked points of a mark. -/
def markPoints (m : Mark x M) :
    Set (MarkedPoint (γ.component 1).FullSubcategory (toClosedSurface M)) :=
  Set.range (markPoint φ c m)

/-- The decorated surface of a mark of an extended X-surface. -/
def markSurface (M : ExtendedXSurface X x) (m : Mark x M.toXManifold) :
    DecoratedSurface (γ.component 1).FullSubcategory where
  surface := toClosedSurface M.toXManifold
  lagrangian := M.lagrangian
  isLagrangian := M.isLagrangian
  marks := markPoints φ c m
  finite_marks := Set.finite_range _
  injOn_pt := by
    rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩ h
    rw [injective_triangleCurve_zero m h]

/-- An embedding of marks carries the marked point of a triangle to that of its image. -/
theorem markPoint_comp {m : Mark x M} {m' : Mark x N} {j : M.M → N.M}
    {g : Fin m.T.numVertices → Fin m'.T.numVertices}
    (hj : ContMDiff (𝓡 2) (𝓡 2) 1 j)
    (happly : ∀ (y : m.T.complex.stdRealization) (y' : m'.T.complex.stdRealization),
      (∀ v, (y' : Fin m'.T.numVertices → ℝ) (g v) = (y : Fin m.T.numVertices → ℝ) v) →
        m'.T.toHomeomorph y' = j (m.T.toHomeomorph y))
    (hg : Function.Injective g)
    (hneg : ∀ p, g ∘ p ∈ m'.negativeTriangles ↔ p ∈ m.negativeTriangles)
    (hdeg : ∀ u v, {u, v} ∈ m.T.faces → m'.deg φ (g u) (g v) = m.deg φ u v)
    {t : m.T.Simplex 2} {t' : m'.T.Simplex 2} (hv : ∀ a, g (t.vertex a) = t'.vertex a) :
    (markPoint φ c m' t').pt = j (markPoint φ c m t).pt ∧
      (markPoint φ c m' t').positive = (markPoint φ c m t).positive ∧
      ((markPoint φ c m' t').vec : EuclideanSpace ℝ (Fin 2)) =
        mfderiv (𝓡 2) (𝓡 2) j (markPoint φ c m t).pt (markPoint φ c m t).vec ∧
      (markPoint φ c m' t').colour = (markPoint φ c m t).colour := by
  classical
  have hc := comp_triangleCurve happly hg hv
  have he : g ∘ ⇑t.vertex = ⇑t'.vertex := funext hv
  have hd : ∀ a b, m'.deg φ (t'.vertex a) (t'.vertex b) = m.deg φ (t.vertex a) (t.vertex b) :=
    fun a b => by
      rw [← hv a, ← hv b]
      exact hdeg _ _ ((m.T.complex.isRelLowerSet_faces t.2.1).2
        (by simp [Finset.insert_subset_iff, TriangulationB.Simplex.vertex, Finset.orderEmbOfFin_mem])
        (Finset.insert_nonempty _ _))
  refine ⟨congrFun hc 0, ?_, ?_, triangleColour_congr c (hd 1 0) (hd 2 1) (hd 2 0)
    (deg_triangle φ m' t') (deg_triangle φ m t)⟩
  · simp only [markPoint, ← he, hneg]
  · show (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleCurve m' t') 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = _
    rw [hc, mfderiv_comp (0 : ℝ) (hj.mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_triangleCurve m t).1]
    rfl

/-- An isomorphism of marks carries the marked points of the one onto those of the other. -/
theorem image_markPoints_of_iso {f : M.XHomeomorph N} {m : Mark x M} {m' : Mark x N}
    (i : Mark.Iso f m m') :
    MarkedPoint.map (S := toClosedSurface M) (S' := toClosedSurface N) f.toDiffeomorph ''
      markPoints φ c m = markPoints φ c m' := by
  classical
  let img : m.T.Simplex 2 → m'.T.Simplex 2 := fun t =>
    ⟨t.1.image i.e, (i.mem_iff _).2 t.2.1,
      by rw [Finset.card_image_of_injective _ i.e.injective, t.2.2]⟩
  have hv : ∀ t a, i.e (t.vertex a) = (img t).vertex a := fun t => congrFun
    (Finset.orderEmbOfFin_unique (img t).2.2
      (fun a => Finset.mem_image_of_mem i.e (Finset.orderEmbOfFin_mem _ _ a))
      fun a b hab => i.lt _ _ (t.vertex.strictMono hab)
        ((m.T.complex.isRelLowerSet_faces t.2.1).2
          (by simp [Finset.insert_subset_iff, TriangulationB.Simplex.vertex, Finset.orderEmbOfFin_mem])
          (Finset.insert_nonempty _ _)))
  have key : ∀ t, MarkedPoint.map (S := toClosedSurface M) (S' := toClosedSurface N)
      f.toDiffeomorph (markPoint φ c m t) = markPoint φ c m' (img t) := fun t => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := markPoint_comp φ c (f.toDiffeomorph.contMDiff.of_le (by simp))
      i.apply i.e.injective i.mem_negativeTriangles_iff (fun _ _ h => i.deg_eq φ h) (hv t)
    exact MarkedPoint.ext_of h₁.symm h₂.symm h₃.symm h₄.symm
  have hsurj : Function.Surjective img := fun t' => by
    refine ⟨⟨t'.1.image i.e.symm, (i.mem_iff _).1 ?_,
      by rw [Finset.card_image_of_injective _ i.e.symm.injective, t'.2.2]⟩, Subtype.ext ?_⟩ <;>
      simp [img, Finset.image_image, t'.2.1]
  rw [markPoints, markPoints, ← Set.range_comp, show MarkedPoint.map (S := toClosedSurface M)
    (S' := toClosedSurface N) f.toDiffeomorph ∘ markPoint φ c m = markPoint φ c m' ∘ img from
      funext key, hsurj.range_comp]

end Mark

end DefectTQFT.SurgeryHQFT

end
