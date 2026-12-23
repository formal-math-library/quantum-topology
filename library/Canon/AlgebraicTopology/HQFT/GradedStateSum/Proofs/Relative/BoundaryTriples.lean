/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Completion
import Canon.Geometry.Manifold.Bordism.HQFTBridge.Forget
import Canon.Lemmas.HQFT.StateSum.Relative.Collar
import Canon.Lemmas.Triangulation.BoundarySigns
import Canon.Lemmas.Triangulation.FrameSign
import Canon.Lemmas.Triangulation.PositiveOrderings

/-!
# The triangles of the bases in the orientation of a filling

A filling induces on its bases the orientations of the boundary.  An ordered triangle of the
incoming base that begins a negatively ordered tetrahedron of the filling is a negative triangle
of the mark; on the outgoing base it is one after the exchange of two of its vertices.

## Main results

* `TriangulationB.IsOfClass.exists_boundary_frame_sign`: the sign of a top simplex, of a triangle
  of it in the boundary and of the boundary determinant of the inclusion.
* `HQFT.StateSum.Filling.mem_negativeTriangles₀_iff`,
  `HQFT.StateSum.Filling.mem_negativeTriangles₁_iff`: the boundary orientations.
-/

open Set Filter Topology AlgebraicTopology AbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

universe u u' v'

namespace HQFT

/-- A frame of two vectors in the boundary plane and a third vector, read by the boundary
determinant. -/
theorem det_frame_boundary (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : ∀ v, A v 0 = 0) (w₀ w₁ : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of fun i k : Fin 3 => ![A w₀, A w₁, u] k i).det =
      -(u 0) * boundaryOrientationDet A * (Matrix.of fun i k : Fin 2 => ![w₀, w₁] k i).det := by
  have hw : ∀ w i, A w i = w 0 * A (EuclideanSpace.single 0 1) i +
      w 1 * A (EuclideanSpace.single 1 1) i := by
    intro w i
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr w]
    simp [Fin.sum_univ_two]
  have hB : boundaryOrientationDet A = (Matrix.of fun i k : Fin 3 => ![-EuclideanSpace.single 0 1,
      A (EuclideanSpace.single 0 1), A (EuclideanSpace.single 1 1)] k i).det := by
    refine congrArg Matrix.det (Matrix.ext fun i k => ?_)
    fin_cases k <;> rfl
  rw [hB, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_two]
  simp [hA, hw w₀, hw w₁]
  ring

end HQFT

namespace TriangulationB

variable {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
  [IsManifold (𝓡∂ 3) 1 W] {M : Type u'} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) 1 M]
  {T : TriangulationB W} {T₀ : TriangulationB M}

/-- **The boundary orientation of the signs.**  For a triangle of a surface placed in the boundary
of a triangulated three-manifold as the first three vertices of an ordered tetrahedron, the sign of
the order times both signs of fundamental chains is opposite to the chart signs times the boundary
determinant of the inclusion, at some point of the surface. -/
theorem IsOfClass.exists_boundary_frame_sign (hT : T.IsOfClass (𝓡∂ 3) 1)
    (hT₀ : T₀.IsOfClass (𝓡 2) 1) (o : HQFT.ManifoldOrientation (𝓡∂ 3) W)
    (o₀ : HQFT.ManifoldOrientation (𝓡 2) M) {ε : T.Simplex 3 → ℤˣ}
    (hε : Manifold.IsFundamentalCycle o.toOrientation (T.signedChain ε))
    {ε₀ : T₀.Simplex 2 → ℤˣ}
    (hε₀ : Manifold.IsFundamentalCycle o₀.toOrientation (T₀.signedChain ε₀))
    {j : M → W} (hj : ContMDiff (𝓡 2) (𝓡∂ 3) 1 j) (hb : ∀ y, j y ∈ (𝓡∂ 3).boundary W)
    {ι : Fin T₀.numVertices → Fin T.numVertices} (hι : Function.Injective ι)
    (hmem : ∀ s ∈ T₀.complex.faces, s.image ι ∈ T.complex.faces)
    (happly : ∀ (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ v, (y' : Fin T.numVertices → ℝ) (ι v) = (y : Fin T₀.numVertices → ℝ) v) →
        T.toHomeomorph y' = j (T₀.toHomeomorph y))
    (t : T₀.Simplex 2) (s : T.Simplex 3) (π : Equiv.Perm (Fin 4))
    (hπ : ∀ i : Fin 3, s.vertex (π i.castSucc) = ι (t.vertex i)) :
    ∃ q, (((Equiv.Perm.sign π * ε s * ε₀ t : ℤˣ) : ℤ) : ℝ) *
      ((((o.sign (j q) * o₀.sign q : ℤˣ) : ℤ) : ℝ) *
        HQFT.boundaryOrientationDet (mfderiv (𝓡 2) (𝓡∂ 3) j q)) < 0 := by
  classical
  -- the first vertex, in both triangulations
  set Y : Fin T₀.numVertices → ℝ := Pi.single (t.vertex 0) 1
  set X : Fin T.numVertices → ℝ := Pi.single (ι (t.vertex 0)) 1 with hX
  have hvs : ∀ i, (Pi.single (s.vertex i) 1 : Fin T.numVertices → ℝ) ∈ closedFace s.1 := fun i =>
    ⟨single_mem_stdSimplex ℝ _, fun k hk =>
      Pi.single_eq_of_ne (fun h => hk (by rw [h]; exact Finset.orderEmbOfFin_mem _ _ _)) _⟩
  have hvt : ∀ i, (Pi.single (t.vertex i) 1 : Fin T₀.numVertices → ℝ) ∈ closedFace t.1 := fun i =>
    ⟨single_mem_stdSimplex ℝ _, fun k hk =>
      Pi.single_eq_of_ne (fun h => hk (by rw [h]; exact Finset.orderEmbOfFin_mem _ _ _)) _⟩
  have hXs : X ∈ closedFace s.1 := by
    rw [hX, ← hπ 0]
    exact hvs _
  let y : T₀.complex.stdRealization := ⟨Y, mem_biUnion t.2.1 (hvt 0)⟩
  let x : T.complex.stdRealization := ⟨X, mem_biUnion s.2.1 hXs⟩
  -- the linear extension of coordinates
  let E : (Fin T₀.numVertices → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
    (Function.ExtendByZero.linearMap ℝ ι).toContinuousLinearMap
  have hE : ∀ z a, E z (ι a) = z a := fun z a => hι.extend_apply _ _ a
  have hE₀ : ∀ z i, (∀ a, ι a ≠ i) → E z i = 0 := fun z i hi =>
    Function.extend_apply' _ _ _ (by simpa using hi)
  have hEs : ∀ a, E (Pi.single a 1) = Pi.single (ι a) 1 := fun a => funext fun i => by
    by_cases hi : ∃ b, ι b = i
    · obtain ⟨b, rfl⟩ := hi
      simp [hE, Pi.single_apply, hι.eq_iff]
    · simp only [not_exists] at hi
      simp [hE₀ _ _ hi, Pi.single_eq_of_ne (Ne.symm (hi a))]
  have hsub : ∀ i, ι (t.vertex i) ∈ s.1 := fun i => hπ i ▸ Finset.orderEmbOfFin_mem _ _ _
  have hEmem : ∀ z (hz : z ∈ T₀.complex.stdRealization),
      E z ∈ T.complex.stdRealization := fun z hz => by
    obtain ⟨z', hz'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization hι hmem ⟨z, hz⟩
    exact (show E z = z' from hz'.symm) ▸ z'.2
  have hEface : MapsTo E (closedFace t.1) (closedFace s.1) := fun z hz => by
    refine ⟨?_, fun i hi => ?_⟩
    · obtain ⟨f, -, hf⟩ := mem_iUnion₂.1 (hEmem z (mem_biUnion t.2.1 hz))
      exact hf.1
    · by_cases h : ∃ b, ι b = i
      · obtain ⟨b, rfl⟩ := h
        rw [hE]
        refine hz.2 b fun hb => hi ?_
        rw [← Finset.image_orderEmbOfFin_univ t.1 t.2.2] at hb
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hb
        exact hsub k
      · exact hE₀ _ _ (by simpa using h)
  have hEy : E Y = X := hEs _
  have hp : T.toHomeomorph x = j (T₀.toHomeomorph y) :=
    happly y x fun a => by
      show X (ι a) = Y a
      rw [← hEy, hE]
  -- the two charts
  obtain ⟨G, L, -, -, -, hG, -, hd, -⟩ := hT.exists_chartFun x s.2.1 hXs
  obtain ⟨G₀, L₀, δ, hδ, hsrc, hG₀, -, hd₀, -⟩ := hT₀.exists_chartFun y t.2.1 (hvt 0)
  have hpos := hT.mul_edgeFrameDet_pos o hε s x hXs hG hd
  have hpos₀ := hT₀.mul_edgeFrameDet_pos (d := 1) o₀ hε₀ t y (hvt 0) hG₀ hd₀
  refine ⟨T₀.toHomeomorph y, ?_⟩
  rw [hp] at hpos
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 2) (𝓡∂ 3) j (T₀.toHomeomorph y)
  have hmd := (hj (T₀.toHomeomorph y)).mdifferentiableAt one_ne_zero
  have hA₀ : ∀ v, A v 0 = 0 := Bordism.HQFTBridge.mfderiv_apply_zero_of_mem_boundary hmd (hb _)
  have hGy : G₀ Y = extChartAt (𝓡 2) (T₀.toHomeomorph y) (T₀.toHomeomorph y) := hG₀ y (hvt 0)
  have h₂ : HasFDerivWithinAt
      (writtenInExtChartAt (𝓡 2) (𝓡∂ 3) (T₀.toHomeomorph y) j ∘ G₀) (A.comp L₀)
      (closedFace t.1) Y := by
    refine HasFDerivWithinAt.comp Y ?_ hd₀ (mapsTo_univ _ _)
    have := hmd.hasMFDerivAt.2
    rwa [ModelWithCorners.range_eq_univ, ← hGy] at this
  have h₁ : HasFDerivWithinAt
      (writtenInExtChartAt (𝓡 2) (𝓡∂ 3) (T₀.toHomeomorph y) j ∘ G₀) (L.comp E)
      (closedFace t.1) Y := by
    have hd' : HasFDerivWithinAt G L (closedFace s.1) (E Y) := hEy.symm ▸ hd
    refine (hd'.comp Y E.hasFDerivAt.hasFDerivWithinAt hEface).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [inter_mem_nhdsWithin (closedFace t.1) (Metric.ball_mem_nhds Y hδ)] with z hz
      have hzr : z ∈ T₀.complex.stdRealization := mem_biUnion t.2.1 hz.1
      show writtenInExtChartAt (𝓡 2) (𝓡∂ 3) (T₀.toHomeomorph y) j (G₀ z) = G (E z)
      rw [hG₀ ⟨z, hzr⟩ hz.1, hG ⟨E z, hEmem z hzr⟩ (hEface hz.1), hp,
        happly ⟨z, hzr⟩ ⟨E z, hEmem z hzr⟩ (hE z)]
      simp only [writtenInExtChartAt, Function.comp_apply]
      rw [(extChartAt (𝓡 2) _).left_inv (by rw [extChartAt_source]; exact hsrc ⟨z, hzr⟩ hz)]
    · show writtenInExtChartAt (𝓡 2) (𝓡∂ 3) (T₀.toHomeomorph y) j (G₀ Y) = G (E Y)
      rw [hEy, hGy, hG x hXs, hp]
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  have hLA : ∀ i, L (Pi.single (ι (t.vertex i)) 1 - X) = A (L₀ (Pi.single (t.vertex i) 1 - Y)) :=
    fun i => by
      have := fderiv_eq_on_common h₁ h₂ (fun _ _ => rfl) (hvt 0) (hvt 0)
        (d := Pi.single (t.vertex i) 1 - Y) (by rw [add_sub_cancel]; exact hvt i)
        (by rw [add_sub_cancel]; exact hvt i)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_sub E, hEs, hEy]
        at this
      exact this
  -- the apex points inwards
  have hu : 0 ≤ L (Pi.single (s.vertex (π 3)) 1 - X) 0 := by
    have hproj := (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt X hd
    refine IsLocalMinOn.hasFDerivWithinAt_nonneg ?_ hproj
      (mem_posTangentConeAt_of_segment_subset ?_)
    · refine eventually_nhdsWithin_of_forall fun z hz => ?_
      have hzero : G X 0 = 0 := by
        rw [hG x hXs]
        have hb' : extChartAt (𝓡∂ 3) (T.toHomeomorph x) (T.toHomeomorph x) ∈
            frontier (range (𝓡∂ 3)) := hp.symm ▸ hb _
        rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hb'
        exact hb'.symm
      show G X 0 ≤ G z 0
      rw [hzero, hG ⟨z, mem_biUnion s.2.1 hz⟩ hz]
      exact (chartAt (EuclideanHalfSpace 3) (T.toHomeomorph x) _).2
    · rw [add_sub_cancel]
      exact (convex_closedFace _).segment_subset hXs (hvs _)
  -- the frames
  have hframe : edgeFrameDet L (s.vertex ∘ π) =
      -(L (Pi.single (s.vertex (π 3)) 1 - X) 0) * HQFT.boundaryOrientationDet A *
        edgeFrameDet L₀ t.vertex := by
    have hcols : ∀ k : Fin 3, L (Pi.single ((s.vertex ∘ π) k.succ) 1 -
        Pi.single ((s.vertex ∘ π) 0) 1) = ![A (L₀ (Pi.single (t.vertex 1) 1 - Y)),
          A (L₀ (Pi.single (t.vertex 2) 1 - Y)), L (Pi.single (s.vertex (π 3)) 1 - X)] k := by
      have h0 : s.vertex (π 0) = ι (t.vertex 0) := hπ 0
      have h1 : s.vertex (π 1) = ι (t.vertex 1) := hπ 1
      have h2 : s.vertex (π 2) = ι (t.vertex 2) := hπ 2
      intro k
      fin_cases k
      · show L (Pi.single (s.vertex (π 1)) 1 - Pi.single (s.vertex (π 0)) 1) = _
        rw [h0, h1]
        exact hLA 1
      · show L (Pi.single (s.vertex (π 2)) 1 - Pi.single (s.vertex (π 0)) 1) = _
        rw [h0, h2]
        exact hLA 2
      · show L (Pi.single (s.vertex (π 3)) 1 - Pi.single (s.vertex (π 0)) 1) = _
        rw [h0]
        rfl
    rw [edgeFrameDet, show (Matrix.of fun i k : Fin 3 => L (Pi.single ((s.vertex ∘ π) k.succ) 1 -
        Pi.single ((s.vertex ∘ π) 0) 1) i) = _ from
      congrArg Matrix.of (funext fun i => funext fun k => by rw [hcols k]),
      HQFT.det_frame_boundary A hA₀]
    congr 2
    ext i k
    fin_cases k <;> rfl
  rw [edgeFrameDet_comp_perm] at hframe
  set d₀ := edgeFrameDet L₀ t.vertex
  set u₀ := L (Pi.single (s.vertex (π 3)) 1 - X) 0
  have hsq : ∀ a : ℤˣ, ((a : ℤ) : ℝ) * ((a : ℤ) : ℝ) = 1 := fun a => by
    rcases Int.units_eq_one_or a with h | h <;> simp [h]
  simp only [Units.val_mul, Int.cast_mul]
  set a := (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ)
  have hd : edgeFrameDet L s.vertex = a * (-u₀ * HQFT.boundaryOrientationDet A * d₀) := by
    rw [← hframe, ← mul_assoc, hsq, one_mul]
  rw [hd] at hpos
  have key := mul_pos hpos hpos₀
  refine neg_pos.1 (pos_of_mul_pos_left (b := u₀ * d₀ ^ 2) ?_ (mul_nonneg hu (sq_nonneg _)))
  convert key using 1
  ring

end TriangulationB

namespace HQFT.StateSum.Filling

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{u} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁} (F : Filling W m₀ m₁)

/-- An ordered triangle begins a negatively ordered tetrahedron exactly when its permutation has
the sign that the signs of the tetrahedron and of the triangle prescribe. -/
theorem exists_mem_signedOrderings_iff {M : XManifold.{u} X x 2} {m : Mark x M}
    {ι : Fin m.T.numVertices → Fin F.T.numVertices} (hι : Function.Injective ι)
    (hbase : ∀ s ∈ m.T.faces, s.image ι ∈ F.baseComplex.faces)
    {ε : m.T.Simplex 2 → ℤˣ} {σ : ℤˣ}
    (hsign : ∀ (t : m.T.Simplex 2) (s : F.T.Simplex 3) (π : Equiv.Perm (Fin 4)),
      (∀ i : Fin 3, s.vertex (π i.castSucc) = ι (t.vertex i)) →
        Equiv.Perm.sign π * F.sign s * ε t = σ)
    (r : Fin 3 → Fin m.T.numVertices) :
    (Finset.univ.image r ∈ m.T.faces ∧
        ∃ d, (![ι (r 0), ι (r 1), ι (r 2), d] : Fin 4 → _) ∈
          F.T.signedOrderings fun s => -F.sign s) ↔
      ∃ (t : m.T.Simplex 2) (ρ : Equiv.Perm (Fin 3)),
        r = t.vertex ∘ ρ ∧ Equiv.Perm.sign ρ = -σ * ε t := by
  classical
  -- the order of a tetrahedron that continues an order of a triangle
  have key : ∀ (t : m.T.Simplex 2) (ρ : Equiv.Perm (Fin 3)) (s : F.T.Simplex 3)
      (π : Equiv.Perm (Fin 4)), (∀ i : Fin 3, s.vertex (π i.castSucc) = ι (t.vertex (ρ i))) →
        (Equiv.Perm.sign π = -F.sign s ↔ Equiv.Perm.sign ρ = -σ * ε t) := by
    intro t ρ s π h
    let ρ' : Equiv.Perm (Fin 4) := ρ⁻¹.viaFintypeEmbedding Fin.castSuccEmb
    have hρ' : Equiv.Perm.sign ρ' = Equiv.Perm.sign ρ := by
      rw [Equiv.Perm.viaFintypeEmbedding_sign, Equiv.Perm.sign_inv]
    have hh := hsign t s (π * ρ') fun i => by
      rw [Equiv.Perm.mul_apply, show ρ' i.castSucc = (ρ⁻¹ i).castSucc from
        Equiv.Perm.viaFintypeEmbedding_apply_image _ Fin.castSuccEmb i, h]
      simp
    rw [map_mul, hρ'] at hh
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h2 | h2 <;>
        rcases Int.units_eq_one_or (F.sign s) with h3 | h3 <;>
          rcases Int.units_eq_one_or (ε t) with h4 | h4 <;>
            subst hh <;> simp [h1, h2, h3, h4]
  constructor
  · rintro ⟨hr, d, s, π, he, hs⟩
    have hinj : Function.Injective r := fun a b hab => by
      have hv : Function.Injective (![ι (r 0), ι (r 1), ι (r 2), d] : Fin 4 → _) :=
        he ▸ s.vertex.injective.comp π.injective
      have hc : ∀ i : Fin 3, (![ι (r 0), ι (r 1), ι (r 2), d] : Fin 4 → _) i.castSucc = ι (r i) :=
        fun i => by fin_cases i <;> rfl
      exact Fin.castSucc_injective _ (hv (by rw [hc, hc, hab]))
    obtain ⟨t, ρ, hρ⟩ := TriangulationB.Simplex.exists_vertex_comp_eq hinj hr
    refine ⟨t, ρ, hρ, (key t ρ s π fun i => ?_).1 hs⟩
    rw [show s.vertex (π i.castSucc) = _ from (congrFun he i.castSucc).symm,
      show t.vertex (ρ i) = r i from (congrFun hρ i).symm]
    fin_cases i <;> rfl
  · rintro ⟨t, ρ, rfl, hρ⟩
    refine ⟨(TriangulationB.Simplex.image_vertex_comp t ρ).symm ▸ t.2.1, ?_⟩
    have h3 : (t.1.image ι).card = 3 := by rw [Finset.card_image_of_injective _ hι, t.2.2]
    obtain ⟨d, hd⟩ := F.exists_unique_apex (hbase _ t.2.1) h3
    obtain ⟨hdt, hdT⟩ := (hd d).2 rfl
    let v : Fin 4 → Fin F.T.numVertices :=
      ![ι (t.vertex (ρ 0)), ι (t.vertex (ρ 1)), ι (t.vertex (ρ 2)), d]
    have hvinj : Function.Injective v := fun a b hab => by
      have hne : ∀ k, ι (t.vertex k) ≠ d := fun k h => hdt (h ▸ Finset.mem_image_of_mem ι
        (Finset.orderEmbOfFin_mem _ _ _))
      fin_cases a <;> fin_cases b <;>
        simp [v, hne, Ne.symm (hne _), hι.eq_iff] at hab ⊢
    have hv : Finset.univ.image v = insert d (t.1.image ι) := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i _ => ?_) ?_
      · have hk : ∀ k, ι (t.vertex k) ∈ insert d (t.1.image ι) := fun k =>
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem ι (Finset.orderEmbOfFin_mem _ _ _))
        fin_cases i <;> first | exact hk _ | exact Finset.mem_insert_self _ _
      · rw [Finset.card_image_of_injective _ hvinj, Finset.card_insert_of_notMem hdt, h3]
        rfl
    obtain ⟨s, π, hπ⟩ := TriangulationB.Simplex.exists_vertex_comp_eq hvinj
      (hv.symm ▸ hdT)
    refine ⟨d, s, π, hπ, (key t ρ s π fun i => ?_).2 hρ⟩
    rw [show s.vertex (π i.castSucc) = _ from (congrFun hπ i.castSucc).symm]
    fin_cases i <;> rfl

/-- **The incoming base.**  An ordered triangle of the incoming base begins a negatively ordered
tetrahedron exactly when it is negative on the base. -/
theorem mem_negativeTriangles₀_iff (r : Fin 3 → Fin m₀.T.numVertices) :
    (Finset.univ.image r ∈ m₀.T.faces ∧
        ∃ d, (![F.ι₀ (r 0), F.ι₀ (r 1), F.ι₀ (r 2), d] : Fin 4 → _) ∈
          F.T.signedOrderings fun s => -F.sign s) ↔
      r ∈ m₀.negativeTriangles := by
  obtain ⟨ε, hε⟩ := m₀.isOfClass.exists_signedChain_isFundamentalCycle
    W.xBase₀.orientation.toOrientation finrank_euclideanSpace_fin
  rw [F.exists_mem_signedOrderings_iff (σ := 1) F.injective₀
    (fun s hs => F.mem_baseComplex.2 (Or.inl ⟨s, hs, rfl⟩)) (ε := ε) fun t s π hπ => ?_]
  · constructor
    · rintro ⟨t, ρ, h, hρ⟩
      exact ⟨ε, hε, t, ρ, h, by rw [hρ, neg_one_mul]⟩
    · rintro ⟨ε', hε', t, ρ, h, hρ⟩
      exact ⟨t, ρ, h, by rw [hρ, m₀.isOfClass.signs_unique hε hε', neg_one_mul]⟩
  obtain ⟨q, hq⟩ := F.isOfClass.exists_boundary_frame_sign m₀.isOfClass W.orientation
    W.xBase₀.orientation F.isFundamentalCycle hε (W.contMDiff₀.of_le (by simp))
    (fun y => W.range_union ▸ Or.inl ⟨y, rfl⟩) F.injective₀ F.mem₀ F.apply₀ t s π hπ
  rcases Int.units_eq_one_or (Equiv.Perm.sign π * F.sign s * ε t) with h | h
  · exact h
  · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hq
    exact absurd (W.orientation₀ q) (neg_lt_zero.1 hq).not_gt

/-- **The outgoing base.**  An ordered triangle of the outgoing base begins a negatively ordered
tetrahedron exactly when, its first two vertices exchanged, it is negative on the base. -/
theorem mem_negativeTriangles₁_iff (r : Fin 3 → Fin m₁.T.numVertices) :
    (Finset.univ.image r ∈ m₁.T.faces ∧
        ∃ d, (![F.ι₁ (r 0), F.ι₁ (r 1), F.ι₁ (r 2), d] : Fin 4 → _) ∈
          F.T.signedOrderings fun s => -F.sign s) ↔
      r ∘ Equiv.swap 0 1 ∈ m₁.negativeTriangles := by
  obtain ⟨ε, hε⟩ := m₁.isOfClass.exists_signedChain_isFundamentalCycle
    W.xBase₁.orientation.toOrientation finrank_euclideanSpace_fin
  rw [F.exists_mem_signedOrderings_iff (σ := -1) F.injective₁
    (fun s hs => F.mem_baseComplex.2 (Or.inr ⟨s, hs, rfl⟩)) (ε := ε) fun t s π hπ => ?_]
  · have hsw : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
      Equiv.Perm.sign_swap (by decide)
    constructor
    · rintro ⟨t, ρ, rfl, hρ⟩
      exact ⟨ε, hε, t, ρ * Equiv.swap 0 1, by rw [Equiv.Perm.coe_mul, Function.comp_assoc],
        by rw [map_mul, hρ, hsw]; simp⟩
    · rintro ⟨ε', hε', t, ρ, h, hρ⟩
      refine ⟨t, ρ * Equiv.swap 0 1, ?_, ?_⟩
      · rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ← h, Function.comp_assoc,
          ← Equiv.Perm.coe_mul, Equiv.swap_mul_self, Equiv.Perm.coe_one, Function.comp_id]
      · rw [map_mul, hρ, hsw, m₁.isOfClass.signs_unique hε hε']
        simp
  obtain ⟨q, hq⟩ := F.isOfClass.exists_boundary_frame_sign m₁.isOfClass W.orientation
    W.xBase₁.orientation F.isFundamentalCycle hε (W.contMDiff₁.of_le (by simp))
    (fun y => W.range_union ▸ Or.inr ⟨y, rfl⟩) F.injective₁ F.mem₁ F.apply₁ t s π hπ
  rcases Int.units_eq_one_or (Equiv.Perm.sign π * F.sign s * ε t) with h | h
  · rw [h, Units.val_one, Int.cast_one, one_mul] at hq
    exact absurd (W.orientation₁ q) hq.not_gt
  · exact h

end HQFT.StateSum.Filling

end
