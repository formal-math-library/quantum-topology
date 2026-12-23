/-
The orientation of a tetrahedron read in its coordinates.
-/
import Canon.Lemmas.HQFT.StateSum.FrameSigns
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Coordinates
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.GermMotion
import Canon.Lemmas.Manifold.ModelSpaceOrientation

/-!
# Positive frames in a tetrahedron

In the coordinates at the last three vertices of a tetrahedron the orientation of the manifold is
the standard one, times the sign of the tetrahedron.

## Main results

* `FieldTheoryResults.Orbifold.Dual.preservesAt_cellPoint`
* `FieldTheoryResults.Orbifold.Dual.exists_frame`: frames under a map that preserves or reverses orientation.
* `FieldTheoryResults.Orbifold.Dual.exists_positive_frame`: three vectors whose coordinates have the
  determinant of that sign are the images of the basis of space under an orientation-preserving
  map.
-/

open Set Filter Function Module AbstractSimplicialComplex RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Dual

variable {M : Type} [TopologicalSpace M] {T : TriangulationB M}
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) M} {ε : T.Simplex 3 → ℤˣ}

/-- The coordinates of the edge vectors out of the first vertex are the standard basis. -/
theorem lastThree_edge (i : Fin 3) :
    lastThree (Pi.single i.succ 1 - Pi.single 0 1) = Basis.ofEquivFun spaceCoord i := by
  obtain ⟨h0, h1, h2⟩ := spaceBasis_apply
  fin_cases i <;> simp [lastThree_apply, h0, h1, h2]

/-- **The sign of a tetrahedron** says how its parametrisation meets the orientation. -/
theorem preservesAt_cellPoint (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1)
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) (s : T.Simplex 3) {z : ℝ × ℝ × ℝ}
    (hz : z ∈ openCell) :
    (if ε s = 1 then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
      else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        o (cellPoint T s) z := by
  classical
  have hzc := openCell_subset hz
  have hmd : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (cellPoint T s) z = cellFrame T s z :=
    ((hasMFDerivWithinAt_cellPoint hT s hzc).hasMFDerivAt
      (mem_of_superset (isOpen_openCell.mem_nhds hz) openCell_subset)).mfderiv
  set A : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    (cellFrameEquiv hT s hzc).toLinearEquiv with hA
  let π : (Fin T.numVertices → ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    lastThree.comp (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (s.vertex j))
  let b : stdSimplex ℝ (Fin 4) := ⟨bary z, bary_mem_stdSimplex hzc⟩
  have hb : ∀ i, b i ≠ 0 := fun i => (hz i).ne'
  have hx : s.toSingular b = cellPoint T s z := by rw [cellPoint, dif_pos hzc]
  have hπ : ∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace s.1 →
      π y = cellCoord T s (T.toHomeomorph y) ∧ T.toHomeomorph y ∈ T.simplex s.1 := fun y hy => by
    refine ⟨congrArg lastThree (funext fun j => ?_), ⟨y, hy, rfl⟩⟩
    exact (congrFun (EulerVect.coords_toHomeomorph y) (s.vertex j)).symm
  have hπz : π (stdSimplex.map s.vertex b : Fin T.numVertices → ℝ) = z := by
    have h := hπ ⟨_, T.complex.map_mem_realization s.vertex s.2.1
      (Finset.orderEmbOfFin_mem _ _) b⟩ (map_mem_closedFace s.vertex
        (fun j => Finset.orderEmbOfFin_mem _ _ j) b)
    refine h.1.trans ?_
    show cellCoord T s (s.toSingular b) = z
    rw [hx, cellCoord_cellPoint s hzc]
  set e := extChartAt (𝓡∂ (2 + 1)) (cellPoint T s z)
  have hd : HasFDerivWithinAt (e ∘ cellPoint T s) (cellFrame T s z) closedCell z := by
    have h := (hasMFDerivWithinAt_cellPoint hT s hzc).2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq, preimage_id_eq, modelWithCornersSelf_coe, range_id,
      inter_univ, comp_id] at h
    exact h
  have hmaps : MapsTo π (closedFace s.1) closedCell := fun y hy => by
    have h := hπ ⟨y, closedFace_subset_realization _ s.2.1 hy⟩ hy
    exact h.1 ▸ cellCoord_mem h.2
  have hbE : ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))))) (k : Fin 4),
      (k : ℕ) = i + 1 →
      (((Basis.ofEquivFun spaceCoord).map A).reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1)).symm)) i =
        ((cellFrame T s z).comp π) (Pi.single (s.vertex k) 1 - Pi.single (s.vertex 0) 1) := by
    intro i k hk
    obtain rfl : k = (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1)) i).succ :=
      Fin.ext (by simpa using hk)
    rw [Basis.reindex_apply, Basis.map_apply, ContinuousLinearMap.comp_apply]
    refine congrArg (cellFrame T s z) ((lastThree_edge
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1)) i)).symm.trans
        (congrArg lastThree (funext fun j => ?_)))
    simp [Pi.single_apply, s.vertex.injective.eq_iff]
  have hsign : ∀ c : ℤˣ,
      ((((Basis.ofEquivFun spaceCoord).map A).reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1)).symm)).orientation =
            o.toFun (cellPoint T s z) ∧ c = 1 ∨
        (((Basis.ofEquivFun spaceCoord).map A).reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1)).symm)).orientation =
            -o.toFun (cellPoint T s z) ∧ c = -1) → ε s = c := fun c hc => by
    refine hT.sign_eq_of_frame (G := fun y => e (cellPoint T s (π y))) hε s hb
      (fun y hy => ?_) ?_ (L := (cellFrame T s z).comp π) _ hbE c (by rw [hx]; exact hc)
    · rw [hx, (hπ y hy).1, cellPoint_cellCoord (hπ y hy).2]
    · rw [← hπz] at hd
      exact hπz ▸ hd.comp _ π.hasFDerivAt.hasFDerivWithinAt hmaps
  have hor : (o.toFun (cellPoint T s z) : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (2 + 1)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1)))))) =
      if ε s = 1 then (((Basis.ofEquivFun spaceCoord).map A).reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1)).symm)).orientation
      else -(((Basis.ofEquivFun spaceCoord).map A).reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1)).symm)).orientation := by
    rcases (((Basis.ofEquivFun spaceCoord).map A).reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1)).symm)).orientation_eq_or_eq_neg
        (o.toFun (cellPoint T s z) : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (2 + 1)))
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1)))))) with h | h
    · rw [if_pos (hsign 1 (.inl ⟨h.symm, rfl⟩))]
      exact h
    · rw [if_neg (by rw [hsign (-1) (.inr ⟨by rw [h]; exact (@neg_neg
        (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin (2 + 1)))
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1)))))) _ _).symm, rfl⟩)]; decide)]
      exact h
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [hmd]
    rfl
  · refine Eq.trans ?_ hor.symm
    by_cases h : ε s = 1
    · rw [if_pos h, if_pos h]
      simp only [Manifold.Orientation.ofModel, spaceOrientation, Basis.orientation_reindex,
        Basis.orientation_map]
      rfl
    · rw [if_neg h, if_neg h]
      simp only [Manifold.Orientation.ofModel, spaceOrientation, Basis.orientation_reindex,
        Basis.orientation_map]
      rfl

/-- **Frames under a map of space.** Three vectors whose determinant has the sign `ε` with which a
map of space preserves orientation go to the images of the basis of space under a map that preserves
orientation. -/
theorem exists_frame {f : ℝ × ℝ × ℝ → M} {p : ℝ × ℝ × ℝ} {ε : ℤˣ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p)
    (ho : (if ε = 1 then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
      else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o f p)
    {a b c : ℝ × ℝ × ℝ} (hdet : 0 < ((ε : ℤ) : ℝ) * det3 a b c) :
    ∃ φ : ℝ × ℝ × ℝ → M, φ 0 = f p ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o φ 0 ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) :
          EuclideanSpace ℝ (Fin (2 + 1))) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p a ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (1 : ℝ), (0 : ℝ)) :
          EuclideanSpace ℝ (Fin (2 + 1))) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p b ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :
          EuclideanSpace ℝ (Fin (2 + 1))) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p c := by
  set L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight a +
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight b +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight c)
    with hL
  have hψ : HasFDerivAt (fun w => p + L w) L 0 := L.hasFDerivAt.const_add _
  have hp : (fun w => p + L w) 0 = p := by simp
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f ((fun w => p + L w) 0)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p) := by
    rw [hp]
    exact hf.hasMFDerivAt
  have hcomp := hd.comp (0 : ℝ × ℝ × ℝ) hψ.hasMFDerivAt
  have hψo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (if ε = 1 then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
        else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (fun w => p + L w) 0 := by
    have hLdet : LinearMap.det (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) = det3 a b c := by
      have := clm_det_eq_det3 L
      rw [ContinuousLinearMap.det] at this
      rw [this]
      simp [hL]
    rcases Int.units_eq_one_or ε with h | h
    · rw [if_pos h]
      refine (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ _ _ _).2 (Or.inl ⟨?_, rfl⟩)
      rw [hψ.fderiv, hLdet]
      simpa [h] using hdet
    · rw [if_neg (by rw [h]; decide)]
      refine (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ _ spaceOrientation
        (-spaceOrientation)).2 (Or.inr ⟨?_, rfl⟩)
      rw [hψ.fderiv, hLdet]
      simpa [h] using hdet
  have hm : ∀ w, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (f ∘ fun w => p + L w) 0 w :
      EuclideanSpace ℝ (Fin (2 + 1))) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p (L w) := fun w =>
    (congrArg (fun F : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => F w) hcomp.mfderiv :)
  refine ⟨f ∘ fun w => p + L w, congrArg f hp, hcomp.mdifferentiableAt,
    Manifold.Orientation.PreservesAt.comp (by rwa [map_zero, add_zero]) hψo hd.mdifferentiableAt
      hψ.differentiableAt.mdifferentiableAt, ?_, ?_, ?_⟩
  all_goals
    refine (hm _).trans ?_
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p) (show L _ = _ by simp [hL])

/-- **Positive frames.** Three vectors at a point of an open tetrahedron whose coordinates have a
determinant of the sign of the tetrahedron are the images of the basis of space under a map that
preserves orientation. -/
theorem exists_positive_frame (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1)
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) (s : T.Simplex 3) {z : ℝ × ℝ × ℝ}
    (hz : z ∈ openCell) {a b c : ℝ × ℝ × ℝ}
    (hdet : 0 < ((ε s : ℤ) : ℝ) * det3 a b c) :
    ∃ φ : ℝ × ℝ × ℝ → M, φ 0 = cellPoint T s z ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o φ 0 ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) :
          EuclideanSpace ℝ (Fin (2 + 1))) = cellFrame T s z a ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (1 : ℝ), (0 : ℝ)) :
          EuclideanSpace ℝ (Fin (2 + 1))) = cellFrame T s z b ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :
          EuclideanSpace ℝ (Fin (2 + 1))) = cellFrame T s z c := by
  have hd := (hasMFDerivWithinAt_cellPoint hT s (openCell_subset hz)).hasMFDerivAt
    (mem_of_superset (isOpen_openCell.mem_nhds hz) openCell_subset)
  obtain ⟨φ, h0, h1, h2, h3⟩ := exists_frame hd.mdifferentiableAt (preservesAt_cellPoint hT hε s hz)
    hdet
  rw [hd.mfderiv] at h3
  exact ⟨φ, h0, h1, h2, h3⟩

end FieldTheoryResults.Orbifold.Dual

end
