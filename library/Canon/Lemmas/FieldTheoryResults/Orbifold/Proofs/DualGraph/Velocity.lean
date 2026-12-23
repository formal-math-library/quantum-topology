/-
Velocities read in the coordinates of a tetrahedron.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Coordinates
import Canon.Lemmas.Triangulation.CoordinateDeriv

/-!
# Velocities in the coordinates of a tetrahedron

A tangent vector at a point of a closed tetrahedron has its coordinates at the vertices `1, 2, 3`,
the inverse of the differential of the parametrisation.  They depend continuously on the vector.

## Main definitions

* `FieldTheoryResults.Orbifold.Dual.cellVelocity`: the coordinates of a tangent vector.

## Main results

* `FieldTheoryResults.Orbifold.Dual.cellVelocity_cellFrame`: they invert the frame.
* `FieldTheoryResults.Orbifold.Dual.hasDerivWithinAt_cellCoord`: they are the derivatives along curves.
* `FieldTheoryResults.Orbifold.Dual.continuousOn_cellVelocity`: they are continuous.
-/

open Set Filter Function AbstractSimplicialComplex
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Dual

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  {T : TriangulationB M}

variable (T) in
/-- The coordinates of a tangent vector at the last three vertices of a tetrahedron. -/
def cellVelocity (s : T.Simplex 3) (p : TangentBundle (𝓡∂ (2 + 1)) M) : ℝ × ℝ × ℝ :=
  lastThree fun j => coordDeriv (𝓡∂ (2 + 1)) T s.1 p.1 p.2 (s.vertex j)

/-- The coordinates of a sum of vectors. -/
theorem cellVelocity_add (s : T.Simplex 3) (x : M) (v w : EuclideanSpace ℝ (Fin (2 + 1))) :
    cellVelocity T s ⟨x, v + w⟩ = cellVelocity T s ⟨x, v⟩ + cellVelocity T s ⟨x, w⟩ :=
  (congrArg lastThree (funext fun j => congrFun
    ((coordDeriv (𝓡∂ (2 + 1)) T s.1 x).map_add v w) (s.vertex j))).trans
      (lastThree.map_add _ _)

variable [IsManifold (𝓡∂ (2 + 1)) ∞ M]

omit [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- A tetrahedron has four vertices, one more than the dimension. -/
theorem card_eq_finrank_add_one (s : T.Simplex 3) :
    s.1.card = Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) + 1 := by
  rw [s.2.2, finrank_euclideanSpace_fin]

/-- The differential of the coordinates at the four vertices is given by the last three. -/
theorem rate_cellVelocity (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (s : T.Simplex 3)
    {p : TangentBundle (𝓡∂ (2 + 1)) M} (hp : p.1 ∈ T.simplex s.1) :
    rate (cellVelocity T s p) =
      fun j => coordDeriv (𝓡∂ (2 + 1)) T s.1 p.1 p.2 (s.vertex j) := by
  refine rate_lastThree ?_
  obtain ⟨h0, hsum⟩ := coordDeriv_mem hT s.2.1 (card_eq_finrank_add_one s) hp p.2
  show ∑ j, coordDeriv _ T s.1 p.1 p.2 (s.1.orderEmbOfFin s.2.2 j) = 0
  rw [← Finset.sum_image (f := coordDeriv (𝓡∂ (2 + 1)) T s.1 p.1 p.2)
    (fun _ _ _ _ e => (s.1.orderEmbOfFin s.2.2).injective e), Finset.image_orderEmbOfFin_univ]
  exact (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => h0 v hv).trans hsum

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] in
/-- The coordinates of a multiple of a vector. -/
theorem cellVelocity_smul (s : T.Simplex 3) (x : M) (c : ℝ) (v : EuclideanSpace ℝ (Fin (2 + 1))) :
    cellVelocity T s ⟨x, c • v⟩ = c • cellVelocity T s ⟨x, v⟩ := by
  exact (congrArg lastThree (funext fun j => congrFun
    ((coordDeriv (𝓡∂ (2 + 1)) T s.1 x).map_smul c v) (s.vertex j))).trans
      (lastThree.map_smul c _)

/-- **The derivative of the coordinates along a curve** in a closed tetrahedron. -/
theorem hasDerivWithinAt_cellCoord (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {s : T.Simplex 3}
    {γ : ℝ → M} {S : Set ℝ} {u : ℝ} {L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))}
    (hγ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) γ S u L) (hS : MapsTo γ S (T.simplex s.1))
    (hu : γ u ∈ T.simplex s.1) :
    HasDerivWithinAt (cellCoord T s ∘ γ) (cellVelocity T s ⟨γ u, L 1⟩) S u := by
  have h2 := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (HasMFDerivWithinAt.comp u
    (hasMFDerivWithinAt_coordinates hT s.2.1 (card_eq_finrank_add_one s) hu) hγ hS)
  have h3 := (lastThree.comp (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj
    (R := ℝ) (φ := fun _ => ℝ) (s.vertex j))).hasFDerivAt.comp_hasFDerivWithinAt u h2
  exact h3.hasDerivWithinAt

/-- **The coordinates invert the frame.** -/
theorem cellVelocity_cellFrame (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (s : T.Simplex 3)
    {z : ℝ × ℝ × ℝ} (hz : z ∈ closedCell) (a : ℝ × ℝ × ℝ) :
    cellVelocity T s ⟨cellPoint T s z, cellFrame T s z a⟩ = a := by
  have h2 := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (HasMFDerivWithinAt.comp z
    (hasMFDerivWithinAt_coordinates hT s.2.1 (card_eq_finrank_add_one s) (cellPoint_mem s z))
    (hasMFDerivWithinAt_cellPoint hT s hz) fun w _ => cellPoint_mem s w)
  have h3 := (lastThree.comp (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj
    (R := ℝ) (φ := fun _ => ℝ) (s.vertex j))).hasFDerivAt.comp_hasFDerivWithinAt z h2
  have h4 := h3.congr (f₁ := id) (fun w hw => (cellCoord_cellPoint s hw).symm)
    (cellCoord_cellPoint s hz).symm
  exact DFunLike.congr_fun ((uniqueDiffOn_closedCell z hz).eq h4
    (hasFDerivWithinAt_id z closedCell)) a

/-- The frame inverts the coordinates. -/
theorem cellFrame_cellVelocity (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (s : T.Simplex 3) {x : M}
    (hx : x ∈ T.simplex s.1) (v : EuclideanSpace ℝ (Fin (2 + 1))) :
    cellFrame T s (cellCoord T s x) (cellVelocity T s ⟨x, v⟩) = v := by
  obtain ⟨a, rfl⟩ := (bijective_cellFrame hT s (cellCoord_mem hx)).2 v
  congr 1
  have h := cellVelocity_cellFrame hT s (cellCoord_mem hx) a
  rwa [cellPoint_cellCoord hx] at h

/-- **The coordinates of tangent vectors are continuous** over the closed tetrahedron. -/
theorem continuousOn_cellVelocity (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (s : T.Simplex 3) :
    ContinuousOn (cellVelocity T s)
      {p : TangentBundle (𝓡∂ (2 + 1)) M | p.1 ∈ T.simplex s.1} := by
  intro p₀ hp₀
  have : IsManifold (𝓡∂ (2 + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  set φ := extChartAt (𝓡∂ (2 + 1)) p₀.1 with hφ
  set G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := φ ∘ cellPoint T s
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 (contMDiffOn_cellPoint hT s).1.continuousOn
    _ (isOpen_extChartAt_source (I := 𝓡∂ (2 + 1)) p₀.1)
  have hmem : ∀ {z}, z ∈ closedCell → (cellPoint T s z ∈ φ.source ↔ z ∈ O) := fun {z} hz => by
    have h := Set.ext_iff.1 hOeq z
    simpa [hz, hφ] using h
  set K := closedCell ∩ O
  have hK : UniqueDiffOn ℝ K := uniqueDiffOn_closedCell.inter hO
  have hG : ContDiffOn ℝ 1 G K := fun z hz => by
    refine (contMDiffWithinAt_iff_contDiffWithinAt.1 ?_)
    refine ContMDiffAt.comp_contMDiffWithinAt z (contMDiffAt_extChartAt' ?_)
      (((contMDiffOn_cellPoint hT s).1 z hz.1).mono inter_subset_left)
    simpa [hφ] using (hmem hz.1).2 hz.2
  have hdG : ContinuousOn (fderivWithin ℝ G K) K := hG.continuousOn_fderivWithin hK le_rfl
  -- the chart reading of a vector
  set ψ : TangentBundle (𝓡∂ (2 + 1)) M → EuclideanSpace ℝ (Fin (2 + 1)) := fun p =>
    (tangentMap (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) φ p).2
  have hψ : ContinuousOn ψ {p | p.1 ∈ φ.source} := by
    have h := (contMDiffOn_extChartAt (I := 𝓡∂ (2 + 1)) (n := 1) (x := p₀.1)).continuousOn_tangentMapWithin
      le_rfl (chartAt _ p₀.1).open_source.uniqueMDiffOn
    refine ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))).continuous).comp_continuousOn h).mono ?_
      |>.congr fun p hp => ?_
    · intro p hp
      simpa [hφ] using hp
    · rw [mem_ofPred_eq, extChartAt_source] at hp
      simp only [ψ, comp_apply]
      rw [tangentMapWithin_eq_tangentMap ((chartAt _ p₀.1).open_source.uniqueMDiffWithinAt hp)
        (mdifferentiableAt_extChartAt hp)]
      rfl
  -- the equation
  have key : ∀ p : TangentBundle (𝓡∂ (2 + 1)) M, p.1 ∈ T.simplex s.1 → p.1 ∈ φ.source →
      Bijective (fderivWithin ℝ G K (cellCoord T s p.1)) ∧
      fderivWithin ℝ G K (cellCoord T s p.1) (cellVelocity T s p) = ψ p := by
    intro p hp hs
    set z := cellCoord T s p.1
    have hz : z ∈ closedCell := cellCoord_mem hp
    have hzK : z ∈ K := ⟨hz, (hmem hz).1 (by rwa [cellPoint_cellCoord hp])⟩
    have hs' : p.1 ∈ (chartAt (EuclideanHalfSpace (2 + 1)) p₀.1).source := by
      simpa [hφ] using hs
    have hc : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) G K z
        ((mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) φ p.1).comp
          (cellFrame T s z)) := by
      refine HasMFDerivAt.comp_hasMFDerivWithinAt z ?_
        ((hasMFDerivWithinAt_cellPoint hT s hz).mono inter_subset_left)
      rw [cellPoint_cellCoord hp]
      exact (mdifferentiableAt_extChartAt hs').hasMFDerivAt
    obtain ⟨L, hL, hc'⟩ : ∃ L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)),
        L = (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) φ p.1).comp
          (cellFrame T s z) ∧ HasFDerivWithinAt G L K z :=
      ⟨_, rfl, hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hc⟩
    rw [hc'.fderivWithin (hK z hzK), hL]
    refine ⟨((isInvertible_mfderiv_extChartAt hs).bijective).comp (bijective_cellFrame hT s hz),
      ?_⟩
    show mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) φ p.1
      (cellFrame T s z (cellVelocity T s ⟨p.1, p.2⟩)) = _
    exact congrArg _ (cellFrame_cellVelocity hT s hp p.2)
  -- invert
  have hev : ∀ᶠ p in 𝓝[{p : TangentBundle (𝓡∂ (2 + 1)) M | p.1 ∈ T.simplex s.1}] p₀,
      p.1 ∈ T.simplex s.1 ∧ p.1 ∈ φ.source := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin (2 + 1)))
        (TangentSpace (𝓡∂ (2 + 1)) : M → Type _)).continuousAt.preimage_mem_nhds
        (extChartAt_source_mem_nhds (I := 𝓡∂ (2 + 1)) p₀.1))] with p h1 h2 using ⟨h1, h2⟩
  obtain ⟨hb0, he0⟩ := key p₀ hp₀ (mem_extChartAt_source _)
  have hinv : ∀ L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)), Bijective L →
      ∃ e : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)),
        L = (e : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) := fun L hL =>
    ⟨.ofBijective L (LinearMap.ker_eq_bot.2 hL.1) (LinearMap.range_eq_top.2 hL.2),
      (ContinuousLinearEquiv.coe_ofBijective L _ _).symm⟩
  obtain ⟨e, hee⟩ := hinv _ hb0
  refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun p =>
    (fderivWithin ℝ G K (cellCoord T s p.1)).inverse (ψ p)) ?_
    (hev.mono fun p hp => ?_) ?_
  · refine ContinuousWithinAt.clm_apply ?_
      ((hψ.continuousAt ((FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds
        (extChartAt_source_mem_nhds (I := 𝓡∂ (2 + 1)) p₀.1))).continuousWithinAt)
    have h1 : ContinuousWithinAt (fun p : TangentBundle (𝓡∂ (2 + 1)) M =>
        fderivWithin ℝ G K (cellCoord T s p.1))
        {p : TangentBundle (𝓡∂ (2 + 1)) M | p.1 ∈ T.simplex s.1} p₀ := by
      refine (hdG _ ⟨cellCoord_mem hp₀, (hmem (cellCoord_mem hp₀)).1
        (by rw [cellPoint_cellCoord hp₀]; exact mem_extChartAt_source _)⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun p hp => ⟨cellCoord_mem hp.1,
          (hmem (cellCoord_mem hp.1)).1 (by rw [cellPoint_cellCoord hp.1]; exact hp.2)⟩⟩)
      exact ((continuous_cellCoord s).comp (FiberBundle.continuous_proj _ _)).continuousWithinAt
    have h2 : ContinuousAt ContinuousLinearMap.inverse
        (fderivWithin ℝ G K (cellCoord T s p₀.1)) :=
      hee ▸ (contDiffAt_map_inverse (𝕜 := ℝ) (n := 1) e).continuousAt
    exact h2.comp_continuousWithinAt (f := fun p : TangentBundle (𝓡∂ (2 + 1)) M =>
      fderivWithin ℝ G K (cellCoord T s p.1)) (x := p₀) h1
  · obtain ⟨hb, he⟩ := key p hp.1 hp.2
    obtain ⟨e', he'⟩ := hinv _ hb
    simp only
    rw [← he, he', ContinuousLinearMap.inverse_equiv]
    exact (e'.symm_apply_apply _).symm
  · rw [← he0, hee, ContinuousLinearMap.inverse_equiv]
    exact (e.symm_apply_apply _).symm

end FieldTheoryResults.Orbifold.Dual

end
