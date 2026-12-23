/-
Systems in manifolds with boundary are oriented by their tetrahedra.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.FreeFace
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.ReplaceOriented
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Face

/-!
# Regular systems are oriented

The chain of a system with its free faces on the boundary is a cycle relative to the boundary.
Every component of the interior contains an open tetrahedron, so the system is oriented as soon
as every tetrahedron meets the orientation with its sign at one inner point where it is smooth.

## Main results

* `DefectTQFT.TetraSystem.boundary_chain_mem`: the chain is a cycle relative to the free faces.
* `DefectTQFT.TetraSystem.isLocalCycleAt_chain`: the chain at a point of a smooth tetrahedron.
* `DefectTQFT.TetraSystem.isOriented_of_forall_preservesAt`: orientation by the tetrahedra.
* `DefectTQFT.TetraSystem.IsRegular.isOriented_relBoundary`: regular systems are oriented.
-/

open Set Function Filter AlgebraicTopology Module RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.TetraSystem

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] {A : Set M}

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
/-- The boundary of the chain of a system lies in the closed set that carries the free faces. -/
theorem boundary_chain_mem (T : TetraSystem M A) (hA : IsClosed A) :
    singularChainBoundary M 3 T.chain ∈ singularChainsIn M A 2 := by
  rw [boundary_chain]
  refine Submodule.sum_mem _ fun a ha => single_mem_singularChainsIn_of_forall_mem _
    (fun w => ?_) _
  rw [SingularSimplex.toMap_ofMap]
  exact T.free_face_mem hA (Finset.mem_filter.1 ha).2 w

omit [T2Space M] in
/-- **At an inner point where a tetrahedron is smooth and meets the orientation with its sign the
chain of the system is a local cycle.** -/
theorem isLocalCycleAt_chain (T : TetraSystem M A) {o : Manifold.Orientation (𝓡∂ 3) M}
    {t : Fin T.card} {p : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.openTetrahedron)
    (hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (T.chart t) p)
    (h : (if T.positive t then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
      else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        o (T.chart t) p) :
    Manifold.IsLocalCycleAt o T.chain (T.chart t p) := by
  have hcell : Manifold.IsLocalCycleAt o (Finsupp.single (SingularSimplex.ofMap (T.cell t))
      (if T.positive t then (-1 : ℤ) else 1)) (T.chart t p) := by
    cases ht : T.positive t <;> simp only [ht, Bool.false_eq_true, if_false, if_true] at h ⊢
    · have hc := (T.isLocalCycleAt_cell t hp hd (o := -o)
        (Manifold.Orientation.PreservesAt.of_neg_left h)).neg_of_toFun_eq_neg (o' := o)
          (neg_neg (o.toFun _)).symm
      rwa [← Finsupp.single_neg, neg_neg] at hc
    · exact T.isLocalCycleAt_cell t hp hd h
  exact hcell.of_homologousRel (T.homologousRel_chain t hp).symm

/-- **A system is oriented by its tetrahedra**: its free faces are on the boundary and every
tetrahedron meets the orientation with its sign at an inner point where it is smooth. -/
theorem isOriented_of_forall_preservesAt {T : TetraSystem M A}
    {o : Manifold.Orientation (𝓡∂ 3) M} (hA : A = (𝓡∂ 3).boundary M)
    (h : ∀ t, ∃ p ∈ DualModel.openTetrahedron,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (T.chart t) p ∧
        (if T.positive t then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
          else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
            o (T.chart t) p) :
    T.IsOriented o := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hclosed : IsClosed A := hA ▸ (𝓡∂ 3).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hbd := T.boundary_chain_mem hclosed
  refine Manifold.isFundamentalCycle_iff.2 ⟨hn, hA ▸ hbd, fun x hx => ?_⟩
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  set O := connectedComponentIn ((𝓡∂ 3).interior M) x
  have hO : IsOpen O :=
    ((𝓡∂ 3).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).connectedComponentIn
  have hxO : x ∈ O := mem_connectedComponentIn hx
  have hOi : O ⊆ (𝓡∂ 3).interior M := connectedComponentIn_subset _ _
  -- a tetrahedron over `x`, and an inner point of it over the component of `x`
  obtain ⟨t, y, hy⟩ := T.cell_surjective x
  obtain ⟨p₀, hp₀, hd, hsign⟩ := h t
  set p : ℝ × ℝ × ℝ := ∑ i, y i • DualModel.vertex i
  have hbary : DualModel.bary p = y := DualModel.bary_combination _ y.2.2
  have hpD : DualModel.bary p ∈ stdSimplex ℝ (Fin 4) := hbary ▸ y.2
  have hpx : T.chart t p = x := by
    rw [T.chart_of_mem hpD, ← hy]
    exact congrArg (T.cell t) (Subtype.ext hbary)
  let f : ℝ → ℝ × ℝ × ℝ := fun r => (1 - r) • p + r • p₀
  have hf : ∀ r i, DualModel.bary (f r) i =
      (1 - r) * DualModel.bary p i + r * DualModel.bary p₀ i := fun r i => by
    fin_cases i <;> simp [f, DualModel.bary] <;> ring
  have hfopen : ∀ r ∈ Ioc (0 : ℝ) 1, f r ∈ DualModel.openTetrahedron := fun r hr i => by
    rw [hf]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hr.2) (hpD.1 i))
      (mul_pos hr.1 (hp₀ i))
  have hlim : Tendsto (fun r => T.chart t (f r)) (𝓝[Ioc 0 1] (0 : ℝ)) (𝓝 x) := by
    rw [← hpx]
    refine (T.continuousOn_chart t p hpD).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have hc : Continuous f := by fun_prop
      simpa [f] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioc (0 : ℝ) 1))
    · exact eventually_mem_nhdsWithin.mono fun r hr =>
        openTetrahedron_mem_stdSimplex (hfopen r hr)
  have : (𝓝[Ioc 0 1] (0 : ℝ)).NeBot :=
    left_nhdsWithin_Ioc_neBot zero_lt_one
  obtain ⟨r, hrO, hr⟩ := ((hlim.eventually (hO.mem_nhds hxO)).and
    eventually_mem_nhdsWithin).exists
  have hint : T.chart t '' DualModel.openTetrahedron ⊆ (𝓡∂ 3).interior M := by
    rintro _ ⟨q, hq, rfl⟩
    rw [← (𝓡∂ 3).compl_boundary, mem_compl_iff, ← hA]
    intro hmem
    obtain ⟨j, -, rfl⟩ := T.chart_mem_boundary (.inl hq) hmem
    exact (hq j).ne' (by rw [bary_leg_one, Fin.insertNth_apply_same])
  have hsub : T.chart t '' DualModel.openTetrahedron ⊆ O := by
    have hconv : Convex ℝ DualModel.openTetrahedron := fun u hu v hv a b ha hb hab i => by
      have e : DualModel.bary (a • u + b • v) i =
          a * DualModel.bary u i + b * DualModel.bary v i := by
        fin_cases i <;> simp [DualModel.bary] <;> linear_combination (-1 / 4 : ℝ) * hab
      rw [e]
      exact (convex_Ioi (0 : ℝ)) (hu i) (hv i) ha hb hab
    refine (IsPreconnected.subset_connectedComponentIn ?_
      (mem_image_of_mem _ (hfopen r hr)) hint).trans
      (connectedComponentIn_eq hrO).symm.subset
    exact hconv.isPreconnected.image _
      ((T.continuousOn_chart t).mono fun _ => openTetrahedron_mem_stdSimplex)
  refine Manifold.IsLocalCycleAt.of_isPreconnected hn hO isPreconnected_connectedComponentIn
    (fun z hz => hOi hz) ?_ (hsub ⟨p₀, hp₀, rfl⟩) hxO
    (T.isLocalCycleAt_chain hp₀ hd hsign)
  refine singularChainsIn_mono (fun z hz hzO => ?_) 2 hbd
  have hzi := hOi hzO
  rw [← (𝓡∂ 3).compl_boundary, mem_compl_iff] at hzi
  exact hzi (hA ▸ hz)

/-- **A regular system is oriented.** -/
theorem IsRegular.isOriented_relBoundary {P Q : BordismB.ClosedOrientedManifold 2}
    {W : BordismB P Q} {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)}
    (hT : T.IsRegular) : T.IsOriented W.orientation :=
  isOriented_of_forall_preservesAt rfl fun t => by
    obtain ⟨hd, h⟩ := hT.chart_regular t (DualModel.leg 0 0)
      (Or.inr (mem_iUnion.2 ⟨0, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩))
    exact ⟨_, DualModel.leg_mem_openTetrahedron 0 ⟨le_rfl, zero_lt_one⟩, hd, h⟩

end DefectTQFT.TetraSystem

end
