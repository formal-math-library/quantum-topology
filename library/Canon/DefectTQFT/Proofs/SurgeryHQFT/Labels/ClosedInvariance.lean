/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Closed.Smoothing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.FillingsInvariance
import Canon.Manifold.ModelChangeEuclidean

/-!
# Change invariant values on the triangulations of a closed 3-manifold

Every triangulation of a closed smooth 3-manifold is piecewise linearly homeomorphic to one of class
`C¹`, by a map homotopic to the identity, so with the degrees of paths at its vertices it is joined
to that one by the changes.  A change invariant value is thus the same on all of them.

## Main results

* `DefectTQFT.IsChangeInvariant.eq_of_closed`: one value on all triangulations.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold AbstractSimplicialComplex TriangulationB DefectTQFT.Away
open Canon.Stellar (baseFaces push IsCycle)
open HQFT.StateSum (edgeDegree)

noncomputable section

namespace DefectTQFT

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type*} [Group G]
  (κ : FundamentalGroup.Concat X x ≃* G) {W : Type} [TopologicalSpace W] [T2Space W]
  [CompactSpace W] [Nonempty W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  [IsManifold (𝓡∂ (2 + 1)) ∞ W] [IsManifold (𝓡∂ (2 + 1)) 1 W]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) W}

omit [T2Space W] [CompactSpace W] [Nonempty W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  [IsManifold (𝓡∂ (2 + 1)) ∞ W] [IsManifold (𝓡∂ (2 + 1)) 1 W] in
/-- A point of a triangulation has a coordinate other than zero. -/
theorem exists_point_coord_ne_zero {T : TriangulationB W} (y : T.complex.stdRealization) :
    ∃ i, (y : Fin T.numVertices → ℝ) i ≠ 0 := by
  by_contra h
  push Not at h
  simpa [h] using (realization_subset_stdSimplex T.complex y.2).2

omit [T2Space W] [CompactSpace W] [Nonempty W] [IsManifold (𝓡∂ (2 + 1)) ∞ W]
  [IsManifold (𝓡∂ (2 + 1)) 1 W] in
/-- Without boundary the empty set spans the boundary. -/
theorem isBoundaryVertexSet_empty (hbd : (𝓡∂ (2 + 1)).boundary W = ∅) (T : TriangulationB W) :
    IsBoundaryVertexSet (m := 2) T ∅ := fun y =>
  iff_of_false (fun h => (Set.eq_empty_iff_forall_notMem.1 hbd) _ h) fun h => by
    obtain ⟨i, hi⟩ := exists_point_coord_ne_zero y
    exact Finset.notMem_empty i (h i hi)

/-- Degrees read at the numbers of the vertices. -/
def numberDegree {n : ℕ} (d : Fin n → Fin n → G) : Option ℕ → Option ℕ → G
  | some i, some j => if h : i < n ∧ j < n then d ⟨i, h.1⟩ ⟨j, h.2⟩ else 1
  | _, _ => 1

theorem numberDegree_some {n : ℕ} (d : Fin n → Fin n → G) (i j : Fin n) :
    numberDegree d (some (Fin.valEmbedding i)) (some (Fin.valEmbedding j)) = d i j :=
  dif_pos ⟨i.isLt, j.isLt⟩

omit [T2Space W] [CompactSpace W] [Nonempty W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  [IsManifold (𝓡∂ (2 + 1)) ∞ W] [IsManifold (𝓡∂ (2 + 1)) 1 W] in
/-- Maps that are homotopic are homotopic relative to the preimage of an empty set. -/
theorem homotopicRel_preimage_of_eq_empty {Y : Type*} [TopologicalSpace Y] {f g : C(Y, W)}
    {u : Y → W} {B : Set W} (hB : B = ∅) (h : f.Homotopic g) : f.HomotopicRel g (u ⁻¹' B) := by
  obtain ⟨H⟩ := h
  exact ⟨⟨H, fun t y hy => ((Set.eq_empty_iff_forall_notMem.1 hB) _ hy).elim⟩⟩

open Classical in
/-- **One value on all triangulations of a closed 3-manifold**: a change invariant value is the
same on a triangulation of class `C¹` and on any other, with their fundamental signs and the degrees
of paths at their vertices. -/
theorem IsChangeInvariant.eq_of_closed {α : Sort*}
    {v : ∀ T : TriangulationB W, (T.Simplex (2 + 1) → ℤˣ) →
      (Fin T.numVertices → Fin T.numVertices → G) → α}
    (hv : IsChangeInvariant (d := 2) o v) (hbd : (𝓡∂ (2 + 1)).boundary W = ∅)
    {T T' : TriangulationB W} (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1)
    {ε : T.Simplex (2 + 1) → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    {ε' : T'.Simplex (2 + 1) → ℤˣ} (hε' : Manifold.IsFundamentalCycle o (T'.signedChain ε'))
    (h : C(W, X)) (γ : ∀ a, Path (h (T.vertex a)) x) (γ' : ∀ a, Path (h (T'.vertex a)) x) :
    v T' ε' (edgeDegree κ T' h γ') = v T ε (edgeDegree κ T h γ) := by
  have : BoundarylessManifold (𝓡∂ (2 + 1)) W :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hbd
  let S : TriangulationB W → TriangulationB (Manifold.OverEuclidean 3 W) := id
  obtain ⟨g, cc, hcc, hH⟩ : ∃ (g : Canon.PLHomeomorph T.complex T'.complex)
      (c : C(T.complex.stdRealization, T'.complex.stdRealization)),
      (∀ y, (c y : Fin T'.numVertices → ℝ) = g.toFun y) ∧
        (T.toHomeomorph : C(T.complex.stdRealization, W)).Homotopic
          ((T'.toHomeomorph : C(T'.complex.stdRealization, W)).comp c) :=
    TriangulationB.exists_plHomeomorph_homotopic (S T) (S T')
  have hHrel := homotopicRel_preimage_of_eq_empty (u := T.toHomeomorph) hbd hH
  let p : NamedTriangulation W ℕ := ⟨T, Fin.valEmbedding⟩
  let p' : NamedTriangulation W ℕ := ⟨T', Fin.valEmbedding⟩
  set θ : Fin T.numVertices ↪ ℕ := Fin.valEmbedding
  set θ' : Fin T'.numVertices ↪ ℕ := Fin.valEmbedding
  set D := numberDegree (edgeDegree κ T h γ)
  set D' := numberDegree (edgeDegree κ T' h γ')
  have hflat := isFlatOff_of_eq_edgeDegree (P := (∅ : Finset ℕ)) κ θ γ (D := D)
    fun a b _ => numberDegree_some _ a b
  have hflat' := isFlatOff_of_eq_edgeDegree (P := (∅ : Finset ℕ)) κ θ' γ' (D := D')
    fun a b _ => numberDegree_some _ a b
  have hB := isBoundaryVertexSet_empty hbd T
  have hB' := isBoundaryVertexSet_empty hbd T'
  have hfin := p.isFiniteComplex_faces
  have hfin' := p'.isFiniteComplex_faces
  have hspheres := sphereLinks_coned_rename hT hB θ
  have hrel := isRelativeCycle_push_signedTuples hB hε θ
  have hrel' := isRelativeCycle_push_signedTuples hB' hε' θ'
  rw [Finset.image_empty] at hspheres hrel hrel'
  obtain ⟨C, hC, hCb, -⟩ := exists_coneChain hfin hrel
  have hne : ∀ R : TriangulationB W, Nonempty (Fin R.numVertices) := fun R => by
    obtain ⟨i, -⟩ := exists_point_coord_ne_zero (R.toHomeomorph.symm (Classical.arbitrary W))
    exact ⟨i⟩
  have := hne T
  have := hne T'
  have hnot : ∀ {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} (η : Fin n ↪ ℕ) {y : Fin n → ℝ},
      y ∈ Canon.geometricRealization K →
        ¬(Finset.univ.filter (y · ≠ 0)).image η ⊆ (∅ : Finset ℕ) := by
    intro n K η y hy hs
    have h0 : ∀ i, y i = 0 := fun i => by_contra fun hi => Finset.notMem_empty _
      (hs (Finset.mem_image_of_mem η (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)))
    simpa [h0] using (realization_subset_stdSimplex K hy).2
  have hagree : ∀ y ∈ Canon.geometricRealization T.complex,
      (Finset.univ.filter (y · ≠ 0)).image θ ⊆ ∅ ∨
          (Finset.univ.filter (g.toFun y · ≠ 0)).image θ' ⊆ ∅ →
        (Finset.univ.filter (y · ≠ 0)).image θ = (Finset.univ.filter (g.toFun y · ≠ 0)).image θ' :=
    fun y hy hs => (hs.elim (hnot θ hy) (hnot θ' (g.mapsTo hy))).elim
  have hgauge : GaugeAlong (∅ : Finset ℕ) θ θ' g D D' :=
    gaugeAlong_of_homotopicRel κ h θ θ' g hagree hcc hHrel (ρ := id) (r := ContinuousMap.id _)
      (fun s hs => ⟨by rwa [Finset.image_id], fun y hy => by rwa [Finset.image_id]⟩)
      (.refl _) (ρ' := id) (r' := ContinuousMap.id _)
      (fun s hs => ⟨by rwa [Finset.image_id], fun y hy => by rwa [Finset.image_id]⟩)
      (.refl _) γ γ' (fun a ha => (Finset.notMem_empty _ ha).elim)
      (fun a _ ha _ => (Finset.notMem_empty _ ha).elim)
      (fun a b _ => numberDegree_some _ a b) fun a b _ => numberDegree_some _ a b
  obtain ⟨z, χ, χ', q, C', hcar, hzC, hzC', hC', hch⟩ :=
    exists_labelledChain_transport (P := (∅ : Finset ℕ)) (n := 2 + 1) (by omega) θ θ' g hagree
      (fun u hu => (Finset.notMem_empty u hu).elim) (fun u hu => (Finset.notMem_empty u hu).elim)
      (fun b hb => by simp [Finset.subset_empty.1 hb.2]) hspheres hflat hflat'
      (fun a b hab => (Finset.notMem_empty a (hab.2 (Finset.mem_insert_self a _))).elim)
      hgauge hC
  have hface : ∀ {R : TriangulationB W} {η : Fin R.numVertices ↪ ℕ}
      {b : Finset (Fin R.numVertices)}, b.image η ⊆ (∅ : Finset ℕ) →
      ∀ y : R.complex.stdRealization, (y : Fin R.numVertices → ℝ) ∈ closedFace b →
        R.toHomeomorph y ∈ (𝓡∂ (2 + 1)).boundary W := fun {R η b} hb y hy => by
    obtain ⟨i, hi⟩ := exists_point_coord_ne_zero y
    exact (Finset.notMem_empty _ (hb (Finset.mem_image_of_mem η
      (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hy hi)))).elim
  have hinj : Injective (push θ : ((Fin (2 + 1 + 1) → Fin T.numVertices) →₀ ℤ) → _) :=
    Finsupp.mapDomain_injective θ.injective.comp_left
  have hχ : push χ z = signedTuples T ε := hinj (hzC.trans hCb)
  have hχ' : push χ' z = signedTuples T' ε' :=
    push_eq_signedTuples_of_homotopicRel hε hε' hcar.mapDomain_swap (q := g.toFun ∘ q)
      hcar.placed hcar.placed'
      (fun r hr => (hcar.boundary r hr).imp fun b hb => ⟨hface hb.1, hb.2⟩)
      (fun r hr => (hcar.boundary' r hr).imp fun b hb => ⟨hface hb.1, hb.2⟩)
      cc (fun s hs x y hy => by rw [hcc, hy]; exact hcar.linear s hs x) hHrel hχ
  have hnone : {none} ∈ coned (((∅ : Finset ℕ)) : Set ℕ) p.faces :=
    ⟨by simpa using hfin.empty_mem, fun _ => by simp⟩
  have hapex : ∀ {t}, t ∈ apexFaces (coned (((∅ : Finset ℕ)) : Set ℕ) p.faces) → t = ∅ :=
    fun {t} ht => by
      have e : Finset.eraseNone (insert none (t.image some)) = t := by
        ext
        simp
      have ht' := ht.2 (Finset.mem_insert_self _ _)
      rw [e, Finset.coe_empty] at ht'
      exact Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 ht')
  have hout : ∀ y, ¬InFaces (apexFaces (coned (((∅ : Finset ℕ)) : Set ℕ) p.faces)) y :=
    fun y hy => by
      obtain ⟨t, ht, -, -, hsum⟩ := hy
      simp [hapex ht] at hsum
  refine Eq.trans ?_ (Eq.trans (IsChangeInvariant.eq_of_labelledChain hv (p := p) (p' := p')
    hch (isFiniteComplex_coned hfin) hspheres hnone base_coned.symm base_coned.symm
    (isTopCycle_coe hC) hflat (fun y => iff_of_false ((Set.eq_empty_iff_forall_notMem.1 hbd) _)
      (hout _)) (fun y _ hy _ => (hout _ hy).elim)
    (fun i j _ _ _ _ hij => (Finset.ne_empty_of_mem (Finset.mem_insert_self _ _) (hapex hij)).elim)
    hε ?_ hε' ?_) ?_)
  · exact congrArg (v T' ε') (funext fun a => funext fun b => (numberDegree_some _ a b).symm)
  · funext f
    exact (baseChain_apply C f).symm.trans (DFunLike.congr_fun hCb f)
  · funext f
    exact (baseChain_apply C' f).symm.trans (DFunLike.congr_fun (hzC'.symm.trans
      (congrArg (push θ') hχ')) f)
  · exact congrArg (v T ε) (funext fun a => funext fun b => numberDegree_some _ a b)

end DefectTQFT

end
