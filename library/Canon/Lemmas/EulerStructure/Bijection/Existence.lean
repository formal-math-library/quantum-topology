/-
Every combinatorial Euler structure corresponds to a smooth one.
-/
import Canon.Lemmas.ComplementaryLemmas.EulerStructure.Points
import Canon.Lemmas.EulerStructure.Bijection.Barycentres
import Canon.Lemmas.EulerStructure.Bijection.ChainsInBalls
import Canon.Lemmas.EulerStructure.Bijection.Realise
import Canon.Lemmas.EulerStructure.Correspondence.MoveChain
import Canon.Lemmas.EulerStructure.Correspondence.Unique

/-!
# The smooth structure of a combinatorial Euler structure

On a compact manifold of dimension at least two, possibly with boundary, every combinatorial Euler
structure of a `C¹` triangulation corresponds to a smooth Euler structure.  An Euler chain whose
points are the barycentres is moved into balls by a homeomorphism; outside the balls the singular
field is perturbed to an outward field without zeros, and inside the balls its zeros are removed.

## Main results

* `SmoothEulerStructure.exists_isCanonical`: the smooth structure.
-/

universe u

open Set Filter Bundle AlgebraicTopology SmoothEulerStructure Module Topology Topology.CWComplex
open scoped Manifold ContDiff

noncomputable section

namespace SmoothEulerStructure

open VectorFieldTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I ∞ M]
  {T : TriangulationB M}

/-- **The field.**  Let the barycentres be the boundary of a chain in balls.  Then there is a
relative vector field which is nowhere opposite to the singular field off the balls. -/
theorem exists_isRelativeVectorField_of_balls [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
    (hE : 1 < finrank ℝ E) {ℓ : E →L[ℝ] ℝ} (hI : range I = {y | 0 ≤ ℓ y}) (hT : T.IsOfClass I 1)
    {v : ∀ x : M, TangentSpace I x} (hvc : Continuous fun x => (⟨x, v x⟩ : TangentBundle I M))
    (hv : T.IsCanonicalFieldOn I v univ) {b : Finset (Fin T.numVertices) → M}
    (hb : ∀ s ∈ T.complex.faces, T.IsBarycentre s (b s)) {B : Set M}
    (hB : ∀ x : M, ∃ φ : Metric.closedBall (0 : E) 1 → M, IsEmbedding φ ∧
      B ∩ connectedComponent x = interior (range φ))
    (hbB : ∀ s ∈ T.complex.faces, b s ∈ B) {c : (intChains M).X 1}
    (hc : ((intChains M).d 1 0).hom c =
      ∑ᶠ s ∈ T.complex.faces, (-1 : ℤ) ^ (s.card + 1) • pointChain (b s)) :
    ∃ u : ∀ x : M, TangentSpace I x, IsRelativeVectorField I u ∧
      ∀ x ∉ B, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • v x ≠ 0 := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  have hBo := EulerVect.isOpen_of_balls hB
  have hseg : ∀ x ∈ Bᶜ, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • v x + t • v x ≠ 0 := fun x hx t _ h => by
    rw [← add_smul, sub_add_cancel, one_smul] at h
    obtain ⟨s, hs, hsx⟩ := hT.exists_isBarycentre_of_eq_zero hv h
    exact hx ((hb s hs).point_eq hsx ▸ hbB s hs)
  -- a perturbation of the singular field, made smooth
  obtain ⟨w₀, hw₀, hw₀b⟩ := exists_contMDiff_isOutward I M
  obtain ⟨η, ⟨w, p, hw, hwv, hp, hwp, q, -, hdq⟩, hη⟩ :=
    ((exists_isTraceable_singular hT hI hvc hv hw₀.continuous hw₀b hb (O := fun _ => B)
      fun s hs => hBo.mem_nhds (hbB s hs)).and ((eventually_segment_ne_zero hvc hvc hw₀.continuous
        hBo.isClosed_compl.isCompact hseg).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨g, hg, hgb, hgw, hwg, hgv⟩ := exists_regular_model hw (ι := Unit) (g := fun _ => v)
    (fun _ => hvc) (A := fun _ => Bᶜ) (fun _ => hBo.isClosed_compl) fun _ x hx t ht => by
      rw [hwv x fun _ _ => hx]
      exact hη (x, t) ⟨hx, ht⟩
  have hzero : zeroChain I g = zeroChain I w := finsum_congr fun x => by
    by_cases hx : w x = 0
    · rw [index_congr (hwg x hx)]
    · rw [index_eq_zero hx, index_eq_zero fun h => hx (hgw x h)]
  have hgB : Function.support (index I g) ⊆ {x | g x = 0} := fun x hx =>
    by_contra fun h => hx (index_eq_zero h)
  have hgB' : {x | g x = 0} ⊆ B ∩ I.interior M := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := hwp x (hgw x hx)
    exact ⟨(hp s hs).1, hg.isInteriorPoint _ hx⟩
  -- the zeros bound in the interior of the balls
  obtain ⟨a, ha, hda⟩ := exists_mem_carriedChains_d_eq (V := B ∩ I.interior M)
    (fun x _ => EulerVect.isPathConnected_inter_interior_of_balls I hB x)
    (hg.finite_zeros.subset hgB) (hgB.trans hgB') (c := c + q) (by
      rw [map_add, hc, hdq, add_sub_cancel, ← hzero]
      rfl)
  rw [map_add, hc, hdq, add_sub_cancel, ← hzero] at hda
  obtain ⟨K, hKB, hK, haK⟩ := exists_isCompact_mem_carriedChains ha
  obtain ⟨O, hO, hKO, hOB, hOc⟩ := exists_open_between_and_isCompact_closure hK
    (hBo.inter (ModelWithCorners.isOpen_interior (I := I) one_ne_zero)) hKB
  obtain ⟨u, hu, hu0, ⟨L, hLO, -, hug⟩, -⟩ := exists_regularOff_hasTrace hE hOc
    (hOB.trans inter_subset_right) (w₀ := g) (g := g) ⟨hg, fun _ _ => rfl⟩ hO subset_closure
    (carriedChains_mono hKO haK) hda
  have hLB : L ⊆ B ∩ I.interior M := hLO.trans (subset_closure.trans hOB)
  refine ⟨u, ⟨hu.1.contMDiff.continuous, hu0, fun x hx => ?_⟩, fun x hx t ht => ?_⟩
  · rw [hug x fun h => (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hLB h).2 hx]
    exact hgb x hx
  · rw [hug x fun h => hx (hLB h).1, add_comm]
    simpa using hgv () x hx (1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩

/-- **Every combinatorial Euler structure corresponds to a smooth one**, on a compact manifold of
dimension at least two, possibly with boundary. -/
theorem exists_isCanonical [cw : CWComplex (univ : Set M)] [fin : CWComplex.Finite (univ : Set M)]
    (hE : 1 < finrank ℝ E) {ℓ : E →L[ℝ] ℝ} (hI : range I = {y | 0 ≤ ℓ y}) (hT : T.IsOfClass I 1)
    (hcell : ∀ n (i : cell (univ : Set M) n), ∃ s ∈ T.complex.faces,
      s.card = n.succ ∧ closedCell n i = T.simplex s)
    (hface : ∀ s ∈ T.complex.faces, ∃ (n : ℕ) (i : cell (univ : Set M) n),
      s.card = n.succ ∧ closedCell n i = T.simplex s) (e : EulerStructure M) :
    ∃ σ : SmoothEulerStructure I M, IsCanonical I T e σ := by
  have : CompactSpace T.complex.stdRealization := inferInstance
  have : CompactSpace M := T.toHomeomorph.compactSpace
  have : T2Space M := T.toHomeomorph.t2Space
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  -- an Euler chain whose points are the barycentres
  obtain ⟨p, hpo, hp⟩ := TriangulationB.exists_forall_isBarycentre hcell
  obtain ⟨ξ, rfl, hξp⟩ := ComplementaryLemmas.exists_mk_eq_and_point_eq e p hpo
  have hξ : ∀ (c : Σ n, cell (univ : Set M) n) (s : Finset (Fin T.numVertices)),
      s ∈ T.complex.faces → closedCell c.1 c.2 = T.simplex s → T.IsBarycentre s (ξ.point c) :=
    hξp ▸ hp
  -- the boundary of the chain
  let m : M → ℤ := Function.extend ξ.point (fun c => (-1) ^ c.1) 0
  have hmp : ∀ c, m (ξ.point c) = (-1) ^ c.1 := fun c => ξ.point_injective.extend_apply _ _ c
  have hm0 : Function.support m ⊆ range ξ.point := fun x hx => by
    by_contra h
    exact hx (Function.extend_apply' _ _ _ h)
  have : _root_.Finite (Σ n, cell (univ : Set M) n) := RelCWComplex.finite_cells_of_finite
  have hm : (Function.support m).Finite := (finite_range ξ.point).subset hm0
  have hdξ : ((intChains M).d 1 0).hom ξ.chain = ∑ᶠ x, m x • pointChain x := by
    rw [ξ.d_chain, signedCellSum_eq_finsum, ← finsum_mem_univ (fun x => m x • pointChain x),
      ← finsum_mem_inter_support_eq' _ (range ξ.point) univ fun x hx =>
        ⟨fun _ => mem_univ x, fun _ => hm0 fun h => hx (by simp [h])⟩,
      finsum_mem_range ξ.point_injective]
    exact finsum_congr fun c => by rw [hmp]
  -- the balls, and a chain in the balls with the same boundary
  obtain ⟨B₀, hξB₀, hB₀⟩ := EulerVect.exists_balls I hE (finite_range ξ.point)
  obtain ⟨a, ha, hda⟩ := exists_mem_carriedChains_d_eq
    (fun x _ => EulerVect.isPathConnected_of_balls I hB₀ x) hm (hm0.trans hξB₀) hdξ
  -- this chain is moved into the class of the Euler chain
  obtain ⟨k, hk, hka⟩ := EulerVect.exists_homeomorph_mapChains_sub_mem I hE hm (c' := ξ.chain)
    (hda.trans hdξ) hda.symm fun x => by
      obtain ⟨s, hs, b, hb, hbx, hbi⟩ := hT.exists_isBarycentre_mem_interior hI x
      obtain ⟨n, i, -, hi⟩ := hface s hs
      refine ⟨b, hbx, hbi, ?_⟩
      rw [← (hξ ⟨n, i⟩ s hs hi).point_eq hb, hmp, ← mul_pow]
      simp
  have hkp : ∀ c, k (ξ.point c) = ξ.point c := fun c => hk _ (by
    rw [hmp]
    exact pow_ne_zero _ (by norm_num))
  have hB : ∀ x : M, ∃ φ : Metric.closedBall (0 : E) 1 → M, IsEmbedding φ ∧
      k '' B₀ ∩ connectedComponent x = interior (range φ) := fun x => by
    obtain ⟨φ, hφ, hφB⟩ := hB₀ (k.symm x)
    have h1 := k.image_connectedComponentIn (mem_univ (k.symm x))
    rw [image_univ, k.surjective.range_eq, connectedComponentIn_univ, connectedComponentIn_univ,
      k.apply_symm_apply] at h1
    exact ⟨k ∘ φ, k.isEmbedding.comp hφ, by
      rw [range_comp, ← k.image_interior, ← hφB, image_inter k.injective, h1]⟩
  let ξ₁ : EulerChain M :=
    { chain := mapChains ⟨k, k.continuous⟩ 1 a
      point := ξ.point
      point_mem := ξ.point_mem
      d_chain := by
        obtain ⟨w, hw⟩ := hka
        rw [← ξ.d_chain, ← sub_eq_zero, ← map_sub, ← hw]
        exact congrArg (fun f => f.hom w) ((intChains M).d_comp_d 2 1 0) }
  have hξ₁ : EulerStructure.mk ξ₁ = .mk ξ :=
    Quot.sound (EulerChain.isQuotient_zero_of_sub_mem_range rfl hka)
  obtain ⟨ζ, hζ⟩ := mapChains_mem_carriedChains (f := ⟨k, k.continuous⟩) (mapsTo_image k B₀) ha
  obtain ⟨v, hvc, hv⟩ := hT.exists_continuous_isCanonicalFieldOn
  obtain ⟨u, hu, huv⟩ : ∃ u : ∀ x : M, TangentSpace I x, IsRelativeVectorField I u ∧
      ∀ x ∉ k '' B₀, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • v x ≠ 0 := by
    rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
    · exact ⟨v, ⟨hvc, fun x => hM.elim x, fun x => hM.elim x⟩, fun x => hM.elim x⟩
    · have hb : ∀ s, ∃ x, s ∈ T.complex.faces → T.IsBarycentre s x := fun s => by
        by_cases hs : s ∈ T.complex.faces
        · obtain ⟨n, i, -, hi⟩ := hface s hs
          exact ⟨_, fun _ => hp ⟨n, i⟩ s hs hi⟩
        · exact ⟨x₀, fun h => (hs h).elim⟩
      choose b hb using hb
      refine exists_isRelativeVectorField_of_balls hE hI hT hvc hv hb hB (fun s hs => ?_)
        (d_chain_eq_finsum_faces hcell hface (ξ := ξ₁) hξ hb)
      obtain ⟨n, i, -, hi⟩ := hface s hs
      rw [(hb s hs).point_eq (hξ ⟨n, i⟩ s hs hi)]
      exact ⟨_, hξB₀ ⟨_, rfl⟩, hkp _⟩
  exact ⟨mk u hu, hT, hcell, hface, ξ₁, hξ₁, hξ, k '' B₀, hB, ⟨ζ, hζ⟩, u, v, hu, rfl,
    fun s hs g hg y hy _ => hv s hs g hg y hy trivial, fun x hx => not_sameRay_neg_iff.2 (huv x hx)⟩

end SmoothEulerStructure
