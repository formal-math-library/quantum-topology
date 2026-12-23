/-
The difference of a smooth structure from the perturbed singular field of a triangulation.
-/
import Canon.Lemmas.EulerStructure.Bijection.ChainsInBalls
import Canon.Lemmas.EulerStructure.Correspondence.Unique
import Canon.Lemmas.Triangulation.CellBarycentre

/-!
# Comparing a vector field with the singular field of a triangulation

The fields of a smooth Euler structure differ from the perturbed singular field of a triangulation
by the Euler chain of the corresponding combinatorial structure, up to short chains at the
barycentres.

## Main results

* `VectorFieldTrace.Differ.of_forall_mem_range`: fields nowhere opposite off an open set whose
  one-cycles bound.
* `SmoothEulerStructure.IsCanonical.exists_eventually_differ`: the comparison.
-/

universe u

open Set Filter Bundle AlgebraicTopology VectorFieldTrace Topology Topology.CWComplex
open scoped Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Fields which are nowhere opposite off an open set whose one-cycles bound differ by the chains of
this set which join their zeros. -/
theorem VectorFieldTrace.Differ.of_forall_mem_range {u u' : ∀ x : M, TangentSpace I x}
    (hu : IsTraceable I u) (hu' : IsTraceable I u') {V : Set M} (hV : IsOpen V)
    (hVc : ∀ c ∈ carriedChains V 1, ((intChains M).d 1 0).hom c = 0 →
      c ∈ LinearMap.range ((intChains M).d 2 1).hom)
    (h : ∀ x ∉ V, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • u' x ≠ 0) {z : (intChains M).X 1}
    (hz : z ∈ carriedChains V 1)
    (hdz : ((intChains M).d 1 0).hom z = zeroChain I u' - zeroChain I u) : Differ u u' z := by
  refine ⟨{(u, u', V)}, finite_singleton _, ?_, fun R c hc => ?_⟩
  · rintro _ rfl
    exact ⟨hu, hu', hV, h⟩
  · obtain ⟨h1, h2, h3⟩ := hc _ (mem_singleton _)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h3
    have h4 : c u - c u' - z = a + (b - z) := by
      rw [← hab]
      abel
    rw [h4]
    refine add_mem ha (hVc (b - z) (Submodule.sub_mem _ hb hz) ?_)
    obtain ⟨a', rfl⟩ := ha
    have h5 := congrArg ((intChains M).d 1 0).hom hab
    have h6 : ((intChains M).d 1 0).hom (((intChains M).d 2 1).hom a') = 0 :=
      congrArg (fun f => f.hom a') ((intChains M).d_comp_d 2 1 0)
    rw [map_add, h6, zero_add, map_sub, h1, h2, sub_sub_sub_cancel_left] at h5
    rw [map_sub, h5, hdz, sub_self]

namespace SmoothEulerStructure

variable [IsManifold I ∞ M] {T : TriangulationB M} [cw : CWComplex (univ : Set M)]
  [fin : CWComplex.Finite (univ : Set M)]

/-- **The difference from the singular field.**  Let `e` correspond to `σ`.  The fields of `σ`
differ from the singular field of the triangulation, perturbed by a small multiple of an outward
field and near its zeros, by an Euler chain of `e` and short chains near the barycentres. -/
theorem IsCanonical.exists_eventually_differ {ℓ : E →L[ℝ] ℝ} (hI : range I = {y | 0 ≤ ℓ y})
    {e : EulerStructure M} {σ : SmoothEulerStructure I M} (h : IsCanonical I T e σ)
    {v w₀ : ∀ x : M, TangentSpace I x} (hvc : Continuous fun x => (⟨x, v x⟩ : TangentBundle I M))
    (hv : T.IsCanonicalFieldOn I v univ)
    (hw₀ : Continuous fun x => (⟨x, w₀ x⟩ : TangentBundle I M))
    (hw₀b : ∀ x ∈ I.boundary M, IsOutward I x (w₀ x)) {O : Set M} (hO : IsOpen O)
    (hvO : ∀ x ∉ O, v x ≠ 0) :
    ∃ ξ : EulerChain M, EulerStructure.mk ξ = e ∧
      (∀ (c : Σ n, cell (univ : Set M) n) (s : Finset (Fin T.numVertices)),
        s ∈ T.complex.faces → closedCell c.1 c.2 = T.simplex s → T.IsBarycentre s (ξ.point c)) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ w : ∀ x : M, TangentSpace I x, IsTraceable I w ∧
        (∀ x ∉ O, w x = v x + η • w₀ x) ∧ ∃ q ∈ carriedChains O 1,
          ((intChains M).d 1 0).hom q = zeroChain I w - ((intChains M).d 1 0).hom ξ.chain ∧
          ∀ (u : ∀ x : M, TangentSpace I x) (hu : IsRelativeVectorField I u), mk u hu = σ →
            Differ u w (ξ.chain + q) := by
  have : CompactSpace T.complex.stdRealization := inferInstance
  have : CompactSpace M := T.toHomeomorph.compactSpace
  have : T2Space M := T.toHomeomorph.t2Space
  obtain ⟨hT, hcell, hface, ξ, rfl, hξ, B, hB, ⟨ζ, hζ⟩, u, v', hu, rfl, hv', hne⟩ := h
  have hc : ξ.chain ∈ carriedChains B 1 := ⟨ζ, hζ⟩
  refine ⟨ξ, rfl, hξ, ?_⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · rw [eq_empty_of_isEmpty B, carriedChains_empty, Submodule.mem_bot] at hc
    refine .of_forall fun η => ⟨u, .of_isRelativeVectorField hu, fun x => isEmptyElim x, 0,
      zero_mem _, ?_, fun u' _ _ => ?_⟩
    · rw [hc, map_zero, zeroChain_eq_zero hu.2.1, sub_zero]
    · rw [hc, add_zero, show u' = u from funext fun x => isEmptyElim x]
      exact .refl u
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompact_manifold M I
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  have hseg : ∀ x ∈ Bᶜ, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • v x ≠ 0 := fun x hx => by
    rw [← not_sameRay_neg_iff, ← hT.apply_eq_of_isCanonicalFieldOn hv'
      (fun s hs g hg y hy _ => hv s hs g hg y hy trivial) hx]
    exact hne x hx
  -- the barycentres
  have hb : ∀ s, ∃ x, s ∈ T.complex.faces → T.IsBarycentre s x := fun s => by
    by_cases hs : s ∈ T.complex.faces
    · exact ⟨_, fun _ => ⟨T.barycentreCoord s hs, fun _ => rfl, rfl⟩⟩
    · exact ⟨Classical.arbitrary M, fun h => (hs h).elim⟩
  choose b hb using hb
  have hBo : IsOpen B := EulerVect.isOpen_of_balls hB
  have hbO : ∀ s ∈ T.complex.faces, B ∩ O ∈ 𝓝 (b s) := fun s hs => by
    have h0 := hT.eq_zero_of_isBarycentre hv (hb s hs)
    refine (hBo.inter hO).mem_nhds ⟨?_, ?_⟩ <;> by_contra h
    · exact hseg _ h 1 (by simp) (by simp [h0])
    · exact hvO _ h h0
  filter_upwards [exists_isTraceable_singular hT hI hvc hv hw₀ hw₀b hb hbO,
    (eventually_segment_ne_zero hu.1 hvc hw₀ hBo.isClosed_compl.isCompact hseg).filter_mono
      nhdsWithin_le_nhds] with η ⟨w, _, hw, hwv, _, _, q, hq, hdq⟩ hη
  have hq' := carriedChains_mono (iUnion₂_subset fun _ _ => subset_rfl) hq
  have hdq' : ((intChains M).d 1 0).hom q = zeroChain I w - ((intChains M).d 1 0).hom ξ.chain := by
    rw [hdq, d_chain_eq_finsum_faces hcell hface hξ hb]
  refine ⟨w, hw, fun x hx => hwv x fun s _ h => hx h.2, q,
    carriedChains_mono inter_subset_right hq', hdq', fun u' hu' h => ?_⟩
  have h1 := Differ.trans (tied_of_homologous hu' hu (Quotient.exact h))
    (Differ.of_forall_mem_range (.of_isRelativeVectorField hu) hw hBo
      (fun c hc => mem_range_of_mem_carriedChains_of_balls hB hc) (fun x hx t ht => ?_)
        (add_mem hc (carriedChains_mono inter_subset_left hq')) ?_)
  · rwa [zero_add] at h1
  · rw [hwv x fun s _ h => hx h.1]
    exact hη (x, t) ⟨hx, ht⟩
  · rw [map_add, hdq', add_sub_cancel, zeroChain_eq_zero hu.2.1, sub_zero]

end SmoothEulerStructure
