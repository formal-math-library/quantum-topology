/-
The combinatorial Euler structure which corresponds to a smooth Euler structure is unique.
-/
import Canon.Lemmas.EulerStructure.CanonicalBall
import Canon.Lemmas.EulerStructure.Correspondence.Balls
import Canon.Lemmas.EulerStructure.Correspondence.HomologousTrace
import Canon.Lemmas.EulerStructure.Correspondence.SingularTrace

/-!
# The canonical correspondence is a function of the smooth structure

On a compact manifold with boundary, two combinatorial Euler structures which correspond to smooth
ones have the same difference as the latter: the Euler chains, which lie in balls, differ by
boundaries from the chains traced by the zeros of vector fields.  So two combinatorial Euler
structures which correspond to the same smooth one are equal.

## Main results

* `SmoothEulerStructure.IsCanonical.exists_differ`: the difference.
* `SmoothEulerStructure.IsCanonical.eq_left`: the uniqueness.
-/

universe u

open Set Filter Bundle AlgebraicTopology VectorFieldTrace Topology Topology.CWComplex
open scoped Manifold ContDiff

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Fields which are nowhere opposite over a compact set remain so under small perturbations. -/
theorem eventually_segment_ne_zero {u v w : ∀ x : M, TangentSpace I x}
    (hu : Continuous fun x => (⟨x, u x⟩ : TangentBundle I M))
    (hv : Continuous fun x => (⟨x, v x⟩ : TangentBundle I M))
    (hw : Continuous fun x => (⟨x, w x⟩ : TangentBundle I M)) {A : Set M} (hA : IsCompact A)
    (h : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • v x ≠ 0) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ z ∈ A ×ˢ Icc (0 : ℝ) 1,
      (1 - z.2) • u z.1 + z.2 • (v z.1 + η • w z.1) ≠ 0 := by
  refine (hA.prod isCompact_Icc).eventually_forall_of_forall_eventually fun z hz => ?_
  have hvw : Continuous fun z : ℝ × M × ℝ =>
      (⟨z.2.1, v z.2.1 + z.1 • w z.2.1⟩ : TangentBundle I M) := by
    have := Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × M × ℝ => z.2.1)
      (hv.comp (f := fun z : ℝ × M × ℝ => z.2.1) (by fun_prop))
      (hw.comp (f := fun z : ℝ × M × ℝ => z.2.1) (by fun_prop))
      (continuous_const (y := (1 : ℝ))) continuous_fst
    simpa using this
  have h1 : IsOpen {z : ℝ × M × ℝ |
      (1 - z.2.2) • u z.2.1 + z.2.2 • (v z.2.1 + z.1 • w z.2.1) ≠ 0} :=
    Manifold.isOpen_setOf_tangent_ne_zero (p := fun z : ℝ × M × ℝ => z.2.1)
      (Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × M × ℝ => z.2.1)
        (hu.comp (f := fun z : ℝ × M × ℝ => z.2.1) (by fun_prop)) hvw (by fun_prop) (by fun_prop))
  exact h1.mem_nhds (by simpa using h z.1 hz.1 z.2 hz.2)

variable [IsManifold I ∞ M] {T : TriangulationB M} [cw : CWComplex (univ : Set M)]
  [fin : CWComplex.Finite (univ : Set M)]

/-- **The difference of two smooth Euler structures** which correspond to combinatorial ones is the
difference of the Euler chains at the barycentres. -/
theorem IsCanonical.exists_differ {ℓ : E →L[ℝ] ℝ} (hI : range I = {y | 0 ≤ ℓ y})
    {e₁ e₂ : EulerStructure M} {σ₁ σ₂ : SmoothEulerStructure I M} (h₁ : IsCanonical I T e₁ σ₁)
    (h₂ : IsCanonical I T e₂ σ₂) : ∃ ξ₁ ξ₂ : EulerChain M, EulerStructure.mk ξ₁ = e₁ ∧
      EulerStructure.mk ξ₂ = e₂ ∧ ξ₁.point = ξ₂.point ∧
      ∀ (u₁ u₂ : ∀ x : M, TangentSpace I x) (hu₁ : IsRelativeVectorField I u₁)
        (hu₂ : IsRelativeVectorField I u₂), mk u₁ hu₁ = σ₁ → mk u₂ hu₂ = σ₂ →
          Differ u₁ u₂ (ξ₁.chain - ξ₂.chain) := by
  have : CompactSpace T.complex.stdRealization := inferInstance
  have : CompactSpace M := T.toHomeomorph.compactSpace
  have : T2Space M := T.toHomeomorph.t2Space
  obtain ⟨hT, hcell, hface, ξ₁, rfl, hξ₁, B₁, hB₁, ⟨ζ₁, hζ₁⟩, u₁, v₁, hu₁, rfl, hv₁, hne₁⟩ := h₁
  obtain ⟨-, -, -, ξ₂, rfl, hξ₂, B₂, hB₂, ⟨ζ₂, hζ₂⟩, u₂, v₂, hu₂, rfl, hv₂, hne₂⟩ := h₂
  have hc₁ : ξ₁.chain ∈ carriedChains B₁ 1 := ⟨ζ₁, hζ₁⟩
  have hc₂ : ξ₂.chain ∈ carriedChains B₂ 1 := ⟨ζ₂, hζ₂⟩
  have hpt : ξ₁.point = ξ₂.point := by
    funext c
    obtain ⟨s, hs, -, hc⟩ := hcell c.1 c.2
    exact (hξ₁ c s hs hc).point_eq (hξ₂ c s hs hc)
  refine ⟨ξ₁, ξ₂, rfl, rfl, hpt, fun u₁' u₂' hu₁' hu₂' h₁ h₂ => ?_⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · rw [eq_empty_of_isEmpty B₁, carriedChains_empty, Submodule.mem_bot] at hc₁
    rw [eq_empty_of_isEmpty B₂, carriedChains_empty, Submodule.mem_bot] at hc₂
    rw [hc₁, hc₂, sub_zero, show u₁' = u₂' from funext fun x => isEmptyElim x]
    exact .refl u₂'
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompact_manifold M I
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  have ht₁ : Tied u₁' u₁ := tied_of_homologous hu₁' hu₁ (Quotient.exact h₁)
  have ht₂ : Tied u₂ u₂' := tied_of_homologous hu₂ hu₂' (Quotient.exact h₂.symm)
  suffices h : Differ u₁ u₂ (ξ₁.chain - ξ₂.chain) by
    have := Differ.trans ht₁ (h.trans ht₂)
    rwa [zero_add, add_zero] at this
  -- the barycentres
  have hb : ∀ s, ∃ x, s ∈ T.complex.faces → T.IsBarycentre s x := fun s => by
    by_cases hs : s ∈ T.complex.faces
    · obtain ⟨n, i, -, hi⟩ := hface s hs
      exact ⟨_, fun _ => hξ₁ ⟨n, i⟩ s hs hi⟩
    · exact ⟨Classical.arbitrary M, fun h => (hs h).elim⟩
  choose b hb using hb
  have hd₁ := d_chain_eq_finsum_faces hcell hface hξ₁ hb
  have hd₂ := d_chain_eq_finsum_faces hcell hface hξ₂ hb
  obtain ⟨v, hvc, hv⟩ := hT.exists_continuous_isCanonicalFieldOn
  -- the balls
  have hBo : ∀ {B : Set M}, (∀ x : M, ∃ φ : Metric.closedBall (0 : E) 1 → M, IsEmbedding φ ∧
      B ∩ connectedComponent x = interior (range φ)) → IsOpen B := fun {B} hB => by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨φ, -, hφ⟩ := hB x
    have h1 : IsOpen (B ∩ connectedComponent x) := hφ ▸ isOpen_interior
    exact mem_of_superset (h1.mem_nhds ⟨hx, mem_connectedComponent⟩) inter_subset_left
  have hseg : ∀ {B : Set M} {u v' : ∀ x : M, TangentSpace I x}, T.IsCanonicalFieldOn I v' Bᶜ →
      (∀ x ∉ B, ¬ SameRay ℝ (u x) (-v' x)) →
      ∀ x ∈ Bᶜ, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • v x ≠ 0 := fun {B u v'} hv' hne x hx => by
    rw [← not_sameRay_neg_iff, ← hT.apply_eq_of_isCanonicalFieldOn hv'
      (fun s hs g hg y hy _ => hv s hs g hg y hy trivial) hx]
    exact hne x hx
  have hseg₁ := hseg hv₁ hne₁
  have hseg₂ := hseg hv₂ hne₂
  have hbB : ∀ s ∈ T.complex.faces, B₁ ∩ B₂ ∈ 𝓝 (b s) := fun s hs => by
    have h0 := hT.eq_zero_of_isBarycentre hv (hb s hs)
    refine ((hBo hB₁).inter (hBo hB₂)).mem_nhds ⟨?_, ?_⟩ <;> by_contra h
    · exact hseg₁ _ h 1 (by simp) (by simp [h0])
    · exact hseg₂ _ h 1 (by simp) (by simp [h0])
  -- a perturbation of the singular field
  obtain ⟨w₀, hw₀, hw₀b⟩ := exists_contMDiff_isOutward I M
  obtain ⟨η, ⟨⟨w, -, hw, hwv, -, -, q, hq, hdq⟩, hη₁⟩, hη₂⟩ :=
    (((exists_isTraceable_singular hT hI hvc hv hw₀.continuous hw₀b hb hbB).and
      ((eventually_segment_ne_zero hu₁.1 hvc hw₀.continuous
        (hBo hB₁).isClosed_compl.isCompact hseg₁).filter_mono nhdsWithin_le_nhds)).and
          ((eventually_segment_ne_zero hu₂.1 hvc hw₀.continuous
            (hBo hB₂).isClosed_compl.isCompact hseg₂).filter_mono nhdsWithin_le_nhds)).exists
  have hq' := carriedChains_mono (iUnion₂_subset fun _ _ => subset_rfl) hq
  -- the traces
  refine ⟨{(u₁, w, B₁), (u₂, w, B₂)}, by simp, ?_, fun R c hc => ?_⟩
  · rintro p (rfl | rfl)
    · refine ⟨.of_isRelativeVectorField hu₁, hw, hBo hB₁, fun x hx t ht => ?_⟩
      simp only [hwv x fun s _ h => hx h.1]
      exact hη₁ (x, t) ⟨hx, ht⟩
    · refine ⟨.of_isRelativeVectorField hu₂, hw, hBo hB₂, fun x hx t ht => ?_⟩
      simp only [hwv x fun s _ h => hx h.2]
      exact hη₂ (x, t) ⟨hx, ht⟩
  have key : ∀ (ξ : EulerChain M) (B : Set M) (u : ∀ x : M, TangentSpace I x),
      (∀ x : M, ∃ φ : Metric.closedBall (0 : E) 1 → M, IsEmbedding φ ∧
        B ∩ connectedComponent x = interior (range φ)) → IsRelativeVectorField I u →
      (u, w, B) ∈ ({(u₁, w, B₁), (u₂, w, B₂)} : Set _) → ξ.chain ∈ carriedChains B 1 →
      q ∈ carriedChains B 1 →
      ((intChains M).d 1 0).hom ξ.chain =
          ∑ᶠ s ∈ T.complex.faces, (-1 : ℤ) ^ (s.card + 1) • pointChain (b s) →
        ξ.chain + q - (c u - c w) ∈ LinearMap.range ((intChains M).d 2 1).hom := by
    intro ξ B u hB hu hQu hξB hqB hdξ
    obtain ⟨h1, h2, h3⟩ := hc _ hQu
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h3
    have hda : ((intChains M).d 1 0).hom a = 0 := by
      obtain ⟨a', rfl⟩ := ha
      exact congrArg (fun f => f.hom a') ((intChains M).d_comp_d 2 1 0)
    have hdb : ((intChains M).d 1 0).hom b = zeroChain I w := by
      have h4 := congrArg ((intChains M).d 1 0).hom hab
      rw [map_add, hda, zero_add, map_sub, h1, h2, zeroChain_eq_zero hu.2.1, sub_zero,
        sub_sub_cancel] at h4
      exact h4
    have h5 := mem_range_of_mem_carriedChains_of_balls hB (sub_mem (add_mem hξB hqB) hb) (by
      rw [map_sub, map_add, hdξ, hdq, hdb]
      abel)
    have h6 := sub_mem h5 ha
    have h7 : ξ.chain + q - b - a = ξ.chain + q - (c u - c w) := by
      rw [← hab]
      abel
    rwa [h7] at h6
  have h₁ := key ξ₁ B₁ u₁ hB₁ hu₁ (Or.inl rfl) hc₁ (carriedChains_mono inter_subset_left hq') hd₁
  have h₂ := key ξ₂ B₂ u₂ hB₂ hu₂ (Or.inr rfl) hc₂ (carriedChains_mono inter_subset_right hq') hd₂
  have h3 := sub_mem h₂ h₁
  have h4 : ξ₂.chain + q - (c u₂ - c w) - (ξ₁.chain + q - (c u₁ - c w)) =
      c u₁ - c u₂ - (ξ₁.chain - ξ₂.chain) := by abel
  rwa [h4] at h3

/-- **A smooth Euler structure corresponds to at most one combinatorial Euler structure.** -/
theorem IsCanonical.eq_left {ℓ : E →L[ℝ] ℝ} (hI : range I = {y | 0 ≤ ℓ y})
    {e₁ e₂ : EulerStructure M} {σ : SmoothEulerStructure I M} (h₁ : IsCanonical I T e₁ σ)
    (h₂ : IsCanonical I T e₂ σ) : e₁ = e₂ := by
  have : CompactSpace T.complex.stdRealization := inferInstance
  have : CompactSpace M := T.toHomeomorph.compactSpace
  have : T2Space M := T.toHomeomorph.t2Space
  obtain ⟨ξ₁, ξ₂, rfl, rfl, hpt, h⟩ := h₁.exists_differ hI h₂
  rcases isEmpty_or_nonempty M with hM | hM
  · have h0 : (LinearMap.id : (intChains M).X 1 →ₗ[ℤ] (intChains M).X 1) = 0 :=
      simplexChain_linearMap_ext fun s => isEmptyElim (s (stdSimplex.vertex 0))
    rw [EulerChain.eq_of_chain_eq ((LinearMap.congr_fun h0 ξ₁.chain).trans
      (LinearMap.congr_fun h0 ξ₂.chain).symm)]
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompact_manifold M I
  induction σ using Quotient.inductionOn with
  | h u =>
    refine Quot.sound (EulerChain.isQuotient_zero_of_sub_mem_range hpt ?_)
    have h1 := (h u.1 u.1 u.2 u.2 rfl rfl).sub_mem (.refl u.1)
    rwa [sub_zero] at h1

end SmoothEulerStructure
