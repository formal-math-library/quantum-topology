/-
The square of the differential of minus knot Floer homology.
-/
import Canon.KnotFloer.TorsionCobordism.Proofs.MinusComparison

/-!
# The complex `CFK⁻` is a complex

The complex `CF⁻` over `F₂[v]` of the three-sphere, which counts the disks with the power `v^{n_z}`,
is filtered by `w`, and the differential of `CFK⁻` is the part of its differential that keeps the
levels.  So its square vanishes when that of the differential of `CF⁻` does.

## Main results

* `RefinedNotions.KnotFloer.holdsForGenericPath_differential_comp_self`: the square vanishes for every
  diagram of a knot, complex structure and triple, at a generic path.
-/

open HeegaardFloer FloerAnalysis MixedLemmas.KnotFloer

open scoped Manifold ContDiff

namespace RefinedNotions.KnotFloer

/-- The part of a differential that keeps the levels is a differential. -/
theorem comp_self_eq_zero_of_isGradedPart {I A : Type*} [AddCommGroup A] {M M' : I → AddSubgroup A}
    {d d₀ : A →+ A} {p : A →+ (I →₀ A)} (hp : IsGradedPart M M' d d₀ p) (hd : ∀ a, d (d a) = 0)
    (hM' : ∀ i, ∀ a ∈ M' i, d a ∈ M' i) (a : A) : d₀ (d₀ a) = 0 := by
  rw [← hp.sum_eq a, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : d₀ (p a i) ∈ M i := hp.part_map a i ▸ hp.part_mem _ _
  have h2 := hM' i _ (hp.map_sub_map_mem i _ (hp.part_mem a i))
  rw [map_sub, hd, zero_sub] at h2
  have h3 := neg_mem (add_mem h2 (hp.map_sub_map_mem i _ h1))
  have h4 := hp.part_eq_zero i (d₀ (d₀ (p a i))) (by simpa using h3)
  rwa [hp.part_map, hp.part_map, hp.part_part, Finsupp.single_eq_same] at h4

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S}

/-- The square of the differential of `CFK⁻` vanishes if the differential of `CF⁻` keeps the
filtration and its square vanishes. -/
theorem differential_comp_self
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    [Finite ↥(torus a ∩ torus b)] {M : ↥(torus a ∩ torus b) → ℤ}
    {A : ↥(torus a ∩ torus b) → Fin 1 → ℚ}
    (h : IsGrading a b (fun _ : Fin 1 => z) (fun _ : Fin 1 => w) J id M A)
    (hw : w ∈ offCurves a b)
    (hle : ∀ s, ∀ c ∈ alexanderLevel id A s,
      minusDifferential a b (fun _ : Fin 1 => z) J c ∈ alexanderLevel id A s)
    (hdd : minusDifferential a b (fun _ : Fin 1 => z) J ∘ₗ
      minusDifferential a b (fun _ : Fin 1 => z) J = 0) :
    IsMinusHomology.differential a b w z J ∘ₗ IsMinusHomology.differential a b w z J = 0 :=
  LinearMap.ext fun c => comp_self_eq_zero_of_isGradedPart (isGradedPart_minusDifferential h hw hle)
    (fun c => LinearMap.congr_fun hdd c) (fun s c hc => by
      obtain ⟨t, hts, hc⟩ := mem_monomialSpan_lt_iff.1 hc
      exact mem_monomialSpan_lt_iff.2 ⟨t, hts, (mem_alexanderLevel_iff t _).1
        (hle _ _ ((mem_alexanderLevel_iff t c).2 hc))⟩) c

/-- **The square of the differential of `CFK⁻` vanishes** for every Heegaard diagram of a knot with
two basepoints, complex structure and triple, at a generic path. -/
theorem holdsForGenericPath_differential_comp_self {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : _root_.KnotFloer.IsUpsilon.IsData a b z w B V η K) :
    HoldsForGenericPath h.2.2.2 fun J =>
      IsMinusHomology.differential a b w z J ∘ₗ IsMinusHomology.differential a b w z J = 0 := by
  classical
  have : CompactSpace S := h.compactSpace
  obtain ⟨n, G, c, hG⟩ := _root_.KnotFloer.exists_presentsAt K
  obtain ⟨f, hf⟩ := (_root_.KnotFloer.isUpsilon_agreement K G c hG.presents).1
  have hgen := hf.2 S _ _ _ _ d a b z w B V η h
  obtain ⟨hdiag, hB, hV, hT⟩ := h
  obtain ⟨H₁, H₂, α, β, ι, hknot, hc, ha, hb⟩ := hdiag
  obtain ⟨la, lb, -, hl, -⟩ := PointedDiagram.exists_lifts_of_isComplex hc
  have hι := hc.complexStructure.isEmbedding.injective
  obtain rfl : a = Set.range ∘ la := funext fun k => by
    rw [ha, show α k = ι ∘ la k from funext fun u => ((hl k u).1).symm, Set.range_comp,
      Set.preimage_image_eq _ hι]
    rfl
  obtain rfl : b = Set.range ∘ lb := funext fun k => by
    rw [hb, show β k = ι ∘ lb k from funext fun u => ((hl k u).2).symm, Set.range_comp,
      Set.preimage_image_eq _ hι]
    rfl
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- no circles: one generator
    have hsub : Subsingleton ↥(torus (Set.range ∘ la) ∩ torus (Set.range ∘ lb)) :=
      FloerAnalysis.Grid.subsingleton_torus_inter_zero _ _
    obtain ⟨U, hU, hUd, hUP⟩ := hgen
    refine ⟨U, hU, hUd, fun J hJ => ?_⟩
    obtain ⟨M, A, hMA, -⟩ := hUP J hJ
    obtain ⟨h0, -, -, -⟩ := MinusLaws.eq_zero_of_subsingleton hMA
    refine differential_comp_self hMA ?_ (fun s c _ => ?_) ?_
    · rintro (hw | hw) <;> exact (Set.mem_iUnion.1 hw).elim fun k _ => k.elim0
    · rw [h0]; exact Submodule.zero_mem _
    · rw [h0]; rfl
  -- the diagram on the Riemann surface
  have hd' : 0 < d + 1 - 1 := by omega
  have hz : ∀ j : Fin 1, ι ((fun _ : Fin 1 => z) j) = ![ι z] j := fun j => by
    rw [Subsingleton.elim j 0]
    rfl
  have hknot' : Manifold3.IsKnotDiagram d 1 H₁ H₂ α β ![ι z] (ι ∘ fun _ : Fin 1 => w) K := by
    rwa [show (ι ∘ fun _ : Fin 1 => w) = ![ι w] from funext fun j => by
      rw [Subsingleton.elim j 0]; rfl]
  let D := PointedDiagram.ofComplex (w' := fun _ => z) hc hd' hl hz
  let P : NearlySymmetricData D := ⟨B, V, η, hT.elim fun _ h => h.1, hB⟩
  have hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) (fun _ => w) K :=
    FloerAnalysis.Grid.isKnotDiagramOf_ofComplex hc hd' hl hz hknot'
  have hw : w ∈ offCurves (Set.range ∘ la) (Set.range ∘ lb) :=
    PointedDiagram.VanishesOnPeriodic.mem_offCurves
      (FloerAnalysis.Grid.vanishesOnPeriodic_of_isKnotDiagramOf_sphere rfl hK)
      ((Set.Finite.mem_toFinset _).2 ⟨(0 : Fin 1), rfl⟩)
  have hpath : P.HoldsForGenericPath fun J => P.IsPath J :=
    ⟨Set.univ, IsGδ.univ, dense_univ, fun J _ => J.2.1⟩
  have hsq := holdsForGenericPath_comp_self_eq_zero (D := D) rfl (0 : Fin 1) hK P hV
  obtain ⟨U, hU, hUd, hUP⟩ := hgen.and_of_compactSpace (hpath.and_of_compactSpace hsq)
  refine ⟨U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨⟨M, A, hMA, -⟩, hJp, hJsq⟩ := hUP J hJ
  have hfin : Finite ↥(torus (Set.range ∘ la) ∩ torus (Set.range ∘ lb)) := D.finite_generator
  exact differential_comp_self hMA hw
    (_root_.KnotFloer.IsUpsilon.differential_mem (D := D) P hw hJp hMA).1 hJsq

end RefinedNotions.KnotFloer
