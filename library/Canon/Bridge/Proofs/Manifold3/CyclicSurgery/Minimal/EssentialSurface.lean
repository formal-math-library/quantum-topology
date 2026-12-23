/-
The essential surface of an action in which the meridians fix stars, in a cyclic filling.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.BoundaryTrace
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.InsideSteps
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.MeridianStep
import Canon.Bridge.Proofs.Manifold3.EssentialSystem
import Canon.Bridge.Proofs.Manifold3.NotCyclic

/-!
# The essential surface with meridian boundary

A group action on a tree in which the torus fixes a vertex and the meridians fix the stars of the
vertices fixed by the torus gives, if the filling has cyclic groups, an essential system with
meridian boundary.  One starts from a closed surface of the action and reduces the weight of the
capped surface in the filling, then the measure of its part in the manifold: a surface that
misses the torus and cannot be simplified in the manifold compresses in the filling.

## Main results

* `Manifold3.CyclicSurgery.IsTubeExterior.not_isPi1Injective_image`
* `Manifold3.CyclicSurgery.IsTubeExterior.exists_essentialSystem`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace Manifold3.CyclicSurgery.IsTubeExterior

open Canon

variable {W M : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
  [IsManifold (𝓡 3) ∞ W] [T2Space W] [CompactSpace W] [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {j : C(M, W)} {ν : Circle × ℂ → W}

omit [IsManifold (𝓡 3) ∞ W] [T2Space W] [CompactSpace W] in
/-- A closed π₁-injective surface that is no sphere does not stay π₁-injective in a filling with
cyclic groups. -/
theorem not_isPi1Injective_image (h : IsTubeExterior j ν) (hor : Canon.IsOrientableManifold 3 M)
    (hW : ∀ w, IsCyclic (FundamentalGroup W w)) {S : Set M} (hS : IsSmoothTwoSidedSurface S)
    (hd : Disjoint S ((𝓡∂ 3).boundary M)) (hinj : Canon.IsPi1Injective S) {x : M} (hx : x ∈ S)
    (hsph : IsEmpty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ¬ Canon.IsPi1Injective (j '' S) := by
  intro hA
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  set C := connectedComponentIn S x with hC
  have hCs := hS.component x
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCs.1.isCompact
  have : Nonempty C := ⟨⟨x, mem_connectedComponentIn hx⟩⟩
  have : ConnectedSpace C :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
  have hint : manifoldInterior 2 C = univ := manifoldBoundary_eq_empty_iff.1 <|
    eq_empty_of_forall_notMem fun u hu => by
      have hu' := (hCs.mem_boundary_iff u).1 hu
      rw [manifoldBoundary_eq_boundary] at hu'
      exact disjoint_left.1 hd (connectedComponentIn_subset S x u.2) hu'
  obtain ⟨c, hc, -⟩ := exists_componentCollar hS x
  have horC : Canon.IsOrientableManifold 2 C :=
    isOrientableManifold_two_of_prod_real hCs.isTopologicalManifoldWithBoundary
      (hor.of_isOpenEmbedding hc)
  let u : C := ⟨x, mem_connectedComponentIn hx⟩
  refine horC.not_isCyclic_fundamentalGroup hint hsph u ?_
  let i : C(C, S) := ⟨fun y => ⟨y, connectedComponentIn_subset S x y.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  let ι : C(S, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let φ : S ≃ₜ (j '' S : Set W) := h.isEmbedding.homeomorphImage S
  let φc : C(S, (j '' S : Set W)) := ⟨φ, φ.continuous⟩
  let κ : C((j '' S : Set W), W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : Injective (FundamentalGroup.map i u) := fun a b hab => by
    refine hinj.connectedComponentIn x u ?_
    have key : ∀ g, FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(C, M)) u g =
        FundamentalGroup.map ι (i u) (FundamentalGroup.map i u g) := fun g =>
      fundamentalGroup_map_comp ι i g
    rw [key, key, hab]
  have := hW (κ (φc (i u)))
  exact isCyclic_of_injective
    (((FundamentalGroup.map κ (φc (i u))).comp (FundamentalGroup.map φc (i u))).comp
      (FundamentalGroup.map i u))
    (((hA (φc (i u))).comp (FundamentalGroup.map_homeomorph_bijective φ (i u)).injective).comp hi)

variable {x₀ : M} {V : Type*} [MulAction (FundamentalGroup M x₀) V] {T : SimpleGraph V}

/-- **The essential surface with meridian boundary.** Let the group of an irreducible manifold
act on a tree without inversion and without fixed vertex so that the torus fixes a vertex and the
meridians fix the stars of the vertices fixed by the torus. If the groups of the filling are
cyclic, some essential system meets the boundary in finitely many, but at least one, meridian
circles, and the group of each of its components fixes a vertex. -/
theorem exists_essentialSystem [ConnectedSpace M] (h : IsTubeExterior j ν)
    (hirr : Canon.IsIrreducible M) (hor : Canon.IsOrientableManifold 3 M)
    (hW : ∀ w, IsCyclic (FundamentalGroup W w)) (hT : T.IsTree)
    (hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    (hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) T)
    (hfix : ∀ u : V, ∃ g : FundamentalGroup M x₀, g • u ≠ u)
    {b : M} (hb : b ∈ (𝓡∂ 3).boundary M) (p₀ : Path.Homotopic.Quotient x₀ b) {v₀ : V}
    (hv₀ : ∀ l : Path b b, (∀ t, l t ∈ (𝓡∂ 3).boundary M) →
      FundamentalGroup.fromPath ((p₀.trans (.mk l)).trans p₀.symm) • v₀ = v₀)
    (hmer : ∀ (b : M) (z : Circle) (m : Path b b),
      (∀ t, j (m t) ∈ ν '' ({z} ×ˢ sphere 0 1)) →
      ∀ (p : Path.Homotopic.Quotient x₀ b) (v : V),
      (∀ l : Path b b, (∀ t, j (l t) ∈ ν '' (univ ×ˢ sphere 0 1)) →
        FundamentalGroup.fromPath ((p.trans (.mk l)).trans p.symm) • v = v) →
      ∀ w, w = v ∨ T.Adj v w →
        FundamentalGroup.fromPath ((p.trans (.mk m)).trans p.symm) • w = w) :
    ∃ (S : Set M) (Z : Set Circle), Manifold3.IsEssentialSystem S ∧ Z.Finite ∧ Z.Nonempty ∧
      S ∩ (𝓡∂ 3).boundary M = j ⁻¹' (ν '' (Z ×ˢ sphere 0 1)) ∧
      ∀ y ∈ S, ∀ p : Path.Homotopic.Quotient x₀ y, ∃ v : V,
        ∀ l : Path y y, (∀ t, l t ∈ connectedComponentIn S y) →
          FundamentalGroup.fromPath ((p.trans (.mk l)).trans p.symm) • v = v := by
  set P : Prop :=
    ∃ (S : Set M) (Z : Set Circle), Manifold3.IsEssentialSystem S ∧ Z.Finite ∧ Z.Nonempty ∧
      S ∩ (𝓡∂ 3).boundary M = j ⁻¹' (ν '' (Z ×ˢ sphere 0 1)) ∧
      ∀ y ∈ S, ∀ p : Path.Homotopic.Quotient x₀ y, ∃ v : V,
        ∀ l : Path y y, (∀ t, l t ∈ connectedComponentIn S y) →
          FundamentalGroup.fromPath ((p.trans (.mk l)).trans p.symm) • v = v
  suffices key : ∀ (m : Lex (ℕ × Lex (ℕ × ℕ))) (A : Set W) (Z : Set Circle),
      IsCappedSurface ν A Z → toLex (surfaceWeight A, surfaceMeasure (j ⁻¹' A)) = m →
      ∀ L : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (j ⁻¹' A)ᶜ,
      SidesNear T L →
      P by
    obtain ⟨L₀⟩ := nonempty_labelling_of_fixed h.isPathConnected_boundary hb p₀ hv₀
    obtain ⟨S₀, hS₀, hd₀, L, hL⟩ := exists_level_sidesNear hT hadj hinv L₀
    have hA₀ := h.exists_cappedSurface_of_disjoint hS₀ hd₀
    have hpre : S₀ = j ⁻¹' (j '' S₀) := (h.isEmbedding.injective.preimage_image S₀).symm
    obtain ⟨L', hL'⟩ : ∃ L' : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v)
        (j ⁻¹' (j '' S₀))ᶜ, SidesNear T L' := by
      rw [← hpre]
      exact ⟨L, hL⟩
    exact key _ _ _ hA₀ rfl L' hL'
  intro m
  induction m using WellFoundedLT.induction with
  | _ m ih =>
  intro A Z hA hm
  subst hm
  set S := j ⁻¹' A with hSdef
  intro L hL
  have hS : IsSmoothTwoSidedSurface S := hA.preimage_isSmoothTwoSidedSurface h
  obtain ⟨ρ, hρ, hcap⟩ := hA.exists_capped
  have htrace : S ∩ (𝓡∂ 3).boundary M = j ⁻¹' (ν '' (Z ×ˢ sphere 0 1)) :=
    h.preimage_inter_boundary hρ hcap
  -- the descent
  have down : ∀ (A' : Set W) (Z' : Set Circle), IsCappedSurface ν A' Z' →
      surfaceWeight A' ≤ surfaceWeight A → surfaceMeasure (j ⁻¹' A') < surfaceMeasure S →
      ∀ L' : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (j ⁻¹' A')ᶜ,
      SidesNear T L' → P := fun A' Z' hA' hw hmes L' hL' =>
    ih _ (Prod.Lex.toLex_lt_toLex.2 (hw.lt_or_eq.imp id fun he => ⟨he, hmes⟩)) A' Z' hA' rfl L' hL'
  have compress : ∀ {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M} {F : M → ℝ},
      IsCompressionChart S e → IsCompressionFunction e F →
      surfaceMeasure (compressed S e) < surfaceMeasure S → P := fun {e F} he hF hlt => by
    obtain ⟨A', hA', hpre, hw⟩ := hA.exists_compressed h he hF
    obtain ⟨L', hL'⟩ := exists_sidesNear_compressed he hL
    obtain ⟨L'', hL''⟩ : ∃ L'' : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v)
        (j ⁻¹' A')ᶜ, SidesNear T L'' := by
      rw [hpre]
      exact ⟨L', hL'⟩
    exact down A' Z hA' hw (hpre ▸ hlt) L'' hL''
  have delete : ∀ {K : Set M} {x : M}, x ∈ S → IsClosed K →
      IsOpen (K \ connectedComponentIn S x) → connectedComponentIn S x ⊆ K →
      (∃ L' : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (S \ K)ᶜ,
        SidesNear T L') → P := fun {K x} hx hK hKo hCK hex => by
    obtain ⟨hS', hlt⟩ := hS.surfaceMeasure_diff_lt hx hK hKo hCK
    obtain ⟨A', Z', hA', hpre, hw⟩ := hA.exists_diff h hK hS'.1
    obtain ⟨L'', hL''⟩ : ∃ L'' : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v)
        (j ⁻¹' A')ᶜ, SidesNear T L'' := by
      rw [hpre]
      exact hex
    exact down A' Z' hA' hw (hpre ▸ hlt) L'' hL''
  by_cases hinj : Canon.IsPi1Injective S
  swap
  · obtain ⟨e, F, he, hF, -, -, hlt⟩ := exists_compressionData_of_not_isPi1Injective hS hinj
    exact compress he hF hlt
  by_cases hcomp : IsCompressibleSurface S
  · rcases hcomp with ⟨e, hs, ht, hsm, hsm', hmem, hno⟩ | ⟨g, hg, hgb, hgS, -⟩
    · have he : IsCompressionChart S e := ⟨hs, ht, hmem⟩
      have hF := IsCompressionChart.isCompressionFunction_of_smooth hsm hsm'
      have hS' := he.isSmoothTwoSidedSurface hS hF
      exact compress he hF
        (he.surfaceMeasure_compressed_lt hS hS' hno hS'.nonempty_homeomorph_sphere)
    · rw [manifoldBoundary_eq_boundary] at hgb
      exact (h.not_exists_boundaryDisc hA.finite g hg hgb fun p hp =>
        (htrace.le ⟨(Set.ext_iff.1 hgS p).2 hp, hgb (mem_range_self p)⟩)).elim
  by_cases hsph : ∃ x ∈ S,
      Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  · obtain ⟨x, hx, e⟩ := hsph
    obtain ⟨K, hK, hKo, hCK, hex⟩ := exists_sidesNear_diff_ball hS hL e
      (hirr.2 _ e (hS.component x).isTwoSided)
    exact delete hx hK hKo hCK hex
  by_cases hpar : ∃ x ∈ S, Canon.IsBoundaryParallel (connectedComponentIn S x)
  · obtain ⟨x, hx, hp⟩ := hpar
    obtain ⟨K, hK, hKo, hCK, hex⟩ := exists_sidesNear_diff_product hS hL hx hp
    exact delete hx hK hKo hCK hex
  push Not at hsph hpar
  have hne : S.Nonempty := by
    by_contra hempty
    obtain ⟨v, hv⟩ := (L.restrict (W' := univ) fun y _ hy => hempty ⟨y, hy⟩).exists_forall_act_eq
    obtain ⟨g, hg⟩ := hfix v
    exact hg (hv g)
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · -- a closed surface compresses in the filling
    obtain ⟨x, hx⟩ := hne
    have hd : Disjoint S ((𝓡∂ 3).boundary M) := disjoint_iff_inter_eq_empty.2 (by
      rw [htrace, empty_prod, image_empty, preimage_empty])
    have hAim : A = j '' S := by
      rw [hSdef, image_preimage_eq_of_subset]
      intro y hy
      rw [h.range_eq]
      rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
      exact notMem_empty z ((hcap z w ((mem_ball_zero_iff.1 hw).trans hρ)).1 hy)
    have hninj : ¬ Canon.IsPi1Injective A :=
      hAim ▸ h.not_isPi1Injective_image hor hW hS hd hinj hx (hsph x hx)
    obtain ⟨A', Z', hA', ⟨L', hL'⟩, hlt⟩ := h.exists_capped_lt hA hninj hadj hmer L hL
    exact ih _ (Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)) A' Z' hA' rfl L' hL'
  · refine ⟨S, Z, hS.isEssentialSystem hne hcomp hinj hsph hpar hirr hor, hA.finite, hZ, htrace,
      fun y hy p => ?_⟩
    obtain ⟨c, hc, hc₀, hcS⟩ := exists_componentCollar hS y
    exact exists_fixed_of_component L hc hc₀ hcS (mem_connectedComponentIn hy) p

end Manifold3.CyclicSurgery.IsTubeExterior

end
