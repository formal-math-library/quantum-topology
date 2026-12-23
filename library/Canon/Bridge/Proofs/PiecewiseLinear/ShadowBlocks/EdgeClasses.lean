/-
The class of the map of the sphere around an edge that the two ends of its block give.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.EdgeCones
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.EdgeRims
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Classification

/-!
# The class at an edge

The bijections of the part around an edge that fix the shadow fall, on the sphere around the
edge, into two classes up to isotopy fixing the triangles, told apart by the orientation.  One
whose twists keep orientation at the far end of the block is in the class of the identity.

## Main results

* `HandleCalculus.isotopicToId_endMap`: the class.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.MarkedSphere
open Canon.GluingSpines (chainSet fullSet restrict)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c}
  {X : Set E} {v w : E}

/-- **The class at an edge.** -/
theorem isotopicToId_endMap (hK : K.IsCombinatorialManifoldWithBoundary 4) (ω : K.Orientation 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hfull : fullSet K X = X)
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hvw : v ≠ w)
    (he : ({v, w} : Finset E) ∈ K.faces) (heX : (({v, w} : Finset E) : Set E) ⊆ X)
    {q : E → Fin 3 → ℝ}
    (hq : IsPiecewiseAffineBijOn q (upperLink K c hc {v, w}).space (Metric.sphere 0 1))
    {Γ : E × ℝ → E}
    (hΓ : IsPiecewiseAffineBijOn Γ
      (chainSet (derived K c hc) c₁ (upChains K c {v, w}) ×ˢ Icc (0 : ℝ) 1)
      (dualCell (derived K c hc) c₁ {c {v, w}}))
    (hlid₀ : Γ '' (chainSet (derived K c hc) c₁ (upChains K c {v, w}) ×ˢ {0}) =
      dualCell (derived K c hc) c₁ {v, c {v, w}})
    (hlid₁ : Γ '' (chainSet (derived K c hc) c₁ (upChains K c {v, w}) ×ˢ {1}) =
      dualCell (derived K c hc) c₁ {w, c {v, w}})
    (hbase : Γ '' (chainSet (derived K c hc) c₁ (upChains K c {v, w}) ×ˢ {0} ∪
          chainSet (derived K c hc) c₁ (upChains K c {v, w}) ×ˢ {1} ∪
          chainSet (derived K c hc) c₁ (upChains K c {v, w} \ {{c {v, w}}}) ×ˢ Icc (0 : ℝ) 1) =
        (upperLink (derived K c hc) c₁ hc₁ {c {v, w}}).space)
    {χ : E → E} (hχ : IsPiecewiseAffineBijOn χ
      (chainSet (derived K c hc) c₁ (upChains K c {v, w}))
      (chainSet (derived K c hc) c₁ (upChains K c {v, w})))
    (hχtop : ∀ G : E → E, IsPiecewiseAffineBijOn G (dualCell (derived K c hc) c₁ {c {v, w}})
        (dualCell (derived K c hc) c₁ {c {v, w}}) →
      (∀ u ∈ chainSet (derived K c hc) c₁ (upChains K c {v, w}), G (Γ (u, 1)) = Γ (χ u, 1)) →
      ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
        HasSign ω ω G (dualCell (derived K c hc) c₁ {c {v, w}}) ε → ε = 1)
    {ψ : E → E} (hψS : IsPiecewiseAffineBijOn ψ (upperLink K c hc {v, w}).space
      (upperLink K c hc {v, w}).space)
    (hψ : ∀ y ∈ chainSet (derived K c hc) c₁ (upChains K c {v, w} \ {{c {v, w}}}),
      ψ (eraseMap {v, w} hc₁ y) = eraseMap {v, w} hc₁ (χ y))
    (hψP : ∀ τ ∈ K.faces, {v, w} ⊂ τ → (τ : Set E) ⊆ X → ψ (c τ) = c τ) :
    IsotopicToId (upperLink K c hc {v, w}).space
      (c '' {τ ∈ K.faces | {v, w} ⊂ τ ∧ (τ : Set E) ⊆ X}) ψ := by
  classical
  have hKc : ∀ s ∈ K.faces, s.card ≤ 5 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hK hs
  set e : Finset E := {v, w}
  set U := chainSet (derived K c hc) c₁ (upChains K c e)
  set R := chainSet (derived K c hc) c₁ (upChains K c e \ {{c e}})
  set S := (upperLink K c hc e).space
  set P := c '' {τ ∈ K.faces | e ⊂ τ ∧ (τ : Set E) ⊆ X}
  obtain ⟨-, hPS, hPfin, hPcard⟩ := exists_upperLink_triangles (hc := hc) hK.1 hX hfull hvw he heX
  obtain ⟨q₁, ρ, hq₁, hρ, hρP, hρq⟩ :=
    exists_reflection_points (finite_upperLink hK.1) hq hPS hPfin hPcard
  obtain ⟨PB, Rf, r, hPB, hconn, hPBs, hr, hrE, hRf, hRfval, hRfsign⟩ :=
    exists_edgeReflection hK.1 he hc₁ hq₁ hKc ω hΓ hρ hρq
  have hPBK : PB.space ⊆ K.space :=
    hPBs ▸ (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.le
  -- bijections fixed on a lid keep the orientation
  have hfixed : ∀ z t, t ∈ Icc (0 : ℝ) 1 → z ∈ X → ({z} : Finset E) ∈ K.faces →
      Γ '' (U ×ˢ {t}) = dualCell (derived K c hc) c₁ {z, c e} →
      ∀ G : E → E, IsPiecewiseAffineBijOn G PB.space PB.space →
        (∀ u ∈ U, G (Γ (u, t)) = Γ (u, t)) →
        ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → HasSign ω ω G PB.space ε → ε = 1 := by
    intro z t ht hzX hz hlid G hG hfix ε hε hs
    obtain ⟨A', hA', hA's⟩ := exists_vertexManifold hK.1 hX hfull hc₁ hz hzX
    obtain ⟨C, hC, hCs, hCc, hCtop⟩ := exists_edgeLid hK.1 he hc₁ hq hΓ ht
    refine HasSign.eq_one_of_fixed (m := 3) hK.1 hKc hPB hA' hC hCc hCtop ?_ hPBK
      (hA's ▸ (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.le) hG ?_ hε hs
    · rw [hPBs, hA's, hCs, hlid, dualCell_inter hc₁, Finset.union_comm, ← Finset.insert_eq]
    · rw [hCs]
      rintro _ ⟨⟨u, t'⟩, ⟨hu, rfl⟩, rfl⟩
      exact hfix u hu
  have hv := (singleton_mem_of_pair he).1
  have hw := (singleton_mem_of_pair he).2
  -- cones from isotopies
  have hE := isPiecewiseAffineBijOn_eraseMap_upRim he hK.1 hc₁
  obtain ⟨PR, hPR, hPRs⟩ :=
    exists_complex_chainSet (finite_derived hK.1) hc₁ (upChains K c e \ {{c e}})
  obtain ⟨i, hi, hiinv⟩ := exists_symm_space hPR (hPRs.symm ▸ hE)
  rw [hPRs] at hi hiinv
  have hcone : ∀ χ' ψ', IsPiecewiseAffineBijOn χ' U U →
      (∀ y ∈ R, ψ' (eraseMap e hc₁ y) = eraseMap e hc₁ (χ' y)) → IsotopicToId S P ψ' →
      ∃ g : E → E, IsPiecewiseAffineBijOn g PB.space PB.space ∧
        (∀ u ∈ U, g (Γ (u, 1)) = Γ (χ' u, 1)) ∧ HasSign ω ω g PB.space 1 := by
    rintro χ' ψ' hχ' hψ' ⟨H, hH, hH0, hH1, -⟩
    have hχR : χ' '' R = R := image_upRim hK.1 he hc₁ hq hK.1 he hc₁ hq hχ'
    obtain ⟨hM, hM0, hM1⟩ := exists_rimFamily hE hi hiinv hH
      (fun x hx ↦ ⟨Prod.ext (hH0 x hx) rfl, Prod.ext (hH1 x hx) rfl⟩)
      (fun y hy ↦ hχR.subset (mem_image_of_mem χ' hy)) hψ'
    obtain ⟨g, hg, hg0, hg1, -, -⟩ := exists_prismCone (hc := hc₁) (finite_derived hK.1)
      (singleton_mem_derived.2 ⟨e, he, rfl⟩) (U := U) (R := R)
      (exists_complex_chainSet (finite_derived hK.1) hc₁ _)
      (exists_complex_chainSet (finite_derived hK.1) hc₁ _) (chainSet_mono sdiff_subset) hΓ
      ⟨c e, by
        exact mem_iUnion₂.2 ⟨{{c e}}, ⟨⟨by simp [singleton_mem_derived (hc := hc).2 ⟨e, he, rfl⟩],
          by simp⟩, by simpa using singleton_mem_upChains hc he⟩,
          by simp [hc₁.apply_singleton (singleton_mem_derived (hc := hc).2 ⟨e, he, rfl⟩)]⟩⟩
      hbase hχ' hχR hM hM0 hM1
    rw [← hPBs] at hg
    obtain ⟨ε, hε, hs, -⟩ := exists_hasSign (m := 3) hK.1 hK.1 hKc hKc ω ω hPB hconn hPBK
      hPB.1 hPBK hg
    obtain rfl := hfixed v 0 (by simp) (heX (by simp [e])) hv hlid₀ g hg hg0 ε hε hs
    exact ⟨g, hg, hg1, hs⟩
  -- the inverse reflection
  obtain ⟨k, hk, hkinv⟩ := exists_symm_space hPB.1 hRf
  have hksign : HasSign ω ω k PB.space (-1) :=
    hRfsign.symm hk.bijOn.mapsTo fun y hy ↦ hkinv.2 hy
  have hkr : ∀ u ∈ U, k (Γ (r u, 1)) = Γ (u, 1) := fun u hu ↦ by
    rw [← hRfval u hu 1 (by simp)]
    exact hkinv.1 (hPBs ▸ hΓ.bijOn.mapsTo (mk_mem_prod hu (by simp)))
  have hno : ∀ χ' ψ', IsPiecewiseAffineBijOn χ' U U →
      (∀ y ∈ R, ψ' (eraseMap e hc₁ y) = eraseMap e hc₁ (r (χ' y))) →
      (∀ G : E → E, IsPiecewiseAffineBijOn G PB.space PB.space →
        (∀ u ∈ U, G (Γ (u, 1)) = Γ (χ' u, 1)) →
        ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → HasSign ω ω G PB.space ε → ε = 1) →
      ¬ IsotopicToId S P ψ' := by
    intro χ' ψ' hχ' hψ' htop hiso
    obtain ⟨g, hg, hg1, hgs⟩ := hcone (r ∘ χ') ψ' (hr.comp hχ') hψ' hiso
    have hs := hgs.comp_bijOn (m := 3) hK.1 hK.1 hKc hKc hPB.1 hPB.1 hPBK hPBK hg
      hk.isPiecewiseAffineOn hksign
    have := htop (k ∘ g) (hk.comp hg)
      (fun u hu ↦ by
        simp only [Function.comp_apply]
        rw [hg1 u hu]
        exact hkr (χ' u) (hχ'.bijOn.mapsTo hu)) _ (.inr (one_mul _)) hs
    norm_num at this
  -- the classification
  have hqS : IsPiecewiseAffineBijOn q₁ S (plSphere 2) := by rwa [plSphere_eq_sphere]
  obtain ⟨φ, hφ, -⟩ := exists_symm_space (finite_upperLink hK.1) hqS
  have hcard : P.encard ≤ 3 := (encard_le_coe_iff_finite_ncard_le (k := 3)).2 ⟨hPfin, hPcard⟩
  rcases isotopicToId_or_isotopicToId_comp hφ hψS hρ hcard
      (fun a ha ↦ by obtain ⟨τ, ⟨hτ, h₁, h₂⟩, rfl⟩ := ha.1; exact hψP τ hτ h₁ h₂)
      (fun a ha ↦ hρP ha.1) with h | h | h
  · exact h
  · refine absurd h (hno id ρ ⟨isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.id ℝ E) _, bijOn_id _⟩ (fun y hy ↦ (hrE y hy).symm)
      fun G hG hGtop ↦ hfixed w 1 (by simp) (heX (by simp [e])) hw hlid₁ G hG hGtop)
  · refine absurd h (hno χ (ρ ∘ ψ) hχ (fun y hy ↦ ?_) fun G hG ↦ ?_)
    · have hχR : χ '' R = R := image_upRim hK.1 he hc₁ hq hK.1 he hc₁ hq hχ
      rw [Function.comp_apply, hψ y hy, hrE _ (hχR.subset (mem_image_of_mem χ hy))]
    · rw [hPBs] at hG ⊢
      exact hχtop G hG

end HandleCalculus
