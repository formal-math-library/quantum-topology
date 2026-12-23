/-
The band about a separating annulus.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.Sides.TwoSided
import Canon.Bridge.Proofs.Surface.Submanifold
import Canon.Lemmas.TopManifold.Corner
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.AnnulusRecognition

/-!
# The band about a separating annulus

A connected surface with abelian non-trivial group that meets the boundary and is the common part
of two closed sets covering an orientable manifold, half spaces in charts at its points, is an
annulus with a band.

## Main results

* `CyclicSurgery.exists_band_of_sides`
-/

open Set Metric Topology Function
open scoped unitInterval

noncomputable section

namespace CyclicSurgery

open NormalSurfaces.AnnulusCut

/-- **The band.** -/
theorem exists_band_of_sides {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [SecondCountableTopology M] (hM : Canon.IsTopologicalManifoldWithBoundary 3 M)
    (hor : Canon.IsOrientableManifold 3 M) {A B : Set M} (hA : IsClosed A) (hB : IsClosed B)
    (hcov : A ∪ B = univ) (hconn : IsConnected (A ∩ B))
    (hb : ((A ∩ B) ∩ Canon.manifoldBoundary 3 M).Nonempty)
    (hbch : ∀ x ∈ A ∩ B, x ∈ Canon.manifoldBoundary 3 M →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ A ↔ 0 ≤ (Φ y).1 2) ∧ (y ∈ B ↔ (Φ y).1 2 ≤ 0))
    (hich : ∀ x ∈ A ∩ B, x ∉ Canon.manifoldBoundary 3 M →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ A ↔ 0 ≤ Φ y 2) ∧ (y ∈ B ↔ Φ y 2 ≤ 0))
    {x : ↥(A ∩ B)} [Nontrivial (FundamentalGroup ↥(A ∩ B) x)]
    (hcomm : ∀ a b : FundamentalGroup ↥(A ∩ B) x, a * b = b * a) :
    ∃ c : (Circle × I) × ℝ → M, IsBand c ∧ (range fun p => c (p, 0)) = A ∩ B := by
  let := TopologicalSpace.metrizableSpaceMetric M
  have hAne : A.Nonempty := hconn.nonempty.mono inter_subset_left
  have hBne : B.Nonempty := hconn.nonempty.mono inter_subset_right
  -- the height
  let f : M → ℝ := fun y => infDist y B - infDist y A
  have hf : ∀ y, (0 ≤ f y ↔ y ∈ A) ∧ (f y ≤ 0 ↔ y ∈ B) := by
    intro y
    have hpos : ∀ {K : Set M}, IsClosed K → K.Nonempty → y ∉ K → 0 < infDist y K :=
      fun hK hne => (hK.notMem_iff_infDist_pos hne).1
    refine ⟨⟨fun h => by_contra fun hy => ?_, fun hy => ?_⟩,
      ⟨fun h => by_contra fun hy => ?_, fun hy => ?_⟩⟩
    · have hyB : y ∈ B := (hcov.ge (mem_univ y)).resolve_left hy
      simp only [f, infDist_zero_of_mem hyB, zero_sub, neg_nonneg] at h
      exact absurd h (not_le.2 (hpos hA hAne hy))
    · simp only [f, infDist_zero_of_mem hy, sub_zero]
      exact infDist_nonneg
    · have hyA : y ∈ A := (hcov.ge (mem_univ y)).resolve_right hy
      simp only [f, infDist_zero_of_mem hyA, sub_zero] at h
      exact absurd h (not_le.2 (hpos hB hBne hy))
    · simp only [f, infDist_zero_of_mem hy, zero_sub, neg_nonpos]
      exact infDist_nonneg
  let toHalf : EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 2 × ℝ :=
    { toFun := fun z => (⟨!₂[z.1 0, z.1 1], by simpa using z.2⟩, z.1 2)
      invFun := fun p => ⟨!₂[p.1.1 0, p.1.1 1, p.2], by simpa using p.1.2⟩
      left_inv := fun z => Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp)
      right_inv := fun p => Prod.ext (Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp))
        (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hcharts : ∀ s ∈ A ∩ B, ∃ c : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ),
      s ∈ c.source ∧ ∀ y ∈ c.source, (y ∈ A ↔ 0 ≤ (c y).2) ∧ (y ∈ B ↔ (c y).2 ≤ 0) := by
    intro s hs
    by_cases hsb : s ∈ Canon.manifoldBoundary 3 M
    · obtain ⟨Φ, hsΦ, hΦ⟩ := hbch s hs hsb
      exact ⟨Φ.transHomeomorph toHalf, hsΦ, fun y hy => hΦ y hy⟩
    · obtain ⟨Φ, hsΦ, hΦ⟩ := hich s hs hsb
      refine ⟨(Φ.transHomeomorph TopManifold.planeProdLine).trans
        ((Canon.euclideanToHalfSpace (n := 2)).prod (OpenPartialHomeomorph.refl ℝ)),
        by simpa [Canon.euclideanToHalfSpace] using hsΦ, fun y hy => ?_⟩
      exact hΦ y (by simpa using hy.1)
  set G : Set M := A ∩ B
  have hG : Canon.IsProperlyEmbeddedSurface G :=
    Canon.isProperlyEmbeddedSurface_of_charts (hA.inter hB) fun s hs => by
      obtain ⟨c, hsc, hc⟩ := hcharts s hs
      refine ⟨c, hsc, fun y hy => ?_⟩
      show y ∈ A ∧ y ∈ B ↔ _
      rw [(hc y hy).1, (hc y hy).2, le_antisymm_iff]
      exact and_comm
  obtain ⟨k, hk, hk₀⟩ := Canon.SurfaceSide.isTwoSided_of_height (f := f) hM isOpen_univ
    (hA.inter hB).isCompact (subset_univ _) hG
    ((continuous_infDist_pt B).sub (continuous_infDist_pt A)).continuousOn
    (fun y _ => by
      show f y = 0 ↔ y ∈ A ∧ y ∈ B
      rw [← (hf y).1, ← (hf y).2, le_antisymm_iff]
      exact and_comm) fun s hs => by
      obtain ⟨c, hsc, hc⟩ := hcharts s hs
      exact ⟨c, hsc, subset_univ _, fun y hy =>
        ⟨(hf y).1.trans (hc y hy).1, (hf y).2.trans (hc y hy).2⟩⟩
  have : CompactSpace G := isCompact_iff_compactSpace.1 (hA.inter hB).isCompact
  have : ConnectedSpace G := isConnected_iff_connectedSpace.1 hconn
  let L₀ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let L : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (Homeomorph.addRight (L₀.symm ⟨0, by simp⟩)).trans L₀
  have hL : L 0 = ⟨0, by simp⟩ := by simp [L]
  have hko : IsOpenEmbedding fun q : G × ℝ => k (q.1, L q.2) :=
    hk.comp ((Homeomorph.refl G).prodCongr L).isOpenEmbedding
  obtain ⟨φ⟩ := (Canon.isOrientableManifold_two_of_prod_real hG.isSurface
      (hor.of_isOpenEmbedding hko)).nonempty_homeomorph_annulus_of_commute
    (S := G) (by
      obtain ⟨y, hyG, hy⟩ := hb
      obtain ⟨z, hz, -⟩ := hG.boundary_eq.ge ⟨hyG, hy⟩
      exact ⟨z, hz⟩) hcomm
  let c : (Circle × I) × ℝ → M := fun q => k (φ q.1, L q.2)
  have hc0 : ∀ p, c (p, 0) = φ p := fun p => by simp only [c, hL, hk₀]
  refine ⟨c, .of_collar (hko.comp (φ.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding) fun p => ?_,
    ?_⟩
  · rw [hc0]
    refine Iff.trans ?_ (Set.ext_iff.1 TopManifold.boundary_circle_prod_unitInterval p)
    constructor
    · intro h
      obtain ⟨z, hz, hzp⟩ := hG.boundary_eq.ge ⟨(φ p).2, h⟩
      rw [← TopManifold.preimage_boundary φ, mem_preimage,
        TopManifold.boundary_eq_other_of_other hG.isSurface, ← Subtype.ext hzp]
      exact hz
    · intro h
      rw [← TopManifold.preimage_boundary φ, mem_preimage,
        TopManifold.boundary_eq_other_of_other hG.isSurface] at h
      exact (hG.boundary_eq.le ⟨_, h, rfl⟩).2
  · rw [show (fun p => c (p, 0)) = Subtype.val ∘ φ from funext hc0, φ.surjective.range_comp,
      Subtype.range_coe]

end CyclicSurgery
