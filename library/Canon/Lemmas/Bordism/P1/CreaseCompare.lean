/-
Two fillings with tangent data known near the boundary.
-/
import Canon.Lemmas.Bordism.P1.GluedData

/-!
# Comparison of two glued fillings

Two fillings of the same manifold with tangent data which near the boundary are read in the same way
have the same data there.

## Main results

* `BordismB.IsReadNear.pullsBack_collar`.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Manifold
open BordismPresentation.Signature (isLocalDiffeomorph_seamBicollar seamBicollar_of_nonneg
  seamBicollar_of_nonpos_left)

noncomputable section

namespace BordismB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  {U : Type} [TopologicalSpace U] [ChartedSpace H U] [IsManifold I ∞ U] [T2Space U]
  {V : Type} [TopologicalSpace V] [ChartedSpace H V] [IsManifold I ∞ V] [T2Space V]
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {cU : EuclideanHalfSpace 1 × Y → U} {cV : EuclideanHalfSpace 1 × Y → V}
  {oU : Manifold.Orientation I U} {oV : Manifold.Orientation I V} {oP : Manifold.Orientation I P}
  {u : U → P} {v : V → P}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {θA θB : ℝ × (ℝ × Y) → (ℝ × (ℝ × E') →L[ℝ] G) × (G →L[ℝ] ℝ × (ℝ × E'))}
  {τU : ℝ × U → (ℝ × E →L[ℝ] G) × (G →L[ℝ] ℝ × E)}
  {τV : ℝ × V → (ℝ × E →L[ℝ] G) × (G →L[ℝ] ℝ × E)} {Z₁ Z₂ : Bounding I P oP}
  {p₁ : Z₁.carrier → (EuclideanSpace ℝ (Fin 1) × E →L[ℝ] G) ×
    (G →L[ℝ] EuclideanSpace ℝ (Fin 1) × E)}
  {p₂ : Z₂.carrier → (EuclideanSpace ℝ (Fin 1) × E →L[ℝ] G) ×
    (G →L[ℝ] EuclideanSpace ℝ (Fin 1) × E)} {δ : ℝ}

/-- **Data which near the boundary are read in the same way agree there.** -/
theorem IsReadNear.pullsBack_collar (hP : IsSeamGluing I J cU cV oU oV oP u v)
    (hU : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cU) (hUi : Injective cU)
    (hV : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cV) (hVi : Injective cV)
    (h₁ : IsReadNear J cU cV u v θA θB τU τV Z₁ p₁ δ)
    (h₂ : IsReadNear J cU cV u v θA θB τU τV Z₂ p₂ δ)
    (hp₁ : ∀ x ∉ ((𝓡∂ 1).prod I).boundary Z₁.carrier, IsDataAt ((𝓡∂ 1).prod I) p₁ x)
    (hp₂ : ∀ x ∉ ((𝓡∂ 1).prod I).boundary Z₂.carrier, IsDataAt ((𝓡∂ 1).prod I) p₂ x)
    {t : ℝ} (ht : 0 < t) (htδ : t < δ) (x : P)
    {q : (EuclideanSpace ℝ (Fin 1) × E →L[ℝ] G) × (G →L[ℝ] EuclideanSpace ℝ (Fin 1) × E)}
    (hq : PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p₁ Z₁.collar (halfLineMk t, x) q) :
    PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p₂ Z₂.collar (halfLineMk t, x) q := by
  have hχ := isLocalDiffeomorph_seamBicollar hP hU hUi hV hVi
  have hc₁ := fun z => (Z₁.isLocalDiffeomorph_collar z).mdifferentiableAt (by simp)
  have hc₂ := fun z => (Z₂.isLocalDiffeomorph_collar z).mdifferentiableAt (by simp)
  have hU' : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞
      (fun z : ℝ × Y => (-z.1, z.2)) :=
    ((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.prodCongr
      (Diffeomorph.refl J Y ∞)).isLocalDiffeomorph
  -- over the two-sided collar, off the seam
  have hnear : ∀ s y, s ≠ 0 → ∀ q, PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p₁ Z₁.collar
      (halfLineMk t, seamBicollar cU cV u v (s, y)) q →
      PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p₂ Z₂.collar
        (halfLineMk t, seamBicollar cU cV u v (s, y)) q := by
    intro s y hs q hq
    rcases lt_or_gt_of_ne hs with hs | hs
    · exact (h₁.nearU (t, (s, y)) ht htδ hs).pullsBack (h₂.nearU (t, (s, y)) ht htδ hs)
        (isLocalDiffeomorphAt_halfLineMk_prod (hχ (s, y)) ht) (mdifferentiableAt_creaseTurn ht hs)
        (hc₁ _) (hc₂ _) hq
    · have h := (h₁.nearV (t, (-s, y)) ht htδ (neg_lt_zero.2 hs)).pullsBack
        (h₂.nearV (t, (-s, y)) ht htδ (neg_lt_zero.2 hs))
        (isLocalDiffeomorphAt_halfLineMk_prod
          (e := fun q : ℝ × Y => seamBicollar cU cV u v (-q.1, q.2))
          ((hU' (-s, y)).comp _ _ (hχ _)) ht)
        (mdifferentiableAt_creaseTurn ht (neg_lt_zero.2 hs)) (hc₁ _) (hc₂ _) (q := q)
      simp only [neg_neg] at h
      exact h hq
  have hi : ∀ (Z : Bounding I P oP) (z : EuclideanHalfSpace 1 × P),
      (show EuclideanSpace ℝ (Fin 1) × E →L[ℝ] EuclideanSpace ℝ (Fin 1) × E from
        mfderiv ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) Z.collar z).IsInvertible := fun Z z =>
    isInvertible_mfderiv (Z.isLocalDiffeomorph_collar z)
  by_cases hx : x ∈ range (seamBicollar cU cV u v)
  · obtain ⟨⟨s, y⟩, rfl⟩ := hx
    rcases ne_or_eq s 0 with hs | rfl
    · exact hnear s y hs q hq
    have hE : CompleteSpace E := FiniteDimensional.complete ℝ E
    obtain ⟨q₁, hq₁, hq₁'⟩ := (hp₁ _ (Z₁.collar_notMem_boundary ht _)).exists_pullsBack
      (Z₁.isLocalDiffeomorph_collar _).contMDiffAt (Eventually.of_forall (hi Z₁))
    obtain ⟨q₂, hq₂, hq₂'⟩ := (hp₂ _ (Z₂.collar_notMem_boundary ht _)).exists_pullsBack
      (Z₂.isLocalDiffeomorph_collar _).contMDiffAt (Eventually.of_forall (hi Z₂))
    have hlim : Tendsto (fun s : ℝ => ((halfLineMk t : EuclideanHalfSpace 1),
        seamBicollar cU cV u v (s, y))) (𝓝[≠] 0)
        (𝓝 (halfLineMk t, seamBicollar cU cV u v (0, y))) :=
      ((continuous_const.prodMk (hχ.contMDiff.continuous.comp
        (continuous_id.prodMk continuous_const))).tendsto 0).mono_left nhdsWithin_le_nhds
    have heq : q₁ (halfLineMk t, seamBicollar cU cV u v (0, y)) =
        q₂ (halfLineMk t, seamBicollar cU cV u v (0, y)) := by
      refine hq₁.eq_of_frequently hq₂ (hlim.frequently (Eventually.frequently ?_))
      filter_upwards [hlim.eventually hq₁', hlim.eventually hq₂', self_mem_nhdsWithin]
        with s h1 h2 hs
      exact (hnear s y hs _ h1).unique h2 (hi Z₂ _).injective
    rw [hq.unique hq₁'.self_of_nhds (hi Z₁ _).injective, heq]
    exact hq₂'.self_of_nhds
  rcases (hP.2.2.1.1.symm ▸ mem_univ x : x ∈ range u ∪ range v) with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · have hw : w ∉ range cU := fun ⟨⟨h, y⟩, hh⟩ => hx ⟨(-halfLineCoord h, y), by
      rw [seamBicollar_of_nonpos_left cU cV u v (neg_nonpos.2 (halfLineCoord_nonneg h)), neg_neg,
        halfLineMk_coord, hh]⟩
    exact (h₁.farU (t, w) ht htδ hw).pullsBack (h₂.farU (t, w) ht htδ hw)
      (isLocalDiffeomorphAt_halfLineMk_prod (e := u)
        (hP.2.2.2.1 w fun ⟨q, _, hq⟩ => hw ⟨q, hq⟩).1 ht) mdifferentiableAt_id (hc₁ _) (hc₂ _) hq
  · have hw : w ∉ range cV := fun ⟨⟨h, y⟩, hh⟩ => hx ⟨(halfLineCoord h, y), by
      rw [seamBicollar_of_nonneg hP (halfLineCoord_nonneg h), halfLineMk_coord, hh]⟩
    exact (h₁.farV (t, w) ht htδ hw).pullsBack (h₂.farV (t, w) ht htδ hw)
      (isLocalDiffeomorphAt_halfLineMk_prod (e := v)
        (hP.2.2.2.2.1 w fun ⟨q, _, hq⟩ => hw ⟨q, hq⟩).1 ht) mdifferentiableAt_id (hc₁ _) (hc₂ _) hq

end BordismB

end
