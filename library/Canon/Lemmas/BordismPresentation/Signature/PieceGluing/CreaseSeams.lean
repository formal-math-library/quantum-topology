/-
The data of a crease from three seam gluings.
-/
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.Componentwise
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.Crease
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.CreaseMaps

/-!
# The data of a crease from three seam gluings

The boundaries `PA = U ∪ F`, `PB = F ∪ V` and `P = U ∪ V` of two pieces and of their gluing give
the data of a gluing with a crease, the two-sided collars being those of the three seams.  So
bounding manifolds of `PA` and `PB` glue to one of `P`.

## Main results

* `BordismPresentation.Signature.exists_creaseData`.
* `BordismPresentation.Signature.exists_gluing_of_seams`: bounding manifolds of `PA` and `PB` glue
  to one of `P`.
* `BordismPresentation.Signature.exists_componentwise_gluing_of_seams`: if the two are
  componentwise, so is the result.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB

noncomputable section

namespace BordismPresentation.Signature

open _root_.Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  {U : Type} [TopologicalSpace U] [ChartedSpace H U] [IsManifold I ∞ U] [T2Space U]
  {V : Type} [TopologicalSpace V] [ChartedSpace H V] [IsManifold I ∞ V] [T2Space V]
  {F : Type} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {PA : Type} [TopologicalSpace PA] [ChartedSpace H PA] [IsManifold I ∞ PA]
  {PB : Type} [TopologicalSpace PB] [ChartedSpace H PB] [IsManifold I ∞ PB]
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {cU : EuclideanHalfSpace 1 × Y → U} {cV : EuclideanHalfSpace 1 × Y → V}
  {cF : EuclideanHalfSpace 1 × Y → F}
  {oU : Manifold.Orientation I U} {oV : Manifold.Orientation I V}
  {oF oF' : Manifold.Orientation I F} {oPA : Manifold.Orientation I PA}
  {oPB : Manifold.Orientation I PB} {oP : Manifold.Orientation I P}
  {uA : U → PA} {ιA : F → PA} {ιB : F → PB} {vB : V → PB} {u : U → P} {v : V → P}

/-- **Three seam gluings give the data of a crease.** -/
theorem exists_creaseData (hA : IsSeamGluing I J cU cF oU oF oPA uA ιA)
    (hB : IsSeamGluing I J cF cV oF' oV oPB ιB vB) (ho : oF' = -oF)
    (hP : IsSeamGluing I J cU cV oU oV oP u v)
    (hU : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cU) (hUi : Injective cU)
    (hV : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cV) (hVi : Injective cV)
    (hFc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cF) (hFi : Injective cF)
    (hbd : I.boundary F = cF '' {p | p.1.1 0 = 0}) (hne : Nonempty F → Nonempty P) :
    ∃ (jA : PA → P) (jB : PB → P), (∀ w, jA (uA w) = u w) ∧ (∀ w, jB (vB w) = v w) ∧
      CreaseData oF oPA oPB oP J ιA ιB (seamBicollar cU cF uA ιA)
        (fun p => seamBicollar cF cV ιB vB (-p.1, p.2)) (seamBicollar cU cV u v) jA jB := by
  obtain ⟨jA, jB, hjA, hjB, hlA, hlB, hiA, hiB, ⟨hcov, hdis, hdis'⟩, hneg, hpos⟩ :=
    exists_crease_maps hA hB hP hne
  let ρ : (ℝ × Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod J, 𝓘(ℝ, ℝ).prod J⟯ (ℝ × Y) :=
    (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.prodCongr (Diffeomorph.refl J Y ∞)
  have hρ : (fun p : ℝ × Y => seamBicollar cF cV ιB vB (-p.1, p.2)) =
      seamBicollar cF cV ιB vB ∘ ρ := rfl
  have hmem : ∀ z, z ∈ I.boundary F ↔ ∃ y, z = cF (halfLineMk 0, y) := fun z => by
    rw [hbd]
    exact mem_image_halfLine_zero_iff cF z
  have hseam : ∀ y, seamBicollar cU cV u v (0, y) ∈ seamBicollar cU cV u v '' {p | p.1 = 0} :=
    fun y => ⟨(0, y), rfl, rfl⟩
  refine ⟨jA, jB, hjA, hjB,
    { continuous_ιA := hA.1.2
      continuous_ιB := hB.1.1
      injective_ιA := hA.2.1.2
      injective_ιB := hB.2.1.1
      interior_ιA := fun z hz => hA.2.2.2.2.1 z (hbd ▸ hz)
      interior_ιB := fun z hz => ?_
      isLocalDiffeomorph_χA := isLocalDiffeomorph_seamBicollar hA hU hUi hFc hFi
      isLocalDiffeomorph_χB := fun p => ?_
      isLocalDiffeomorph_χ := isLocalDiffeomorph_seamBicollar hP hU hUi hV hVi
      injective_χA := injective_seamBicollar hA hUi hFi
      injective_χB := hρ ▸ (injective_seamBicollar hB hFi hVi).comp ρ.injective
      injective_χ := injective_seamBicollar hP hUi hVi
      mem_range_ιA_iff := seamBicollar_mem_range_right_iff hA hUi
      mem_range_ιB_iff := fun s y => ?_
      exists_piece := fun s hs y => seamBicollar_crease hA hs y
      exists_of_mem_boundary := fun z hz => ?_
      free_jA := hlA
      free_jB := hlB
      injOn_jA := hiA
      injOn_jB := hiB
      jA_ne_jB := fun q q' hq hq' he =>
        Set.disjoint_left.1 hdis (mem_image_of_mem jA hq) (he ▸ mem_image_of_mem jB hq')
      jA_ne_seam := fun q y hq he => Set.disjoint_left.1 hdis'
        (Or.inl (mem_image_of_mem jA hq)) (he ▸ hseam y)
      jB_ne_seam := fun q y hq he => Set.disjoint_left.1 hdis'
        (Or.inr (mem_image_of_mem jB hq)) (he ▸ hseam y)
      cover := fun p => ?_
      χ_of_neg := fun s hs y => hneg s y hs
      χ_of_pos := fun s hs y => ?_ }⟩
  · have h := hB.2.2.2.1 z (hbd ▸ hz)
    refine ⟨h.1, ?_⟩
    have h' := h.2.neg_neg
    rwa [ho, Manifold.Orientation.neg_neg] at h'
  · rw [hρ]
    exact (ρ.isLocalDiffeomorph p).comp _ _ (isLocalDiffeomorph_seamBicollar hB hFc hFi hV hVi _)
  · constructor
    · intro ⟨z, hz⟩
      by_contra hs
      obtain ⟨y', -, hy'⟩ :=
        (hB.2.2.1.2 z (cV (halfLineMk (-s), y))).1
          (hz.trans (seamBicollar_of_nonneg hB (neg_nonneg.2 (not_le.1 hs).le) y))
      exact notMem_face_of_pos hVi (neg_pos.2 (not_le.1 hs)) y
        ((mem_image_halfLine_zero_iff cV _).2 ⟨y', hy'⟩)
    · intro hs
      exact ⟨_, (seamBicollar_of_nonpos_left cF cV ιB vB (neg_nonpos.2 hs) y).symm⟩
  · obtain ⟨y, rfl⟩ := (hmem z).1 hz
    exact ⟨y, (seamBicollar_of_nonneg hA le_rfl y).symm⟩
  · rcases (hcov.symm ▸ mem_univ p : p ∈ _) with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) |
      ⟨⟨s, y⟩, hs, rfl⟩
    · exact Or.inl ⟨q, hq, rfl⟩
    · exact Or.inr (Or.inl ⟨q, hq, rfl⟩)
    · obtain rfl : s = 0 := hs
      exact Or.inr (Or.inr ⟨y, rfl⟩)
  · show seamBicollar cU cV u v (s, y) = jB (seamBicollar cF cV ιB vB (- -s, y))
    rw [neg_neg]
    exact hpos s y hs

variable [FiniteDimensional ℝ E]
  {A : Type} [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) A]
  [IsManifold ((𝓡∂ 1).prod I) ∞ A] [T2Space A] [CompactSpace A]
  {B : Type} [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) B]
  [IsManifold ((𝓡∂ 1).prod I) ∞ B] [T2Space B] [CompactSpace B]
  [CompactSpace F] [CompactSpace Y] [T2Space Y] [T2Space P] [BoundarylessManifold I P]

/-- **Bounding manifolds glue along the piece.**  On `U` and on `V` the boundary of the result is
that of the two manifolds; its collar is theirs near the free parts and, at the crease, theirs with
the corner opened. -/
theorem exists_gluing_of_seams (hA : IsSeamGluing I J cU cF oU oF oPA uA ιA)
    (hB : IsSeamGluing I J cF cV oF' oV oPB ιB vB) (ho : oF' = -oF)
    (hP : IsSeamGluing I J cU cV oU oV oP u v)
    (hU : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cU) (hUi : Injective cU)
    (hV : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cV) (hVi : Injective cV)
    (hFc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cF) (hFi : Injective cF)
    (hbd : I.boundary F = cF '' {p | p.1.1 0 = 0}) (hne : Nonempty F → Nonempty P)
    {oA : Manifold.Orientation ((𝓡∂ 1).prod I) A} {cA : EuclideanHalfSpace 1 × PA → A}
    (hcA : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ cA) (hiA : Injective cA)
    (hoA : (BordismB.halfLine.prod oPA).Reverses oA cA)
    (hbA : ((𝓡∂ 1).prod I).boundary A = cA '' {p | p.1.1 0 = 0})
    {oB : Manifold.Orientation ((𝓡∂ 1).prod I) B} {cB : EuclideanHalfSpace 1 × PB → B}
    (hcB : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ cB) (hiB : Injective cB)
    (hoB : (BordismB.halfLine.prod oPB).Reverses oB cB)
    (hbB : ((𝓡∂ 1).prod I).boundary B = cB '' {p | p.1.1 0 = 0}) :
    ∃ (W : BordismB.Bounding I P oP) (i₁ : A → W.carrier) (i₂ : B → W.carrier)
      (jA : PA → P) (jB : PB → P),
      BordismB.IsPieceGluing ((𝓡∂ 1).prod I) I (fun p => cA (p.1, ιA p.2))
        (fun p => cB (p.1, ιB p.2)) oA oB W.orientation i₁ i₂ ∧
      (∀ w, W.collar (halfLineMk 0, u w) = i₁ (cA (halfLineMk 0, uA w))) ∧
      (∀ w, W.collar (halfLineMk 0, v w) = i₂ (cB (halfLineMk 0, vB w))) ∧
      (∀ q ∉ range ιA, ∀ᶠ z in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), q),
        W.collar (z.1, jA z.2) = i₁ (cA z)) ∧
      (∀ q ∉ range ιB, ∀ᶠ z in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), q),
        W.collar (z.1, jB z.2) = i₂ (cB z)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : EuclideanHalfSpace 1, halfLineCoord t < ε → ∀ s : ℝ, ∀ y,
        (s ≤ 0 → W.collar (t, seamBicollar cU cV u v (s, y)) =
          i₁ (cA (halfLineMk (cornerUnfold (-s, halfLineCoord t)).2,
            seamBicollar cU cF uA ιA (-(cornerUnfold (-s, halfLineCoord t)).1, y)))) ∧
        (0 ≤ s → W.collar (t, seamBicollar cU cV u v (s, y)) =
          i₂ (cB (halfLineMk (cornerUnfold (s, halfLineCoord t)).2,
            seamBicollar cF cV ιB vB ((cornerUnfold (s, halfLineCoord t)).1, y)))) := by
  obtain ⟨jA, jB, hjA, hjB, D⟩ := exists_creaseData hA hB ho hP hU hUi hV hVi hFc hFi hbd hne
  obtain ⟨W, i₁, i₂, hW, hgA, hgB, ε, hε, hcr⟩ :=
    exists_bounding_isPieceGluing D hcA hiA hoA hbA hcB hiB hoB hbB
  obtain ⟨-, -, ⟨-, hglue⟩, -⟩ := id hW
  have hseam : ∀ z, i₁ (cA (halfLineMk 0, ιA z)) = i₂ (cB (halfLineMk 0, ιB z)) :=
    fun z => (hglue _ _).2 ⟨z, rfl, rfl⟩
  have hY : ∀ y, W.collar (halfLineMk 0, u (cU (halfLineMk 0, y))) =
      i₁ (cA (halfLineMk 0, uA (cU (halfLineMk 0, y)))) := fun y => by
    have h0 : halfLineCoord (halfLineMk 0 : EuclideanHalfSpace 1) = 0 :=
      halfLineCoord_mk_of_nonneg le_rfl
    have h := (hcr (halfLineMk 0) (h0.symm ▸ hε) 0 y).1 le_rfl
    rw [h0, neg_zero, cornerUnfold_of_le (w := ((0 : ℝ), (0 : ℝ))) (by simp)] at h
    simpa [seamBicollar] using h
  refine ⟨W, i₁, i₂, jA, jB, hW, fun w => ?_, fun w => ?_, hgA, hgB, ε, hε, fun t ht s y =>
    ⟨(hcr t ht s y).1, fun hs => ?_⟩⟩
  · by_cases hw : uA w ∈ range ιA
    · obtain ⟨z, hz⟩ := hw
      obtain ⟨y, rfl, -⟩ := (hA.2.2.1.2 w z).1 hz.symm
      exact hY y
    · have h := (hgA _ hw).self_of_nhds
      rw [hjA] at h
      exact h
  · by_cases hw : vB w ∈ range ιB
    · obtain ⟨z, hz⟩ := hw
      obtain ⟨y, rfl, rfl⟩ := (hB.2.2.1.2 z w).1 hz
      rw [← hz, ← hseam, ← (hP.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩, hY,
        (hA.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩]
    · have h := (hgB _ hw).self_of_nhds
      rw [hjB] at h
      exact h
  · have h := (hcr t ht s y).2 hs
    rwa [neg_neg] at h

variable [LocallyConnectedSpace A] [LocallyConnectedSpace B] [LocallyConnectedSpace F]
  [T2Space PA] [T2Space PB] [CompactSpace P] [LocallyConnectedSpace P]

/-- **Componentwise bounding manifolds glue to a componentwise one.** -/
theorem exists_componentwise_gluing_of_seams (hA : IsSeamGluing I J cU cF oU oF oPA uA ιA)
    (hB : IsSeamGluing I J cF cV oF' oV oPB ιB vB) (ho : oF' = -oF)
    (hP : IsSeamGluing I J cU cV oU oV oP u v)
    (hU : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cU) (hUi : Injective cU)
    (hV : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cV) (hVi : Injective cV)
    (hFc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cF) (hFi : Injective cF)
    (hbd : I.boundary F = cF '' {p | p.1.1 0 = 0})
    (hwF : IsComponentwise fun y => cF (halfLineMk 0, y))
    {oA : Manifold.Orientation ((𝓡∂ 1).prod I) A} {cA : EuclideanHalfSpace 1 × PA → A}
    (hcA : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ cA) (hiA : Injective cA)
    (hoA : (BordismB.halfLine.prod oPA).Reverses oA cA)
    (hbA : ((𝓡∂ 1).prod I).boundary A = cA '' {p | p.1.1 0 = 0})
    (hwA : IsComponentwise fun p => cA (halfLineMk 0, p))
    {oB : Manifold.Orientation ((𝓡∂ 1).prod I) B} {cB : EuclideanHalfSpace 1 × PB → B}
    (hcB : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ cB) (hiB : Injective cB)
    (hoB : (BordismB.halfLine.prod oPB).Reverses oB cB)
    (hbB : ((𝓡∂ 1).prod I).boundary B = cB '' {p | p.1.1 0 = 0})
    (hwB : IsComponentwise fun p => cB (halfLineMk 0, p)) :
    ∃ (W : BordismB.Bounding I P oP) (i₁ : A → W.carrier) (i₂ : B → W.carrier)
      (jA : PA → P) (jB : PB → P),
      BordismB.IsPieceGluing ((𝓡∂ 1).prod I) I (fun p => cA (p.1, ιA p.2))
        (fun p => cB (p.1, ιB p.2)) oA oB W.orientation i₁ i₂ ∧
      (IsComponentwise fun p => W.collar (halfLineMk 0, p)) ∧
      (∀ w, W.collar (halfLineMk 0, u w) = i₁ (cA (halfLineMk 0, uA w))) ∧
      (∀ w, W.collar (halfLineMk 0, v w) = i₂ (cB (halfLineMk 0, vB w))) ∧
      (∀ q ∉ range ιA, ∀ᶠ z in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), q),
        W.collar (z.1, jA z.2) = i₁ (cA z)) ∧
      (∀ q ∉ range ιB, ∀ᶠ z in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), q),
        W.collar (z.1, jB z.2) = i₂ (cB z)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : EuclideanHalfSpace 1, halfLineCoord t < ε → ∀ s : ℝ, ∀ y,
        (s ≤ 0 → W.collar (t, seamBicollar cU cV u v (s, y)) =
          i₁ (cA (halfLineMk (cornerUnfold (-s, halfLineCoord t)).2,
            seamBicollar cU cF uA ιA (-(cornerUnfold (-s, halfLineCoord t)).1, y)))) ∧
        (0 ≤ s → W.collar (t, seamBicollar cU cV u v (s, y)) =
          i₂ (cB (halfLineMk (cornerUnfold (s, halfLineCoord t)).2,
            seamBicollar cF cV ιB vB ((cornerUnfold (s, halfLineCoord t)).1, y)))) := by
  obtain ⟨W, i₁, i₂, jA, jB, hW, hU', hV', hfar⟩ := exists_gluing_of_seams hA hB ho hP hU hUi hV
    hVi hFc hFi hbd (fun ⟨z⟩ => ⟨u (cU (halfLineMk 0, (hwF.1 z).choose))⟩) hcA hiA hoA hbA hcB hiB
    hoB hbB
  refine ⟨W, i₁, i₂, jA, jB, hW, ?_, hU', hV', hfar⟩
  obtain ⟨⟨hi₁c, hi₂c⟩, ⟨hi₁, hi₂⟩, ⟨hcov, hglue⟩, -⟩ := hW
  have hic : Continuous fun p => W.collar (halfLineMk 0, p) :=
    W.isLocalDiffeomorph_collar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)
  have hii : Injective fun p => W.collar (halfLineMk 0, p) :=
    fun p q h => (Prod.mk.inj (W.injective_collar h)).2
  have hseam : ∀ z, i₁ (cA (halfLineMk 0, ιA z)) = i₂ (cB (halfLineMk 0, ιB z)) :=
    fun z => (hglue _ _).2 ⟨z, rfl, rfl⟩
  have hF : ∀ z, i₁ (cA (halfLineMk 0, ιA z)) ∈ range (fun p => W.collar (halfLineMk 0, p)) ↔
      z ∈ range fun y => cF (halfLineMk 0, y) := by
    refine fun z => ⟨fun ⟨p, hp⟩ => ?_, ?_⟩
    · rcases (hP.2.2.1.1.symm ▸ mem_univ p : p ∈ range u ∪ range v) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · replace hp := (hU' w).symm.trans hp
        obtain ⟨y, -, hy⟩ := (hA.2.2.1.2 w z).1 (Prod.mk.inj (hiA (hi₁ hp))).2
        exact ⟨y, hy.symm⟩
      · replace hp := ((hV' w).symm.trans hp).trans (hseam z)
        obtain ⟨y, hy, -⟩ := (hB.2.2.1.2 z w).1 (Prod.mk.inj (hiB (hi₂ hp))).2.symm
        exact ⟨y, hy.symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨u (cU (halfLineMk 0, y)),
        (hU' _).trans (by rw [(hA.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩])⟩
  refine isComponentwise_of_gluing hwA
    (hcA.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)) hwB
    (hcB.contMDiff.continuous.comp (continuous_const.prodMk continuous_id))
    (hA.1.2.isClosedEmbedding hA.2.1.2) (hB.1.1.isClosedEmbedding hB.2.1.1) hwF
    (hFc.contMDiff.continuous.comp (continuous_const.prodMk continuous_id))
    (hi₁c.isClosedEmbedding hi₁) (hi₂c.isClosedEmbedding hi₂) hcov hglue
    (hic.isClosedEmbedding hii) (fun p => ?_) (fun q => ?_) (fun q => ?_) hF
  · rcases (hP.2.2.1.1.symm ▸ mem_univ p : p ∈ range u ∪ range v) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact Or.inl ⟨uA w, (hU' w).symm⟩
    · exact Or.inr ⟨vB w, (hV' w).symm⟩
  · rcases (hA.2.2.1.1.symm ▸ mem_univ q : q ∈ range uA ∪ range ιA) with ⟨w, rfl⟩ | hq
    · exact Or.inr ⟨u w, hU' w⟩
    · exact Or.inl hq
  · rcases (hB.2.2.1.1.symm ▸ mem_univ q : q ∈ range ιB ∪ range vB) with hq | ⟨w, rfl⟩
    · exact Or.inl hq
    · exact Or.inr ⟨v w, hV' w⟩

end BordismPresentation.Signature
