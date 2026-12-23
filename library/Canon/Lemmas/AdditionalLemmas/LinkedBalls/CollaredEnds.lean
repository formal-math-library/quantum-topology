/-
Surfaces that are products near an end of a 4-manifold are collared in every copy of it.
-/
import Canon.FoamCategories.Ball.Cobordism
import Canon.Lemmas.FoamCategories.Ball.ShellTwist
import Canon.Lemmas.Manifold.HalfLineDerivative
import Canon.Lemmas.Manifold.SeamDiffeomorph
import Canon.FurtherTheorems.LinksInSpheres.Cobordism

/-!
# Collared ends

A surface in a compact 4-manifold that is the product of a link and the half line near an end which
is a 3-sphere is collared along this sphere in every 4-manifold that contains a copy of the first.

## Main results

* `AdditionalLemmas.LinkedBalls.inter_image_eq_image_carrier`: the surface meets the end in the link.
* `AdditionalLemmas.LinkedBalls.isCollaredAlong_mapImmersion`: the copy of the surface is collared.
-/

open Set Function Metric Module Manifold FoamCat Lasagna FurtherTheorems.LinksInSpheres
open scoped Manifold ContDiff Topology

noncomputable section

namespace AdditionalLemmas.LinkedBalls

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {S W W' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  [IsManifold (𝓡 3) ∞ S] [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W']

omit [IsManifold (𝓡 3) ∞ S] in
/-- The differential of the half line times a 3-sphere, in coordinates of the sphere. -/
theorem exists_hasMFDerivWithinAt_halfLineMk_prod (f : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S) (p : S3) {t : ℝ}
    (ht : 0 ≤ t) :
    ∃ L : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3),
      HasMFDerivWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod (𝓡 3))
        (fun q : S3 × ℝ => (halfLineMk q.2, f q.1)) (univ ×ˢ Ici 0) (p, t) L ∧ Injective L ∧
      ∀ r, L (0, r) = (r • EuclideanSpace.single 0 1, 0) := by
  have h1 := (hasMFDerivWithinAt_halfLineMk ht).comp (p, t)
    (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (p, t)).hasMFDerivWithinAt
    (s := univ ×ˢ Ici 0) fun q hq => hq.2
  have h2 := ((f.mdifferentiable (by simp) p).hasMFDerivAt.comp (p, t)
    (hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (p, t))).hasMFDerivWithinAt (s := univ ×ˢ Ici 0)
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) f p
  have hA : Injective A := (f.mfderivToContinuousLinearEquiv (by simp) p).injective
  refine ⟨_, h1.prodMk h2, fun v w e => Prod.ext (hA (congrArg Prod.snd e)) ?_,
    fun r => Prod.ext rfl A.map_zero⟩
  have e' := congrArg (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) => z.1 0) e
  exact (mul_one v.2).symm.trans (e'.trans (mul_one w.2))

/-- Where a surface is a product near an end, its points in the end are those of the link. -/
theorem inter_image_eq_image_carrier {K : OrientedFramedLink (𝓡 3) S}
    {c : EuclideanHalfSpace 1 × S → W} {s : ℝ} {F : OrientedSurface (𝓡∂ 4) W}
    (h : IsProductNearEnd K c s F) :
    F.carrier ∩ c '' {p | p.1.1 0 = 0} = (fun x => c (halfLineMk 0, x)) '' K.carrier := by
  obtain ⟨ε, hε, h⟩ := h
  ext w
  constructor
  · rintro ⟨hw, p, hp, rfl⟩
    exact ⟨p.2, ((h p.1 (hp.trans_lt hε)).1 _).1 hw, congrArg c (eq_halfLineMk_zero_prod hp).symm⟩
  · rintro ⟨x, hx, rfl⟩
    have h0 : (halfLineMk 0).1 0 = 0 := halfLineCoord_mk_of_nonneg le_rfl
    exact ⟨((h _ (h0.trans_lt hε)).1 x).2 hx, _, h0, rfl⟩

/-- **Collared ends.**  A surface that is a product near an end of a compact 4-manifold is collared
along this end in every 4-manifold that contains a copy of the first. -/
theorem isCollaredAlong_mapImmersion [CompactSpace W] [T2Space W'] {K : OrientedFramedLink (𝓡 3) S}
    {c : EuclideanHalfSpace 1 × S → W} (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c)
    (hci : Injective c) {s : ℝ} {F : OrientedSurface (𝓡∂ 4) W} (hF : IsProductNearEnd K c s F)
    {D : W → W'} (hD : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ D) (hDi : Injective D)
    (hDd : ∀ w, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) D w)) (f : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S) {n : ℕ}
    {γ : Fin n → ℝ → W'}
    (hγ : tangentMap (𝓡 3) (𝓡∂ 4) (fun x => D (c (halfLineMk 0, x))) '' K.tangents =
      {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨γ i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (γ i) t (1 : ℝ)⟩}) :
    IsCollaredAlong (range D) (range fun x => D (c (halfLineMk 0, x))) γ s
      (F.mapImmersion D hD hDi hDd) := by
  obtain ⟨ε, hε, h⟩ := hF
  set m : S3 × ℝ → EuclideanHalfSpace 1 × S := fun q => (halfLineMk q.2, f q.1) with hm
  set A : Set (S3 × ℝ) := univ ×ˢ Ico 0 ε with hA
  have hu (q) (hq : q ∈ A) : UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) A q :=
    (uniqueMDiffOn_univ.prod (uniqueDiffOn_Ico (0 : ℝ) ε).uniqueMDiffOn) q hq
  have hms : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod (𝓡 3)) ∞ m A :=
    (contMDiffOn_iff_halfLineCoord_comp.2 (contMDiff_snd.contMDiffOn.congr fun q hq =>
      halfLineCoord_mk_of_nonneg hq.2.1)).prodMk (f.contMDiff.comp contMDiff_fst).contMDiffOn
  have hmi : InjOn m A := fun q hq r hr e => Prod.ext (f.injective (congrArg Prod.snd e)) <| by
    have e' := congrArg (fun z => halfLineCoord z.1) e
    rwa [halfLineCoord_mk_of_nonneg hq.2.1, halfLineCoord_mk_of_nonneg hr.2.1] at e'
  have hmA : m '' A = {z | halfLineCoord z.1 < ε} := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (halfLineCoord_mk_of_nonneg hq.2.1).trans_lt hq.2.2
    · exact fun hz => ⟨(f.symm z.2, halfLineCoord z.1), ⟨mem_univ _, halfLineCoord_nonneg _, hz⟩,
        Prod.ext (halfLineMk_coord _) (f.apply_symm_apply _)⟩
  have hmε {q} (hq : q ∈ A) : (m q).1.1 0 < ε := hmA.le (mem_image_of_mem m hq)
  have hcd : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (D ∘ c) := hD.comp hc.contMDiff
  have hcb (z) : Injective (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (D ∘ c) z) := by
    rw [mfderiv_comp z (hD.mdifferentiableAt (by simp)) (hc.contMDiff.mdifferentiableAt (by simp))]
    exact (hDd _).comp ((hc z).mfderivToContinuousLinearEquiv (by simp)).injective
  have hd (p : S3) {t : ℝ} (ht : t ∈ Ico 0 ε) :
      ∃ L : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3),
        mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ((D ∘ c) ∘ m) A (p, t) =
          (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (D ∘ c) (m (p, t))).comp L ∧ Injective L ∧
        ∀ r, L (0, r) = (r • EuclideanSpace.single 0 1, 0) := by
    obtain ⟨L, hL, hLi, hL0⟩ := exists_hasMFDerivWithinAt_halfLineMk_prod f p ht.1
    exact ⟨L, ((hcd.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt (p, t)
      (hL.mono (prod_mono subset_rfl Ico_subset_Ici_self))).mfderivWithin (hu _ ⟨mem_univ _, ht⟩),
      hLi, hL0⟩
  have hi : Injective fun x => D (c (halfLineMk 0, x)) := fun x y e =>
    congrArg Prod.snd (hci (hDi e))
  have hlink (x : S) : x ∈ K.carrier ↔ ∃ i t, D (c (halfLineMk 0, x)) = γ i t := by
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨i, t, a, -, e⟩ := hγ.le (mem_image_of_mem _ hv)
      exact ⟨i, t, congrArg Bundle.TotalSpace.proj e⟩
    · rintro ⟨i, t, e⟩
      obtain ⟨v, hv, e'⟩ := hγ.ge ⟨i, t, 1, one_pos, rfl⟩
      exact ⟨v, hv, hi ((congrArg Bundle.TotalSpace.proj e').trans e.symm)⟩
  refine ⟨ε, (D ∘ c) ∘ m, hε, hcd.comp_contMDiffOn hms,
    (hDi.comp hci).comp_injOn hmi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨p, t⟩ ⟨-, ht⟩
    obtain ⟨L, hL, hLi, -⟩ := hd p ht
    rw [hL]
    let B : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (D ∘ c) (m (p, t))).comp L
    have hB : Injective B := (hcb _).comp hLi
    exact ⟨hB, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B.toLinearMap)
      (by simp)).1 hB⟩
  · ext y
    constructor
    · rintro ⟨⟨p, t⟩, ⟨-, rfl⟩, rfl⟩
      exact ⟨f p, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(f.symm x, 0), ⟨mem_univ _, rfl⟩, congrArg (fun z => D (c (halfLineMk 0, z)))
        (f.apply_symm_apply x)⟩
  · rintro _ ⟨q, -, rfl⟩
    exact mem_range_self _
  · rintro _ ⟨x, rfl⟩
    rw [image_comp, image_comp, hmA,
      ← (hD.continuous.isClosedEmbedding hDi).isEmbedding.map_nhds_eq]
    refine Filter.image_mem_map ((hc.isOpenMap _ ?_).mem_nhds ⟨_, ?_, rfl⟩)
    · exact isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
    · exact (halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε
  · ext y
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, q, hq, e⟩
      obtain rfl : c (m q) = w := hDi e
      exact ⟨q, ⟨hq, (hlink _).1 (((h _ (hmε hq)).1 _).1 hw)⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
      exact ⟨mem_image_of_mem D (((h _ (hmε hq)).1 _).2 ((hlink _).2 hq')), q, hq, rfl⟩
  · intro p i t e
    have h0 : (p, (0 : ℝ)) ∈ A := ⟨mem_univ _, le_rfl, hε⟩
    obtain ⟨⟨x, v⟩, hv, e'⟩ := hγ.ge ⟨i, t, 1, one_pos, rfl⟩
    obtain rfl : x = f p := hi ((congrArg Bundle.TotalSpace.proj e').trans e.symm)
    obtain ⟨L, hL, -, hL0⟩ := hd p h0.2
    have hmk {x y : W'} {v w : EuclideanSpace ℝ (Fin 4)} (hxy : x = y) (hvw : v = w) :
        (⟨x, v⟩ : TangentBundle (𝓡∂ 4) W') = ⟨y, w⟩ := by rw [hxy, hvw]
    have hT (z : TangentBundle ((𝓡∂ 1).prod (𝓡 3)) (EuclideanHalfSpace 1 × S)) :
        tangentMap (𝓡∂ 4) (𝓡∂ 4) D (tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c z) =
          tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (D ∘ c) z :=
      (tangentMap_comp_at z (hD.mdifferentiableAt (by simp))
        (hc.contMDiff.mdifferentiableAt (by simp))).symm
    refine ⟨_, (h _ (hmε h0)).2 _ hv, Prod.ext ?_ ?_⟩
    · refine (hT _).trans (hmk e ?_)
      let B : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
        mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) (D ∘ c) (m (p, 0))
      have h1 : (EuclideanSpace.single 0 s, 0) = s • L (0, 1) := by
        rw [hL0, one_smul]
        refine Prod.ext (PiLp.ext fun i => ?_) (smul_zero s).symm
        simp [Subsingleton.elim i 0]
      exact (congrArg B h1).trans ((B.map_smul s _).trans
        (congrArg (s • ·) (DFunLike.congr_fun hL (0, 1)).symm))
    · refine (hT _).trans (Eq.trans ?_ (e'.trans (hmk rfl (one_smul ℝ _))))
      exact (congrArg _ (tangentMap_prod_right (x₀ := halfLineMk 0)).symm).trans
        (tangentMap_comp_at (g := D ∘ c) (f := fun x => (halfLineMk 0, x)) ⟨f p, v⟩
          (hcd.mdifferentiableAt (by simp))
          ((contMDiff_const.prodMk contMDiff_id).mdifferentiableAt one_ne_zero)).symm

end AdditionalLemmas.LinkedBalls

end
