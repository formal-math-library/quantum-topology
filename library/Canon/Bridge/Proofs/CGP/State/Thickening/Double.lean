/-
A bordism inside a closed manifold.
-/
import Canon.Other.Proofs.Lemmas.Manifold.GlueOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.TQFT.Bordism

/-!
# A bordism inside a closed manifold

Two copies of an oriented bordism, the second with the opposite orientation, glued along all
their boundary, make a closed oriented manifold.  The first copy sits in it with bijective
differentials, and each collar goes on through the boundary as an open band.

## Main results

* `Canon.Bordism.exists_closed_superspace`: the closed manifold, the inclusion and the bands.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The fold of two copies of a manifold onto it is a local diffeomorphism. -/
theorem isLocalDiffeomorph_fold :
    IsLocalDiffeomorph I I ∞ (Sum.elim id id : M ⊕ M → M) := by
  have hid : IsLocalDiffeomorph I I ∞ (id : M → M) :=
    (Diffeomorph.refl I M ∞).isLocalDiffeomorph
  rintro (x | x)
  · have hj : IsLocalDiffeomorphAt I I ∞ (Sum.inl : M → M ⊕ M) x := isLocalDiffeomorph_inl x
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (f := id ∘ hj.localInverse)
      (IsLocalDiffeomorphAt.comp (K := I) (P := M) hj.localInverse_isLocalDiffeomorphAt
        (hid _)) ?_
    filter_upwards [hj.localInverse.open_source.mem_nhds hj.localInverse_mem_source] with p hp
    conv_lhs => rw [← hj.localInverse_right_inv hp]
    rfl
  · have hj : IsLocalDiffeomorphAt I I ∞ (Sum.inr : M → M ⊕ M) x := isLocalDiffeomorph_inr x
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (f := id ∘ hj.localInverse)
      (IsLocalDiffeomorphAt.comp (K := I) (P := M) hj.localInverse_isLocalDiffeomorphAt
        (hid _)) ?_
    filter_upwards [hj.localInverse.open_source.mem_nhds hj.localInverse_mem_source] with p hp
    conv_lhs => rw [← hj.localInverse_right_inv hp]
    rfl

variable {d : ℕ} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]

/-- The change from the collar coordinate to its negative has bijective differentials. -/
theorem bijective_mfderiv_negCoord (p : N) :
    Bijective (mfderiv ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod 𝓘(ℝ))
      (fun q : N × EuclideanHalfSpace 1 => (q.1, -halfLineCoord q.2)) (p, 0)) := by
  let ℓ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
  have hd : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (fun x : EuclideanHalfSpace 1 => -halfLineCoord x) 0 ℓ := by
    have h := HasMFDerivAt.comp (0 : EuclideanHalfSpace 1)
      ((ℓ.hasFDerivAt (x := (𝓡∂ 1) 0)).hasMFDerivAt) (𝓡∂ 1).hasMFDerivAt
    exact h.congr_mfderiv (ContinuousLinearMap.comp_id _)
  change Bijective (mfderiv ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod 𝓘(ℝ))
    (Prod.map id fun x : EuclideanHalfSpace 1 => -halfLineCoord x) (p, 0))
  rw [mfderiv_prodMap mdifferentiableAt_id hd.mdifferentiableAt, mfderiv_id, hd.mfderiv]
  have hℓ : Bijective ℓ := ⟨fun a b h => PiLp.ext fun i => by
      rw [Subsingleton.elim i 0]
      exact neg_injective h,
    fun t => ⟨WithLp.toLp 2 fun _ => -t, neg_neg t⟩⟩
  exact Bijective.prodMap bijective_id hℓ

/-- A band of the glued space read in a manifold, with the parameter reversed. -/
theorem isLocalDiffeomorph_band {d : ℕ} {M P Q : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) P] [TopologicalSpace Q]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {K : ModelWithCorners ℝ E' H'} {R : Type*} [TopologicalSpace R] [ChartedSpace H' R]
    {s : Q → R} (hs : IsLocalDiffeomorph ((𝓡 d).prod (𝓡∂ 1)) K ∞ s) {σ : P × ℝ → Q}
    (hσ : IsLocalDiffeomorph ((𝓡 d).prod 𝓘(ℝ)) ((𝓡 d).prod (𝓡∂ 1)) ∞ σ) {i : M → P}
    (hi : IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ i) :
    IsLocalDiffeomorph ((𝓡 d).prod 𝓘(ℝ)) K ∞ fun q : M × ℝ => s (σ (i q.1, -q.2)) := fun q =>
  (((hi q.1).prodMap ((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph q.2)).comp
    _ _ (hσ (i q.1, -q.2))).comp _ _ (hs _)

end Canon.Manifold

namespace Canon.Bordism

open Canon.Manifold

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- An oriented bordism lies in a closed oriented manifold, with bijective differentials, with
the orientations off the boundary, and with collars that go on as bands through the boundary. -/
theorem exists_closed_superspace (W : Bordism X Y) :
    ∃ (D : ClosedOrientedManifold (d + 1)) (j : W.carrier → D.carrier)
      (sI : X.carrier × ℝ → D.carrier) (sO : Y.carrier × ℝ → D.carrier),
      ContMDiff (collarModel d) (𝓡 (d + 1)) ∞ j ∧ Injective j ∧
      (∀ w, Bijective (mfderiv (collarModel d) (𝓡 (d + 1)) j w)) ∧
      (∀ w, (collarModel d).IsInteriorPoint w →
        PreservesOrientationAt W.orientation D.orientation j w) ∧
      IsLocalDiffeomorph ((𝓡 d).prod 𝓘(ℝ)) (𝓡 (d + 1)) ∞ sI ∧
      IsLocalDiffeomorph ((𝓡 d).prod 𝓘(ℝ)) (𝓡 (d + 1)) ∞ sO ∧
      (∀ x u, 0 ≤ u → j (W.inCollar (x, halfLineMk u)) = sI (x, u)) ∧
      (∀ y u, 0 ≤ u → j (W.outCollar (y, halfLineMk u)) = sO (y, u)) ∧
      (∀ x u, sI (x, u) ∈ range j → 0 ≤ u) ∧ ∀ y u, sO (y, u) ∈ range j → 0 ≤ u := by
  classical
  -- the collar of the whole boundary
  let c : (X.carrier ⊕ Y.carrier) × EuclideanHalfSpace 1 → W.carrier :=
    Sum.elim id id ∘ sumProdMap W.inCollar W.outCollar
  have hc : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c := fun p =>
    IsLocalDiffeomorphAt.comp (K := collarModel d) (P := W.carrier)
      (isLocalDiffeomorph_sumProdMap W.isLocalDiffeomorph_inCollar
        W.isLocalDiffeomorph_outCollar p)
      (isLocalDiffeomorph_fold _)
  have hci : Injective c := by
    rintro ⟨x | x, s⟩ ⟨y | y, t⟩ h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (W.isOpenEmbedding_inCollar.injective h)
      rfl
    · exact absurd ⟨_, rfl⟩ (disjoint_left.1 W.disjoint_collars ⟨(x, s), h⟩)
    · exact absurd ⟨_, rfl⟩ (disjoint_left.1 W.disjoint_collars ⟨(y, t), h.symm⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (W.isOpenEmbedding_outCollar.injective h)
      rfl
  have hclosed : IsClosed (range fun p => c (p, 0)) :=
    (isCompact_range (hc.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  let G : CollarGluing (𝓡 d) (X.carrier ⊕ Y.carrier) W.carrier W.carrier :=
    { collar₁ := c
      collar₂ := c
      injective₁ := hci
      injective₂ := hci
      isLocalDiffeomorph₁ := hc
      isLocalDiffeomorph₂ := hc
      isClosed₁ := hclosed
      isClosed₂ := hclosed }
  let oC : ManifoldOrientation (collarModel d) ((X.carrier ⊕ Y.carrier) × EuclideanHalfSpace 1) :=
    W.orientation.comap c (hc.contMDiff.of_le (by simp)) fun p =>
      bijective_differential (hc p) (by simp)
  have h₁ : IsOrientationPreserving oC W.orientation G.collar₁ :=
    W.orientation.isOrientationPreserving_comap c _ _
  have h₂ : IsOrientationReversing oC (-W.orientation) G.collar₂ := by
    rw [IsOrientationReversing, neg_neg]
    exact h₁
  -- off the glued set there are only interior points
  have hbd : ∀ w : W.carrier, w ∈ G.away₁ → ¬(collarModel d).IsBoundaryPoint w := by
    intro w hw hb
    rcases (Set.ext_iff.1 W.boundary_eq w).1 hb with ⟨⟨x, t⟩, ht, rfl⟩ | ⟨⟨y, t⟩, ht, rfl⟩
    · cases ht
      exact hw ⟨Sum.inl x, rfl⟩
    · cases ht
      exact hw ⟨Sum.inr y, rfl⟩
  have hint : ∀ p : G.Space, (collarModel d).IsInteriorPoint p := fun p => by
    rw [(collarModel d).isInteriorPoint_iff_not_isBoundaryPoint]
    intro hp
    rcases (Set.ext_iff.1 G.boundary_eq p).1 hp with ⟨w, hw, -⟩ | ⟨w, hw, -⟩ <;>
      exact hbd w hw.2 hw.1
  have e : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (d + 1)) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨D, _, _, _, _, oD, ι, hι, he, hr, hιo⟩ := exists_interiorModel_of_equiv
    (I := collarModel d) (F := G.Space) e (G.orientation h₁ h₂)
  have hsurj : Surjective ι := fun p => by
    rw [← Set.mem_range, hr]
    exact hint p
  have : CompactSpace D := ⟨by
    rw [he.isEmbedding.isInducing.isCompact_iff, image_univ, hsurj.range_eq]
    exact isCompact_univ⟩
  choose s hs using hsurj
  have hsl : ∀ z, s (ι z) = z := fun z => he.injective (hs _)
  have hsc : Continuous s :=
    he.isEmbedding.isInducing.continuous_iff.2 (continuous_id.congr fun p => (hs p).symm)
  have hsd : IsLocalDiffeomorph (collarModel d) (𝓡 (d + 1)) ∞ s := fun p =>
    (hι (s p)).of_comp hsc.continuousAt
      (((Diffeomorph.refl (collarModel d) G.Space ∞).isLocalDiffeomorph p).congr_of_eventuallyEq
        (Eventually.of_forall hs))
  -- the first copy
  set j : W.carrier → D := s ∘ G.inl
  have hjc : ∀ p : (X.carrier ⊕ Y.carrier) × EuclideanHalfSpace 1,
      j (c p) = s (G.seam (p.1, -halfLineCoord p.2)) := fun p =>
    congrArg s (G.inl_collar₁ p.1 p.2)
  have hji : Injective j := fun a b h => G.inl_injective (by
    have := congrArg ι h
    rwa [show ι (j a) = G.inl a from hs _, show ι (j b) = G.inl b from hs _] at this)
  have hcases : ∀ w : W.carrier, w ∈ G.away₁ ∨ ∃ p, c (p, 0) = w := fun w =>
    (em (w ∈ G.away₁)).imp_right fun h => not_not.1 h
  have hj : ContMDiff (collarModel d) (𝓡 (d + 1)) ∞ j := by
    intro w
    rcases hcases w with hw | ⟨p, rfl⟩
    · exact ((G.isLocalDiffeomorphAt_inl hw).comp _ _ (hsd _)).contMDiffAt
    · refine (hc (p, 0)).contMDiffAt_comp_iff_o.1 ?_
      rw [show j ∘ c = fun q => s (G.seam (q.1, -halfLineCoord q.2)) from funext hjc]
      exact (hsd.contMDiff.comp (G.isLocalDiffeomorph_seam.contMDiff.comp
        (contMDiff_fst.prodMk (contMDiff_halfLineCoord.comp contMDiff_snd).neg))).contMDiffAt
  have hjb : ∀ w, Bijective (mfderiv (collarModel d) (𝓡 (d + 1)) j w) := by
    intro w
    rcases hcases w with hw | ⟨p, rfl⟩
    · have hl : IsLocalDiffeomorphAt (collarModel d) (𝓡 (d + 1)) ∞ j w :=
        (G.isLocalDiffeomorphAt_inl hw).comp _ _ (hsd _)
      exact (bijective_differential (I := collarModel d) (J := 𝓡 (d + 1)) hl (by simp) :)
    set κ : (X.carrier ⊕ Y.carrier) × EuclideanHalfSpace 1 → (X.carrier ⊕ Y.carrier) × ℝ :=
      fun q => (q.1, -halfLineCoord q.2) with hκdef
    have hκm : ContMDiff (collarModel d) ((𝓡 d).prod 𝓘(ℝ)) ∞ κ :=
      contMDiff_fst.prodMk (contMDiff_halfLineCoord.comp contMDiff_snd).neg
    have h1 : mfderiv (collarModel d) (𝓡 (d + 1)) (j ∘ c) (p, 0) =
        (mfderiv (collarModel d) (𝓡 (d + 1)) j (c (p, 0))).comp
          (mfderiv (collarModel d) (collarModel d) c (p, 0)) :=
      mfderiv_comp _ (hj.mdifferentiableAt (by simp)) ((hc _).mdifferentiableAt (by simp))
    have h2 : mfderiv (collarModel d) (𝓡 (d + 1)) ((s ∘ G.seam) ∘ κ) (p, 0) =
        (mfderiv ((𝓡 d).prod 𝓘(ℝ)) (𝓡 (d + 1)) (s ∘ G.seam) (κ (p, 0))).comp
          (mfderiv (collarModel d) ((𝓡 d).prod 𝓘(ℝ)) κ (p, 0)) :=
      mfderiv_comp _ (((G.isLocalDiffeomorph_seam _).comp _ _ (hsd _)).mdifferentiableAt (by simp))
        (hκm.mdifferentiableAt (by simp))
    have hκb : Bijective (mfderiv (collarModel d) ((𝓡 d).prod 𝓘(ℝ)) κ (p, 0)) :=
      bijective_mfderiv_negCoord p
    have he' : j ∘ c = (s ∘ G.seam) ∘ κ := funext hjc
    have hb : Bijective (mfderiv (collarModel d) (𝓡 (d + 1)) (j ∘ c) (p, 0)) := by
      rw [he', h2]
      exact (bijective_differential ((G.isLocalDiffeomorph_seam _).comp _ _ (hsd _))
        (by simp)).comp hκb
    rw [h1] at hb
    exact (Bijective.of_comp_iff _ (bijective_differential (hc _) (by simp))).1 hb
  refine ⟨{ carrier := D, orientation := oD }, j, fun q => s (G.seam (Sum.inl q.1, -q.2)),
    fun q => s (G.seam (Sum.inr q.1, -q.2)), hj, hji, hjb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hwa : w ∈ G.away₁ := by
      by_contra h
      obtain ⟨p, rfl⟩ := not_not.1 h
      refine ((collarModel d).isInteriorPoint_iff_not_isBoundaryPoint _).1 hw ?_
      refine (Set.ext_iff.1 W.boundary_eq _).2 ?_
      rcases p with x | y
      exacts [Or.inl ⟨(x, 0), rfl, rfl⟩, Or.inr ⟨(y, 0), rfl, rfl⟩]
    have hl := G.isLocalDiffeomorphAt_inl hwa
    refine PreservesOrientationAt.comp ?_ (G.preservesOrientationAt_inl (hc₁ := h₁) (hc₂ := h₂) hwa)
      ((hsd _).mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))
    have h := PreservesOrientationAt.of_comp_right (g := s) (hιo (s (G.inl w)))
      ((preservesOrientationAt_id (s (G.inl w))).congr (Eventually.of_forall hsl))
      ((hsd _).mdifferentiableAt (by simp)) (hι.mdifferentiable (by simp) _)
    rwa [hs] at h
  · exact isLocalDiffeomorph_band hsd G.isLocalDiffeomorph_seam isLocalDiffeomorph_inl
  · exact isLocalDiffeomorph_band hsd G.isLocalDiffeomorph_seam isLocalDiffeomorph_inr
  · intro x u hu
    rw [show W.inCollar (x, halfLineMk u) = c (Sum.inl x, halfLineMk u) from rfl, hjc,
      halfLineCoord_mk, max_eq_left hu]
  · intro y u hu
    rw [show W.outCollar (y, halfLineMk u) = c (Sum.inr y, halfLineMk u) from rfl, hjc,
      halfLineCoord_mk, max_eq_left hu]
  all_goals
    rintro x u ⟨w, hw⟩
    by_contra hu
    have h := congrArg ι hw
    rw [show ι (j w) = G.inl w from hs _, hs,
      G.seam_of_nonneg (by linarith : (0 : ℝ) ≤ -u)] at h
    obtain ⟨p, -, hp⟩ := G.inl_eq_inr_iff.1 h
    have := congrArg (fun q => halfLineCoord q.2) (G.injective₂ hp)
    simp [max_eq_left (le_of_lt (by linarith : (0 : ℝ) < -u))] at this
    linarith

end Canon.Bordism
