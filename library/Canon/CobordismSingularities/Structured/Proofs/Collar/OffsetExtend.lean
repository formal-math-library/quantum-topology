import Canon.CobordismSingularities.Structured.Proofs.Collar.DoubleChart
import Canon.CobordismSingularities.Structured.Proofs.Collar.ExtendSetup
import Canon.CobordismSingularities.Structured.Proofs.Collar.ForgetLocal
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetAgree
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetBlend
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetChart
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetPullback
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetRealisation
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReindex
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.EmbeddingExtendSmooth
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedLift
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BoundedEmbedding

/-!
# Identifications extend

Over classes of frames in a compact set offsets of the doubles of the links given on a closed
neighbourhood of the boundary of the parameters extend from a smaller neighbourhood over a chart
of the doubles, collapsed near the wall, to offsets with lifts over all parameters; these give an
identification with the same walls over the boundary.

## Main results

* `CobordismSingularities.Collar.IsOffsetData.exists_isIdentification_extend`: offsets extend.
-/

open Set Filter Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Structured.Excision (ConfigShape IsLinkData)
open CobordismSingularities.StrataSmoothing (StrataCoords embImage IsSmoothAlongFst)
open HigherBord (extendZero extendZero_injective)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X : ConfigShape n (k + 1)} [T2Space (X.Frame (Fin.last k).succ)]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
    (X.Frame (Fin.last k).succ)]

omit [T2Space (X.Frame (Fin.last k).succ)]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
    (X.Frame (Fin.last k).succ)] in
/-- Without frames there are no points and anything is offsets. -/
theorem isOffsetData_of_isEmpty [IsEmpty (X.Frame (Fin.last k).succ)] {m : ℕ} {K : Fin n → ℕ}
    {a : SimplexCategory} (σ : StructuredFamily
      (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a) :
    IsOffsetData σ univ (fun _ _ _ ↦ (0 : Fin k → ℝ)) (N := 0) (fun _ _ ↦ 0)
        (le_refl k) le_rfl ∧
      ∀ β c, movedLift σ β c = ∅ := by
  have hd : ∀ x, x ∉ doubleOn σ univ := fun x ⟨_, β, hx⟩ ↦
    let ⟨_, u, _⟩ := exists_classMk_eq
      (value σ ⟨Excision.placePoint k x, σ.family.mem_total_of_mem_part hx⟩)
    isEmptyElim u
  refine ⟨⟨fun x hx ↦ absurd hx (hd x), fun x hx ↦ absurd hx (hd x),
    fun j ↦ ⟨fun x hx ↦ absurd hx (hd x), fun q p hp ↦ absurd hp.1 (hd _)⟩,
    fun j x hx ↦ absurd hx (hd x), fun j x hx ↦ absurd hx (hd x), fun j x hx ↦ absurd hx (hd x),
    fun j y hy ↦ absurd hy.1 (hd _), fun j x hx ↦ absurd hx (hd x),
    fun i j _ x hx ↦ absurd hx (hd x), fun i j _ x hx ↦ absurd hx (hd x),
    ⟨fun _ ↦ 1, continuousOn_const, fun _ _ ↦ one_pos, fun i j _ x hx ↦ absurd hx (hd x)⟩,
    fun j ↦ ⟨fun y hy ↦ absurd hy.1 (hd _),
      ⟨0, fun x hx ↦ absurd hx (hd x), fun q hq ↦ absurd hq.1 (hd _)⟩,
      fun y hy ↦ absurd hy.1 (hd _), fun y _ hy ↦ absurd hy (hd _), ?_⟩,
    fun j y hy ↦ absurd hy.1 (hd _), fun j y hy ↦ absurd hy.1 (hd _),
    fun q _ _ ↦ ⟨univ, isOpen_univ, trivial, 1, one_pos, fun x hx ↦ absurd hx (hd x)⟩⟩,
    fun β c ↦ eq_empty_of_forall_notMem fun z _ ↦ isEmptyElim z.2.2⟩
  rw [show offsetImages σ univ (fun _ _ _ ↦ (0 : Fin k → ℝ)) j = ∅ from
    eq_empty_of_forall_notMem fun y hy ↦ hd _ hy.1]
  simp

/-- **Offsets extend.** Offsets over a closed neighbourhood of the boundary, over classes of
frames in a compact set, give an identification with their walls over the boundary. -/
theorem IsOffsetData.exists_isIdentification_extend (hk : k < n) (hX : IsLinkData X)
    (hB : HasBandedLinks X) {m : ℕ} {K : Fin n → ℕ} {l : ℕ} {σ : StructuredFamily
      (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K
        (SimplexCategory.mk l)}
    (hσ : IsClassConfig σ) {L : Set (FrameClass X)} (hL : IsCompact L)
    (hLval : ∀ p, classFrameClass X (value σ p) ∈ L) {Q : Set (Canon.TopologicalSimplex l)}
    (hQ : IsClosed Q) (hnb : ∀ s : Canon.TopologicalSimplex l, (∃ j, s.1 j = 0) → Q ∈ nhds s)
    {M₀ N₀ r₀ : ℕ} {hM₀ : k ≤ M₀} {hr₀ : k ≤ r₀}
    {ι₀ : Fin (k + 1) → Point n l → (Fin M₀ → ℝ) → (Fin r₀ → ℝ)}
    {h₀ : Fin (k + 1) → Point n l × (Fin r₀ → ℝ) →
      (Fin N₀ → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r₀ → ℝ)}
    (H₀ : IsOffsetData σ Q ι₀ h₀ hM₀ hr₀) :
    ∃ ω', IsIdentification σ ω' ∧ ∀ β d, ∀ z ∈ movedLift σ β d, (∃ j, z.1.2.1 j = 0) →
      ω' z.1 z.2.2 = offsetWalls σ ι₀ h₀ z.1 z.2.2 := by
  let B : Set (Canon.TopologicalSimplex l) := {s | ∃ j, s.1 j = 0}
  cases isEmpty_or_nonempty (X.Frame (Fin.last k).succ) with
  | inl h =>
    obtain ⟨H, hz⟩ := isOffsetData_of_isEmpty σ
    exact ⟨_, H.isIdentification hk hX hσ hB, fun β d z hzm ↦ by simp [hz] at hzm⟩
  | inr h =>
  have hLσ : ∀ x ∈ doubleOn σ univ, pointClasses σ x ⊆ L :=
    fun x _ ↦ pointClasses_subset hLval x
  obtain ⟨H₁, H₂, θ, hH₁, hH₂, hBH₂', hH₂₁, hH₁Q, -, hθB, hθ⟩ := exists_boundary_cutoff hnb
  have hBH₂ : B ⊆ H₂ := hBH₂'.trans interior_subset
  -- the chart and the banded family of the doubles of the links
  obtain ⟨M, hM, hlinks, hbanded⟩ := hB.banded L hL
  obtain ⟨N₁, hchart⟩ := hσ.exists_doubleChart hk
  obtain ⟨D, π, u, hch⟩ := hchart N₁ le_rfl
  have hmaps : MapsTo u D L := fun q hq ↦
    hLσ _ (hch.foot_mem q hq) (by rw [hch.classes q hq]; rfl)
  obtain ⟨ε, hS⟩ := hbanded _ D u hch.isOpen hch.continuous hmaps
  have hlinksQ : ∀ x ∈ doubleOn σ Q, ∀ b ∈ pointClasses σ x, ∀ j, ∀ e ∈ linkDoubleSet X j b,
      ∀ q, M ≤ q → e q = 0 := fun x hx b hb ↦ hlinks b (hLσ x ⟨trivial, hx.2⟩ hb)
  have hbase : ∀ x ∈ doubleOn σ Q, ∀ q, N₁ ≤ q → x.1.1 q = 0 :=
    fun x hx ↦ hch.base x ⟨trivial, hx.2⟩
  set ι := reindexOffsets M r₀ ι₀
  set h := reindexLifts N₁ r₀ h₀
  have H : IsOffsetData σ Q ι h hM hr₀ :=
    IsOffsetData.reindex hk hσ H₀ le_rfl hlinksQ hM hQ hbase
  obtain ⟨c, hc, hcι⟩ := H.exists_wallWidth hk hσ hQ
  -- the embedding over the interior of `Q`, extended
  let U : Set (Fin l → ℝ) := simplexRetract ⁻¹' interior Q
  have hU : IsOpen U := isOpen_interior.preimage continuous_simplexRetract
  obtain ⟨w₀, hι₀, hsm₀⟩ := H.exists_bandedEmbedding (U := D ∩ Prod.snd ⁻¹' U) hσ hk.le hch
    (hch.isOpen.inter (hU.preimage continuous_snd)) inter_subset_left
    fun q hq ↦ interior_subset hq.2
  obtain ⟨R, hR, hrR, w, ι₂, hι₂, hw, hsm₂, O, hO, hHO, hagO⟩ : ∃ R, ∃ hR : k ≤ R, r₀ ≤ R ∧
      ∃ w ι₂, (linkStrataCoords hM).IsBandedEmbedding (linkStrataCoords hR)
        (linkFamily X u D M) D w ι₂ ∧ (∀ q ∈ D, w q ≤ ε q) ∧
      (∀ j : Fin (k + 1), IsSmoothAlongFst (k - (j : ℕ)) (embImage ι₂ (linkFamily X u D M) j)) ∧
      ∃ O, IsOpen O ∧ simplexRetract ⁻¹' H₁ ⊆ O ∧ ∀ j, ∀ q ∈ linkFamily X u D M j, q.2.2 ∈ O →
        extendZero R (ι₂ j q) = extendZero r₀ (ι j (chartPoint (π q.2, q.2.2)) q.1) := by
    have hfam : (fun j ↦ linkFamily X u D M j ∩ Prod.snd ⁻¹' (Prod.snd ⁻¹' U)) =
        linkFamily X u (D ∩ Prod.snd ⁻¹' U) M := funext fun j ↦ Set.ext fun q ↦ and_right_comm
    exact hS.exists_embedding_extend_smoothAlongFst hU (hH₁.preimage continuous_simplexRetract)
      (fun q hq ↦ hH₁Q hq) (by rw [hfam]; exact hι₀) fun j ↦ by rw [hfam]; exact hsm₀ j
  -- bounded, with the offsets over `Q` kept
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ j, ∀ x ∈ doubleOn σ Q, ∀ e ∈ pointLink σ j M x,
      ‖ι j x e‖ ≤ R₀ := by
    choose C hC using fun j ↦ (H.family j).bounded.exists_norm_le
    refine ⟨Finset.univ.sup' Finset.univ_nonempty C, fun j x hx e he ↦ ?_⟩
    exact (hC j _ ⟨(x, ι j x e), ⟨⟨⟨trivial, hx.2⟩, e, he, rfl⟩, hx.1⟩, rfl⟩).trans
      (Finset.le_sup' C (Finset.mem_univ j))
  obtain ⟨w₃, ι₃, hι₃, hw₃, hsm₃, hbdd₃, hsame⟩ : ∃ w₃ ι₃,
      (linkStrataCoords hM).IsBandedEmbedding (linkStrataCoords hR) (linkFamily X u D M) D w₃ ι₃ ∧
      (∀ q ∈ D, w₃ q ≤ w q) ∧
      (∀ j : Fin (k + 1), IsSmoothAlongFst (k - (j : ℕ)) (embImage ι₃ (linkFamily X u D M) j)) ∧
      (∀ j, Bornology.IsBounded (Prod.fst '' embImage ι₃ (linkFamily X u D M) j)) ∧
      ∀ j q, ‖ι₂ j q‖ ≤ R₀ → ι₃ j q = ι₂ j q :=
    hι₂.exists_bounded hch.isOpen (fun j q hq ↦ hq.1) hsm₂ R₀
  -- the lifts of the vectors of the chart
  have hT := hι₃.isBanded_embImage hS fun q hq ↦ (hw₃ q hq).trans (hw q hq)
  obtain ⟨wΛ, C, Λ, W, hwΛc, hwΛ, hΛ⟩ :=
    StrataCoords.exists_bandedLift hT.toIsBandedStrata hch.isOpen hι₃.continuous_width
      hι₃.width_pos fun j ↦ by
        rw [inter_eq_left.2 fun q hq ↦ hT.dom j q hq]
        exact hsm₃ j
  have hTD : (fun j ↦ embImage ι₃ (linkFamily X u D M) j ∩ Prod.snd ⁻¹' D) =
      embImage ι₃ (linkFamily X u D M) := funext fun j ↦ inter_eq_left.2 fun q hq ↦ hT.dom j q hq
  rw [hTD] at hΛ
  set ι' := chartOffsets hch.pos c ι₃
  set h' := chartLifts hch.pos c Λ
  have H' : IsOffsetData σ univ ι' h' hM hR :=
    hch.isOffsetData_chartOffsets hk hσ hc
      (fun q hq j e he p hp ↦ hlinks _ (hmaps hq) j e he p hp) hS hι₃ hsm₃
      (fun j ↦ (hbdd₃ j).subset (image_mono inter_subset_left)) hwΛc.continuousOn
      (fun q hq ↦ (hwΛ q hq).1) (fun j ↦ ?_) (fun j q hq v ↦ (hΛ.lifted j).lift_mem
        ((q.1, q.2.1), q.2.2) hq v) hΛ.support hΛ.flip fun i j hij q hq hlt ↦
          ⟨hΛ.slide i j hij q hq hlt, fun v ↦ ⟨hΛ.radial_eq_zero i j hij q hq hlt v,
            hΛ.proj i j hij q hq hlt v⟩⟩
  swap
  · exact
      ((((hΛ.lifted j).smooth_lift).isControlled (hΛ.lifted j).field.isOpen).1.continuousOn).mono
      (hΛ.lifted j).field.subset
  -- agreement over `H₁`
  have HR : IsOffsetData σ Q (reindexOffsets M R ι) (reindexLifts N₁ R h) hM hR :=
    IsOffsetData.reindex hk hσ H hrR hlinksQ hM hQ hbase
  have hag : ∀ j, ∀ x : Point n l, x.2 ∈ H₁ → ∀ e ∈ pointLink σ j M x,
      ι' j x e = reindexOffsets M R ι j x e := by
    intro j x hx e he
    have hxd := mem_doubleOn_of_mem_pointLink hk.le hσ (interior_subset (hH₁Q hx)) he
    obtain ⟨hy, hye⟩ := hcι x hxd j e he
    have hy' : collapsePoint c x ∈ doubleOn σ univ := ⟨trivial, hy.2⟩
    have hq := pointChart_collapsePoint hch.pos c x
    have hqD : pointChart N₁ (collapsePoint c x) ∈ D := hch.mem _ hy'
    have hpt := chartPoint_pointChart (hch.base _ hy')
    have hmem : (e, pointChart N₁ (collapsePoint c x)) ∈ linkFamily X u D M j := by
      refine ⟨hqD, ?_⟩
      obtain ⟨b, hb, hbe⟩ := he
      rw [← hc.pointClasses_collapsePoint, hch.pointClasses_eq hy', mem_singleton_iff] at hb
      · exact hb ▸ hbe
      · exact (hσ.isBordismFamilyOfDim_doubleOn hk.le).mem_box x ⟨trivial, hxd.2⟩
    have h₁ := hagO j _ hmem (hHO (show simplexRetract (simplexCoords x.2) ∈ H₁ by
      rwa [simplexRetract_simplexCoords]))
    dsimp only at h₁
    rw [hch.eq_self _ hqD (hpt.symm ▸ hy'), Prod.eta, hpt, hye, hq] at h₁
    have h₂ : ι₂ j (e, collapseChart hch.pos c (pointChart N₁ x)) = reindexOffsets M R ι j x e := by
      refine extendZero_injective R (h₁.trans ?_)
      rw [reindexOffsets, Reduction.extendZero_pad hrR,
        show (Reduction.pad M M e : Fin M → ℝ) = e from funext fun p ↦ by simp [Reduction.pad]]
    refine (hsame j _ ((congrArg norm h₂).trans_le ?_)).trans h₂
    have hn := hR₀ j x hxd e he
    rw [reindexOffsets, show (Reduction.pad M M e : Fin M → ℝ) = e from
      funext fun p ↦ by simp [Reduction.pad]]
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hn)).2 fun p ↦ ?_
    simp only [Reduction.pad, ContinuousLinearMap.pi_apply]
    split_ifs
    · exact (norm_le_pi_norm (ι j x e) _).trans hn
    · simpa using (norm_nonneg _).trans hn
  have hf := HR.blend hk.le hσ H' hH₁ hH₁Q θ
    (fun s hs ↦ interior_subset (hH₂₁ (hθ s hs))) hag
  refine ⟨offsetWalls σ ι' (blendLift θ (reindexLifts N₁ R h) h'),
    hf.isIdentification hk hX hσ hB, fun β d z hz hzB ↦ ?_⟩
  have hzQ : z.1.2 ∈ Q := interior_subset (hH₁Q (interior_subset (hH₂₁ (hBH₂ hzB))))
  rw [← offsetWalls_reindex hk hσ H₀ le_rfl hlinksQ hX hM hbase hzQ,
    ← offsetWalls_reindex hk hσ H hrR hlinksQ hX hM hbase hzQ]
  refine offsetWalls_congr (Q := B) hk hσ hX (fun x hx ↦ hf.links x ⟨trivial, hx.2⟩) hM
    (fun j x hx ↦ ⟨?_, ?_⟩) (fun j x hx e he ↦ ?_) hz hzB
  · exact ((HR.smooth j).1 x ⟨interior_subset (hH₁Q (interior_subset (hH₂₁ (hBH₂ hx.1)))),
      hx.2⟩).differentiable (by norm_num)
  · exact ((H'.smooth j).1 x ⟨trivial, hx.2⟩).differentiable (by norm_num)
  · have hxH := interior_subset (hH₂₁ (hBH₂ hx.1))
    refine ⟨hag j x hxH e he, ?_⟩
    simp [blendLift, hθB x.2 hx.1]

end CobordismSingularities.Collar
