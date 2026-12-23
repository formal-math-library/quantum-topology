/-
Chains of cuts in a compact subset of space, pushed apart.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Depth.TameChain

/-!
# Pushing the stages of a chain apart

The stages of a chain of cuts in a compact set `M` of space are pushed successively into their
interiors.  The images lie each in the interior of the one before, the first in the interior of
`M`, have bicollars and are π₁-injective wherever `M` is: they form a tame chain.

## Main results

* `LowDimensionalTopology.Tower.exists_tameChain`
-/

open Set Metric Topology Function
open Canon Canon.Chartwise
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

/-- The composite `s 0 ∘ ⋯ ∘ s (j - 1)`. -/
def pushBefore {Y : Type*} (s : ℕ → Y → Y) : ℕ → Y → Y
  | 0 => id
  | j + 1 => pushBefore s j ∘ s j

variable {M : Set (EuclideanSpace ℝ (Fin 3))} {X : ℕ → Set (EuclideanSpace ℝ (Fin 3))}
  {s : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {n : ℕ}

/-- The composites are injective on the stages and homotopic to their inclusions. -/
theorem pushBefore_spec (hX0 : X 0 ⊆ M) (hnest : ∀ j < n, X (j + 1) ⊆ X j)
    (hs : ∀ j ≤ n, ContinuousOn (s j) (X j) ∧ InjOn (s j) (X j) ∧
      ∃ H : I × X j → E₃, Continuous H ∧ (∀ p, H p ∈ X j) ∧ (∀ x : X j, H (0, x) = x) ∧
        ∀ x : X j, H (1, x) = s j x)
    {j : ℕ} (hj : j ≤ n) :
    InjOn (pushBefore s j) (X j) ∧ InjOn (pushBefore s (j + 1)) (X j) ∧
      ∃ G G' F : C(X j, M), (∀ x : X j, (G x : E₃) = pushBefore s j x) ∧
        (∀ x : X j, (G' x : E₃) = pushBefore s (j + 1) x) ∧ (∀ x : X j, (F x : E₃) = x) ∧
        G.Homotopic F ∧ G'.Homotopic F := by
  have hstep : ∀ j ≤ n, InjOn (pushBefore s j) (X j) →
      (∃ G F : C(X j, M), (∀ x : X j, (G x : E₃) = pushBefore s j x) ∧
        (∀ x : X j, (F x : E₃) = x) ∧ G.Homotopic F) →
      InjOn (pushBefore s (j + 1)) (X j) ∧
      ∃ G G' F : C(X j, M), (∀ x : X j, (G x : E₃) = pushBefore s j x) ∧
        (∀ x : X j, (G' x : E₃) = pushBefore s (j + 1) x) ∧ (∀ x : X j, (F x : E₃) = x) ∧
        G.Homotopic F ∧ G'.Homotopic F := by
    intro j hj hinj ⟨G, F, hG, hF, hGF⟩
    obtain ⟨hsc, hsi, H, hH, hHX, hH0, hH1⟩ := hs j hj
    have hmem : ∀ x : X j, s j x ∈ X j := fun x => hH1 x ▸ hHX _
    let ψ : C(X j, X j) := ⟨fun x => ⟨s j x, hmem x⟩,
      (continuousOn_iff_continuous_domRestrict.1 hsc).subtype_mk _⟩
    have hψ : ψ.Homotopic (ContinuousMap.id _) := ContinuousMap.Homotopic.symm
      ⟨⟨⟨fun p => ⟨H p, hHX p⟩, hH.subtype_mk _⟩, fun x => Subtype.ext (hH0 x),
        fun x => Subtype.ext (hH1 x)⟩⟩
    refine ⟨fun a ha b hb e => hsi ha hb (hinj (hmem ⟨a, ha⟩) (hmem ⟨b, hb⟩) e),
      G, G.comp ψ, F, hG, fun x => hG (ψ x), hF, hGF, ?_⟩
    exact (((ContinuousMap.Homotopic.refl G).comp hψ).trans (by rw [ContinuousMap.comp_id])).trans
      hGF
  induction j with
  | zero =>
    let F : C(X 0, M) := ⟨inclusion hX0, continuous_inclusion hX0⟩
    exact ⟨injOn_id _, hstep 0 hj (injOn_id _) ⟨F, F, fun _ => rfl, fun _ => rfl, .refl F⟩⟩
  | succ j ih =>
    obtain ⟨-, hinj, -, G', F, -, hG', hF, -, hGF⟩ := ih (by omega)
    let ι : C(X (j + 1), X j) := ⟨inclusion (hnest j hj), continuous_inclusion _⟩
    exact ⟨hinj.mono (hnest j hj), hstep (j + 1) hj (hinj.mono (hnest j hj))
      ⟨G'.comp ι, F.comp ι, fun x => hG' (ι x), fun x => hF (ι x),
        hGF.comp (ContinuousMap.Homotopic.refl ι)⟩⟩

/-- Discs retreat into the image of a map homotopic to the inclusion as they do into the set. -/
theorem discsRetreat_of_homotopic {S O : Set E₃} {r : E₃ → E₃} (hS : IsCompact S)
    (hr : InjOn r S) (hSO : DiscsRetreat O S) (hMO : M ⊆ O)
    {G F : C(S, M)} (hG : ∀ x : S, (G x : E₃) = r x) (hF : ∀ x : S, (F x : E₃) = x)
    (hGF : G.Homotopic F) : DiscsRetreat O (r '' S) := by
  have hcont : Continuous (S.domRestrict r) :=
    (continuous_subtype_val.comp G.continuous).congr hG
  have := isCompact_iff_compactSpace.1 hS
  have he : IsEmbedding (S.domRestrict r) := (hcont.isClosedEmbedding hr.injective).isEmbedding
  obtain ⟨φ, hφ⟩ := exists_homeomorph_image he
  refine DiscsRetreat.of_nullhomotopic fun γ γ' hγ hnull => ?_
  let φc : C(r '' S, S) := ⟨φ.symm, φ.symm.continuous⟩
  let j : C(M, O) := ⟨inclusion hMO, continuous_inclusion hMO⟩
  have h₁ : (j.comp (G.comp (φc.comp γ))) = γ' := ContinuousMap.ext fun z => Subtype.ext (by
    show (G (φ.symm (γ z)) : E₃) = γ' z
    rw [hG, ← hφ, φ.apply_symm_apply, hγ])
  have h₂ : (j.comp (F.comp (φc.comp γ))).Homotopic γ' := h₁ ▸
    (ContinuousMap.Homotopic.refl j).comp (hGF.symm.comp (ContinuousMap.Homotopic.refl _))
  obtain ⟨y, hy⟩ := hnull
  have h₃ := hSO.nullhomotopic (φc.comp γ) (j.comp (F.comp (φc.comp γ)))
    (fun z => (hF (φ.symm (γ z))).symm) ⟨y, h₂.trans hy⟩
  have h₄ := h₃.comp_right (⟨φ, φ.continuous⟩ : C(S, r '' S))
  rwa [show (⟨φ, φ.continuous⟩ : C(S, r '' S)).comp (φc.comp γ) = γ from
    ContinuousMap.ext fun z => φ.apply_symm_apply (γ z)] at h₄

/-- **Pushing apart.** -/
theorem exists_tameChain (hM : IsCompact M) {O : Set (EuclideanSpace ℝ (Fin 3))} (hMO : M ⊆ O)
    (hOM : DiscsRetreat O M) {Y : ℕ → Set M} {g : ℕ → M → Circle} (hc : IsCutChain Y g n) :
    ∃ Z g', IsTameChain O Z g' n ∧ Z 0 ⊆ interior M := by
  classical
  have : CompactSpace M := isCompact_iff_compactSpace.1 hM
  let X : ℕ → Set E₃ := fun j => Subtype.val '' Y j
  have hval : ∀ A : Set M, IsEmbedding (A.domRestrict (Subtype.val : M → E₃)) := fun A =>
    IsEmbedding.subtypeVal.comp .subtypeVal
  have hXc : ∀ j ≤ n, IsCompact (X j) := fun j hj =>
    (hc.isCutStage j hj).isCompact.image continuous_subtype_val
  have hXm : ∀ j ≤ n, TopManifold.IsTopologicalManifold 3 (X j) := fun j hj =>
    (hc.isCutStage j hj).isManifold.of_homeomorph (exists_homeomorph_image (hval _)).choose
  have hXn : ∀ j < n, X (j + 1) ⊆ X j := fun j hj => image_mono (hc.nested j hj)
  have hX0 : X 0 ⊆ M := Subtype.coe_image_subset _ _
  have hXedge : ∀ j ≤ n, frontier (X j) = Subtype.val '' edgeSet (Y j) := fun j hj =>
    (edgeSet_eq_frontier (hXc j hj).isClosed (hXm j hj)).symm.trans (edgeSet_image (hval _))
  have hXr : ∀ j ≤ n, DiscsRetreat O (X j) := fun j hj => by
    refine hOM.trans ?_ (Subtype.coe_image_subset _ _)
    have h := discsRetreat_image (hval univ) (subset_univ _) (hc.isCutStage j hj).discsRetreat
    rwa [image_univ, Subtype.range_coe] at h
  have hp : ∀ j ≤ n, ∃ (s : E₃ → E₃) (c : frontier (X j) × Ioo (-1 : ℝ) 1 → E₃)
      (H : I × X j → E₃),
      ContinuousOn s (X j) ∧ InjOn s (X j) ∧ MapsTo s (X j) (interior (X j)) ∧
      (Continuous H ∧ (∀ p, H p ∈ X j) ∧ (∀ x : X j, H (0, x) = x) ∧
        ∀ x : X j, H (1, x) = s x) ∧
      IsEmbedding c ∧ range c ⊆ interior (X j) ∧ IsOpen (range c) ∧
      (∀ x, c (x, ⟨0, by simp⟩) = s x) ∧ ∀ p, c p ∈ s '' X j ↔ (0 : ℝ) ≤ p.2 :=
    fun j hj => exists_push (hXc j hj) (hXm j hj)
  choose! s c H hsc hsi hsint hH hce hcint hcop hc0 hcs using hp
  set R := pushBefore s
  have hR : ∀ j ≤ n, _ := fun j hj => pushBefore_spec hX0 hXn
    (fun i hi => ⟨hsc i hi, hsi i hi, H i, hH i hi⟩) hj
  -- the composites on a stage
  have hRc : ∀ j ≤ n, ContinuousOn (R j) (X j) ∧ ContinuousOn (R (j + 1)) (X j) ∧
      MapsTo (R j) (X j) M := fun j hj => by
    obtain ⟨-, -, G, G', -, hG, hG', -⟩ := hR j hj
    refine ⟨continuousOn_iff_continuous_domRestrict.2
        ((continuous_subtype_val.comp G.continuous).congr hG),
      continuousOn_iff_continuous_domRestrict.2
        ((continuous_subtype_val.comp G'.continuous).congr hG'),
      fun x hx => ?_⟩
    show R j x ∈ M
    rw [← show (G ⟨x, hx⟩ : E₃) = R j x from hG ⟨x, hx⟩]
    exact (G ⟨x, hx⟩).2
  have hRopen : ∀ j ≤ n, ∀ V ⊆ interior (X j), IsOpen V → IsOpen (R j '' V) := fun j hj V hV hVo =>
    isOpen_image_of_injOn_of_chartedSpace finrank_euclideanSpace_fin hVo
      ((hRc j hj).1.mono (hV.trans interior_subset)) ((hR j hj).1.mono (hV.trans interior_subset))
  set Z : ℕ → Set E₃ := fun j => R (j + 1) '' X j
  have hsR : ∀ j x, R (j + 1) x = R j (s j x) := fun _ _ => rfl
  have hemb : ∀ j ≤ n, IsEmbedding ((X j).domRestrict (R (j + 1))) := fun j hj => by
    have := isCompact_iff_compactSpace.1 (hXc j hj)
    exact ((continuousOn_iff_continuous_domRestrict.1 (hRc j hj).2.1).isClosedEmbedding
      (hR j hj).2.1.injective).isEmbedding
  have hZc : ∀ j ≤ n, IsCompact (Z j) := fun j hj => (hXc j hj).image_of_continuousOn (hRc j hj).2.1
  have hZm : ∀ j ≤ n, TopManifold.IsTopologicalManifold 3 (Z j) := fun j hj =>
    (hXm j hj).of_homeomorph (exists_homeomorph_image (hemb j hj)).choose
  have hZfr : ∀ j ≤ n, frontier (Z j) = R (j + 1) '' frontier (X j) := fun j hj => by
    rw [← edgeSet_eq_frontier (hZc j hj).isClosed (hZm j hj),
      ← edgeSet_eq_frontier (hXc j hj).isClosed (hXm j hj)]
    exact edgeSet_image (hemb j hj)
  have hnested : ∀ j < n, Z (j + 1) ⊆ interior (Z j) := fun j hj => by
    have hV : interior (X (j + 1)) ⊆ interior (X j) := interior_mono (hXn j hj)
    refine Subset.trans ?_ (interior_maximal (image_mono ((interior_subset).trans (hXn j hj)))
      (hRopen (j + 1) hj _ subset_rfl isOpen_interior))
    rintro _ ⟨x, hx, rfl⟩
    rw [hsR]
    exact mem_image_of_mem _ (hsint (j + 1) hj hx)
  -- the inverse on a stage
  let ρ : ℕ → E₃ → E₃ := fun j => invFunOn (R (j + 1)) (X j)
  have hρ : ∀ j ≤ n, LeftInvOn (ρ j) (R (j + 1)) (X j) := fun j hj =>
    (hR j hj).2.1.leftInvOn_invFunOn
  have hρc : ∀ j ≤ n, ContinuousOn (ρ j) (Z j) := fun j hj => by
    obtain ⟨φ, hφ⟩ := exists_homeomorph_image (hemb j hj)
    refine continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp φ.symm.continuous).congr fun z => ?_)
    obtain ⟨x, rfl⟩ := φ.surjective z
    simpa [hφ] using (hρ j hj x.2).symm
  let g₀ : ℕ → E₃ → Circle := fun j y => if h : y ∈ M then g j ⟨y, h⟩ else 1
  have hg₀ : ∀ j (y : M), g₀ j y = g j y := fun j y => by simp [g₀, dif_pos y.2]
  have hinvM : ∀ j, ContinuousOn (g₀ j) (X j) ↔ ContinuousOn (g j) (Y j) := fun j => by
    refine ⟨fun h => (h.comp continuous_subtype_val.continuousOn
      fun y hy => mem_image_of_mem _ hy).congr fun y _ => (hg₀ j y).symm, fun h => ?_⟩
    rw [IsEmbedding.subtypeVal.isInducing.continuousOn_image_iff]
    exact h.congr fun y _ => hg₀ j y
  have hlift : ∀ j (A : Set M), (∃ θ : E₃ → ℝ, ContinuousOn θ (Subtype.val '' A) ∧
      ∀ y ∈ Subtype.val '' A, Circle.exp (θ y) = g₀ j y) ↔
      ∃ θ : M → ℝ, ContinuousOn θ A ∧ ∀ y ∈ A, Circle.exp (θ y) = g j y := by
    refine fun j A => ⟨exists_lift_comp continuous_subtype_val.continuousOn
      (fun y hy => mem_image_of_mem _ hy) fun y _ => (hg₀ j y).symm, fun ⟨θ, hθ, hθg⟩ => ?_⟩
    refine ⟨fun y => if h : y ∈ M then θ ⟨y, h⟩ else 0, ?_, ?_⟩
    · rw [IsEmbedding.subtypeVal.isInducing.continuousOn_image_iff]
      exact hθ.congr fun y _ => by simp
    · rintro _ ⟨y, hy, rfl⟩
      simp [hθg y hy, hg₀]
  refine ⟨Z, fun j => g₀ j ∘ ρ j, ⟨hZc, fun j hj => ?_, hnested,
    fun j hj => hasPlaneCharts_frontier (hZc j hj).isClosed (hZm j hj), fun j hj => ?_,
    fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    fun j hj h => hc.not_exists_lift_edge j hj ?_⟩, ?_⟩
  · exact ((hc.isCutStage j hj).isConnected.image _ continuous_subtype_val.continuousOn).image _
      (hRc j hj).2.1
  · -- the bicollar
    obtain ⟨φ, hφ⟩ := exists_homeomorph_image (X := frontier (X j)) (e := R (j + 1))
      ((hemb j hj).comp (IsEmbedding.inclusion (hXc j hj).isClosed.frontier_subset))
    let e : frontier (Z j) ≃ₜ frontier (X j) :=
      (Homeomorph.setCongr (hZfr j hj)).trans φ.symm
    refine ⟨fun p => R j (c j (e p.1, p.2)), ?_, fun x => ?_, fun p => ?_⟩
    · have hce' : IsOpenEmbedding (c j) := ⟨hce j hj, hcop j hj⟩
      have hR' : IsOpenEmbedding ((interior (X j)).domRestrict (R j)) := by
        refine .of_continuous_injective_isOpenMap
          (continuousOn_iff_continuous_domRestrict.1 ((hRc j hj).1.mono interior_subset))
          ((hR j hj).1.mono interior_subset).injective fun V hV => ?_
        rw [show (interior (X j)).domRestrict (R j) '' V = R j '' (Subtype.val '' V) from
          by rw [image_image]; rfl]
        exact hRopen j hj _ (Subtype.coe_image_subset _ _)
          (isOpen_interior.isOpenMap_subtype_val _ hV)
      refine (hR'.comp (?_ : IsOpenEmbedding fun p : frontier (Z j) × Ioo (-1 : ℝ) 1 =>
        (⟨c j (e p.1, p.2),
        hcint j hj (mem_range_self _)⟩ : interior (X j))))
      exact .of_comp _ isOpen_interior.isOpenEmbedding_subtypeVal (hce'.comp
        (e.prodCongr (Homeomorph.refl (Ioo (-1 : ℝ) 1))).isOpenEmbedding)
    · show R j (c j (e x, ⟨0, _⟩)) = x
      rw [hc0 j hj, ← hsR]
      exact (hφ (e x)).symm.trans (congrArg Subtype.val
        (φ.apply_symm_apply (Homeomorph.setCongr (hZfr j hj) x)))
    · show R j (c j (e p.1, p.2)) ∈ R (j + 1) '' X j ↔ _
      rw [show R (j + 1) = R j ∘ s j from rfl, image_comp,
        (hR j hj).1.mem_image_iff
          (fun y hy => by obtain ⟨x, hx, rfl⟩ := hy; exact interior_subset (hsint j hj hx))
          (interior_subset (hcint j hj (mem_range_self _)))]
      exact hcs j hj _
  · obtain ⟨-, hinj, -, G', F, -, hG', hF, -, hGF⟩ := hR j hj
    exact discsRetreat_of_homotopic (hXc j hj) hinj (hXr j hj) hMO hG' hF hGF
  · rw [hZfr j hj]
    refine discsRetreat_image (hemb j hj) (hXc j hj).isClosed.frontier_subset ?_
    rw [hXedge j hj]
    exact discsRetreat_image (hval _) (edgeSet_subset _) (hc.isCutStage j hj).discsRetreat_edge
  · rw [← edgeSet_eq_frontier (hZc j hj).isClosed (hZm j hj)]
    exact not_sphere_image (hemb j hj) (not_sphere_image (hval _) (hc.isCutStage j hj).not_sphere)
  · exact ((hinvM j).2 (hc.continuousOn j hj)).comp (hρc j hj.le) fun z hz => by
      obtain ⟨x, hx, rfl⟩ := hz
      rwa [hρ j hj.le hx]
  · refine exists_lift_comp ((hsc (j + 1) hj).comp (hρc (j + 1) hj) fun z hz => ?_) ?_
      (fun z hz => ?_) ((hlift j _).2 (hc.exists_lift_succ j hj))
    · obtain ⟨x, hx, rfl⟩ := hz
      rwa [hρ (j + 1) hj hx]
    · rintro _ ⟨x, hx, rfl⟩
      rw [comp_apply, hρ (j + 1) hj hx]
      exact interior_subset (hsint (j + 1) hj hx)
    · obtain ⟨x, hx, rfl⟩ := hz
      show g₀ j (ρ j (R (j + 2) x)) = g₀ j (s (j + 1) (ρ (j + 1) (R (j + 2) x)))
      rw [hρ (j + 1) hj hx, hsR (j + 1) x,
        hρ j hj.le (hXn j hj (interior_subset (hsint (j + 1) hj hx)))]
  · rw [← hlift j]
    refine exists_lift_comp ((hRc j hj.le).2.1.mono ?_) ?_ (fun y hy => ?_) h
    · rw [← hXedge j hj.le]
      exact (hXc j hj.le).isClosed.frontier_subset
    · rw [← hXedge j hj.le, hZfr j hj.le]
      exact mapsTo_image _ _
    · rw [comp_apply, hρ j hj.le]
      rw [← hXedge j hj.le] at hy
      exact (hXc j hj.le).isClosed.frontier_subset hy
  · refine Subset.trans ?_ (interior_maximal
      (image_subset_iff.2 fun x hx => (hRc 0 n.zero_le).2.2 (interior_subset hx))
      (hRopen 0 n.zero_le _ subset_rfl isOpen_interior))
    rintro _ ⟨x, hx, rfl⟩
    rw [hsR]
    exact mem_image_of_mem _ (hsint 0 n.zero_le hx)

end LowDimensionalTopology.Tower
