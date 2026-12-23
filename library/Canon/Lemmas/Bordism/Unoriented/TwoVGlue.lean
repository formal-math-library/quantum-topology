/-
Vertical gluings of bordisms between bordisms exist.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoVGlueCarrier
import Canon.Lemmas.Bordism.Unoriented.TwoFaces
import Canon.Lemmas.Bordism.Unoriented.GluedSideCollar

/-!
# Vertical gluings of bordisms between bordisms exist

Let `k₁`, `k₂` be maps of the segment `[0, 1]` such that the maps `(u, x) ↦ (k₁ u, x)` and
`(u, x) ↦ (k₂ u, x)` present the cylinders over `M` and over `N` as gluings of two copies of
themselves.  Then any two bordisms between bordisms `W₁ : TwoBordism S T` and
`W₂ : TwoBordism T U` have a vertical gluing whose sides are glued by `k₁` and `k₂`.

The manifold of the gluing is `Unoriented.BordismB.TwoBordism.VGlueCarrier W₁ W₂`.  The collars
of its source and target are those of `W₁` and of `W₂`.  The collar of each side is made of the
collars of that side in `W₁` and in `W₂`, cut down near the side so that they fit together along
the common face `T` (`Unoriented.BordismB.exists_sideCollar_of_isGluing`).

## Main results

* `Unoriented.BordismB.TwoBordism.exists_isVGluing`: the gluing exists.
* `Unoriented.BordismB.TwoBordism.Class.exists_isVComp`,
  `Unoriented.BordismB.TwoBordism.Class.existsUnique_isVComp`: any two classes which share a
  face have a vertical composite, and only one.
-/

namespace Unoriented

open scoped Manifold ContDiff
open Topology Set Function Manifold

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedManifold m} {S T U : BordismB M N}
  {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}

/-- The shrinking of the half line into `[0, ε)` fixes the points of coordinate at most
`ε / 4`. -/
theorem halfLineMap_shrink_eq_self {ε : ℝ} (hε : 0 < ε) {t : EuclideanHalfSpace 1}
    (ht : t.1 0 < ε / 4) : halfLineMap (SmoothReparam.shrink ε) t = t :=
  halfLineMap_eq_self (SmoothReparam.shrink_of_le hε (le_of_lt ht))

/-- The values of the shrinking of the half line into `[0, ε)` have coordinate below `ε`. -/
theorem halfLineMap_shrink_coord_lt {ε : ℝ} (hε : 0 < ε) (t : EuclideanHalfSpace 1) :
    (halfLineMap (SmoothReparam.shrink ε) t).1 0 < ε := by
  show halfLineCoord (halfLineMk (SmoothReparam.shrink ε (halfLineCoord t))) < ε
  rw [halfLineCoord_mk_of_nonneg (SmoothReparam.shrink_nonneg hε (halfLineCoord_nonneg t))]
  exact SmoothReparam.shrink_lt hε _

/-- Any two bordisms between bordisms which share a face have a vertical gluing, whose sides
are glued by any pair of maps `k₁`, `k₂` of the segment which present the cylinders over `M` and
over `N` as gluings of two copies of themselves. -/
theorem exists_isVGluing
    (hM : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁) (cylinderMap M k₂))
    (hN : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N k₁) (cylinderMap N k₂))
    (W₁ : TwoBordism S T) (W₂ : TwoBordism T U) :
    ∃ (X : TwoBordism S U) (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
      IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂ := by
  -- the constants of the corners and of the faces
  obtain ⟨a₁, ha₁, hcM₁⟩ := W₁.exists_targetCollar_inCollar
  obtain ⟨a₂, ha₂, hcN₁⟩ := W₁.exists_targetCollar_outCollar
  obtain ⟨a₃, ha₃, hcM₂⟩ := W₂.exists_sourceCollar_inCollar
  obtain ⟨a₄, ha₄, hcN₂⟩ := W₂.exists_sourceCollar_outCollar
  obtain ⟨a₅, ha₅, hFM₁⟩ := W₁.exists_of_inCollar_eq_targetCollar_zero
  obtain ⟨a₆, ha₆, hFN₁⟩ := W₁.exists_of_outCollar_eq_targetCollar_zero
  obtain ⟨a₇, ha₇, hFM₂⟩ := W₂.exists_of_inCollar_eq_sourceCollar_zero
  obtain ⟨a₈, ha₈, hFN₂⟩ := W₂.exists_of_outCollar_eq_sourceCollar_zero
  obtain ⟨ε, hε, hε₁, hε₂, hε₃, hε₄, hε₅, hε₆, hε₇, hε₈⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ a₁ ∧ ε ≤ a₂ ∧
      ε ≤ a₃ ∧ ε ≤ a₄ ∧ ε ≤ a₅ ∧ ε ≤ a₆ ∧ ε ≤ a₇ ∧ ε ≤ a₈ :=
    ⟨min (min (min a₁ a₂) (min a₃ a₄)) (min (min a₅ a₆) (min a₇ a₈)),
      lt_min (lt_min (lt_min ha₁ ha₂) (lt_min ha₃ ha₄)) (lt_min (lt_min ha₅ ha₆) (lt_min ha₇ ha₈)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  set r : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 :=
    halfLineMap (SmoothReparam.shrink ε) with hr
  have hrlt : ∀ t, (r t).1 0 < ε := halfLineMap_shrink_coord_lt hε
  have hrid : ∀ t : EuclideanHalfSpace 1, t.1 0 < ε / 4 → r t = t := fun t ht =>
    halfLineMap_shrink_eq_self hε ht
  have hz : ∀ {δ : ℝ}, 0 < δ → (halfLineMk 0).1 0 < δ := fun hδ => halfLineMk_zero_coord_lt hδ
  have hz0 : (halfLineMk 0).1 0 = 0 := (halfLine_coord_eq_zero_iff _).2 rfl
  have hr0 : r (halfLineMk 0) = halfLineMk 0 := hrid _ (hz (by linarith))
  -- the collars of the two sides
  obtain ⟨κM, hκM₁, hκM₂, hκMi, hκMd⟩ := exists_sideCollar_of_isGluing hM hε
    (injective_vglueInl W₁ W₂) (injective_vglueInr W₁ W₂) (vglueInl_eq_vglueInr_iff W₁ W₂)
    (isLocalDiffeomorphAt_vglueInl W₁ W₂) (isLocalDiffeomorphAt_vglueInr W₁ W₂)
    (fun q => isLocalDiffeomorphAt_verticalBicollar_vglue W₁ W₂ (0, q))
    W₁.isLocalDiffeomorph_inCollar W₁.injective_inCollar W₂.isLocalDiffeomorph_inCollar
    W₂.injective_inCollar T.isLocalDiffeomorph_inCollar T.injective_inCollar
    (fun s t x hs ht => hcM₁ s t x (hs.trans_le hε₁) (ht.trans_le hε₁))
    (fun s t x hs ht => hcM₂ s t x (hs.trans_le hε₃) (ht.trans_le hε₃))
    (fun t c q ht => hFM₁ t c q (ht.trans_le hε₅))
    (fun t c q ht => hFM₂ t c q (ht.trans_le hε₇))
  obtain ⟨κN, hκN₁, hκN₂, hκNi, hκNd⟩ := exists_sideCollar_of_isGluing hN hε
    (injective_vglueInl W₁ W₂) (injective_vglueInr W₁ W₂) (vglueInl_eq_vglueInr_iff W₁ W₂)
    (isLocalDiffeomorphAt_vglueInl W₁ W₂) (isLocalDiffeomorphAt_vglueInr W₁ W₂)
    (fun q => isLocalDiffeomorphAt_verticalBicollar_vglue W₁ W₂ (0, q))
    W₁.isLocalDiffeomorph_outCollar W₁.injective_outCollar W₂.isLocalDiffeomorph_outCollar
    W₂.injective_outCollar T.isLocalDiffeomorph_outCollar T.injective_outCollar
    (fun s t y hs ht => hcN₁ s t y (hs.trans_le hε₂) (ht.trans_le hε₂))
    (fun s t y hs ht => hcN₂ s t y (hs.trans_le hε₄) (ht.trans_le hε₄))
    (fun t c q ht => hFN₁ t c q (ht.trans_le hε₆))
    (fun t c q ht => hFN₂ t c q (ht.trans_le hε₈))
  replace hκM₁ : ∀ t c, κM (t, cylinderMap M k₁ c) =
      vglueInl W₁ W₂ (W₁.inCollar (r t, c)) := hκM₁
  replace hκM₂ : ∀ t c, κM (t, cylinderMap M k₂ c) =
      vglueInr W₁ W₂ (W₂.inCollar (r t, c)) := hκM₂
  replace hκN₁ : ∀ t c, κN (t, cylinderMap N k₁ c) =
      vglueInl W₁ W₂ (W₁.outCollar (r t, c)) := hκN₁
  replace hκN₂ : ∀ t c, κN (t, cylinderMap N k₂ c) =
      vglueInr W₁ W₂ (W₂.outCollar (r t, c)) := hκN₂
  have hκM₁0 : ∀ c, κM (halfLineMk 0, cylinderMap M k₁ c) =
      vglueInl W₁ W₂ (W₁.inCollar (halfLineMk 0, c)) := fun c => by rw [hκM₁, hr0]
  have hκM₂0 : ∀ c, κM (halfLineMk 0, cylinderMap M k₂ c) =
      vglueInr W₁ W₂ (W₂.inCollar (halfLineMk 0, c)) := fun c => by rw [hκM₂, hr0]
  have hκN₁0 : ∀ c, κN (halfLineMk 0, cylinderMap N k₁ c) =
      vglueInl W₁ W₂ (W₁.outCollar (halfLineMk 0, c)) := fun c => by rw [hκN₁, hr0]
  have hκN₂0 : ∀ c, κN (halfLineMk 0, cylinderMap N k₂ c) =
      vglueInr W₁ W₂ (W₂.outCollar (halfLineMk 0, c)) := fun c => by rw [hκN₂, hr0]
  -- the collars of the two sides have disjoint images
  have hdisj : Disjoint (range κM) (range κN) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨t, g⟩, rfl⟩ ⟨⟨t', g'⟩, h⟩
    have hg : g ∈ range (cylinderMap M k₁) ∪ range (cylinderMap M k₂) :=
      hM.range_union ▸ mem_univ _
    have hg' : g' ∈ range (cylinderMap N k₁) ∪ range (cylinderMap N k₂) :=
      hN.range_union ▸ mem_univ _
    rcases hg with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases hg' with ⟨c', rfl⟩ | ⟨c', rfl⟩
    · rw [hκM₁, hκN₁] at h
      exact W₁.inCollar_ne_outCollar _ _ (injective_vglueInl W₁ W₂ h).symm
    · rw [hκM₁, hκN₂] at h
      obtain ⟨q, h1, h2⟩ := (vglueInl_eq_vglueInr_iff W₁ W₂ _ _).1 h.symm
      obtain ⟨x, -, hq⟩ := hFM₁ _ _ _ ((hrlt t).trans_le hε₅) h1
      obtain ⟨y, -, hq'⟩ := hFN₂ _ _ _ ((hrlt t').trans_le hε₈) h2
      exact T.inCollar_ne_outCollar _ _ (hq.symm.trans hq')
    · rw [hκM₂, hκN₁] at h
      obtain ⟨q, h1, h2⟩ := (vglueInl_eq_vglueInr_iff W₁ W₂ _ _).1 h
      obtain ⟨y, -, hq⟩ := hFN₁ _ _ _ ((hrlt t').trans_le hε₆) h1
      obtain ⟨x, -, hq'⟩ := hFM₂ _ _ _ ((hrlt t).trans_le hε₇) h2
      exact T.inCollar_ne_outCollar _ _ (hq'.symm.trans hq)
    · rw [hκM₂, hκN₂] at h
      exact W₂.inCollar_ne_outCollar _ _ (injective_vglueInr W₁ W₂ h).symm
  -- the four corners
  have hcSM : ∃ δ : ℝ, 0 < δ ∧ ∀ (s t : EuclideanHalfSpace 1) (x : M.carrier), s.1 0 < δ →
      t.1 0 < δ → vglueInl W₁ W₂ (W₁.sourceCollar (s, S.inCollar (t, x))) =
        κM (t, (BordismB.cylinder M).inCollar (s, x)) := by
    obtain ⟨b₁, hb₁, h₁⟩ := W₁.exists_sourceCollar_inCollar
    obtain ⟨b₂, hb₂, h₂⟩ := hM.exists_inCollar
    refine ⟨min (min b₁ b₂) (ε / 4), lt_min (lt_min hb₁ hb₂) (by linarith),
      fun s t x hs ht => ?_⟩
    have e : κM (t, (BordismB.cylinder M).inCollar (s, x)) =
        κM (t, cylinderMap M k₁ ((BordismB.cylinder M).inCollar (s, x))) := by
      rw [h₂ (s, x) (hs.trans_le ((min_le_left _ _).trans (min_le_right _ _)))]
    rw [h₁ s t x (hs.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))), e, hκM₁,
      hrid t (ht.trans_le (min_le_right _ _))]
  have hcSN : ∃ δ : ℝ, 0 < δ ∧ ∀ (s t : EuclideanHalfSpace 1) (y : N.carrier), s.1 0 < δ →
      t.1 0 < δ → vglueInl W₁ W₂ (W₁.sourceCollar (s, S.outCollar (t, y))) =
        κN (t, (BordismB.cylinder N).inCollar (s, y)) := by
    obtain ⟨b₁, hb₁, h₁⟩ := W₁.exists_sourceCollar_outCollar
    obtain ⟨b₂, hb₂, h₂⟩ := hN.exists_inCollar
    refine ⟨min (min b₁ b₂) (ε / 4), lt_min (lt_min hb₁ hb₂) (by linarith),
      fun s t y hs ht => ?_⟩
    have e : κN (t, (BordismB.cylinder N).inCollar (s, y)) =
        κN (t, cylinderMap N k₁ ((BordismB.cylinder N).inCollar (s, y))) := by
      rw [h₂ (s, y) (hs.trans_le ((min_le_left _ _).trans (min_le_right _ _)))]
    rw [h₁ s t y (hs.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))), e, hκN₁,
      hrid t (ht.trans_le (min_le_right _ _))]
  have hcTM : ∃ δ : ℝ, 0 < δ ∧ ∀ (s t : EuclideanHalfSpace 1) (x : M.carrier), s.1 0 < δ →
      t.1 0 < δ → vglueInr W₁ W₂ (W₂.targetCollar (s, U.inCollar (t, x))) =
        κM (t, (BordismB.cylinder M).outCollar (s, x)) := by
    obtain ⟨b₁, hb₁, h₁⟩ := W₂.exists_targetCollar_inCollar
    obtain ⟨b₂, hb₂, h₂⟩ := hM.exists_outCollar
    refine ⟨min (min b₁ b₂) (ε / 4), lt_min (lt_min hb₁ hb₂) (by linarith),
      fun s t x hs ht => ?_⟩
    have e : κM (t, (BordismB.cylinder M).outCollar (s, x)) =
        κM (t, cylinderMap M k₂ ((BordismB.cylinder M).outCollar (s, x))) := by
      rw [h₂ (s, x) (hs.trans_le ((min_le_left _ _).trans (min_le_right _ _)))]
    rw [h₁ s t x (hs.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))), e, hκM₂,
      hrid t (ht.trans_le (min_le_right _ _))]
  have hcTN : ∃ δ : ℝ, 0 < δ ∧ ∀ (s t : EuclideanHalfSpace 1) (y : N.carrier), s.1 0 < δ →
      t.1 0 < δ → vglueInr W₁ W₂ (W₂.targetCollar (s, U.outCollar (t, y))) =
        κN (t, (BordismB.cylinder N).outCollar (s, y)) := by
    obtain ⟨b₁, hb₁, h₁⟩ := W₂.exists_targetCollar_outCollar
    obtain ⟨b₂, hb₂, h₂⟩ := hN.exists_outCollar
    refine ⟨min (min b₁ b₂) (ε / 4), lt_min (lt_min hb₁ hb₂) (by linarith),
      fun s t y hs ht => ?_⟩
    have e : κN (t, (BordismB.cylinder N).outCollar (s, y)) =
        κN (t, cylinderMap N k₂ ((BordismB.cylinder N).outCollar (s, y))) := by
      rw [h₂ (s, y) (hs.trans_le ((min_le_left _ _).trans (min_le_right _ _)))]
    rw [h₁ s t y (hs.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))), e, hκN₂,
      hrid t (ht.trans_le (min_le_right _ _))]
  -- the boundary
  have hbd : ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary (VGlueCarrier W₁ W₂) =
      ((fun p => vglueInl W₁ W₂ (W₁.sourceCollar p)) '' {p | p.1.1 0 = 0} ∪
        (fun p => vglueInr W₁ W₂ (W₂.targetCollar p)) '' {p | p.1.1 0 = 0}) ∪
      (κM '' {p | p.1.1 0 = 0} ∪ κN '' {p | p.1.1 0 = 0}) := by
    ext x
    rw [mem_boundary_vglue_iff]
    constructor
    · rintro (⟨w, hw, hb, rfl⟩ | ⟨w, hw, hb, rfl⟩ | ⟨q, hq, rfl⟩)
      · rw [W₁.boundary_eq] at hb
        rcases hb with (⟨p, hp, rfl⟩ | h) | (⟨⟨t, c⟩, hp, rfl⟩ | ⟨⟨t, c⟩, hp, rfl⟩)
        · exact Or.inl (Or.inl ⟨p, hp, rfl⟩)
        · exact absurd h hw
        · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hp
          exact Or.inr (Or.inl ⟨(halfLineMk 0, cylinderMap M k₁ c), hp, hκM₁0 c⟩)
        · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hp
          exact Or.inr (Or.inr ⟨(halfLineMk 0, cylinderMap N k₁ c), hp, hκN₁0 c⟩)
      · rw [W₂.boundary_eq] at hb
        rcases hb with (h | ⟨p, hp, rfl⟩) | (⟨⟨t, c⟩, hp, rfl⟩ | ⟨⟨t, c⟩, hp, rfl⟩)
        · exact absurd h hw
        · exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
        · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hp
          exact Or.inr (Or.inl ⟨(halfLineMk 0, cylinderMap M k₂ c), hp, hκM₂0 c⟩)
        · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hp
          exact Or.inr (Or.inr ⟨(halfLineMk 0, cylinderMap N k₂ c), hp, hκN₂0 c⟩)
      · rw [T.boundary_eq] at hq
        rcases hq with ⟨⟨t, x⟩, hp, rfl⟩ | ⟨⟨t, y⟩, hp, rfl⟩
        · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hp
          rw [W₁.targetCollar_inCollar_zero]
          exact Or.inr (Or.inl ⟨(halfLineMk 0, cylinderMap M k₁ _), hp, hκM₁0 _⟩)
        · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hp
          rw [W₁.targetCollar_outCollar_zero]
          exact Or.inr (Or.inr ⟨(halfLineMk 0, cylinderMap N k₁ _), hp, hκN₁0 _⟩)
    · rintro ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | (⟨⟨t, g⟩, hp, rfl⟩ | ⟨⟨t, g⟩, hp, rfl⟩))
      · refine Or.inl ⟨W₁.sourceCollar p, ?_, ?_, rfl⟩
        · rintro ⟨q, -, hq⟩
          exact W₁.sourceCollar_ne_targetCollar p q hq.symm
        · rw [W₁.boundary_eq]
          exact Or.inl (Or.inl ⟨p, hp, rfl⟩)
      · refine Or.inr (Or.inl ⟨W₂.targetCollar p, ?_, ?_, rfl⟩)
        · rintro ⟨q, -, hq⟩
          exact W₂.sourceCollar_ne_targetCollar q p hq
        · rw [W₂.boundary_eq]
          exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
      · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hp
        have hg : g ∈ range (cylinderMap M k₁) ∪ range (cylinderMap M k₂) :=
          hM.range_union ▸ mem_univ _
        rcases hg with ⟨c, rfl⟩ | ⟨c, rfl⟩
        · rw [hκM₁0]
          by_cases hw : W₁.inCollar (halfLineMk 0, c) ∈ W₁.targetCollar '' {p | p.1.1 0 = 0}
          · obtain ⟨⟨s, q⟩, hs, hq⟩ := hw
            obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs
            obtain ⟨x, -, rfl⟩ := hFM₁ _ _ _ (hz ha₅) hq.symm
            refine Or.inr (Or.inr ⟨_, ?_, by rw [hq]⟩)
            rw [T.boundary_eq]
            exact Or.inl ⟨(halfLineMk 0, x), hz0, rfl⟩
          · refine Or.inl ⟨_, hw, ?_, rfl⟩
            rw [W₁.boundary_eq]
            exact Or.inr (Or.inl ⟨(halfLineMk 0, c), hz0, rfl⟩)
        · rw [hκM₂0]
          by_cases hw : W₂.inCollar (halfLineMk 0, c) ∈ W₂.sourceCollar '' {p | p.1.1 0 = 0}
          · obtain ⟨⟨s, q⟩, hs, hq⟩ := hw
            obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs
            obtain ⟨x, -, rfl⟩ := hFM₂ _ _ _ (hz ha₇) hq.symm
            refine Or.inr (Or.inr ⟨T.inCollar (halfLineMk 0, x), ?_, ?_⟩)
            · rw [T.boundary_eq]
              exact Or.inl ⟨(halfLineMk 0, x), hz0, rfl⟩
            · rw [← hq]
              exact (vglueInl_eq_vglueInr_iff W₁ W₂ _ _).2 ⟨_, rfl, rfl⟩
          · refine Or.inr (Or.inl ⟨_, hw, ?_, rfl⟩)
            rw [W₂.boundary_eq]
            exact Or.inr (Or.inl ⟨(halfLineMk 0, c), hz0, rfl⟩)
      · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hp
        have hg : g ∈ range (cylinderMap N k₁) ∪ range (cylinderMap N k₂) :=
          hN.range_union ▸ mem_univ _
        rcases hg with ⟨c, rfl⟩ | ⟨c, rfl⟩
        · rw [hκN₁0]
          by_cases hw : W₁.outCollar (halfLineMk 0, c) ∈ W₁.targetCollar '' {p | p.1.1 0 = 0}
          · obtain ⟨⟨s, q⟩, hs, hq⟩ := hw
            obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs
            obtain ⟨y, -, rfl⟩ := hFN₁ _ _ _ (hz ha₆) hq.symm
            refine Or.inr (Or.inr ⟨_, ?_, by rw [hq]⟩)
            rw [T.boundary_eq]
            exact Or.inr ⟨(halfLineMk 0, y), hz0, rfl⟩
          · refine Or.inl ⟨_, hw, ?_, rfl⟩
            rw [W₁.boundary_eq]
            exact Or.inr (Or.inr ⟨(halfLineMk 0, c), hz0, rfl⟩)
        · rw [hκN₂0]
          by_cases hw : W₂.outCollar (halfLineMk 0, c) ∈ W₂.sourceCollar '' {p | p.1.1 0 = 0}
          · obtain ⟨⟨s, q⟩, hs, hq⟩ := hw
            obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs
            obtain ⟨y, -, rfl⟩ := hFN₂ _ _ _ (hz ha₈) hq.symm
            refine Or.inr (Or.inr ⟨T.outCollar (halfLineMk 0, y), ?_, ?_⟩)
            · rw [T.boundary_eq]
              exact Or.inr ⟨(halfLineMk 0, y), hz0, rfl⟩
            · rw [← hq]
              exact (vglueInl_eq_vglueInr_iff W₁ W₂ _ _).2 ⟨_, rfl, rfl⟩
          · refine Or.inr (Or.inl ⟨_, hw, ?_, rfl⟩)
            rw [W₂.boundary_eq]
            exact Or.inr (Or.inr ⟨(halfLineMk 0, c), hz0, rfl⟩)
  refine ⟨{ carrier := VGlueCarrier W₁ W₂
            sourceCollar := fun p => vglueInl W₁ W₂ (W₁.sourceCollar p)
            targetCollar := fun p => vglueInr W₁ W₂ (W₂.targetCollar p)
            inCollar := κM
            outCollar := κN
            isLocalDiffeomorph_sourceCollar := isLocalDiffeomorph_vglueInl_sourceCollar W₁ W₂
            injective_sourceCollar := (injective_vglueInl W₁ W₂).comp W₁.injective_sourceCollar
            isLocalDiffeomorph_targetCollar := isLocalDiffeomorph_vglueInr_targetCollar W₁ W₂
            injective_targetCollar := (injective_vglueInr W₁ W₂).comp W₂.injective_targetCollar
            isLocalDiffeomorph_inCollar := hκMd
            injective_inCollar := hκMi
            isLocalDiffeomorph_outCollar := hκNd
            injective_outCollar := hκNi
            disjoint_range_sourceCollar_targetCollar :=
              disjoint_range_vglue_sourceCollar_targetCollar W₁ W₂
            disjoint_range_inCollar_outCollar := hdisj
            exists_sourceCollar_inCollar := hcSM
            exists_sourceCollar_outCollar := hcSN
            exists_targetCollar_inCollar := hcTM
            exists_targetCollar_outCollar := hcTN
            boundary_eq := hbd }, vglueInl W₁ W₂, vglueInr W₁ W₂, ?_⟩
  exact ⟨⟨continuous_vglueInl W₁ W₂, continuous_vglueInr W₁ W₂⟩,
    ⟨injective_vglueInl W₁ W₂, injective_vglueInr W₁ W₂⟩,
    ⟨range_vglueInl_union_range_vglueInr W₁ W₂, vglueInl_eq_vglueInr_iff W₁ W₂⟩,
    isLocalDiffeomorphAt_vglueInl W₁ W₂, isLocalDiffeomorphAt_vglueInr W₁ W₂,
    fun q => isLocalDiffeomorphAt_verticalBicollar_vglue W₁ W₂ (0, q),
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩, hM, hN,
    ε / 4, by linarith,
    fun p hp => by
      show vglueInl W₁ W₂ (W₁.inCollar p) = κM (p.1, cylinderMap M k₁ p.2)
      rw [hκM₁, hrid p.1 hp],
    fun p hp => by
      show vglueInr W₁ W₂ (W₂.inCollar p) = κM (p.1, cylinderMap M k₂ p.2)
      rw [hκM₂, hrid p.1 hp],
    fun p hp => by
      show vglueInl W₁ W₂ (W₁.outCollar p) = κN (p.1, cylinderMap N k₁ p.2)
      rw [hκN₁, hrid p.1 hp],
    fun p hp => by
      show vglueInr W₁ W₂ (W₂.outCollar p) = κN (p.1, cylinderMap N k₂ p.2)
      rw [hκN₂, hrid p.1 hp]⟩

/-- Any two classes of bordisms between bordisms which share a face have a vertical composite,
for any pair of maps `k₁`, `k₂` of the segment which present the cylinders over `M` and over `N`
as gluings of two copies of themselves. -/
theorem Class.exists_isVComp
    (hM : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁) (cylinderMap M k₂))
    (hN : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N k₁) (cylinderMap N k₂))
    (f : Class S T) (g : Class T U) : ∃ h : Class S U, Class.IsVComp k₁ k₂ f g h := by
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isVGluing hM hN W₁ W₂
  exact ⟨Class.mk X, W₁, W₂, X, j₁, j₂, rfl, rfl, rfl, hX⟩

/-- Vertical composition is an operation on classes: for a pair of maps `k₁`, `k₂` of the
segment which present the cylinders over `M` and over `N` as gluings of two copies of
themselves, any two classes which share a face have one and only one vertical composite. -/
theorem Class.existsUnique_isVComp
    (hM : IsGluing (BordismB.cylinder M) (BordismB.cylinder M) (BordismB.cylinder M)
      (cylinderMap M k₁) (cylinderMap M k₂))
    (hN : IsGluing (BordismB.cylinder N) (BordismB.cylinder N) (BordismB.cylinder N)
      (cylinderMap N k₁) (cylinderMap N k₂))
    (f : Class S T) (g : Class T U) : ∃! h : Class S U, Class.IsVComp k₁ k₂ f g h := by
  obtain ⟨h, hh⟩ := Class.exists_isVComp hM hN f g
  exact ⟨h, hh, fun h' hh' => hh'.unique hh⟩

end TwoBordism

end BordismB

end

end Unoriented
