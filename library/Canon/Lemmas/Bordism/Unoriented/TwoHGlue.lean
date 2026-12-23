/-
Horizontal gluings of bordisms between bordisms exist.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoHGlueCarrier
import Canon.Lemmas.Bordism.Unoriented.TwoFaces
import Canon.Lemmas.Bordism.Unoriented.GluedSideCollar
import Canon.Lemmas.Bordism.Unoriented.Collar

/-!
# Horizontal gluings of bordisms between bordisms exist

Let `S`, `T` be bordisms from `M` to `N` and `S'`, `T'` bordisms from `N` to `P`, let `a₁`, `a₂`
present a bordism `A` as a gluing of `S` and `S'`, and let `b₁`, `b₂` present a bordism `B` as a
gluing of `T` and `T'`.  Then any two bordisms between bordisms `W : TwoBordism S T` and
`W' : TwoBordism S' T'` have a horizontal gluing, a bordism from `A` to `B`.

The manifold of the gluing is `Unoriented.BordismB.TwoBordism.HGlueCarrier W W'`.  The collars
of its sides over `M` and over `P` are those of `W` and of `W'`.  The collar of its source is
made of the collars of the sources of `W` and of `W'`, cut down near the source so that they fit
together along the common side, and likewise for its target
(`Unoriented.BordismB.exists_sideCollar_of_isGluing`).

## Main results

* `Unoriented.BordismB.TwoBordism.exists_isHGluing`: the gluing exists.
* `Unoriented.BordismB.TwoBordism.Class.exists_isHComp`,
  `Unoriented.BordismB.TwoBordism.Class.existsUnique_isHComp`: any two classes have a horizontal
  composite, and only one, for given presentations of the glued source and target.
-/

namespace Unoriented

open scoped Manifold ContDiff
open Topology Set Function Manifold

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N P : ClosedManifold m} {S T : BordismB M N} {S' T' : BordismB N P}
  {A B : BordismB M P} {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier}
  {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}

/-- Any two bordisms between bordisms with a common side have a horizontal gluing, for any
presentations `a₁`, `a₂` of a bordism `A` as a gluing of their sources and `b₁`, `b₂` of a
bordism `B` as a gluing of their targets. -/
theorem exists_isHGluing (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (W : TwoBordism S T) (W' : TwoBordism S' T') :
    ∃ (X : TwoBordism A B) (j : W.carrier → X.carrier) (j' : W'.carrier → X.carrier),
      IsHGluing W W' X a₁ a₂ b₁ b₂ j j' := by
  -- the constants of the corners and of the faces
  obtain ⟨d₁, hd₁, hcS⟩ := W.exists_sourceCollar_outCollar
  obtain ⟨d₂, hd₂, hcS'⟩ := W'.exists_sourceCollar_inCollar
  obtain ⟨d₃, hd₃, hcT⟩ := W.exists_targetCollar_outCollar
  obtain ⟨d₄, hd₄, hcT'⟩ := W'.exists_targetCollar_inCollar
  obtain ⟨d₅, hd₅, hFS⟩ := W.exists_of_sourceCollar_eq_outCollar_zero
  obtain ⟨d₆, hd₆, hFS'⟩ := W'.exists_of_sourceCollar_eq_inCollar_zero
  obtain ⟨d₇, hd₇, hFT⟩ := W.exists_of_targetCollar_eq_outCollar_zero
  obtain ⟨d₈, hd₈, hFT'⟩ := W'.exists_of_targetCollar_eq_inCollar_zero
  obtain ⟨ε, hε, hε₁, hε₂, hε₃, hε₄, hε₅, hε₆, hε₇, hε₈⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ d₁ ∧ ε ≤ d₂ ∧
      ε ≤ d₃ ∧ ε ≤ d₄ ∧ ε ≤ d₅ ∧ ε ≤ d₆ ∧ ε ≤ d₇ ∧ ε ≤ d₈ :=
    ⟨min (min (min d₁ d₂) (min d₃ d₄)) (min (min d₅ d₆) (min d₇ d₈)),
      lt_min (lt_min (lt_min hd₁ hd₂) (lt_min hd₃ hd₄)) (lt_min (lt_min hd₅ hd₆) (lt_min hd₇ hd₈)),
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
  have hrlt : ∀ t, (r t).1 0 < ε := by
    intro t
    show halfLineCoord (halfLineMk (SmoothReparam.shrink ε (halfLineCoord t))) < ε
    rw [halfLineCoord_mk_of_nonneg (SmoothReparam.shrink_nonneg hε (halfLineCoord_nonneg t))]
    exact SmoothReparam.shrink_lt hε _
  have hrid : ∀ t : EuclideanHalfSpace 1, t.1 0 < ε / 4 → r t = t := fun t ht =>
    halfLineMap_eq_self (SmoothReparam.shrink_of_le hε (le_of_lt ht))
  have hz : ∀ {δ : ℝ}, 0 < δ → (halfLineMk 0).1 0 < δ := fun hδ => halfLineMk_zero_coord_lt hδ
  have hz0 : (halfLineMk 0).1 0 = 0 := (halfLine_coord_eq_zero_iff _).2 rfl
  have hr0 : r (halfLineMk 0) = halfLineMk 0 := hrid _ (hz (by linarith))
  -- the collars of the source and of the target
  obtain ⟨κS, hκS₁, hκS₂, hκSi, hκSd⟩ := exists_sideCollar_of_isGluing hA hε
    (injective_hglueInl W W') (injective_hglueInr W W') (hglueInl_eq_hglueInr_iff W W')
    (isLocalDiffeomorphAt_hglueInl W W') (isLocalDiffeomorphAt_hglueInr W W')
    (fun c => isLocalDiffeomorphAt_horizontalBicollar_hglue W W' (0, c))
    W.isLocalDiffeomorph_sourceCollar W.injective_sourceCollar
    W'.isLocalDiffeomorph_sourceCollar W'.injective_sourceCollar
    (BordismB.cylinder N).isLocalDiffeomorph_inCollar (BordismB.cylinder N).injective_inCollar
    (fun s t y hs ht => (hcS t s y (ht.trans_le hε₁) (hs.trans_le hε₁)).symm)
    (fun s t y hs ht => (hcS' t s y (ht.trans_le hε₂) (hs.trans_le hε₂)).symm)
    (fun t p c ht => hFS t p c (ht.trans_le hε₅))
    (fun t p c ht => hFS' t p c (ht.trans_le hε₆))
  obtain ⟨κT, hκT₁, hκT₂, hκTi, hκTd⟩ := exists_sideCollar_of_isGluing hB hε
    (injective_hglueInl W W') (injective_hglueInr W W') (hglueInl_eq_hglueInr_iff W W')
    (isLocalDiffeomorphAt_hglueInl W W') (isLocalDiffeomorphAt_hglueInr W W')
    (fun c => isLocalDiffeomorphAt_horizontalBicollar_hglue W W' (0, c))
    W.isLocalDiffeomorph_targetCollar W.injective_targetCollar
    W'.isLocalDiffeomorph_targetCollar W'.injective_targetCollar
    (BordismB.cylinder N).isLocalDiffeomorph_outCollar (BordismB.cylinder N).injective_outCollar
    (fun s t y hs ht => (hcT t s y (ht.trans_le hε₃) (hs.trans_le hε₃)).symm)
    (fun s t y hs ht => (hcT' t s y (ht.trans_le hε₄) (hs.trans_le hε₄)).symm)
    (fun t q c ht => hFT t q c (ht.trans_le hε₇))
    (fun t q c ht => hFT' t q c (ht.trans_le hε₈))
  replace hκS₁ : ∀ t p, κS (t, a₁ p) = hglueInl W W' (W.sourceCollar (r t, p)) := hκS₁
  replace hκS₂ : ∀ t p, κS (t, a₂ p) = hglueInr W W' (W'.sourceCollar (r t, p)) := hκS₂
  replace hκT₁ : ∀ t q, κT (t, b₁ q) = hglueInl W W' (W.targetCollar (r t, q)) := hκT₁
  replace hκT₂ : ∀ t q, κT (t, b₂ q) = hglueInr W W' (W'.targetCollar (r t, q)) := hκT₂
  have hκS₁0 : ∀ p, κS (halfLineMk 0, a₁ p) =
      hglueInl W W' (W.sourceCollar (halfLineMk 0, p)) := fun p => by rw [hκS₁, hr0]
  have hκS₂0 : ∀ p, κS (halfLineMk 0, a₂ p) =
      hglueInr W W' (W'.sourceCollar (halfLineMk 0, p)) := fun p => by rw [hκS₂, hr0]
  have hκT₁0 : ∀ q, κT (halfLineMk 0, b₁ q) =
      hglueInl W W' (W.targetCollar (halfLineMk 0, q)) := fun q => by rw [hκT₁, hr0]
  have hκT₂0 : ∀ q, κT (halfLineMk 0, b₂ q) =
      hglueInr W W' (W'.targetCollar (halfLineMk 0, q)) := fun q => by rw [hκT₂, hr0]
  -- the collars of the source and of the target have disjoint images
  have hdisj : Disjoint (range κS) (range κT) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨t, g⟩, rfl⟩ ⟨⟨t', g'⟩, h⟩
    have hg : g ∈ range a₁ ∪ range a₂ := hA.range_union ▸ mem_univ _
    have hg' : g' ∈ range b₁ ∪ range b₂ := hB.range_union ▸ mem_univ _
    rcases hg with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> rcases hg' with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [hκS₁, hκT₁] at h
      exact W.sourceCollar_ne_targetCollar _ _ (injective_hglueInl W W' h).symm
    · rw [hκS₁, hκT₂] at h
      obtain ⟨c, h1, h2⟩ := (hglueInl_eq_hglueInr_iff W W' _ _).1 h.symm
      obtain ⟨y, -, hc⟩ := hFS _ _ _ ((hrlt t).trans_le hε₅) h1
      obtain ⟨y', -, hc'⟩ := hFT' _ _ _ ((hrlt t').trans_le hε₈) h2
      exact (BordismB.cylinder N).inCollar_ne_outCollar _ _ (hc.symm.trans hc')
    · rw [hκS₂, hκT₁] at h
      obtain ⟨c, h1, h2⟩ := (hglueInl_eq_hglueInr_iff W W' _ _).1 h
      obtain ⟨y, -, hc⟩ := hFT _ _ _ ((hrlt t').trans_le hε₇) h1
      obtain ⟨y', -, hc'⟩ := hFS' _ _ _ ((hrlt t).trans_le hε₆) h2
      exact (BordismB.cylinder N).inCollar_ne_outCollar _ _ (hc'.symm.trans hc)
    · rw [hκS₂, hκT₂] at h
      exact W'.sourceCollar_ne_targetCollar _ _ (injective_hglueInr W W' h).symm
  -- the four corners
  have hcSM : ∃ δ : ℝ, 0 < δ ∧ ∀ (s t : EuclideanHalfSpace 1) (x : M.carrier), s.1 0 < δ →
      t.1 0 < δ → κS (s, A.inCollar (t, x)) =
        hglueInl W W' (W.inCollar (t, (BordismB.cylinder M).inCollar (s, x))) := by
    obtain ⟨e₁, he₁, h₁⟩ := W.exists_sourceCollar_inCollar
    obtain ⟨e₂, he₂, h₂⟩ := hA.exists_inCollar
    refine ⟨min (min e₁ e₂) (ε / 4), lt_min (lt_min he₁ he₂) (by linarith),
      fun s t x hs ht => ?_⟩
    rw [← h₂ (t, x) (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))), hκS₁,
      hrid s (hs.trans_le (min_le_right _ _)),
      h₁ s t x (hs.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)))]
  have hcSP : ∃ δ : ℝ, 0 < δ ∧ ∀ (s t : EuclideanHalfSpace 1) (z : P.carrier), s.1 0 < δ →
      t.1 0 < δ → κS (s, A.outCollar (t, z)) =
        hglueInr W W' (W'.outCollar (t, (BordismB.cylinder P).inCollar (s, z))) := by
    obtain ⟨e₁, he₁, h₁⟩ := W'.exists_sourceCollar_outCollar
    obtain ⟨e₂, he₂, h₂⟩ := hA.exists_outCollar
    refine ⟨min (min e₁ e₂) (ε / 4), lt_min (lt_min he₁ he₂) (by linarith),
      fun s t z hs ht => ?_⟩
    rw [← h₂ (t, z) (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))), hκS₂,
      hrid s (hs.trans_le (min_le_right _ _)),
      h₁ s t z (hs.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)))]
  have hcTM : ∃ δ : ℝ, 0 < δ ∧ ∀ (s t : EuclideanHalfSpace 1) (x : M.carrier), s.1 0 < δ →
      t.1 0 < δ → κT (s, B.inCollar (t, x)) =
        hglueInl W W' (W.inCollar (t, (BordismB.cylinder M).outCollar (s, x))) := by
    obtain ⟨e₁, he₁, h₁⟩ := W.exists_targetCollar_inCollar
    obtain ⟨e₂, he₂, h₂⟩ := hB.exists_inCollar
    refine ⟨min (min e₁ e₂) (ε / 4), lt_min (lt_min he₁ he₂) (by linarith),
      fun s t x hs ht => ?_⟩
    rw [← h₂ (t, x) (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))), hκT₁,
      hrid s (hs.trans_le (min_le_right _ _)),
      h₁ s t x (hs.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)))]
  have hcTP : ∃ δ : ℝ, 0 < δ ∧ ∀ (s t : EuclideanHalfSpace 1) (z : P.carrier), s.1 0 < δ →
      t.1 0 < δ → κT (s, B.outCollar (t, z)) =
        hglueInr W W' (W'.outCollar (t, (BordismB.cylinder P).outCollar (s, z))) := by
    obtain ⟨e₁, he₁, h₁⟩ := W'.exists_targetCollar_outCollar
    obtain ⟨e₂, he₂, h₂⟩ := hB.exists_outCollar
    refine ⟨min (min e₁ e₂) (ε / 4), lt_min (lt_min he₁ he₂) (by linarith),
      fun s t z hs ht => ?_⟩
    rw [← h₂ (t, z) (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))), hκT₂,
      hrid s (hs.trans_le (min_le_right _ _)),
      h₁ s t z (hs.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)))]
  -- the boundary
  have hbd : ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary (HGlueCarrier W W') =
      (κS '' {p | p.1.1 0 = 0} ∪ κT '' {p | p.1.1 0 = 0}) ∪
      ((fun p => hglueInl W W' (W.inCollar p)) '' {p | p.1.1 0 = 0} ∪
        (fun p => hglueInr W W' (W'.outCollar p)) '' {p | p.1.1 0 = 0}) := by
    ext x
    rw [mem_boundary_hglue_iff]
    constructor
    · rintro (⟨w, hw, hb, rfl⟩ | ⟨w, hw, hb, rfl⟩ | ⟨c, hc, rfl⟩)
      · rw [W.boundary_eq] at hb
        rcases hb with (⟨⟨t, p⟩, hp, rfl⟩ | ⟨⟨t, q⟩, hp, rfl⟩) | (⟨p, hp, rfl⟩ | h)
        · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hp
          exact Or.inl (Or.inl ⟨(halfLineMk 0, a₁ p), hp, hκS₁0 p⟩)
        · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hp
          exact Or.inl (Or.inr ⟨(halfLineMk 0, b₁ q), hp, hκT₁0 q⟩)
        · exact Or.inr (Or.inl ⟨p, hp, rfl⟩)
        · exact absurd h hw
      · rw [W'.boundary_eq] at hb
        rcases hb with (⟨⟨t, p⟩, hp, rfl⟩ | ⟨⟨t, q⟩, hp, rfl⟩) | (h | ⟨p, hp, rfl⟩)
        · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hp
          exact Or.inl (Or.inl ⟨(halfLineMk 0, a₂ p), hp, hκS₂0 p⟩)
        · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hp
          exact Or.inl (Or.inr ⟨(halfLineMk 0, b₂ q), hp, hκT₂0 q⟩)
        · exact absurd h hw
        · exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
      · rw [(BordismB.cylinder N).boundary_eq] at hc
        rcases hc with ⟨⟨t, y⟩, hp, rfl⟩ | ⟨⟨t, y⟩, hp, rfl⟩
        · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hp
          rw [← W.sourceCollar_outCollar_zero]
          exact Or.inl (Or.inl ⟨(halfLineMk 0, a₁ _), hp, hκS₁0 _⟩)
        · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hp
          rw [← W.targetCollar_outCollar_zero]
          exact Or.inl (Or.inr ⟨(halfLineMk 0, b₁ _), hp, hκT₁0 _⟩)
    · rintro ((⟨⟨t, g⟩, hp, rfl⟩ | ⟨⟨t, g⟩, hp, rfl⟩) | (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩))
      · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hp
        have hg : g ∈ range a₁ ∪ range a₂ := hA.range_union ▸ mem_univ _
        rcases hg with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · rw [hκS₁0]
          by_cases hw : W.sourceCollar (halfLineMk 0, p) ∈ W.outCollar '' {p | p.1.1 0 = 0}
          · obtain ⟨⟨s, c⟩, hs, hc⟩ := hw
            obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs
            obtain ⟨y, -, rfl⟩ := hFS _ _ _ (hz hd₅) hc.symm
            refine Or.inr (Or.inr ⟨_, ?_, by rw [hc]⟩)
            rw [(BordismB.cylinder N).boundary_eq]
            exact Or.inl ⟨(halfLineMk 0, y), hz0, rfl⟩
          · refine Or.inl ⟨_, hw, ?_, rfl⟩
            rw [W.boundary_eq]
            exact Or.inl (Or.inl ⟨(halfLineMk 0, p), hz0, rfl⟩)
        · rw [hκS₂0]
          by_cases hw : W'.sourceCollar (halfLineMk 0, p) ∈ W'.inCollar '' {p | p.1.1 0 = 0}
          · obtain ⟨⟨s, c⟩, hs, hc⟩ := hw
            obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs
            obtain ⟨y, -, rfl⟩ := hFS' _ _ _ (hz hd₆) hc.symm
            refine Or.inr (Or.inr ⟨(BordismB.cylinder N).inCollar (halfLineMk 0, y), ?_, ?_⟩)
            · rw [(BordismB.cylinder N).boundary_eq]
              exact Or.inl ⟨(halfLineMk 0, y), hz0, rfl⟩
            · rw [← hc]
              exact (hglueInl_eq_hglueInr_iff W W' _ _).2 ⟨_, rfl, rfl⟩
          · refine Or.inr (Or.inl ⟨_, hw, ?_, rfl⟩)
            rw [W'.boundary_eq]
            exact Or.inl (Or.inl ⟨(halfLineMk 0, p), hz0, rfl⟩)
      · obtain rfl := (halfLine_coord_eq_zero_iff t).1 hp
        have hg : g ∈ range b₁ ∪ range b₂ := hB.range_union ▸ mem_univ _
        rcases hg with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · rw [hκT₁0]
          by_cases hw : W.targetCollar (halfLineMk 0, q) ∈ W.outCollar '' {p | p.1.1 0 = 0}
          · obtain ⟨⟨s, c⟩, hs, hc⟩ := hw
            obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs
            obtain ⟨y, -, rfl⟩ := hFT _ _ _ (hz hd₇) hc.symm
            refine Or.inr (Or.inr ⟨_, ?_, by rw [hc]⟩)
            rw [(BordismB.cylinder N).boundary_eq]
            exact Or.inr ⟨(halfLineMk 0, y), hz0, rfl⟩
          · refine Or.inl ⟨_, hw, ?_, rfl⟩
            rw [W.boundary_eq]
            exact Or.inl (Or.inr ⟨(halfLineMk 0, q), hz0, rfl⟩)
        · rw [hκT₂0]
          by_cases hw : W'.targetCollar (halfLineMk 0, q) ∈ W'.inCollar '' {p | p.1.1 0 = 0}
          · obtain ⟨⟨s, c⟩, hs, hc⟩ := hw
            obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs
            obtain ⟨y, -, rfl⟩ := hFT' _ _ _ (hz hd₈) hc.symm
            refine Or.inr (Or.inr ⟨(BordismB.cylinder N).outCollar (halfLineMk 0, y), ?_, ?_⟩)
            · rw [(BordismB.cylinder N).boundary_eq]
              exact Or.inr ⟨(halfLineMk 0, y), hz0, rfl⟩
            · rw [← hc]
              exact (hglueInl_eq_hglueInr_iff W W' _ _).2 ⟨_, rfl, rfl⟩
          · refine Or.inr (Or.inl ⟨_, hw, ?_, rfl⟩)
            rw [W'.boundary_eq]
            exact Or.inl (Or.inr ⟨(halfLineMk 0, q), hz0, rfl⟩)
      · refine Or.inl ⟨W.inCollar p, ?_, ?_, rfl⟩
        · rintro ⟨q, -, hq⟩
          exact W.inCollar_ne_outCollar p q hq.symm
        · rw [W.boundary_eq]
          exact Or.inr (Or.inl ⟨p, hp, rfl⟩)
      · refine Or.inr (Or.inl ⟨W'.outCollar p, ?_, ?_, rfl⟩)
        · rintro ⟨q, -, hq⟩
          exact W'.inCollar_ne_outCollar q p hq
        · rw [W'.boundary_eq]
          exact Or.inr (Or.inr ⟨p, hp, rfl⟩)
  refine ⟨{ carrier := HGlueCarrier W W'
            sourceCollar := κS
            targetCollar := κT
            inCollar := fun p => hglueInl W W' (W.inCollar p)
            outCollar := fun p => hglueInr W W' (W'.outCollar p)
            isLocalDiffeomorph_sourceCollar := hκSd
            injective_sourceCollar := hκSi
            isLocalDiffeomorph_targetCollar := hκTd
            injective_targetCollar := hκTi
            isLocalDiffeomorph_inCollar := isLocalDiffeomorph_hglueInl_inCollar W W'
            injective_inCollar := (injective_hglueInl W W').comp W.injective_inCollar
            isLocalDiffeomorph_outCollar := isLocalDiffeomorph_hglueInr_outCollar W W'
            injective_outCollar := (injective_hglueInr W W').comp W'.injective_outCollar
            disjoint_range_sourceCollar_targetCollar := hdisj
            disjoint_range_inCollar_outCollar := disjoint_range_hglue_inCollar_outCollar W W'
            exists_sourceCollar_inCollar := hcSM
            exists_sourceCollar_outCollar := hcSP
            exists_targetCollar_inCollar := hcTM
            exists_targetCollar_outCollar := hcTP
            boundary_eq := hbd }, hglueInl W W', hglueInr W W', ?_⟩
  exact ⟨⟨hA, hB⟩, ⟨continuous_hglueInl W W', continuous_hglueInr W W'⟩,
    ⟨injective_hglueInl W W', injective_hglueInr W W'⟩,
    ⟨range_hglueInl_union_range_hglueInr W W', hglueInl_eq_hglueInr_iff W W'⟩,
    isLocalDiffeomorphAt_hglueInl W W', isLocalDiffeomorphAt_hglueInr W W',
    fun c => isLocalDiffeomorphAt_horizontalBicollar_hglue W W' (0, c),
    ⟨ε / 4, by linarith,
      fun p hp => by
        show hglueInl W W' (W.sourceCollar p) = κS (p.1, a₁ p.2)
        rw [hκS₁, hrid p.1 hp],
      fun p hp => by
        show hglueInr W W' (W'.sourceCollar p) = κS (p.1, a₂ p.2)
        rw [hκS₂, hrid p.1 hp],
      fun p hp => by
        show hglueInl W W' (W.targetCollar p) = κT (p.1, b₁ p.2)
        rw [hκT₁, hrid p.1 hp],
      fun p hp => by
        show hglueInr W W' (W'.targetCollar p) = κT (p.1, b₂ p.2)
        rw [hκT₂, hrid p.1 hp]⟩,
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩

/-- Any two classes of bordisms between bordisms with a common side have a horizontal
composite, for any presentations `a₁`, `a₂` of a bordism `A` as a gluing of their sources and
`b₁`, `b₂` of a bordism `B` as a gluing of their targets. -/
theorem Class.exists_isHComp (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (f : Class S T) (g : Class S' T') : ∃ h : Class A B, Class.IsHComp a₁ a₂ b₁ b₂ f g h := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  obtain ⟨X, j, j', hX⟩ := exists_isHGluing hA hB W W'
  exact ⟨Class.mk X, W, W', X, j, j', rfl, rfl, rfl, hX⟩

/-- Horizontal composition is an operation on classes: for presentations `a₁`, `a₂` of a
bordism `A` as a gluing of the sources and `b₁`, `b₂` of a bordism `B` as a gluing of the
targets, any two classes with a common side have one and only one horizontal composite. -/
theorem Class.existsUnique_isHComp (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (f : Class S T) (g : Class S' T') :
    ∃! h : Class A B, Class.IsHComp a₁ a₂ b₁ b₂ f g h := by
  obtain ⟨h, hh⟩ := Class.exists_isHComp hA hB f g
  exact ⟨h, hh, fun h' hh' => hh'.unique hh⟩

end TwoBordism

end BordismB

end

end Unoriented
