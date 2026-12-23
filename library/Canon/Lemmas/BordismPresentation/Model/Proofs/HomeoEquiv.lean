/-
Bordisms between bordisms which are homeomorphic compatibly with the faces are equivalent.
-/
import Canon.Lemmas.BordismPresentation.Model.CollarInset
import Canon.Lemmas.BordismPresentation.Model.GluingCriteria
import Canon.Lemmas.BordismPresentation.Model.Shape
import Canon.Lemmas.BordismPresentation.Model.Proofs.HomeoSmoothing

/-!
# A homeomorphism which matches the faces gives an equivalence

Let `W` and `W'` be oriented bordisms between bordisms of surfaces, every component of `W` with a
boundary point.  If a homeomorphism `W → W'` matches the four faces, then `W` and `W'` are
equivalent: the homeomorphism is straightened along the four collars in turn, after which it is
smooth near the boundary, and is then smoothed in the interior.  So two classes with one shape
are equal.

## Main results

* `BordismPresentation.Model.exists_isCrossing_level`: the four pairs of adjacent collars cross
  in products only.
* `BordismPresentation.Model.equiv_of_homeomorph_faces`: the master lemma.
* `BordismPresentation.Model.HasShape.eq`: classes with one shape are equal.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold Topology BordismB BordismB.TwoBordism

noncomputable section

namespace BordismPresentation.Model

/-- The collars `c` and `d` cross in the product `c (s, e (t, x)) = d (t, e' (s, x))` below the
level `δ`, and meet there only in it. -/
def IsCrossing {X F G K : Type*} (c : EuclideanHalfSpace 1 × F → X)
    (d : EuclideanHalfSpace 1 × G → X) (e : EuclideanHalfSpace 1 × K → F)
    (e' : EuclideanHalfSpace 1 × K → G) (δ : ℝ) : Prop :=
  (∀ s t x, halfLineCoord s < δ → halfLineCoord t < δ →
      c (s, e (t, x)) = d (t, e' (s, x))) ∧
    ∀ s y t z, halfLineCoord s < δ → halfLineCoord t < δ →
      c (s, y) = d (t, z) → ∃ x, y = e (t, x) ∧ z = e' (s, x)

variable {X Y F G K : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
  {c : EuclideanHalfSpace 1 × F → X} {c' : EuclideanHalfSpace 1 × F → Y}
  {d : EuclideanHalfSpace 1 × G → X} {d' : EuclideanHalfSpace 1 × G → Y}
  {e : EuclideanHalfSpace 1 × K → F} {e' : EuclideanHalfSpace 1 × K → G} {δ δ' : ℝ}

omit [TopologicalSpace X] [TopologicalSpace F] in
/-- A crossing below a level is one below every lower level. -/
theorem IsCrossing.mono (h : IsCrossing c d e e' δ) (hle : δ' ≤ δ) : IsCrossing c d e e' δ' :=
  ⟨fun s t x hs ht => h.1 s t x (hs.trans_le hle) (ht.trans_le hle),
    fun s y t z hs ht he => h.2 s y t z (hs.trans_le hle) (ht.trans_le hle) he⟩

omit [TopologicalSpace X] [TopologicalSpace F] in
/-- Crossing is symmetric. -/
theorem IsCrossing.symm (h : IsCrossing c d e e' δ) : IsCrossing d c e' e δ :=
  ⟨fun s t x hs ht => (h.1 t s x ht hs).symm, fun s y t z hs ht he => by
    obtain ⟨x, hx, hx'⟩ := h.2 t z s y ht hs he.symm
    exact ⟨x, hx', hx⟩⟩

omit [TopologicalSpace X] [TopologicalSpace F] in
/-- Collars with disjoint ranges cross, in no point. -/
theorem isCrossing_of_disjoint (h : Disjoint (range c) (range d)) :
    IsCrossing c d (fun p : EuclideanHalfSpace 1 × Empty => p.2.elim)
      (fun p => p.2.elim) δ :=
  ⟨fun _ _ x => x.elim, fun _ _ _ _ _ _ he => absurd ⟨_, he.symm⟩ (disjoint_left.1 h ⟨_, rfl⟩)⟩

/-- Straightening along `c` keeps what is known along a crossing collar. -/
theorem collar_eq_of_isCrossing (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c')
    (h : IsCrossing c d e e' δ) (h' : IsCrossing c' d' e e' δ) {ψ ψ₁ : X ≃ₜ Y} {a : ℝ}
    (ha : 0 < a) (hψ₁ : ∀ q, halfLineCoord q.1 ≤ a → ψ₁ (c q) = c' q)
    (hψ₁' : ∀ x, ψ₁ (collarTwist c (insetProfile a) x) = collarTwist c' (insetProfile a) (ψ x))
    (haδ : 2 * a < δ) {τ : ℝ} (hτ : τ < δ) (hd : ∀ q, halfLineCoord q.1 ≤ τ → ψ (d q) = d' q) :
    ∀ q, halfLineCoord q.1 ≤ τ → ψ₁ (d q) = d' q :=
  collar_eq_of_straighten hc hc' h.1 h'.1 h.2 h'.2 ha hψ₁ hψ₁' haδ hτ hd

variable {M N : ClosedOrientedManifold 1} {S T : BordismB M N}

/-- Below some level the four pairs of adjacent collars of a bordism between bordisms cross in
products only. -/
theorem exists_isCrossing_level (W : TwoBordism S T) : ∃ δ : ℝ, 0 < δ ∧
    IsCrossing W.sourceCollar W.inCollar S.inCollar (BordismB.cylinder M).inCollar δ ∧
    IsCrossing W.sourceCollar W.outCollar S.outCollar (BordismB.cylinder N).inCollar δ ∧
    IsCrossing W.targetCollar W.inCollar T.inCollar (BordismB.cylinder M).outCollar δ ∧
    IsCrossing W.targetCollar W.outCollar T.outCollar (BordismB.cylinder N).outCollar δ := by
  have hemb : ∀ {A B : Type} [TopologicalSpace A]
      [ChartedSpace (EuclideanHalfSpace 2) A] [TopologicalSpace B]
      [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B] {f : EuclideanHalfSpace 1 × B → A},
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ f → Injective f → IsOpenEmbedding f :=
    fun hf hi => IsOpenEmbedding.of_continuous_injective_isOpenMap hf.contMDiff.continuous hi
      hf.isOpenMap
  have hd₀ : ∀ {a : ℝ}, 0 < a → (halfLineMk 0).1 0 < a := fun {a} ha => by
    show halfLineCoord (halfLineMk 0) < a
    rwa [halfLineCoord_mk_of_nonneg le_rfl]
  obtain ⟨a₁, ha₁, h₁⟩ := W.exists_sourceCollar_inCollar
  obtain ⟨b₁, hb₁, k₁⟩ := W.forget.exists_of_sourceCollar_eq_inCollar_zero
  obtain ⟨a₂, ha₂, h₂⟩ := W.exists_sourceCollar_outCollar
  obtain ⟨b₂, hb₂, k₂⟩ := W.forget.exists_of_sourceCollar_eq_outCollar_zero
  obtain ⟨a₃, ha₃, h₃⟩ := W.exists_targetCollar_inCollar
  obtain ⟨b₃, hb₃, k₃⟩ := W.forget.exists_of_targetCollar_eq_inCollar_zero
  obtain ⟨a₄, ha₄, h₄⟩ := W.exists_targetCollar_outCollar
  obtain ⟨b₄, hb₄, k₄⟩ := W.forget.exists_of_targetCollar_eq_outCollar_zero
  have oI : IsOpenEmbedding W.inCollar := W.forget.isOpenEmbedding_inCollar
  have oO : IsOpenEmbedding W.outCollar := W.forget.isOpenEmbedding_outCollar
  have cS : Continuous W.sourceCollar := W.forget.continuous_sourceCollar
  have cT : Continuous W.targetCollar := W.forget.continuous_targetCollar
  obtain ⟨δ₁, hδ₁, hle₁, o₁⟩ := exists_collar_overlap
    cS oI
    (hemb S.isLocalDiffeomorph_inCollar S.injective_inCollar)
    (e' := (BordismB.cylinder M).inCollar) ha₁ h₁
    fun y z he => (k₁ _ y z (hd₀ hb₁) he).imp fun _ h => h.1
  obtain ⟨δ₂, hδ₂, hle₂, o₂⟩ := exists_collar_overlap
    cS oO
    (hemb S.isLocalDiffeomorph_outCollar S.injective_outCollar)
    (e' := (BordismB.cylinder N).inCollar) ha₂ h₂
    fun y z he => (k₂ _ y z (hd₀ hb₂) he).imp fun _ h => h.1
  obtain ⟨δ₃, hδ₃, hle₃, o₃⟩ := exists_collar_overlap
    cT oI
    (hemb T.isLocalDiffeomorph_inCollar T.injective_inCollar)
    (e' := (BordismB.cylinder M).outCollar) ha₃ h₃
    fun y z he => (k₃ _ y z (hd₀ hb₃) he).imp fun _ h => h.1
  obtain ⟨δ₄, hδ₄, hle₄, o₄⟩ := exists_collar_overlap
    cT oO
    (hemb T.isLocalDiffeomorph_outCollar T.injective_outCollar)
    (e' := (BordismB.cylinder N).outCollar) ha₄ h₄
    fun y z he => (k₄ _ y z (hd₀ hb₄) he).imp fun _ h => h.1
  have hmk : ∀ {A B C Z : Type} {c : EuclideanHalfSpace 1 × A → Z}
      {d : EuclideanHalfSpace 1 × B → Z} {e : EuclideanHalfSpace 1 × C → A}
      {e' : EuclideanHalfSpace 1 × C → B} {a δ : ℝ}, δ ≤ a →
      (∀ s t x, halfLineCoord s < a → halfLineCoord t < a →
        c (s, e (t, x)) = d (t, e' (s, x))) →
      (∀ s y t z, halfLineCoord s < δ → halfLineCoord t < δ →
        c (s, y) = d (t, z) → ∃ x, y = e (t, x) ∧ z = e' (s, x)) →
      IsCrossing c d e e' δ :=
    fun hle h o => ⟨fun s t x hs ht => h s t x (hs.trans_le hle) (ht.trans_le hle), o⟩
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄),
    (hmk hle₁ h₁ o₁).mono ?_, (hmk hle₂ h₂ o₂).mono ?_, (hmk hle₃ h₃ o₃).mono ?_,
    (hmk hle₄ h₄ o₄).mono ?_⟩
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- **A homeomorphism which matches the four faces gives an equivalence**, if every component of
the source has a boundary point. -/
theorem equiv_of_homeomorph_faces {W W' : TwoBordism S T}
    (hconn : ∀ w : W.carrier, ∃ b ∈ ((𝓡∂ 1).prod (𝓡∂ 2)).boundary W.carrier,
      b ∈ connectedComponent w)
    (ψ : W.carrier ≃ₜ W'.carrier)
    (hs : ∀ p : S.carrier, ψ (W.sourceCollar (halfLineMk 0, p)) =
      W'.sourceCollar (halfLineMk 0, p))
    (ht : ∀ q : T.carrier, ψ (W.targetCollar (halfLineMk 0, q)) =
      W'.targetCollar (halfLineMk 0, q))
    (hi : ∀ c : (BordismB.cylinder M).carrier, ψ (W.inCollar (halfLineMk 0, c)) =
      W'.inCollar (halfLineMk 0, c))
    (ho : ∀ c : (BordismB.cylinder N).carrier, ψ (W.outCollar (halfLineMk 0, c)) =
      W'.outCollar (halfLineMk 0, c)) : W.Equiv W' := by
  obtain ⟨δ, hδ, hSI, hSO, hTI, hTO⟩ := exists_isCrossing_level W
  obtain ⟨δ', hδ', hSI', hSO', hTI', hTO'⟩ := exists_isCrossing_level W'
  set D := min δ δ' with hD
  have hDpos : 0 < D := lt_min hδ hδ'
  set a := D / 3 with haD
  have ha : 0 < a := by positivity
  have ha2 : 2 * a < D := by rw [haD]; linarith
  have haD' : a < D := by rw [haD]; linarith
  have hd : D ≤ δ := min_le_left _ _
  have hd' : D ≤ δ' := min_le_right _ _
  have hlev : ∀ {A : Type} {Z Z' : Type} {c : EuclideanHalfSpace 1 × A → Z}
      {c' : EuclideanHalfSpace 1 × A → Z'} {f : Z → Z'},
      (∀ y, f (c (halfLineMk 0, y)) = c' (halfLineMk 0, y)) →
      ∀ q : EuclideanHalfSpace 1 × A, halfLineCoord q.1 ≤ 0 → f (c q) = c' q := by
    intro A Z Z' c c' f h q hq
    have : q.1 = halfLineMk 0 := halfLine_ext (by
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact le_antisymm hq (halfLineCoord_nonneg _))
    rw [show q = (halfLineMk 0, q.2) from Prod.ext this rfl]
    exact h q.2
  have h0 : ∀ {b : ℝ}, 0 ≤ b → halfLineCoord (halfLineMk 0) ≤ b := fun {b} hb => by
    rwa [halfLineCoord_mk_of_nonneg le_rfl]
  -- the source
  obtain ⟨ψ₁, s₁, f₁⟩ := exists_homeomorph_collar_eq W.forget.isOpenEmbedding_sourceCollar
    W'.forget.isOpenEmbedding_sourceCollar ψ hs ha
  have t₁ := collar_eq_of_isCrossing W.forget.isOpenEmbedding_sourceCollar
    W'.forget.isOpenEmbedding_sourceCollar
    (isCrossing_of_disjoint W.disjoint_range_sourceCollar_targetCollar)
    (isCrossing_of_disjoint W'.disjoint_range_sourceCollar_targetCollar) ha s₁ f₁ ha2 hDpos
    (hlev ht)
  have i₁ := collar_eq_of_isCrossing W.forget.isOpenEmbedding_sourceCollar
    W'.forget.isOpenEmbedding_sourceCollar (hSI.mono hd) (hSI'.mono hd') ha s₁ f₁ ha2 hDpos
    (hlev hi)
  have o₁ := collar_eq_of_isCrossing W.forget.isOpenEmbedding_sourceCollar
    W'.forget.isOpenEmbedding_sourceCollar (hSO.mono hd) (hSO'.mono hd') ha s₁ f₁ ha2 hDpos
    (hlev ho)
  -- the target
  obtain ⟨ψ₂, t₂, f₂⟩ := exists_homeomorph_collar_eq W.forget.isOpenEmbedding_targetCollar
    W'.forget.isOpenEmbedding_targetCollar ψ₁ (fun y => t₁ _ (h0 le_rfl)) ha
  have s₂ := collar_eq_of_isCrossing W.forget.isOpenEmbedding_targetCollar
    W'.forget.isOpenEmbedding_targetCollar
    (isCrossing_of_disjoint W.disjoint_range_sourceCollar_targetCollar.symm)
    (isCrossing_of_disjoint W'.disjoint_range_sourceCollar_targetCollar.symm) ha t₂ f₂ ha2 haD'
    s₁
  have i₂ := collar_eq_of_isCrossing W.forget.isOpenEmbedding_targetCollar
    W'.forget.isOpenEmbedding_targetCollar (hTI.mono hd) (hTI'.mono hd') ha t₂ f₂ ha2 hDpos i₁
  have o₂ := collar_eq_of_isCrossing W.forget.isOpenEmbedding_targetCollar
    W'.forget.isOpenEmbedding_targetCollar (hTO.mono hd) (hTO'.mono hd') ha t₂ f₂ ha2 hDpos o₁
  -- the side over `M`
  obtain ⟨ψ₃, i₃, f₃⟩ := exists_homeomorph_collar_eq W.forget.isOpenEmbedding_inCollar
    W'.forget.isOpenEmbedding_inCollar ψ₂ (fun y => i₂ _ (h0 le_rfl)) ha
  have s₃ := collar_eq_of_isCrossing W.forget.isOpenEmbedding_inCollar
    W'.forget.isOpenEmbedding_inCollar (hSI.mono hd).symm (hSI'.mono hd').symm ha i₃ f₃ ha2 haD'
    s₂
  have t₃ := collar_eq_of_isCrossing W.forget.isOpenEmbedding_inCollar
    W'.forget.isOpenEmbedding_inCollar (hTI.mono hd).symm (hTI'.mono hd').symm ha i₃ f₃ ha2 haD'
    t₂
  have o₃ := collar_eq_of_isCrossing W.forget.isOpenEmbedding_inCollar
    W'.forget.isOpenEmbedding_inCollar
    (isCrossing_of_disjoint W.disjoint_range_inCollar_outCollar)
    (isCrossing_of_disjoint W'.disjoint_range_inCollar_outCollar) ha i₃ f₃ ha2 hDpos o₂
  -- the side over `N`
  obtain ⟨ψ₄, o₄, f₄⟩ := exists_homeomorph_collar_eq W.forget.isOpenEmbedding_outCollar
    W'.forget.isOpenEmbedding_outCollar ψ₃ (fun y => o₃ _ (h0 le_rfl)) ha
  have s₄ := collar_eq_of_isCrossing W.forget.isOpenEmbedding_outCollar
    W'.forget.isOpenEmbedding_outCollar (hSO.mono hd).symm (hSO'.mono hd').symm ha o₄ f₄ ha2
    haD' s₃
  have t₄ := collar_eq_of_isCrossing W.forget.isOpenEmbedding_outCollar
    W'.forget.isOpenEmbedding_outCollar (hTO.mono hd).symm (hTO'.mono hd').symm ha o₄ f₄ ha2
    haD' t₃
  have i₄ := collar_eq_of_isCrossing W.forget.isOpenEmbedding_outCollar
    W'.forget.isOpenEmbedding_outCollar
    (isCrossing_of_disjoint W.disjoint_range_inCollar_outCollar.symm)
    (isCrossing_of_disjoint W'.disjoint_range_inCollar_outCollar.symm) ha o₄ f₄ ha2 haD' i₃
  -- the straightened homeomorphism matches interior points
  have hint : ∀ w, ((𝓡∂ 1).prod (𝓡∂ 2)).IsInteriorPoint w ↔
      ((𝓡∂ 1).prod (𝓡∂ 2)).IsInteriorPoint (ψ₄ w) := fun w => by
    rw [((𝓡∂ 1).prod (𝓡∂ 2)).isInteriorPoint_iff_not_isBoundaryPoint,
      ((𝓡∂ 1).prod (𝓡∂ 2)).isInteriorPoint_iff_not_isBoundaryPoint, not_iff_not]
    change w ∈ ((𝓡∂ 1).prod (𝓡∂ 2)).boundary W.carrier ↔
      ψ₄ w ∈ ((𝓡∂ 1).prod (𝓡∂ 2)).boundary W'.carrier
    rw [boundary_eq_faces W, boundary_eq_faces W']
    refine or_congr (or_congr ?_ ?_) (or_congr ?_ ?_) <;>
      refine exists_congr fun y => ?_
    · exact ⟨fun h => (s₄ _ (h0 ha.le)).symm.trans (congrArg ψ₄ h),
        fun h => ψ₄.injective ((s₄ _ (h0 ha.le)).trans h)⟩
    · exact ⟨fun h => (t₄ _ (h0 ha.le)).symm.trans (congrArg ψ₄ h),
        fun h => ψ₄.injective ((t₄ _ (h0 ha.le)).trans h)⟩
    · exact ⟨fun h => (i₄ _ (h0 ha.le)).symm.trans (congrArg ψ₄ h),
        fun h => ψ₄.injective ((i₄ _ (h0 ha.le)).trans h)⟩
    · exact ⟨fun h => (o₄ _ (h0 ha.le)).symm.trans (congrArg ψ₄ h),
        fun h => ψ₄.injective ((o₄ _ (h0 ha.le)).trans h)⟩
  -- and is smooth near the boundary
  have hreg : ∀ {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace 2) A]
      {c : EuclideanHalfSpace 1 × A → W.carrier} {c' : EuclideanHalfSpace 1 × A → W'.carrier},
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ 2)) ((𝓡∂ 1).prod (𝓡∂ 2)) ∞ c →
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ 2)) ((𝓡∂ 1).prod (𝓡∂ 2)) ∞ c' →
      (∀ q, halfLineCoord q.1 ≤ a → ψ₄ (c q) = c' q) →
      ∀ q : EuclideanHalfSpace 1 × A, halfLineCoord q.1 ≤ a / 2 →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 2)) ((𝓡∂ 1).prod (𝓡∂ 2)) ∞ ψ₄ (c q) := by
    intro A _ _ c c' hc hc' h q hq
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hc q) (hc' q) ?_
    exact Filter.eventually_of_mem ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds (show halfLineCoord q.1 < a by linarith))
      fun p hp => h p (le_of_lt hp)
  let P : Set W.carrier :=
    (W.sourceCollar '' {q | halfLineCoord q.1 ≤ a / 2} ∪
      W.targetCollar '' {q | halfLineCoord q.1 ≤ a / 2}) ∪
    (W.inCollar '' {q | halfLineCoord q.1 ≤ a / 2} ∪
      W.outCollar '' {q | halfLineCoord q.1 ≤ a / 2})
  have hP : IsClosed P :=
    ((isClosed_image_halfLineCoord_le W.forget.continuous_sourceCollar _).union
      (isClosed_image_halfLineCoord_le W.forget.continuous_targetCollar _)).union
    ((isClosed_image_halfLineCoord_le W.forget.continuous_inCollar _).union
      (isClosed_image_halfLineCoord_le W.forget.continuous_outCollar _))
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_eqOn_of_boundary (I := (𝓡∂ 1).prod (𝓡∂ 2))
    (by simp) ψ₄ hint hP
    (fun w hw => by
      rw [((𝓡∂ 1).prod (𝓡∂ 2)).isInteriorPoint_iff_not_isBoundaryPoint, not_not] at hw
      have hw' : w ∈ ((𝓡∂ 1).prod (𝓡∂ 2)).boundary W.carrier := hw
      rw [boundary_eq_faces W] at hw'
      rcases hw' with (⟨y, rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩ | ⟨y, rfl⟩
      exacts [Or.inl (Or.inl ⟨_, h0 (by linarith), rfl⟩),
        Or.inl (Or.inr ⟨_, h0 (by linarith), rfl⟩),
        Or.inr (Or.inl ⟨_, h0 (by linarith), rfl⟩), Or.inr (Or.inr ⟨_, h0 (by linarith), rfl⟩)])
    (by
      rintro w ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      exacts [hreg W.isLocalDiffeomorph_sourceCollar W'.isLocalDiffeomorph_sourceCollar s₄ q hq,
        hreg W.isLocalDiffeomorph_targetCollar W'.isLocalDiffeomorph_targetCollar t₄ q hq,
        hreg W.isLocalDiffeomorph_inCollar W'.isLocalDiffeomorph_inCollar i₄ q hq,
        hreg W.isLocalDiffeomorph_outCollar W'.isLocalDiffeomorph_outCollar o₄ q hq])
  have hle : a / 2 ≤ a := by linarith
  have φs : ∀ p, halfLineCoord p.1 < a / 2 → Φ (W.sourceCollar p) = W'.sourceCollar p :=
    fun p hp => (hΦ (Or.inl (Or.inl ⟨p, hp.le, rfl⟩))).trans (s₄ p (hp.le.trans hle))
  have φt : ∀ p, halfLineCoord p.1 < a / 2 → Φ (W.targetCollar p) = W'.targetCollar p :=
    fun p hp => (hΦ (Or.inl (Or.inr ⟨p, hp.le, rfl⟩))).trans (t₄ p (hp.le.trans hle))
  have φi : ∀ p, halfLineCoord p.1 < a / 2 → Φ (W.inCollar p) = W'.inCollar p :=
    fun p hp => (hΦ (Or.inr (Or.inl ⟨p, hp.le, rfl⟩))).trans (i₄ p (hp.le.trans hle))
  have φo : ∀ p, halfLineCoord p.1 < a / 2 → Φ (W.outCollar p) = W'.outCollar p :=
    fun p hp => (hΦ (Or.inr (Or.inr ⟨p, hp.le, rfl⟩))).trans (o₄ p (hp.le.trans hle))
  -- orientation is preserved at the boundary, so everywhere
  refine ⟨Φ, fun w => ?_, a / 2, by positivity, φs, φt, φi, φo⟩
  obtain ⟨b, hb, hbw⟩ := hconn w
  have hε : 0 < a / 2 := by positivity
  rw [boundary_eq_faces W] at hb
  have hbd : W.orientation.PreservesAt W'.orientation Φ b := by
    rcases hb with (⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact preservesAt_of_collar W.isLocalDiffeomorph_sourceCollar W.preserves_sourceCollar
        W'.preserves_sourceCollar Φ hε φs x
    · exact Orientation.preservesAt_neg_neg_iff.1 (preservesAt_of_collar
        W.isLocalDiffeomorph_targetCollar W.reverses_targetCollar W'.reverses_targetCollar Φ hε
          φt x)
    · exact Orientation.preservesAt_neg_neg_iff.1 (preservesAt_of_collar
        W.isLocalDiffeomorph_inCollar W.reverses_inCollar W'.reverses_inCollar Φ hε φi x)
    · exact preservesAt_of_collar W.isLocalDiffeomorph_outCollar W.preserves_outCollar
        W'.preserves_outCollar Φ hε φo x
  exact hbd.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_connectedComponent (fun y _ => Φ.isLocalDiffeomorph y) hbw mem_connectedComponent

/-- The four maps of a shape reach every component of it. -/
def CellShape.IsReached (Q : CellShape S T) : Prop :=
  ∀ x : Q.carrier, ∃ b ∈ (range Q.src ∪ range Q.tgt) ∪ (range Q.inSide ∪ range Q.outSide),
    b ∈ connectedComponent x

/-- **Classes with one shape are equal**, if the four maps reach every component of the shape. -/
theorem HasShape.eq {a b : Class S T} {Q : CellShape S T} (ha : HasShape a Q) (hb : HasShape b Q)
    (hQ : Q.IsReached) : a = b := by
  obtain ⟨W, rfl, h, hs, ht, hi, ho⟩ := ha
  obtain ⟨W', rfl, h', hs', ht', hi', ho'⟩ := hb
  refine Class.mk_eq_mk_iff.2 (equiv_of_homeomorph_faces (fun w => ?_) (h.trans h'.symm) ?_ ?_
    ?_ ?_)
  · obtain ⟨x, hx, hxc⟩ := hQ (h w)
    refine ⟨h.symm x, ?_, ?_⟩
    · rw [boundary_eq_faces W]
      rcases hx with (⟨y, rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl (Or.inl ⟨y, by rw [← hs, h.symm_apply_apply]⟩)
      · exact Or.inl (Or.inr ⟨y, by rw [← ht, h.symm_apply_apply]⟩)
      · exact Or.inr (Or.inl ⟨_, by rw [← hi, h.symm_apply_apply]⟩)
      · exact Or.inr (Or.inr ⟨_, by rw [← ho, h.symm_apply_apply]⟩)
    · have := h.symm.continuous.image_connectedComponent_subset (h w) ⟨x, hxc, rfl⟩
      rwa [h.symm_apply_apply] at this
  · exact fun p => by rw [Homeomorph.trans_apply, hs, ← hs', h'.symm_apply_apply]
  · exact fun q => by rw [Homeomorph.trans_apply, ht, ← ht', h'.symm_apply_apply]
  · intro c
    rw [show c = (cylinderDiffeomorph M).symm (cylinderDiffeomorph M c) from
        ((cylinderDiffeomorph M).symm_apply_apply c).symm,
      Homeomorph.trans_apply, hi, ← hi', h'.symm_apply_apply]
  · intro c
    rw [show c = (cylinderDiffeomorph N).symm (cylinderDiffeomorph N c) from
        ((cylinderDiffeomorph N).symm_apply_apply c).symm,
      Homeomorph.trans_apply, ho, ← ho', h'.symm_apply_apply]

end BordismPresentation.Model
