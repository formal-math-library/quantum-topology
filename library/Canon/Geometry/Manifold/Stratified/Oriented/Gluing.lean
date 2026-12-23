/-
The composition of stratified bordisms by gluing collars.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Cylinder
import Canon.Lemmas.OrientedStratified.Collar
import Canon.Lemmas.Topology.GluedSpace

/-!
# Gluing stratified bordisms

Two bordisms `W₁ : M → N` and `W₂ : N → P` are glued along `N`. The result is covered by the two
bordisms away from `N` and by `N × ℝ`, which joins the two collars of `N`: for `s < 0` the point
`(y, s)` is that of the outgoing collar at `-s`, for `s > 0` that of the incoming collar at `s`.
The smooth structures of the strata near `N` are those of `N × [0, ∞)` read through `(y, exp s)`.

## Main definitions

* `OrientedStratified.Bord.comp`: the glued bordism from `M` to `P`.
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped ContDiff NNReal

noncomputable section

universe u

namespace OrientedStratified

/-- The three spaces `A`, `B` and `C` as a family. -/
def threeSpaces (A B C : Type u) : Fin 3 → Type u
  | 0 => A
  | 1 => B
  | 2 => C

instance threeSpaces.instTopologicalSpace (A B C : Type u) [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] : ∀ i, TopologicalSpace (threeSpaces A B C i)
  | 0 => ‹TopologicalSpace A›
  | 1 => ‹TopologicalSpace B›
  | 2 => ‹TopologicalSpace C›

namespace Gluing

variable {n : ℕ}

/-- `(y, s) ↦ (y, exp s)`. -/
def expLine {X : Type u} (q : X × ℝ) : X × (Ici 0 : Set ℝ) :=
  (q.1, ⟨Real.exp q.2, (Real.exp_pos q.2).le⟩)

theorem isOpenEmbedding_expLine (X : Type u) [TopologicalSpace X] :
    IsOpenEmbedding (expLine : X × ℝ → X × (Ici 0 : Set ℝ)) := by
  let h : ℝ ≃ₜ {t : (Ici 0 : Set ℝ) | 0 < (t : ℝ)} :=
    { toFun := fun s => ⟨⟨Real.exp s, (Real.exp_pos s).le⟩, Real.exp_pos s⟩
      invFun := fun t => Real.log t.1.1
      left_inv := fun s => Real.log_exp s
      right_inv := fun t => Subtype.ext (Subtype.ext (Real.exp_log t.2))
      continuous_toFun := by fun_prop
      continuous_invFun := Continuous.log (by fun_prop) fun t => t.2.ne' }
  exact IsOpenEmbedding.id.prodMap ((isOpen_lt continuous_const
    continuous_subtype_val).isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding)

theorem range_expLine (X : Type u) :
    range (expLine : X × ℝ → X × (Ici 0 : Set ℝ)) = {p | 0 < (p.2 : ℝ)} := by
  ext p
  refine ⟨fun ⟨q, hq⟩ => hq ▸ Real.exp_pos q.2, fun hp => ⟨(p.1, Real.log p.2), ?_⟩⟩
  exact Prod.ext rfl (Subtype.ext (Real.exp_log hp))

/-- The coordinate `t ↦ -log t` of the outgoing collar in the joined collar. -/
def negLog : OpenPartialHomeomorph ℝ ℝ where
  toFun t := -Real.log t
  invFun s := Real.exp (-s)
  source := Ioo 0 1
  target := Ioi 0
  map_source' t ht := neg_pos.2 (Real.log_neg ht.1 ht.2)
  map_target' _ hs := ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (neg_lt_zero.2 hs)⟩
  left_inv' t ht := by simp [Real.exp_log ht.1]
  right_inv' s _ := by simp
  open_source := isOpen_Ioo
  open_target := isOpen_Ioi
  continuousOn_toFun := (Real.continuousOn_log.mono fun _ ht => ne_of_gt ht.1).neg
  continuousOn_invFun := (Real.continuous_exp.comp continuous_neg).continuousOn

/-- The coordinate `t ↦ log t` of the incoming collar in the joined collar. -/
def posLog : OpenPartialHomeomorph ℝ ℝ where
  toFun := Real.log
  invFun := Real.exp
  source := Ioi 1
  target := Ioi 0
  map_source' _ ht := Real.log_pos ht
  map_target' _ hs := Real.one_lt_exp_iff.2 hs
  left_inv' t ht := Real.exp_log (zero_lt_one.trans ht)
  right_inv' s _ := Real.log_exp s
  open_source := isOpen_Ioi
  open_target := isOpen_Ioi
  continuousOn_toFun := Real.continuousOn_log.mono fun _ ht => ne_of_gt (zero_lt_one.trans ht)
  continuousOn_invFun := Real.continuous_exp.continuousOn

variable {M N P : Closed.{u} n} (W₁ : Bord M N) (W₂ : Bord N P)

/-- The outgoing boundary of a bordism. -/
def outEnd (y : N.carrier) : W₁.carrier := W₁.outCollar.toFun (y, halfLineZero)

/-- The incoming boundary of a bordism. -/
def inEnd (y : N.carrier) : W₂.carrier := W₂.inCollar.toFun (y, halfLineZero)

theorem isClosedEmbedding_outEnd : IsClosedEmbedding (outEnd W₁) :=
  (W₁.outCollar.isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const)).isClosedEmbedding
    fun _ _ h => congrArg Prod.fst (W₁.outCollar.injective h)

theorem isClosedEmbedding_inEnd : IsClosedEmbedding (inEnd W₂) :=
  (W₂.inCollar.isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const)).isClosedEmbedding
    fun _ _ h => congrArg Prod.fst (W₂.inCollar.injective h)

/-- The glued space. -/
abbrev Space : Type u := GluedSpace (outEnd W₁) (inEnd W₂)

/-- The outgoing collar with the coordinate first. -/
def outSwap (q : ℝ≥0 × N.carrier) : W₁.carrier := W₁.outCollar.toFun (q.2, ⟨q.1, q.1.2⟩)

/-- The incoming collar with the coordinate first. -/
def inSwap (q : ℝ≥0 × N.carrier) : W₂.carrier := W₂.inCollar.toFun (q.2, ⟨q.1, q.1.2⟩)

theorem outSwap_zero (y : N.carrier) : outSwap W₁ (0, y) = outEnd W₁ y := rfl

theorem inSwap_zero (y : N.carrier) : inSwap W₂ (0, y) = inEnd W₂ y := rfl

/-- The pieces of the glued bordism. -/
abbrev Piece : Fin 3 → Type u :=
  threeSpaces ((range (outEnd W₁))ᶜ : Set W₁.carrier) (N.carrier × ℝ)
    ((range (inEnd W₂))ᶜ : Set W₂.carrier)

/-- The joined collar. -/
def seam (q : N.carrier × ℝ) : Space W₁ W₂ :=
  GluedSpace.bicollar (outEnd W₁) (inEnd W₂) (outSwap W₁) (inSwap W₂) (q.2, q.1)

/-- The inclusions of the pieces. -/
def incl : ∀ i, Piece W₁ W₂ i → Space W₁ W₂
  | 0 => fun x => GluedSpace.inl _ _ x.1
  | 1 => seam W₁ W₂
  | 2 => fun x => GluedSpace.inr _ _ x.1

/-- The stratifications of the pieces. -/
def pieceStrat : ∀ i, Stratification halfSpace (n + 1) (Piece W₁ W₂ i)
  | 0 => W₁.strat.comap Subtype.val
      (isClosedEmbedding_outEnd W₁).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
  | 1 => N.strat.prodHalf.comap expLine (isOpenEmbedding_expLine _)
  | 2 => W₂.strat.comap Subtype.val
      (isClosedEmbedding_inEnd W₂).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal

theorem isOpenEmbedding_incl : ∀ i, IsOpenEmbedding (incl W₁ W₂ i)
  | 0 => GluedSpace.isOpenEmbedding_inl_compl (isClosedEmbedding_outEnd W₁)
      (isClosedEmbedding_inEnd W₂)
  | 1 => by
    let g : ℝ≥0 × N.carrier ≃ₜ N.carrier × (Ici 0 : Set ℝ) := Homeomorph.prodComm _ _
    have hc₁ : IsOpenEmbedding (outSwap W₁) :=
      W₁.outCollar.isOpenEmbedding.comp g.isOpenEmbedding
    have hc₂ : IsOpenEmbedding (inSwap W₂) :=
      W₂.inCollar.isOpenEmbedding.comp g.isOpenEmbedding
    exact (GluedSpace.isOpenEmbedding_bicollar (isClosedEmbedding_outEnd W₁).injective
      (isClosedEmbedding_inEnd W₂).injective hc₁ hc₂ (outSwap_zero W₁) (inSwap_zero W₂)).comp
      (Homeomorph.prodComm _ _).isOpenEmbedding
  | 2 => GluedSpace.isOpenEmbedding_inr_compl (isClosedEmbedding_outEnd W₁)
      (isClosedEmbedding_inEnd W₂)

theorem seam_zero (y : N.carrier) : seam W₁ W₂ (y, 0) = GluedSpace.inl _ _ (outEnd W₁ y) :=
  GluedSpace.bicollar_zero (outSwap_zero W₁) y

theorem exists_mem_range_incl (x : Space W₁ W₂) : ∃ i, x ∈ range (incl W₁ W₂ i) := by
  rcases GluedSpace.exists_eq_inl_compl_or_bicollar_or_inr_compl (c₁ := outSwap W₁)
    (c₂ := inSwap W₂) (outSwap_zero W₁) x with ⟨u, rfl⟩ | ⟨p, rfl⟩ | ⟨v, rfl⟩
  · exact ⟨0, u, rfl⟩
  · exact ⟨1, (p.2, p.1), rfl⟩
  · exact ⟨2, v, rfl⟩

/-- On the outgoing side the joined collar is an isomorphism onto the first bordism. -/
theorem exists_iso_seam_first (q : N.carrier × ℝ) (hq : q.2 < 0) :
    ∃ φ, (pieceStrat W₁ W₂ 1).IsOrientedIsoAt (pieceStrat W₁ W₂ 0) φ q ∧
      incl W₁ W₂ 0 ∘ φ =ᶠ[𝓝 q] incl W₁ W₂ 1 := by
  classical
  let g : N.carrier × (Ici 0 : Set ℝ) → N.carrier × (Ici 0 : Set ℝ) :=
    fun r => (r.1, ⟨max (negLog r.2) 0, mem_Ici.2 (le_max_right _ _)⟩)
  have hsrc : Real.exp q.2 ∈ negLog.source := ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 hq⟩
  have hg : N.strat.prodHalf.IsOrientedIsoAt N.strat.prodHalf.rev g (expLine q) :=
    N.strat.isOrientedIsoAt_reparam_rev negLog
      ((contDiffOn_id (𝕜 := ℝ)).log (fun t ht => ne_of_gt ht.1)).neg
      (Real.contDiff_exp.comp contDiff_neg).contDiffOn
      (fun t ht => ⟨fun _ => neg_pos.2 (Real.log_neg ht.1 ht.2), fun _ => ht.1⟩)
      (fun t ht => iff_of_false (ne_of_gt ht.1) (neg_pos.2 (Real.log_neg ht.1 ht.2)).ne')
      (expLine q) hsrc g
      (fun r hr => ⟨rfl, max_eq_left (show (0 : ℝ) ≤ negLog r.2 from (negLog.map_source hr).le)⟩)
      fun t ht => by
        show deriv (fun t => -Real.log t) t < 0
        simp [Real.deriv_log, ht.1]
  have hout : (pieceStrat W₁ W₂ 1).IsOrientedIsoAt W₁.strat
      (W₁.outCollar.toFun ∘ (g ∘ expLine)) q :=
    ((Stratification.isOrientedIsoAt_comap _ _ (isOpenEmbedding_expLine _) q).comp hg).comp
      (W₁.outCollar.isOrientedIsoAt _)
  have hne : ∀ r : N.carrier × ℝ, r.2 < 0 →
      W₁.outCollar.toFun (g (expLine r)) ∉ range (outEnd W₁) := by
    rintro r hr ⟨y, hy⟩
    have h := congrArg (fun p : N.carrier × (Ici 0 : Set ℝ) => (p.2 : ℝ))
      (W₁.outCollar.injective hy)
    change (0 : ℝ) = max (-Real.log (Real.exp r.2)) 0 at h
    rw [Real.log_exp, max_eq_left (neg_nonneg.2 hr.le)] at h
    linarith
  let φ : N.carrier × ℝ → ((range (outEnd W₁))ᶜ : Set W₁.carrier) := fun r =>
    if h : W₁.outCollar.toFun (g (expLine r)) ∈ range (outEnd W₁) then
      ⟨W₁.outCollar.toFun (g (expLine q)), hne q hq⟩
    else ⟨W₁.outCollar.toFun (g (expLine r)), h⟩
  have hev : ∀ᶠ r in 𝓝 q, (φ r : W₁.carrier) = W₁.outCollar.toFun (g (expLine r)) ∧ r.2 < 0 := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hq)] with r hr
    exact ⟨congrArg Subtype.val (dif_neg (hne r hr)), hr⟩
  refine ⟨φ, ?_, ?_⟩
  · refine Stratification.IsOrientedIsoAt.of_comp_left
      (Stratification.isOrientedIsoAt_comap _ _
        (isClosedEmbedding_outEnd W₁).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal (φ q))
      (hout.congr (hev.mono fun r hr => hr.1)) ?_
    exact IsInducing.subtypeVal.continuousAt_iff.2
      (hout.1.continuousAt.congr (hev.mono fun r hr => hr.1.symm))
  · filter_upwards [hev] with r hr
    show GluedSpace.inl _ _ (φ r : W₁.carrier) = GluedSpace.bicollar _ _ _ _ (r.2, r.1)
    rw [GluedSpace.bicollar_of_nonpos hr.2.le, hr.1]
    refine congrArg _ (congrArg W₁.outCollar.toFun (Prod.ext rfl (Subtype.ext ?_)))
    show max (-Real.log (Real.exp r.2)) 0 = max (-r.2) 0
    rw [Real.log_exp]

/-- On the incoming side the joined collar is an isomorphism onto the second bordism. -/
theorem exists_iso_seam_second (q : N.carrier × ℝ) (hq : 0 < q.2) :
    ∃ φ, (pieceStrat W₁ W₂ 1).IsOrientedIsoAt (pieceStrat W₁ W₂ 2) φ q ∧
      incl W₁ W₂ 2 ∘ φ =ᶠ[𝓝 q] incl W₁ W₂ 1 := by
  classical
  let g : N.carrier × (Ici 0 : Set ℝ) → N.carrier × (Ici 0 : Set ℝ) :=
    fun r => (r.1, ⟨max (posLog r.2) 0, mem_Ici.2 (le_max_right _ _)⟩)
  have hsrc : Real.exp q.2 ∈ posLog.source := Real.one_lt_exp_iff.2 hq
  have hg : N.strat.prodHalf.IsOrientedIsoAt N.strat.prodHalf g (expLine q) :=
    N.strat.isOrientedIsoAt_reparam posLog
      ((contDiffOn_id (𝕜 := ℝ)).log (fun t ht => ne_of_gt (zero_lt_one.trans ht)))
      Real.contDiff_exp.contDiffOn
      (fun t ht => ⟨fun _ => Real.log_pos ht, fun _ => zero_lt_one.trans ht⟩)
      (fun t ht => iff_of_false (ne_of_gt (zero_lt_one.trans ht)) (Real.log_pos ht).ne')
      (expLine q) hsrc g
      (fun r hr => ⟨rfl, max_eq_left (show (0 : ℝ) ≤ posLog r.2 from (posLog.map_source hr).le)⟩)
      fun t ht => by
        show 0 < deriv Real.log t
        rw [Real.deriv_log]
        exact inv_pos.2 (zero_lt_one.trans ht)
  have hin : (pieceStrat W₁ W₂ 1).IsOrientedIsoAt W₂.strat
      (W₂.inCollar.toFun ∘ (g ∘ expLine)) q :=
    ((Stratification.isOrientedIsoAt_comap _ _ (isOpenEmbedding_expLine _) q).comp hg).comp
      (W₂.inCollar.isOrientedIsoAt _)
  have hne : ∀ r : N.carrier × ℝ, 0 < r.2 →
      W₂.inCollar.toFun (g (expLine r)) ∉ range (inEnd W₂) := by
    rintro r hr ⟨y, hy⟩
    have h := congrArg (fun p : N.carrier × (Ici 0 : Set ℝ) => (p.2 : ℝ))
      (W₂.inCollar.injective hy)
    change (0 : ℝ) = max (Real.log (Real.exp r.2)) 0 at h
    rw [Real.log_exp, max_eq_left hr.le] at h
    linarith
  let φ : N.carrier × ℝ → ((range (inEnd W₂))ᶜ : Set W₂.carrier) := fun r =>
    if h : W₂.inCollar.toFun (g (expLine r)) ∈ range (inEnd W₂) then
      ⟨W₂.inCollar.toFun (g (expLine q)), hne q hq⟩
    else ⟨W₂.inCollar.toFun (g (expLine r)), h⟩
  have hev : ∀ᶠ r in 𝓝 q, (φ r : W₂.carrier) = W₂.inCollar.toFun (g (expLine r)) ∧ 0 < r.2 := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hq)] with r hr
    exact ⟨congrArg Subtype.val (dif_neg (hne r hr)), hr⟩
  refine ⟨φ, ?_, ?_⟩
  · refine Stratification.IsOrientedIsoAt.of_comp_left
      (Stratification.isOrientedIsoAt_comap _ _
        (isClosedEmbedding_inEnd W₂).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal (φ q))
      (hin.congr (hev.mono fun r hr => hr.1)) ?_
    exact IsInducing.subtypeVal.continuousAt_iff.2
      (hin.1.continuousAt.congr (hev.mono fun r hr => hr.1.symm))
  · filter_upwards [hev] with r hr
    show GluedSpace.inr _ _ (φ r : W₂.carrier) = GluedSpace.bicollar _ _ _ _ (r.2, r.1)
    rw [GluedSpace.bicollar_of_nonneg (outSwap_zero W₁) (inSwap_zero W₂) hr.2.le, hr.1]
    refine congrArg _ (congrArg W₂.inCollar.toFun (Prod.ext rfl (Subtype.ext ?_)))
    show max (Real.log (Real.exp r.2)) 0 = max r.2 0
    rw [Real.log_exp]

/-- Compatibility of two pieces can be read in either order. -/
theorem compatible_symm {i k : Fin 3}
    (h : ∀ z, incl W₁ W₂ k z ∈ range (incl W₁ W₂ i) →
      ∃ φ, (pieceStrat W₁ W₂ k).IsOrientedIsoAt (pieceStrat W₁ W₂ i) φ z ∧
        incl W₁ W₂ i ∘ φ =ᶠ[𝓝 z] incl W₁ W₂ k)
    (y : Piece W₁ W₂ i) (hy : incl W₁ W₂ i y ∈ range (incl W₁ W₂ k)) :
    ∃ φ, (pieceStrat W₁ W₂ i).IsOrientedIsoAt (pieceStrat W₁ W₂ k) φ y ∧
      incl W₁ W₂ k ∘ φ =ᶠ[𝓝 y] incl W₁ W₂ i := by
  obtain ⟨z, hz⟩ := hy
  obtain ⟨φ, hφ, heq⟩ := h z ⟨y, hz.symm⟩
  obtain ⟨ψ, hψ, hψz, hright, -⟩ := hφ.exists_inverse
  have hy' : φ z = y := (isOpenEmbedding_incl W₁ W₂ i).injective (heq.self_of_nhds.trans hz)
  rw [hy'] at hψ hψz hright
  have ht : Tendsto ψ (𝓝 y) (𝓝 z) := by simpa only [ContinuousAt, hψz] using hψ.1.continuousAt
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hright, ht.eventually heq] with w hw hw'
  exact hw'.symm.trans (congrArg (incl W₁ W₂ i) hw)

theorem seam_mem_first {z : N.carrier × ℝ}
    (hz : incl W₁ W₂ 1 z ∈ range (incl W₁ W₂ 0)) : z.2 < 0 := by
  obtain ⟨x, hx⟩ := hz
  change GluedSpace.inl _ _ x.1 = GluedSpace.bicollar _ _ _ _ (z.2, z.1) at hx
  have hc₂ : Function.Injective (inSwap W₂) := W₂.inCollar.injective.comp Prod.swap_injective
  obtain ⟨h1, h2⟩ := (GluedSpace.inl_eq_bicollar_iff (isClosedEmbedding_outEnd W₁).injective
    (isClosedEmbedding_inEnd W₂).injective hc₂ (inSwap_zero W₂)).1 hx
  refine h1.lt_of_ne fun h => x.2 ⟨z.1, ?_⟩
  rw [h2, ← outSwap_zero W₁]
  simp [h]

theorem seam_mem_second {z : N.carrier × ℝ}
    (hz : incl W₁ W₂ 1 z ∈ range (incl W₁ W₂ 2)) : 0 < z.2 := by
  obtain ⟨x, hx⟩ := hz
  change GluedSpace.inr _ _ x.1 = GluedSpace.bicollar _ _ _ _ (z.2, z.1) at hx
  have hc₁ : Function.Injective (outSwap W₁) := W₁.outCollar.injective.comp Prod.swap_injective
  obtain ⟨h1, h2⟩ := (GluedSpace.inr_eq_bicollar_iff (isClosedEmbedding_outEnd W₁).injective
    (isClosedEmbedding_inEnd W₂).injective hc₁ (outSwap_zero W₁) (inSwap_zero W₂)).1 hx
  refine h1.lt_of_ne fun h => x.2 ⟨z.1, ?_⟩
  rw [h2, ← inSwap_zero W₂]
  simp [← h]

theorem compatible_incl : ∀ i k y, incl W₁ W₂ i y ∈ range (incl W₁ W₂ k) →
    ∃ φ, (pieceStrat W₁ W₂ i).IsOrientedIsoAt (pieceStrat W₁ W₂ k) φ y ∧
      incl W₁ W₂ k ∘ φ =ᶠ[𝓝 y] incl W₁ W₂ i := by
  have hsep : ∀ (x : ((range (outEnd W₁))ᶜ : Set W₁.carrier))
      (z : ((range (inEnd W₂))ᶜ : Set W₂.carrier)),
      GluedSpace.inl (outEnd W₁) (inEnd W₂) x.1 ≠ GluedSpace.inr _ _ z.1 := fun x z h => by
    obtain ⟨y, hy, -⟩ := (GluedSpace.inl_eq_inr_iff (isClosedEmbedding_outEnd W₁).injective
      (isClosedEmbedding_inEnd W₂).injective).1 h
    exact x.2 ⟨y, hy.symm⟩
  intro i k
  fin_cases i <;> fin_cases k <;> intro y hy
  · exact ⟨id, Stratification.isOrientedIsoAt_id _ y, EventuallyEq.rfl⟩
  · exact compatible_symm W₁ W₂
      (fun (z : N.carrier × ℝ) hz => exists_iso_seam_first W₁ W₂ z (seam_mem_first W₁ W₂ hz)) y hy
  · obtain ⟨z, hz⟩ := hy
    exact absurd hz.symm (hsep y z)
  · exact exists_iso_seam_first W₁ W₂ y (seam_mem_first W₁ W₂ hy)
  · exact ⟨id, Stratification.isOrientedIsoAt_id _ y, EventuallyEq.rfl⟩
  · exact exists_iso_seam_second W₁ W₂ y (seam_mem_second W₁ W₂ hy)
  · obtain ⟨z, hz⟩ := hy
    exact absurd hz (hsep z y)
  · exact compatible_symm W₁ W₂
      (fun (z : N.carrier × ℝ) hz => exists_iso_seam_second W₁ W₂ z (seam_mem_second W₁ W₂ hz)) y hy
  · exact ⟨id, Stratification.isOrientedIsoAt_id _ y, EventuallyEq.rfl⟩

theorem t2Space : T2Space (Space W₁ W₂) :=
  GluedSpace.t2Space (isClosedEmbedding_outEnd W₁) (isClosedEmbedding_inEnd W₂)

theorem secondCountableTopology : SecondCountableTopology (Space W₁ W₂) := by
  have : ∀ i, SecondCountableTopology (Piece W₁ W₂ i) := by
    intro i
    fin_cases i
    · exact inferInstanceAs (SecondCountableTopology ((range (outEnd W₁))ᶜ : Set W₁.carrier))
    · exact inferInstanceAs (SecondCountableTopology (N.carrier × ℝ))
    · exact inferInstanceAs (SecondCountableTopology ((range (inEnd W₂))ᶜ : Set W₂.carrier))
  have : ∀ i, SecondCountableTopology (range (incl W₁ W₂ i)) := fun i =>
    (isOpenEmbedding_incl W₁ W₂ i).isEmbedding.toHomeomorph.symm.secondCountableTopology
  exact secondCountableTopology_of_countable_cover
    (fun i => (isOpenEmbedding_incl W₁ W₂ i).isOpen_range)
    (eq_univ_of_forall fun x => mem_iUnion.2 (exists_mem_range_incl W₁ W₂ x))

/-- The stratification of the glued space. -/
def strat : Stratification halfSpace (n + 1) (Space W₁ W₂) :=
  have := t2Space W₁ W₂; have := secondCountableTopology W₁ W₂
  Stratification.glue (pieceStrat W₁ W₂) (incl W₁ W₂) (isOpenEmbedding_incl W₁ W₂)
    (exists_mem_range_incl W₁ W₂) (compatible_incl W₁ W₂) (Or.inr rfl)

theorem isOrientedIsoAt_incl (i : Fin 3) (p : Piece W₁ W₂ i) :
    (pieceStrat W₁ W₂ i).IsOrientedIsoAt (strat W₁ W₂) (incl W₁ W₂ i) p :=
  have := t2Space W₁ W₂; have := secondCountableTopology W₁ W₂
  Stratification.isOrientedIsoAt_glue (pieceStrat W₁ W₂) (incl W₁ W₂) (isOpenEmbedding_incl W₁ W₂)
    (exists_mem_range_incl W₁ W₂) (compatible_incl W₁ W₂) (Or.inr rfl) i p

/-- Away from the seam the first bordism maps isomorphically into the glued one. -/
theorem isOrientedIsoAt_inl (x : W₁.carrier) (hx : x ∉ range (outEnd W₁)) :
    W₁.strat.IsOrientedIsoAt (strat W₁ W₂) (GluedSpace.inl _ _) x :=
  (Stratification.isOrientedIsoAt_comap W₁.strat Subtype.val
    (isClosedEmbedding_outEnd W₁).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
    ⟨x, hx⟩).of_comp_right (isOrientedIsoAt_incl W₁ W₂ 0 ⟨x, hx⟩)

/-- Away from the seam the second bordism maps isomorphically into the glued one. -/
theorem isOrientedIsoAt_inr (x : W₂.carrier) (hx : x ∉ range (inEnd W₂)) :
    W₂.strat.IsOrientedIsoAt (strat W₁ W₂) (GluedSpace.inr _ _) x :=
  (Stratification.isOrientedIsoAt_comap W₂.strat Subtype.val
    (isClosedEmbedding_inEnd W₂).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
    ⟨x, hx⟩).of_comp_right (isOrientedIsoAt_incl W₁ W₂ 2 ⟨x, hx⟩)

theorem mem_interior_incl (i : Fin 3) (p : Piece W₁ W₂ i) :
    incl W₁ W₂ i p ∈ (strat W₁ W₂).interior ↔ p ∈ (pieceStrat W₁ W₂ i).interior :=
  Stratification.mem_interior_iff_of_isOrientedIsoAt (isOrientedIsoAt_incl W₁ W₂ i p)

theorem mem_interior_seam (q : N.carrier × ℝ) : q ∈ (pieceStrat W₁ W₂ 1).interior := by
  refine (Stratification.mem_interior_iff_of_isOrientedIsoAt
    (Stratification.isOrientedIsoAt_comap N.strat.prodHalf expLine
      (isOpenEmbedding_expLine _) q)).1 ?_
  exact (Stratification.mem_interior_prodHalf_iff _ _).2 (Real.exp_pos _)

theorem seam_mem_interior (y : N.carrier) :
    GluedSpace.inl _ _ (outEnd W₁ y) ∈ (strat W₁ W₂).interior := by
  rw [← seam_zero W₁ W₂]
  exact (mem_interior_incl W₁ W₂ 1 (y, 0)).2 (mem_interior_seam W₁ W₂ _)

/-- The incoming collar of the glued bordism. -/
def inCollar : StratifiedEmbedding M.strat.prodHalf (strat W₁ W₂) :=
  ⟨GluedSpace.inl _ _ ∘ W₁.inCollar.toFun,
    fun p => (W₁.inCollar.isOrientedIsoAt p).comp (isOrientedIsoAt_inl W₁ W₂ _
      fun ⟨y, hy⟩ => W₁.disjoint_range.le_bot ⟨⟨p, rfl⟩, ⟨(y, halfLineZero), hy⟩⟩),
    (GluedSpace.inl_injective (isClosedEmbedding_outEnd W₁).injective
    (isClosedEmbedding_inEnd W₂).injective).comp W₁.inCollar.injective⟩

/-- The outgoing collar of the glued bordism. -/
def outCollar : StratifiedEmbedding P.strat.prodHalf.rev (strat W₁ W₂) :=
  ⟨GluedSpace.inr _ _ ∘ W₂.outCollar.toFun,
    fun p => (W₂.outCollar.isOrientedIsoAt p).comp (isOrientedIsoAt_inr W₁ W₂ _
      fun ⟨y, hy⟩ => W₂.disjoint_range.le_bot ⟨⟨(y, halfLineZero), hy⟩, ⟨p, rfl⟩⟩),
    (GluedSpace.inr_injective (isClosedEmbedding_outEnd W₁).injective
    (isClosedEmbedding_inEnd W₂).injective).comp W₂.outCollar.injective⟩

theorem boundary_eq : (strat W₁ W₂).interiorᶜ =
    range (fun y => (inCollar W₁ W₂).toFun (y, halfLineZero)) ∪
      range (fun y => (outCollar W₁ W₂).toFun (y, halfLineZero)) := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset ?_ ?_)
  · rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · by_cases hp : p ∈ range (outEnd W₁)
      · obtain ⟨y, rfl⟩ := hp
        exact absurd (seam_mem_interior W₁ W₂ y) hx
      · have hb : p ∈ W₁.strat.interiorᶜ := fun hi => hx
          ((Stratification.mem_interior_iff_of_isOrientedIsoAt
            (isOrientedIsoAt_inl W₁ W₂ p hp)).2 hi)
        rcases W₁.boundary_eq.le hb with ⟨y, rfl⟩ | ⟨y, hy⟩
        · exact Or.inl ⟨y, rfl⟩
        · exact absurd ⟨y, hy⟩ hp
    · by_cases hp : p ∈ range (inEnd W₂)
      · obtain ⟨y, rfl⟩ := hp
        exact absurd ((GluedSpace.inl_seam y) ▸ seam_mem_interior W₁ W₂ y) hx
      · have hb : p ∈ W₂.strat.interiorᶜ := fun hi => hx
          ((Stratification.mem_interior_iff_of_isOrientedIsoAt
            (isOrientedIsoAt_inr W₁ W₂ p hp)).2 hi)
        rcases W₂.boundary_eq.le hb with ⟨y, hy⟩ | ⟨y, rfl⟩
        · exact absurd ⟨y, hy⟩ hp
        · exact Or.inr ⟨y, rfl⟩
  · rintro _ ⟨y, rfl⟩ h
    exact lt_irrefl (0 : ℝ) (((inCollar W₁ W₂).mem_interior_iff_in _).1 h)
  · rintro _ ⟨y, rfl⟩ h
    exact lt_irrefl (0 : ℝ) (((outCollar W₁ W₂).mem_interior_iff_out _).1 h)

theorem interior_isFrontierFinite :
    (strat W₁ W₂).IsFrontierFinite (strat W₁ W₂).interior := by
  refine Stratification.isFrontierFinite_of_cover (pieceStrat W₁ W₂) (incl W₁ W₂)
    (isOpenEmbedding_incl W₁ W₂) (fun x _ => exists_mem_range_incl W₁ W₂ x)
    (fun i j p => Stratification.mem_stratum_iff
      (isOrientedIsoAt_incl W₁ W₂ i p).2.1.self_of_nhds j) fun i => ?_
  rw [show incl W₁ W₂ i ⁻¹' (strat W₁ W₂).interior = (pieceStrat W₁ W₂ i).interior from
    Set.ext (mem_interior_incl W₁ W₂ i)]
  match i with
  | 0 =>
    let e := (isClosedEmbedding_outEnd W₁).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
    have hi : (W₁.strat.comap Subtype.val e).interior = Subtype.val ⁻¹' W₁.strat.interior :=
      Set.ext fun p => (Stratification.mem_interior_iff_of_isOrientedIsoAt
        (Stratification.isOrientedIsoAt_comap W₁.strat _ e p)).symm
    show (W₁.strat.comap Subtype.val e).IsFrontierFinite (W₁.strat.comap Subtype.val e).interior
    rw [hi]
    refine W₁.interior_isFrontierFinite.preimage e.isEmbedding (fun x hx => ?_) fun _ _ => Iff.rfl
    refine Subtype.range_val.ge fun ⟨y, hy⟩ => ?_
    rw [← hy] at hx
    exact lt_irrefl (0 : ℝ) ((W₁.outCollar.mem_interior_iff_out _).1 hx)
  | 1 =>
    have hi : (N.strat.prodHalf.comap expLine (isOpenEmbedding_expLine _)).interior =
        expLine ⁻¹' (univ ×ˢ {t : (Ici 0 : Set ℝ) | 0 < (t : ℝ)}) :=
      (eq_univ_of_forall (mem_interior_seam W₁ W₂)).trans (eq_univ_of_forall
        (fun q : N.carrier × ℝ => (⟨trivial, Real.exp_pos q.2⟩ :
          expLine q ∈ univ ×ˢ {t : (Ici 0 : Set ℝ) | 0 < (t : ℝ)}))).symm
    show (N.strat.prodHalf.comap expLine (isOpenEmbedding_expLine _)).IsFrontierFinite
      (N.strat.prodHalf.comap expLine (isOpenEmbedding_expLine _)).interior
    rw [hi]
    refine (N.isFrontierFinite.prodHalf ?_).preimage (isOpenEmbedding_expLine _).isEmbedding
      (fun p hp => (range_expLine _).ge hp.2) fun _ _ => Iff.rfl
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert isPreconnected_Ioi (a := (0 : ℝ))
    ext t
    exact ⟨fun ⟨s, hs, hst⟩ => hst ▸ hs, fun ht => ⟨⟨t, mem_Ici.2 (le_of_lt ht)⟩, ht, rfl⟩⟩
  | 2 =>
    let e := (isClosedEmbedding_inEnd W₂).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
    have hi : (W₂.strat.comap Subtype.val e).interior = Subtype.val ⁻¹' W₂.strat.interior :=
      Set.ext fun p => (Stratification.mem_interior_iff_of_isOrientedIsoAt
        (Stratification.isOrientedIsoAt_comap W₂.strat _ e p)).symm
    show (W₂.strat.comap Subtype.val e).IsFrontierFinite (W₂.strat.comap Subtype.val e).interior
    rw [hi]
    refine W₂.interior_isFrontierFinite.preimage e.isEmbedding (fun x hx => ?_) fun _ _ => Iff.rfl
    refine Subtype.range_val.ge fun ⟨y, hy⟩ => ?_
    rw [← hy] at hx
    exact lt_irrefl (0 : ℝ) ((W₂.inCollar.mem_interior_iff_in _).1 hx)

theorem neatAt (x : Space W₁ W₂) : (strat W₁ W₂).NeatAt x := by
  obtain ⟨i, p, rfl⟩ := exists_mem_range_incl W₁ W₂ x
  refine (Stratification.neatAt_iff_of_isOrientedIsoAt (isOrientedIsoAt_incl W₁ W₂ i p)).2 ?_
  match i, p with
  | 0, p =>
    exact (Stratification.neatAt_iff_of_isOrientedIsoAt
      (Stratification.isOrientedIsoAt_comap W₁.strat Subtype.val
        (isClosedEmbedding_outEnd W₁).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal p)).1
      fun j hj => W₁.neat j ⟨_, hj⟩
  | 1, p =>
    exact (Stratification.neatAt_iff_of_isOrientedIsoAt
      (Stratification.isOrientedIsoAt_comap N.strat.prodHalf expLine
        (isOpenEmbedding_expLine _) p)).1 (Stratification.neatAt_prodHalf _ _)
  | 2, p =>
    exact (Stratification.neatAt_iff_of_isOrientedIsoAt
      (Stratification.isOrientedIsoAt_comap W₂.strat Subtype.val
        (isClosedEmbedding_inEnd W₂).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal p)).1
      fun j hj => W₂.neat j ⟨_, hj⟩

end Gluing

namespace Bord

/-- The composition of two bordisms: their disjoint union with the two parametrised copies of
the middle manifold identified. The two collars of this manifold join to a neighbourhood of it
that is the product with a line, which gives the glued strata their smooth structures and
orientations.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9

Convention: this is the gluing of chosen representatives; the composition of morphisms is the class of the result, formed with the category of stratified bordisms. Collars are on whole half lines, so no choice of a width is made; the outer collars are kept. -/
def comp {n : ℕ} {M N P : Closed.{u} n} (W₁ : Bord M N) (W₂ : Bord N P) : Bord M P where
  carrier := Gluing.Space W₁ W₂
  t2Space := Gluing.t2Space W₁ W₂
  secondCountableTopology := Gluing.secondCountableTopology W₁ W₂
  strat := Gluing.strat W₁ W₂
  interior_isFrontierFinite := Gluing.interior_isFrontierFinite W₁ W₂
  neat j x := Gluing.neatAt W₁ W₂ x.1 j x.2
  meets_interior _ hT := meets_interior_of_collars (Gluing.inCollar W₁ W₂)
    (Gluing.outCollar W₁ W₂) (Gluing.boundary_eq W₁ W₂) hT
  boundary_isFrontierFinite := boundary_isFrontierFinite_of_collars (Gluing.inCollar W₁ W₂)
    (Gluing.outCollar W₁ W₂) (Gluing.boundary_eq W₁ W₂)
  inCollar := Gluing.inCollar W₁ W₂
  outCollar := Gluing.outCollar W₁ W₂
  disjoint_range := disjoint_left.2 fun x ⟨p, hp⟩ ⟨q, hq⟩ => by
    obtain ⟨y, hy, -⟩ := (GluedSpace.inl_eq_inr_iff (Gluing.isClosedEmbedding_outEnd W₁).injective
      (Gluing.isClosedEmbedding_inEnd W₂).injective).1 (hp.trans hq.symm)
    exact W₁.disjoint_range.le_bot ⟨⟨p, rfl⟩, ⟨(y, halfLineZero), hy.symm⟩⟩
  boundary_eq := Gluing.boundary_eq W₁ W₂

end Bord

end OrientedStratified

end
