import Canon.Lemmas.ComplementaryLemmas.Plumbing.Relation
import Canon.Lemmas.RiemannSurface.InjectiveMap

/-!
# A plumbed surface is determined by its moduli

Two pointed Riemann surfaces that are plumbed from the same diagram with the same moduli are
isomorphic, by an isomorphism that respects the marked points.
-/

open CFT CFT.Phi3Diagram Set Filter
open scoped Manifold Topology

noncomputable section

namespace ComplementaryLemmas.Plumbing

/-! ### Maps of Riemann surfaces -/

section Maps

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- A continuous map of the plane to a Riemann surface that is holomorphic off a point is
holomorphic there. -/
theorem mdifferentiableAt_of_punctured {F : ℂ → X} {c : ℂ} (hc : ContinuousAt F c)
    (h : ∀ᶠ w in 𝓝[≠] c, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F w) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F c := by
  set φ := chartAt ℂ (F c)
  have hs : ∀ᶠ w in 𝓝 c, F w ∈ φ.source := hc.eventually (φ.open_source.mem_nhds
    (mem_chart_source ℂ (F c)))
  have h1 : AnalyticAt ℂ (φ ∘ F) c := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      ((φ.continuousAt (mem_chart_source ℂ (F c))).comp hc)
    filter_upwards [h, hs.filter_mono nhdsWithin_le_nhds] with w hw hws
    exact ((mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hws).comp w hw).differentiableAt
  have h2 := (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ (F c))
    (φ.map_source (mem_chart_source ℂ (F c)))).comp c h1.differentiableAt.mdifferentiableAt
  exact h2.congr_of_eventuallyEq (hs.mono fun w hw => (φ.left_inv hw).symm)

omit [RiemannSurface Y] in
/-- A map is holomorphic if its composition with an injective holomorphic map of the plane is. -/
theorem mdifferentiableAt_of_comp {F : ℂ → X} {G : ℂ → Y} {e : X → Y} {U : Set ℂ} (hU : IsOpen U)
    (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F U) (hinj : InjOn F U)
    (hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G U) (he : ∀ w ∈ U, e (F w) = G w) {u : ℂ} (hu : u ∈ U) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (F u) := by
  obtain ⟨c, hs, -, -, hc, hd, -⟩ := RiemannSurfaceInjective.exists_chart hU hF hinj
  have hmem : c.source ∈ 𝓝 (F u) := c.open_source.mem_nhds (hs ▸ mem_image_of_mem F hu)
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (c (F u)) := by
    rw [hc u hu]
    exact hG.mdifferentiableAt (hU.mem_nhds hu)
  refine (h1.comp (F u) (hd.mdifferentiableAt hmem)).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with x hx
  rw [hs] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  rw [he w hw, Function.comp_apply, hc w hw]

end Maps

/-- Two surjective maps with the same fibres have targets in bijection. -/
theorem exists_equiv_of_surjective {A X Y : Type*} {Φ : A → X} {Ψ : A → Y}
    (hΦ : Function.Surjective Φ) (hΨ : Function.Surjective Ψ)
    (h : ∀ a b, Φ a = Φ b ↔ Ψ a = Ψ b) : ∃ e : X ≃ Y, ∀ a, e (Φ a) = Ψ a :=
  ⟨{ toFun := fun x => Ψ (Function.surjInv hΦ x)
     invFun := fun y => Φ (Function.surjInv hΨ y)
     left_inv := fun x =>
       ((h _ _).2 (Function.surjInv_eq hΨ _)).trans (Function.surjInv_eq hΦ x)
     right_inv := fun y =>
       ((h _ _).1 (Function.surjInv_eq hΦ _)).trans (Function.surjInv_eq hΨ y) },
    fun a => (h _ _).1 (Function.surjInv_eq hΦ (Φ a))⟩

/-- The point of a trinion with a given coordinate at a slot. -/
def slotPoint : Fin 3 → ℂ → ℂ := ![fun w => 3 / w, fun w => 1 + w / 3, fun w => w / 3]

/-- The coordinate of this point. -/
theorem slotCoord_slotPoint (s : Fin 3) (w : ℂ) : slotCoord s (slotPoint s w) = w := by
  fin_cases s
  · exact div_div_cancel₀ three_ne_zero
  · show 3 * (1 + w / 3 - 1) = w
    ring
  · show 3 * (w / 3) = w
    ring

/-- Off the slot the point depends holomorphically on its coordinate. -/
theorem differentiableAt_slotPoint (s : Fin 3) {w : ℂ} (hw : w ≠ 0) :
    DifferentiableAt ℂ (slotPoint s) w := by
  fin_cases s
  · exact (differentiableAt_const _).div differentiableAt_id hw
  · exact (differentiableAt_const _).add (differentiableAt_id.div_const _)
  · exact differentiableAt_id.div_const _

/-- The points of a punctured disc are neither `0` nor `1`. -/
theorem slotPoint_ne (s : Fin 3) {w : ℂ} (hw : w ≠ 0) (h1 : ‖w‖ < 1) :
    slotPoint s w ≠ 0 ∧ slotPoint s w ≠ 1 := by
  have h3 (a : ℂ) (ha : ‖a‖ = 3) : w ≠ a := by
    rintro rfl
    linarith
  fin_cases s
  · exact ⟨div_ne_zero three_ne_zero hw, fun h => h3 3 (by simp) ((div_eq_one_iff_eq hw).1 h).symm⟩
  · refine ⟨fun h => h3 (-3) (by simp) ?_, fun h => hw ?_⟩
    · have h' : 1 + w / 3 = 0 := h
      linear_combination 3 * h'
    · have h' : 1 + w / 3 = 1 := h
      linear_combination 3 * h'
  · exact ⟨div_ne_zero hw three_ne_zero,
      fun h => h3 3 (by simp) ((div_eq_one_iff_eq three_ne_zero).1 h)⟩

/-- The coordinate at a slot is continuous off `0`. -/
theorem continuousAt_slotCoord (s : Fin 3) {z : ℂ} (hz : z ≠ 0) : ContinuousAt (slotCoord s) z := by
  fin_cases s
  · exact continuousAt_const.div continuousAt_id hz
  · exact continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
  · exact continuousAt_const.mul continuousAt_id

variable {g n : ℕ} {Γ : Phi3Diagram g n} {q : Fin Γ.vertices × Fin 3 → ℂ}

/-- The part of a trinion that is kept is open. -/
theorem isOpen_pieces (v : Fin Γ.vertices) : IsOpen {z | (v, z) ∈ Γ.plumbingPieces q} := by
  refine isOpen_iff_eventually.2 fun z hz => ?_
  have h : ∀ᶠ w in 𝓝 z, ∀ s, Γ.pair (v, s) ≠ (v, s) → ‖q (v, s)‖ < ‖slotCoord s w‖ :=
    eventually_all.2 fun s => by
      by_cases hs : Γ.pair (v, s) = (v, s)
      · exact Eventually.of_forall fun _ h => absurd hs h
      · exact ((continuousAt_slotCoord s hz.1).norm.eventually (lt_mem_nhds (hz.2.2 s hs))).mono
          fun w hw _ => hw
  filter_upwards [isOpen_ne.eventually_mem hz.1, isOpen_ne.eventually_mem hz.2.1, h]
    with w h0 h1 h2
  exact ⟨h0, h1, h2⟩

variable (hq : q ∈ Γ.PlumbingModulus)

include hq

/-- The punctured disc at a leg is kept. -/
theorem slotPoint_mem {x : Fin Γ.vertices × Fin 3} (hx : Γ.pair x = x) {w : ℂ} (hw : w ≠ 0)
    (h1 : ‖w‖ < 1) : (x.1, slotPoint x.2 w) ∈ Γ.plumbingPieces q := by
  have hne := slotPoint_ne x.2 hw h1
  refine ⟨hne.1, hne.2, fun s hs => ?_⟩
  by_contra! h
  obtain rfl : s = x.2 := slot_eq_of_norm_sub_lt hne.1 hne.1 (h.trans_lt (hq.1 _ hs).2.2)
    (by rwa [slotCoord_slotPoint]) (by simp)
  exact hs hx

omit hq in
/-- The map `φ` from the trinions to a Riemann surface with the points `m` shows that it is plumbed
with the moduli `q`. -/
def IsPlumbing {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (q : Fin Γ.vertices × Fin 3 → ℂ)
    (φ : Fin Γ.vertices × ℂ → X) (m : Fin n → X) : Prop :=
  (∀ v, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z => φ (v, z)) {z | (v, z) ∈ Γ.plumbingPieces q}) ∧
    φ '' Γ.plumbingPieces q = (range m)ᶜ ∧
    (∀ p p' : Γ.plumbingPieces q,
      φ p = φ p' ↔ (Quot.mk _ p : Γ.PlumbedSurface q) = Quot.mk _ p') ∧
    ∀ k, Tendsto (fun z => φ ((Γ.leg k).1.1, z)) (comap (slotCoord (Γ.leg k).1.2) (𝓝[≠] 0))
      (𝓝 (m k))

section Param

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {φ : Fin Γ.vertices × ℂ → X}
  {m : Fin n → X} {ψ : Fin Γ.vertices × ℂ → Y} {m' : Fin n → Y}

omit [RiemannSurface X] in
/-- Near a point of a trinion the map to the plumbed surface is injective. -/
theorem IsPlumbing.injOn (h : IsPlumbing q φ m) (v : Fin Γ.vertices) (z : ℂ) :
    InjOn (fun w => φ (v, w)) ({w | (v, w) ∈ Γ.plumbingPieces q} ∩ Metric.ball z (1 / 6)) := by
  rintro w ⟨hw, hwz⟩ w' ⟨hw', hwz'⟩ heq
  rcases (mk_eq_mk_iff hq).1 ((h.2.2.1 ⟨_, hw⟩ ⟨_, hw'⟩).1 heq) with h | ⟨s, s', hp, hne, hlt, hmul⟩
  · exact (Prod.ext_iff.1 (congrArg Subtype.val h)).2
  · refine absurd ?_ hne
    rw [hp, slot_eq_of_norm_sub_lt hw.1 hw'.1 hlt
      (norm_lt_one_of_mul_eq hq hne (hw.2.2 s hne) hmul) ?_]
    rw [← dist_eq_norm]
    have := dist_triangle_right w w' z
    rw [Metric.mem_ball] at hwz hwz'
    linarith

/-- The disc at a leg in a plumbed surface. -/
def discMap (φ : Fin Γ.vertices × ℂ → X) (m : Fin n → X) (k : Fin n) : ℂ → X :=
  Function.update (fun w => φ ((Γ.leg k).1.1, slotPoint (Γ.leg k).1.2 w)) 0 (m k)

/-- The disc at a leg is holomorphic. -/
theorem IsPlumbing.mdifferentiableOn_discMap (h : IsPlumbing q φ m) (k : Fin n) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (discMap φ m k) (Metric.ball 0 1) := by
  have h1 (w : ℂ) (hw : w ≠ 0) (hw1 : ‖w‖ < 1) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (discMap φ m k) w := by
    have hm := slotPoint_mem hq (Γ.leg k).2 hw hw1
    have h2 := ((h.1 _).mdifferentiableAt ((isOpen_pieces _).mem_nhds hm)).comp w
      (differentiableAt_slotPoint _ hw).mdifferentiableAt
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with u hu
    exact Function.update_of_ne hu _ _
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  refine MDifferentiableAt.mdifferentiableWithinAt ?_
  by_cases hw0 : w = 0
  · subst hw0
    refine mdifferentiableAt_of_punctured (continuousAt_update_same.2 ?_) ?_
    · refine (h.2.2.2 k).comp (tendsto_comap_iff.2 ?_)
      rw [show slotCoord (Γ.leg k).1.2 ∘ slotPoint (Γ.leg k).1.2 = id from
        funext (slotCoord_slotPoint _)]
      exact tendsto_id
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with u hu hu1
      exact h1 u hu (by rwa [Metric.mem_ball, dist_zero_right] at hu1)
  · exact h1 w hw0 hw

omit [RiemannSurface X] in
/-- The disc at a leg is injective. -/
theorem IsPlumbing.injOn_discMap (h : IsPlumbing q φ m) (k : Fin n) :
    InjOn (discMap φ m k) (Metric.ball 0 1) := by
  have hne (w : ℂ) (hw : w ≠ 0) (hw1 : ‖w‖ < 1) :
      φ ((Γ.leg k).1.1, slotPoint (Γ.leg k).1.2 w) ≠ m k := fun he => by
    have h1 := mem_image_of_mem φ (slotPoint_mem hq (Γ.leg k).2 hw hw1)
    rw [h.2.1, he] at h1
    exact h1 (mem_range_self k)
  intro w hw w' hw' heq
  rw [Metric.mem_ball, dist_zero_right] at hw hw'
  by_cases h0 : w = 0 <;> by_cases h0' : w' = 0
  · rw [h0, h0']
  · rw [h0, discMap, Function.update_self, Function.update_of_ne h0'] at heq
    exact absurd heq.symm (hne w' h0' hw')
  · rw [h0', discMap, Function.update_self, Function.update_of_ne h0] at heq
    exact absurd heq (hne w h0 hw)
  · rw [discMap, Function.update_of_ne h0, Function.update_of_ne h0'] at heq
    have hm := slotPoint_mem hq (Γ.leg k).2 h0 hw
    have hm' := slotPoint_mem hq (Γ.leg k).2 h0' hw'
    rcases (mk_eq_mk_iff hq).1 ((h.2.2.1 ⟨_, hm⟩ ⟨_, hm'⟩).1 heq) with h | ⟨s, s', -, hs, hlt, -⟩
    · rw [← slotCoord_slotPoint (Γ.leg k).1.2 w, ← slotCoord_slotPoint (Γ.leg k).1.2 w']
      exact congrArg (slotCoord _) (Prod.ext_iff.1 (congrArg Subtype.val h)).2
    · obtain rfl : s = (Γ.leg k).1.2 := slot_eq_of_norm_sub_lt hm.1 hm.1 hlt
        (by rwa [slotCoord_slotPoint]) (by simp)
      exact absurd (Γ.leg k).2 hs

/-- A map of plumbed surfaces that is the identity on the trinions is holomorphic. -/
theorem IsPlumbing.mdifferentiable (h : IsPlumbing q φ m) (h' : IsPlumbing q ψ m') {e : X → Y}
    (he : ∀ p ∈ Γ.plumbingPieces q, e (φ p) = ψ p) (hm : ∀ k, e (m k) = m' k) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := by
  intro x
  by_cases hx : x ∈ range m
  · obtain ⟨k, rfl⟩ := hx
    have h0 (φ : Fin Γ.vertices × ℂ → X) : discMap φ m k 0 = m k := Function.update_self _ _ _
    rw [← h0 φ]
    refine mdifferentiableAt_of_comp Metric.isOpen_ball (h.mdifferentiableOn_discMap hq k)
      (h.injOn_discMap hq k) (h'.mdifferentiableOn_discMap hq k) (fun w hw => ?_)
      (Metric.mem_ball_self one_pos)
    rw [Metric.mem_ball, dist_zero_right] at hw
    by_cases hw0 : w = 0
    · rw [hw0, discMap, discMap, Function.update_self, Function.update_self, hm]
    · rw [discMap, discMap, Function.update_of_ne hw0, Function.update_of_ne hw0,
        he _ (slotPoint_mem hq (Γ.leg k).2 hw0 hw)]
  · rw [← mem_compl_iff, ← h.2.1] at hx
    obtain ⟨⟨v, z⟩, hp, rfl⟩ := hx
    exact mdifferentiableAt_of_comp ((isOpen_pieces v).inter Metric.isOpen_ball)
      ((h.1 v).mono inter_subset_left) (h.injOn hq v z) ((h'.1 v).mono inter_subset_left)
      (fun w hw => he _ hw.1) ⟨hp, Metric.mem_ball_self (by norm_num)⟩

omit hq in
/-- A plumbed surface may be replaced by an isomorphic one. -/
theorem IsPlumbing.comp (h : IsPlumbing q φ m) (e : RiemannSurface.Biholomorph X Y) :
    IsPlumbing q (e.toEquiv ∘ φ) (e.toEquiv ∘ m) := by
  refine ⟨fun v => e.mdifferentiable_toFun.comp_mdifferentiableOn (h.1 v), ?_, fun p p' =>
    e.toEquiv.injective.eq_iff.trans (h.2.2.1 p p'), fun k =>
      (e.mdifferentiable_toFun.continuous.tendsto _).comp (h.2.2.2 k)⟩
  rw [image_comp, h.2.1, image_compl_eq e.toEquiv.bijective, range_comp]

end Param

/-- **A plumbed surface is determined by its moduli**, with its marked points. -/
theorem nonempty_iso_of_isPlumbed {S T : PointedRiemannSurface g n} (hS : Γ.IsPlumbed q S)
    (hT : Γ.IsPlumbed q T) : Nonempty (S.Iso T) := by
  obtain ⟨φ, hφ⟩ : ∃ φ, IsPlumbing q φ S.mark := hS
  obtain ⟨ψ, hψ⟩ : ∃ ψ, IsPlumbing q ψ T.mark := hT
  have hsurj {R : PointedRiemannSurface g n} {φ : Fin Γ.vertices × ℂ → R.surface.carrier}
      (h : IsPlumbing q φ R.mark) : Function.Surjective
        (Sum.elim (fun p : Γ.plumbingPieces q => φ p) R.mark) := fun x => by
    by_cases hx : x ∈ range R.mark
    · obtain ⟨k, rfl⟩ := hx
      exact ⟨.inr k, rfl⟩
    · rw [← mem_compl_iff, ← h.2.1] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨.inl ⟨p, hp⟩, rfl⟩
  have hne {R : PointedRiemannSurface g n} {φ : Fin Γ.vertices × ℂ → R.surface.carrier}
      (h : IsPlumbing q φ R.mark) (p : Γ.plumbingPieces q) (k : Fin n) : φ p ≠ R.mark k :=
    fun he => (h.2.1 ▸ mem_image_of_mem φ p.2 : φ p ∈ (range R.mark)ᶜ) ⟨k, he.symm⟩
  obtain ⟨e, he⟩ := exists_equiv_of_surjective (hsurj hφ) (hsurj hψ) (by
    rintro (p | k) (p' | k')
    · exact (hφ.2.2.1 p p').trans (hψ.2.2.1 p p').symm
    · exact iff_of_false (hne hφ p k') (hne hψ p k')
    · exact iff_of_false (hne hφ p' k).symm (hne hψ p' k).symm
    · exact S.mark.injective.eq_iff.trans T.mark.injective.eq_iff.symm)
  have h1 (p) (hp : p ∈ Γ.plumbingPieces q) : e (φ p) = ψ p := he (.inl ⟨p, hp⟩)
  have h2 (k) : e (S.mark k) = T.mark k := he (.inr k)
  exact ⟨⟨{ toEquiv := e
            mdifferentiable_toFun := hφ.mdifferentiable hq hψ h1 h2
            mdifferentiable_invFun := hψ.mdifferentiable hq hφ
              (fun p hp => (Equiv.symm_apply_eq e).2 (h1 p hp).symm)
              fun k => (Equiv.symm_apply_eq e).2 (h2 k).symm }, h2⟩⟩

end ComplementaryLemmas.Plumbing
