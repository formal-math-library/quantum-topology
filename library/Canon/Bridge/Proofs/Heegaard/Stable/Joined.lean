/-
Any two middle surfaces are joined by flows and bends in smooth charts.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Bend
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Birth

/-!
# Middle surfaces joined by bends

A family of functions crosses a birth by flows and at most one bend in a smooth chart, so any two
middle surfaces of a connected closed three-manifold are joined by moves along flows and bends.
This is the Reidemeister–Singer theorem before the bends of a chain are brought to one side.

## Main definitions

* `Bridge.Stable.IsBendEdge N N'`: the low side of `N`, or a bend of it, is moved to that of `N'`;
* `Bridge.Stable.IsBendStep f g`: splitting sets differing by flows or one bend;
* `Bridge.Stable.AreBendJoined f g`: all nodes of `f` and `g` are joined by these edges.

## Main results

* `Bridge.Stable.eqvGen_isBendEdge`: any two nodes of a connected manifold are joined.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Bridge.Stable

open Canon Canon.BirthModel

variable {M : ClosedOrientedManifold 3}

/-- The low side of the first node, or a bend of it, is moved to that of the second. -/
def IsBendEdge (N N' : SplittingNode M) : Prop :=
  IsFlowMovable 3 N.middle.lowSide N'.middle.lowSide ∨
    ∃ V, IsBend N.middle.lowSide V ∧ IsFlowMovable 3 V N'.middle.lowSide

/-- A splitting set of the first function, or a bend of one moved, is moved to one of the
second. -/
def IsBendStep (f g : M.carrier → ℝ) : Prop :=
  ∃ U V, IsSplittingSet f U ∧ IsSplittingSet g V ∧
    (IsFlowMovable 3 U V ∨
      ∃ U' V', IsFlowMovable 3 U U' ∧ IsBend U' V' ∧ IsFlowMovable 3 V' V)

/-- Any node of `f` is joined by edges to any node of `g`. -/
def AreBendJoined (f g : M.carrier → ℝ) : Prop :=
  ∀ P Q, IsMiddleOf f P → IsMiddleOf g Q → Relation.EqvGen IsBendEdge P Q

/-- An inserted birth is one step. -/
theorem IsBirth.isBendStep {G G' : M.carrier → ℝ} {s s' a c : ℝ}
    {ψ : OpenPartialHomeomorph M.carrier Space} (hb : IsBirth G G' s s' a c ψ)
    (hG : IsMorseFunction (𝓡 3) G) (hG' : IsMorseFunction (𝓡 3) G') : IsBendStep G G' := by
  obtain ⟨O, hOo, -, hO0, hshrink⟩ := hb.exists_shrink hG
  obtain ⟨-, X₀, h, hs₀, -⟩ := hG.exists_isSplittingSet
  obtain ⟨Z, φ, hs, hφ, hdense⟩ := hs₀.exists_dense_crossed hG
  obtain ⟨p, hp, hpO⟩ := hdense.exists_mem_open hOo ⟨_, hO0⟩
  obtain ⟨h', hs', hmove, heq⟩ := hs.exists_eq_sub_nhds hG hφ hp
  obtain ⟨W, hW⟩ := hG'.exists_isSplittingSet
  refine ⟨{x | h x < 0}, W, ⟨_, _, hs, rfl⟩, hW, ?_⟩
  by_cases hss : s = s'
  · -- the birth is put beside the cut, on the side of its sign
    have hpc : ¬IsCriticalPoint (𝓡 3) G p := fun hc =>
      hs.cut.field_ne_zero hs.pseudoGradient.contMDiff_field hφ hp
        (hs.pseudoGradient.eq_zero p hc)
    have hmono := hs.pseudoGradient.strictMono_height hφ hG.1 hpc
    have hcont : Tendsto (fun t => φ t p) (𝓝 0) (𝓝 p) :=
      (hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 p (hφ.map_zero p)
    have hnear := hcont.eventually ((heq.and (hOo.eventually_mem hpO)))
    obtain ⟨t, ⟨ht, htO⟩, hts⟩ :
        ∃ t, (h' (φ t p) = G (φ t p) - G p ∧ φ t p ∈ O) ∧ s * t < 0 := by
      rcases sq_eq_one_iff.1 hb.sq with rfl | rfl
      · obtain ⟨t, ht, ht0⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
        exact ⟨t, ht, by linarith [show t < 0 from ht0]⟩
      · obtain ⟨t, ht, ht0⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
        exact ⟨t, ht, by linarith [show (0 : ℝ) < t from ht0]⟩
    have hside : s * h' (φ t p) < 0 := by
      rw [ht]
      rcases sq_eq_one_iff.1 hb.sq with rfl | rfl
      · have : G (φ t p) < G (φ 0 p) := hmono (by linarith)
        rw [hφ.map_zero] at this
        linarith
      · have : G (φ 0 p) < G (φ t p) := hmono (by linarith)
        rw [hφ.map_zero] at this
        linarith
    obtain ⟨ψ', a', c', G'', hb', hN, -, -, hG'', hWm, -⟩ := hshrink _ htO {x | s * h' x < 0}
      ((isOpen_lt (continuous_const.mul hs'.cut.contMDiff.continuous) continuous_const).mem_nhds
        hside)
    obtain ⟨Y, hY⟩ := hb'.exists_isSplitting_of_eq hG.1 hG''.1 hs' hss fun x hx => hN hx
    exact .inl (hmove.trans (IsFlowMovable.symm (hWm _ _ hW ⟨Y, h', hY, rfl⟩)))
  · -- the birth sits on the cut and bends it
    obtain ⟨ψ', a', c', G'', hb', hN, hctr, h0, hG'', hWm, -⟩ :=
      hshrink p hpO {x | h' x = G x - G p} heq
    have hc' : G p = c' := by
      have hpψ : p ∈ ψ'.source := hctr ▸ ψ'.map_target h0
      have h00 : ψ' p = 0 := hctr ▸ ψ'.right_inv h0
      rw [hb'.eq_flat p hpψ, h00]
      simp [flat]
    have hlevel : ∀ x ∈ ψ'.source, h' x = G x - c' := fun x hx => hc' ▸ hN hx
    obtain ⟨Y, hY⟩ := hb'.exists_isSplitting_of_ne hG.1 hG''.1 hs' hss hlevel
    exact .inr ⟨{x | h' x < 0}, {x | h' x + (G'' x - G x) < 0}, hmove,
      IsBirth.isBend hb' hss hlevel, IsFlowMovable.symm (hWm _ _ hW ⟨Y, _, hY, rfl⟩)⟩

/-- Functions whose splitting sets are moved to those of two functions differing by one step
differ by one step. -/
theorem IsBendStep.of_isFlowMovable {f g f' g' : M.carrier → ℝ}
    (hf' : IsMorseFunction (𝓡 3) f') (hg' : IsMorseFunction (𝓡 3) g')
    (hf : ∀ U V, IsSplittingSet f' U → IsSplittingSet f V → IsFlowMovable 3 U V)
    (hg : ∀ U V, IsSplittingSet g' U → IsSplittingSet g V → IsFlowMovable 3 U V)
    (h : IsBendStep f g) : IsBendStep f' g' := by
  obtain ⟨U, V, hU, hV, h⟩ := h
  obtain ⟨U₀, hU₀⟩ := hf'.exists_isSplittingSet
  obtain ⟨V₀, hV₀⟩ := hg'.exists_isSplittingSet
  refine ⟨U₀, V₀, hU₀, hV₀, ?_⟩
  rcases h with hm | ⟨U', V', hU', hst, hV'⟩
  · exact .inl (((hf _ _ hU₀ hU).trans hm).trans (IsFlowMovable.symm (hg _ _ hV₀ hV)))
  · exact .inr ⟨U', V', (hf _ _ hU₀ hU).trans hU', hst,
      hV'.trans (IsFlowMovable.symm (hg _ _ hV₀ hV))⟩

/-- A family crosses a birth by one step. -/
theorem exists_isBendStep_of_isBirthPoint {F : ℝ → M.carrier → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F)) {c : ℝ} {z : M.carrier}
    (hb : IsBirthPoint 3 F c z)
    (hnd : ∀ x, x ≠ z → IsCriticalPoint (𝓡 3) (F c) x →
      IsNondegenerateCriticalPoint (𝓡 3) (F c) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Ioo (c - ε) c, ∃ t ∈ Ioo c (c + ε),
      IsBendStep (F s) (F t) ∨ IsBendStep (F t) (F s) := by
  obtain ⟨s, s', a, d, ψ, G, G', t₁, t₂, h₁, h₂, hopp, hbirth, hG, hG', hF₁, hF₂, hm₁, -, hm₂,
    -⟩ := exists_isBirth_of_isBirthPoint hF hb hnd hε
  have hstep : IsBendStep (F t₁) (F t₂) :=
    (IsBirth.isBendStep hbirth hG hG').of_isFlowMovable hF₁ hF₂ hm₁ hm₂
  rw [abs_lt] at h₁ h₂
  rcases lt_or_gt_of_ne (show t₁ ≠ c from fun h => by simp [h] at hopp) with hlt | hgt
  · have : c < t₂ := by
      by_contra hle
      exact hopp.not_ge (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    exact ⟨t₁, ⟨by linarith, hlt⟩, t₂, ⟨this, by linarith⟩, .inl hstep⟩
  · have : t₂ < c := by
      by_contra hle
      exact hopp.not_ge (mul_nonneg (by linarith) (by linarith))
    exact ⟨t₂, ⟨by linarith, this⟩, t₁, ⟨hgt, by linarith⟩, .inr hstep⟩

namespace AreBendJoined

variable {f g k : M.carrier → ℝ}

/-- Being joined is symmetric. -/
theorem symm (h : AreBendJoined f g) : AreBendJoined g f :=
  fun P Q hP hQ => (h Q P hQ hP).symm

/-- Being joined is transitive through a Morse function. -/
theorem trans [ConnectedSpace M.carrier] (h : AreBendJoined f g)
    (hg : IsMorseFunction (𝓡 3) g) (h' : AreBendJoined g k) : AreBendJoined f k :=
  fun P Q hP hQ => by
    obtain ⟨R, hR⟩ := hg.exists_isMiddleOf
    exact (h P R hP hR).trans _ _ _ (h' R Q hR hQ)

/-- Functions differing by one step are joined. -/
theorem of_isBendStep (hf : IsMorseFunction (𝓡 3) f) (hg : IsMorseFunction (𝓡 3) g)
    (h : IsBendStep f g) : AreBendJoined f g := by
  obtain ⟨U, V, hU, hV, h⟩ := h
  rintro P Q ⟨U₀, hU₀, hP, -⟩ ⟨V₀, hV₀, hQ, -⟩
  have hPU : IsFlowMovable 3 P.middle.lowSide U :=
    hP.symm.trans (hf.isFlowMovable_of_isSplittingSet hU₀ hU)
  have hVQ : IsFlowMovable 3 V Q.middle.lowSide :=
    (hg.isFlowMovable_of_isSplittingSet hV hV₀).trans hQ
  refine .rel _ _ ?_
  rcases h with hm | ⟨U', V', hUU, hs, hVV⟩
  · exact .inl ((hPU.trans hm).trans hVQ)
  · obtain ⟨W, hW, hmove⟩ := hs.exists_of_isFlowMovable (IsFlowMovable.symm (hPU.trans hUU))
    exact .inr ⟨W, hW, hmove.symm.trans (hVV.trans hVQ)⟩

/-- The members of a family at two times of a connected set of Morse times are joined. -/
theorem of_path {F : ℝ → M.carrier → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hm : ∀ t ∈ s, IsMorseFunction (𝓡 3) (F t)) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    AreBendJoined (F a) (F b) := by
  obtain ⟨U, hU⟩ := (hm a ha).exists_isSplittingSet
  obtain ⟨V, hV⟩ := (hm b hb).exists_isSplittingSet
  exact of_isBendStep (hm a ha) (hm b hb)
    ⟨U, V, hU, hV, .inl (isFlowMovable_of_isSplittingSet_path hs hF hm ha hb hU hV).1⟩

end AreBendJoined

/-- If the members of a family are Morse off a finite set of times, at each of which the family
crosses by one step, the ends are joined. -/
theorem areBendJoined_of_family [ConnectedSpace M.carrier] {F : ℝ → M.carrier → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F)) {B : Set ℝ} (hB : B.Finite)
    {a b : ℝ} (hm : ∀ t ∈ Icc a b, t ∉ B → IsMorseFunction (𝓡 3) (F t))
    (hstep : ∀ c ∈ B, c ∈ Ioo a b → ∀ ε > 0, ∃ s ∈ Ioo (c - ε) c, ∃ t ∈ Ioo c (c + ε),
      IsBendStep (F s) (F t) ∨ IsBendStep (F t) (F s))
    (hab : a ≤ b) (ha : a ∉ B) (hb : b ∉ B) : AreBendJoined (F a) (F b) := by
  induction hn : (B ∩ Icc a b).ncard using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
  by_cases he : B ∩ Icc a b = ∅
  · exact .of_path isPreconnected_Icc hF
      (fun t ht => hm t ht fun htB => (he ▸ ⟨htB, ht⟩ : t ∈ (∅ : Set ℝ)))
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  obtain ⟨c, hcB, hc⟩ := nonempty_iff_ne_empty.2 he
  have hca : a < c := lt_of_le_of_ne hc.1 fun e => ha (e ▸ hcB)
  have hcb : c < b := lt_of_le_of_ne hc.2 fun e => hb (e.symm ▸ hcB)
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1
    (inter_mem ((hB.subset (sdiff_subset (t := {c}))).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl) (Ioo_mem_nhds hca hcb))
  have hgood : ∀ u ∈ Ioo (c - ε) (c + ε), u ≠ c → u ∉ B ∧ u ∈ Ioo a b := fun u hu hne => by
    have := hεB (show u ∈ Metric.ball c ε by rwa [Real.ball_eq_Ioo])
    exact ⟨fun h => this.1 ⟨h, hne⟩, this.2⟩
  obtain ⟨s, hs, t, ht, hst⟩ := hstep c hcB ⟨hca, hcb⟩ ε hε
  obtain ⟨hsB, hsI⟩ := hgood s ⟨hs.1, by linarith [hs.2]⟩ hs.2.ne
  obtain ⟨htB, htI⟩ := hgood t ⟨by linarith [ht.1], ht.2⟩ ht.1.ne'
  have hless : ∀ u v, Icc u v ⊆ Icc a b → c ∉ Icc u v →
      (B ∩ Icc u v).ncard < n := fun u v huv hcuv => hn ▸
    ncard_lt_ncard ⟨inter_subset_inter_right _ huv, fun h => hcuv (h ⟨hcB, hc⟩).2⟩
      (hB.inter_of_left _)
  have h₁ : AreBendJoined (F a) (F s) := ih _ (hless a s
    (Icc_subset_Icc le_rfl hsI.2.le) fun h => by linarith [h.2, hs.2])
    (fun u hu => hm u ⟨hu.1, hu.2.trans hsI.2.le⟩)
    (fun u hu huI => hstep u hu ⟨huI.1, huI.2.trans hsI.2⟩) hsI.1.le ha hsB rfl
  have h₂ : AreBendJoined (F t) (F b) := ih _ (hless t b
    (Icc_subset_Icc htI.1.le le_rfl) fun h => by linarith [h.1, ht.1])
    (fun u hu => hm u ⟨htI.1.le.trans hu.1, hu.2⟩)
    (fun u hu huI => hstep u hu ⟨htI.1.trans huI.1, huI.2⟩) htI.2.le htB hb rfl
  have hms := hm s (Ioo_subset_Icc_self hsI) hsB
  have hmt := hm t (Ioo_subset_Icc_self htI) htB
  have h₃ : AreBendJoined (F s) (F t) := hst.elim (AreBendJoined.of_isBendStep hms hmt)
    fun h => (AreBendJoined.of_isBendStep hmt hms h).symm
  exact (h₁.trans hms h₃).trans hmt h₂

/-- Any two nodes of a connected manifold are joined by moves along flows and bends. -/
theorem eqvGen_isBendEdge [ConnectedSpace M.carrier] (N N' : SplittingNode M) :
    Relation.EqvGen IsBendEdge N N' := by
  obtain ⟨f, hf, hN⟩ := N.exists_isMiddleOf
  obtain ⟨g, hg, hN'⟩ := N'.exists_isMiddleOf
  obtain ⟨F, hF, h0, h1, T, hT, hTm, hTb⟩ := exists_generic_path hf hg
  have := areBendJoined_of_family hF T.finite_toSet (a := 0) (b := 1)
    (fun t ht htT => hTm t ht htT)
    (fun c hc _ ε hε => by
      obtain ⟨z, hz, hne⟩ := hTb c hc
      exact exists_isBendStep_of_isBirthPoint hF hz hne hε)
    zero_le_one (fun h => (hT h).1.false) fun h => (hT h).2.false
  rw [h0, h1] at this
  exact this N N' hN hN'

end Bridge.Stable

end
