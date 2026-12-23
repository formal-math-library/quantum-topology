/-
Any two sides relative to a knot are joined by moves keeping it and bends off it.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotSplit.Keeping
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BirthInside
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotBends
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotCut
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotPath
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotSide.Node

/-!
# Sides relative to a knot are joined

The function of a node which carries the knot is adapted to it, any two adapted Morse functions
are joined by a path of adapted functions with finitely many births off the knot, along the Morse
pieces the tangent splitting sets differ by moves keeping the knot, and across a birth by such
moves and at most one bend in a chart off the knot. So any two sides relative to the knot are
joined by these moves and bends: the theorem of Reidemeister and Singer relative to a knot.

## Main definitions

* `FloerAnalysis.MOV.IsSideStep K a b`: one move or bend between sides relative to `K`;
* `FloerAnalysis.MOV.AreSidesJoined K f g`: the sides from tangent splittings of `f`, `g` are
  joined.

## Main results

* `FloerAnalysis.MOV.eqvGen_isSideStep`: any two sides relative to a knot are joined.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

open Canon Canon.BirthModel FloerAnalysis.KnotSplit

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier}

/-- The second side is moved from the first by flows keeping the knot, or is a bend of it off
the knot. -/
def IsSideStep (K : Circle → M.carrier) (a b : {U : Set M.carrier // IsKnotSide K U}) : Prop :=
  IsFlowMovableKeeping (range K) a.1 b.1 ∨ IsBendOff (range K) a.1 b.1

/-- The sides which come from tangent splittings of `f` are joined to those of `g`. -/
def AreSidesJoined (K : Circle → M.carrier) (f g : M.carrier → ℝ) : Prop :=
  ∀ a b : {U : Set M.carrier // IsKnotSide K U}, IsKnotSplittingSet K f a.1 →
    IsKnotSplittingSet K g b.1 → Relation.EqvGen (IsSideStep K) a b

/-- An inserted birth of different signs in a chart off a set bends the cut off that set. -/
theorem isBendOff_of_isBirth {G G' h : M.carrier → ℝ} {s s' a c : ℝ}
    {ψ : OpenPartialHomeomorph M.carrier Space} {P : Set M.carrier}
    (hb : IsBirth G G' s s' a c ψ) (hss : s ≠ s') (hlevel : ∀ x ∈ ψ.source, h x = G x - c)
    (hP : Disjoint ψ.source P) :
    IsBendOff P {x | h x < 0} {x | h x + (G' x - G x) < 0} := by
  obtain ⟨T, hT⟩ : ∃ T : Space ≃ₗᵢ[ℝ] Space, ∀ p,
      flat 1 (-1) (T p) = flat s s' p ∧ height 1 (-1) 0 (T p) = height s s' 0 p := by
    rcases sq_eq_one_iff.1 hb.sq with rfl | rfl <;> rcases sq_eq_one_iff.1 hb.sq' with rfl | rfl
    all_goals first
      | exact absurd rfl hss
      | exact ⟨LinearIsometryEquiv.refl ℝ Space, fun _ => ⟨rfl, rfl⟩⟩
      | exact ⟨Bridge.Stable.swapYZ, fun p =>
          ⟨Bridge.Stable.flat_swapYZ 1 (-1) p, Bridge.Stable.height_swapYZ 1 (-1) 0 p⟩⟩
  refine ⟨ψ.transHomeomorph T.toHomeomorph, transHomeomorph_mem_maximalAtlas_of_contDiff
    hb.mem_atlas _ T.toContinuousLinearEquiv.contDiff T.symm.toContinuousLinearEquiv.contDiff,
    fun p hp => hb.closedBall_subset ?_, fun x hx => ?_, fun x hx => ?_, hP⟩
  · rw [mem_closedBall_zero_iff] at hp ⊢
    exact (T.symm.norm_map p).le.trans hp
  · have hpos := hb.scale_pos
    simp only [mem_ofPred_eq, OpenPartialHomeomorph.transHomeomorph_apply, comp_apply,
      LinearIsometryEquiv.coe_toHomeomorph, (hT (ψ x)).1, (hT (ψ x)).2, hlevel x hx,
      hb.eq_flat x hx, hb.eq_height x hx]
    constructor <;> constructor <;> intro h' <;> nlinarith
  · simp [hb.eq_outside x hx]

namespace AreSidesJoined

variable {f g k : M.carrier → ℝ}

/-- Being joined is symmetric. -/
theorem symm (h : AreSidesJoined K f g) : AreSidesJoined K g f :=
  fun a b ha hb => (h b a hb ha).symm

/-- Being joined is transitive through an adapted Morse function. -/
theorem trans [ConnectedSpace M.carrier] (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) (h : AreSidesJoined K f g)
    (hg : IsKnotHeight K g) (hm : IsMorseFunction (𝓡 3) g) (h' : AreSidesJoined K g k) :
    AreSidesJoined K f k := fun a b ha hb => by
  obtain ⟨W, hW⟩ := hg.exists_isKnotSplittingSet hK hm
  exact (h a ⟨W, isKnotSide_of_isKnotSplittingSet hK hg hm hW⟩ ha hW).trans _ _ _ (h' _ b hW hb)

/-- If the tangent splitting sets differ by moves keeping the knot, the sides are joined. -/
theorem of_isFlowMovableKeeping
    (h : ∀ U V, IsKnotSplittingSet K f U → IsKnotSplittingSet K g V →
      IsFlowMovableKeeping (range K) U V) : AreSidesJoined K f g :=
  fun _ _ ha hb => .rel _ _ (.inl (h _ _ ha hb))

end AreSidesJoined

/-- Along a connected set of times of adapted Morse functions the tangent splitting sets differ
by moves keeping the knot. -/
theorem isFlowMovableKeeping_of_path (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {F : ℝ → M.carrier → ℝ} (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    {s : Set ℝ} (hs : IsPreconnected s)
    (hm : ∀ t ∈ s, IsMorseFunction (𝓡 3) (F t) ∧ IsKnotHeight K (F t)) {a b : ℝ} (ha : a ∈ s)
    (hb : b ∈ s) {U V : Set M.carrier} (hU : IsKnotSplittingSet K (F a) U)
    (hV : IsKnotSplittingSet K (F b) V) : IsFlowMovableKeeping (range K) U V := by
  refine hs.induction₂ (fun a b => ∀ U V, IsKnotSplittingSet K (F a) U →
    IsKnotSplittingSet K (F b) V → IsFlowMovableKeeping (range K) U V) (fun u hu => ?_) ?_ ?_
    ha hb U V hU hV
  · obtain ⟨W, hW⟩ := (hm u hu).2.exists_isKnotSplittingSet hK (hm u hu).1
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hW.eventually_of_contMDiff hK hF (hm u hu).1)]
      with v hv hWv U V hU hV
    exact ((hm u hu).2.isFlowMovableKeeping_of_isKnotSplittingSet hK (hm u hu).1 hU hW).trans
      ((hm v hv).2.isFlowMovableKeeping_of_isKnotSplittingSet hK (hm v hv).1
        (hWv (hm v hv).2) hV)
  · intro x y z _ hy _ hxy hyz U V hU hV
    obtain ⟨W, hW⟩ := (hm y hy).2.exists_isKnotSplittingSet hK (hm y hy).1
    exact (hxy U W hU hW).trans (hyz W V hW hV)
  · exact fun x y _ _ h U V hU hV => (h V U hV hU).symm

/-- The ends of a path of adapted Morse functions are adapted Morse functions whose sides are
joined. -/
theorem areSidesJoined_of_isMorsePathIn (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {f g : M.carrier → ℝ} {P : ℝ → M.carrier → ℝ} (hP : IsMorsePathIn (IsKnotHeight K) f g P) :
    (IsMorseFunction (𝓡 3) f ∧ IsKnotHeight K f) ∧ (IsMorseFunction (𝓡 3) g ∧ IsKnotHeight K g) ∧
      AreSidesJoined K f g := by
  obtain ⟨hs, hm, rfl, rfl⟩ := hP
  exact ⟨hm 0 (left_mem_Icc.2 zero_le_one), hm 1 (right_mem_Icc.2 zero_le_one),
    .of_isFlowMovableKeeping fun U V hU hV => isFlowMovableKeeping_of_path hK hs isPreconnected_Icc
      hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) hU hV⟩

/-- A birth inserted off the knot is crossed by moves keeping it and at most one bend off it. -/
theorem areSidesJoined_of_isBirth [ConnectedSpace M.carrier]
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {G G' : M.carrier → ℝ} {s s' a c : ℝ} {ψ : OpenPartialHomeomorph M.carrier Space}
    (hb : IsBirth G G' s s' a c ψ) (hKψ : Disjoint ψ.source (range K))
    (hG : IsMorseFunction (𝓡 3) G) (hkG : IsKnotHeight K G) : AreSidesJoined K G G' := by
  intro u v hu hv
  obtain ⟨X, h, hs₀, hT₀, hhu⟩ := hu
  obtain ⟨Z, φ, hs, hT, hφ, hdense⟩ := hkG.exists_dense_crossed hK hG hs₀ hT₀
  obtain ⟨O, hOo, hOψ, hO0, hshrink⟩ := exists_shrink_path hb hG
  obtain ⟨p, hp, hpO⟩ := hdense.exists_mem_open hOo ⟨_, hO0⟩
  obtain ⟨h', hs', hmove, heq⟩ := hkG.exists_eq_sub_nhds hG hs hT hφ hp
  have huU : IsFlowMovableKeeping (range K) u.1 {x | h' x < 0} :=
    hhu ▸ hmove.isFlowMovableKeeping hK
  -- the tangent splitting sets of a shrunk birth are moved to those of the given one
  have hend : ∀ {G''}, (∃ P, IsMorsePathIn (fun g => ∀ x ∉ ψ.source, g =ᶠ[𝓝 x] G) G' G'' P) →
      IsMorseFunction (𝓡 3) G'' ∧ IsKnotHeight K G'' ∧
        ∀ W, IsKnotSplittingSet K G'' W → IsFlowMovableKeeping (range K) W v.1 := by
    rintro G'' ⟨P, hPs, hPm, hP0, hP1⟩
    have hk : ∀ m ∈ Icc (0 : ℝ) 1, IsMorseFunction (𝓡 3) (P m) ∧ IsKnotHeight K (P m) :=
      fun m hm => ⟨(hPm m hm).1, hkG.congr_germ hK.isEmbedding.continuous (hPm m hm).1.1 fun z =>
        (hPm m hm).2 _ (disjoint_right.1 hKψ ⟨z, rfl⟩)⟩
    have h1 := hk 1 (right_mem_Icc.2 zero_le_one)
    rw [hP1] at h1
    exact ⟨h1.1, h1.2, fun W hW => isFlowMovableKeeping_of_path hK hPs isPreconnected_Icc hk
      (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) (hP1.symm ▸ hW)
      (hP0.symm ▸ hv)⟩
  by_cases hss : s = s'
  · -- the birth is put beside the cut, on the side of its sign
    have hpc : ¬IsCriticalPoint (𝓡 3) G p := fun hc =>
      hs.cut.field_ne_zero hs.pseudoGradient.contMDiff_field hφ hp
        (hs.pseudoGradient.eq_zero p hc)
    have hmono := hs.pseudoGradient.strictMono_height hφ hG.1 hpc
    have hnear := ((hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 p
      (hφ.map_zero p)).eventually (heq.and (hOo.eventually_mem hpO))
    obtain ⟨t, ⟨ht, htO⟩, hts⟩ :
        ∃ t, (h' (φ t p) = G (φ t p) - G p ∧ φ t p ∈ O) ∧ s * t < 0 := by
      have hne : Tendsto (fun t : ℝ => -s * t) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).mono_left
          nhdsWithin_le_nhds
      obtain ⟨t, ht, ht0⟩ := ((hne.eventually hnear).and self_mem_nhdsWithin).exists
      refine ⟨-s * t, ht, ?_⟩
      rw [← mul_assoc, mul_neg, ← sq, hb.sq, neg_one_mul]
      exact neg_lt_zero.2 ht0
    have hside : s * h' (φ t p) < 0 := by
      rw [ht]
      have h1 : G (φ 0 p) = G p := by rw [hφ.map_zero]
      rcases sq_eq_one_iff.1 hb.sq with rfl | rfl
      · have h2 : G (φ t p) < G (φ 0 p) := hmono (show t < 0 by linarith)
        linarith
      · have h2 : G (φ 0 p) < G (φ t p) := hmono (show 0 < t by linarith)
        linarith
    obtain ⟨ψ', a', c', G'', hb', hN, hsub, -, -, hP⟩ := hshrink _ htO {x | s * h' x < 0}
      ((isOpen_lt (continuous_const.mul hs'.cut.contMDiff.continuous) continuous_const).mem_nhds
        hside)
    obtain ⟨hm'', -, hW⟩ := hend hP
    exact .rel _ _ (.inl (huU.trans (hW _ (exists_knotSplitting_of_eq hb'
      (hKψ.mono_left hsub) hG.1 hm''.1 hs' hT hss fun x hx => hN hx))))
  · -- the birth sits on the cut and bends it
    obtain ⟨ψ', a', c', G'', hb', hN, hsub, hctr, h0, hP⟩ :=
      hshrink p hpO {x | h' x = G x - G p} heq
    obtain ⟨hm'', hk'', hW⟩ := hend hP
    have hc' : G p = c' := by
      have hpψ : p ∈ ψ'.source := hctr ▸ ψ'.map_target h0
      rw [hb'.eq_flat p hpψ, show ψ' p = 0 from hctr ▸ ψ'.right_inv h0]
      simp [flat]
    have hlevel : ∀ x ∈ ψ'.source, h' x = G x - c' := fun x hx => hc' ▸ hN hx
    have hV := exists_knotSplitting_of_ne hb' (hKψ.mono_left hsub) hG.1 hm''.1 hs' hT hss hlevel
    let u' : {U : Set M.carrier // IsKnotSide K U} :=
      ⟨{x | h' x < 0}, u.2.of_isFlowMovableKeeping huU⟩
    let v' : {U : Set M.carrier // IsKnotSide K U} :=
      ⟨{x | h' x + (G'' x - G x) < 0}, isKnotSide_of_isKnotSplittingSet hK hk'' hm'' hV⟩
    exact ((Relation.EqvGen.rel u u' (.inl huU)).trans _ _ _
      (.rel u' v' (.inr (isBendOff_of_isBirth hb' hss hlevel (hKψ.mono_left hsub))))).trans _ _ _
      (.rel v' v (.inl (hW _ hV)))

/-- About each time of a family of adapted functions with isolated births off the knot any two
Morse members are joined. -/
theorem eventually_areSidesJoined [ConnectedSpace M.carrier]
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {F : ℝ → M.carrier → ℝ} (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, IsKnotHeight K (F t)) {T : Finset ℝ} (hT : (T : Set ℝ) ⊆ Ioo 0 1)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ T → IsMorseFunction (𝓡 3) (F t))
    (hb : ∀ t ∈ T, ∃ z, z ∉ range K ∧ IsBirthPoint 3 F t z ∧ ∀ x, x ≠ z →
      IsCriticalPoint (𝓡 3) (F t) x → IsNondegenerateCriticalPoint (𝓡 3) (F t) x) (x : ℝ) :
    ∃ δ > 0, ∀ u ∈ ball x δ ∩ (Icc 0 1 \ T), ∀ v ∈ ball x δ ∩ (Icc 0 1 \ T),
      AreSidesJoined K (F u) (F v) := by
  have hgood : ∀ t ∈ Icc (0 : ℝ) 1 \ T, IsMorseFunction (𝓡 3) (F t) ∧ IsKnotHeight K (F t) :=
    fun t ht => ⟨hm t ht.1 ht.2, hk t ht.1⟩
  have hpath : ∀ {u v : ℝ}, uIcc u v ⊆ Icc 0 1 \ T → AreSidesJoined K (F u) (F v) :=
    fun {u v} huv => .of_isFlowMovableKeeping fun U V hU hV => isFlowMovableKeeping_of_path hK hF
      isPreconnected_uIcc (fun t ht => hgood t (huv ht)) left_mem_uIcc right_mem_uIcc hU hV
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.1
    (((T.finite_toSet.subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl).mem_nhds
      fun h : x ∈ (T : Set ℝ) \ {x} => h.2 rfl)
  by_cases hx : x ∈ T
  swap
  · refine ⟨ε, hε, fun u hu v hv => hpath fun t ht => ⟨ordConnected_Icc.uIcc_subset hu.2.1 hv.2.1
      ht, fun htT => hεT ((convex_ball x ε).ordConnected.uIcc_subset hu.1 hv.1 ht)
        ⟨htT, fun e : t = x => hx (e ▸ htT)⟩⟩⟩
  obtain ⟨hx0, hx1⟩ := hT hx
  obtain ⟨δ, hδ, hδε, hδI⟩ : ∃ δ > 0, δ ≤ ε ∧ ball x δ ⊆ Icc 0 1 := by
    refine ⟨min ε (min x (1 - x)), lt_min hε (lt_min hx0 (by linarith)), min_le_left _ _,
      fun t ht => ?_⟩
    have := abs_lt.1 (lt_of_lt_of_le (Real.dist_eq t x ▸ mem_ball.1 ht) (min_le_right ε _))
    constructor <;> linarith [min_le_left x (1 - x), min_le_right x (1 - x)]
  have hside : ∀ {u v : ℝ}, u ∈ ball x δ → v ∈ ball x δ → 0 < (u - x) * (v - x) →
      AreSidesJoined K (F u) (F v) := fun {u v} hu hv huv => hpath fun t ht => by
    refine ⟨hδI ((convex_ball x δ).ordConnected.uIcc_subset hu hv ht), fun htT => hεT
      (ball_subset_ball hδε ((convex_ball x δ).ordConnected.uIcc_subset hu hv ht))
      ⟨htT, fun e : t = x => ?_⟩⟩
    subst e
    rcases Set.mem_uIcc.1 ht with h | h <;> nlinarith [h.1, h.2]
  obtain ⟨z, hz, hbirth, hnd⟩ := hb x hx
  obtain ⟨s, s', a, c, ψ, G, G', H, t₁, t₂, h₁, h₂, hopp, hGG', hψN, ⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩,
    P₃, hP₃⟩ := exists_isBirth_inside hF hbirth hnd hδ
      (isCompact_range hK.isEmbedding.continuous).isClosed.isOpen_compl hz (C := IsKnotHeight K)
      fun t g ht hg hgerm => (hk t (hδI (by rwa [mem_ball, Real.dist_eq]))).congr_germ
        hK.isEmbedding.continuous hg fun w => hgerm _ fun h => h ⟨w, rfl⟩
  obtain ⟨-, hG, j₁⟩ := areSidesJoined_of_isMorsePathIn hK hP₁
  obtain ⟨hH, hG', j₂⟩ := areSidesJoined_of_isMorsePathIn hK hP₂
  obtain ⟨-, -, j₃⟩ := areSidesJoined_of_isMorsePathIn hK hP₃
  have hcross : AreSidesJoined K (F t₁) (F t₂) :=
    (j₁.trans hK hG.2 hG.1 ((areSidesJoined_of_isBirth hK hGG'
      (disjoint_left.2 fun y hy => hψN hy) hG.1 hG.2).trans hK hG'.2 hG'.1
        j₂.symm)).trans hK hH.2 hH.1 j₃
  refine ⟨δ, hδ, fun u hu v hv => ?_⟩
  have ht₁ : t₁ ∈ ball x δ := by rwa [mem_ball, Real.dist_eq]
  have ht₂ : t₂ ∈ ball x δ := by rwa [mem_ball, Real.dist_eq]
  have hne : ∀ {w : ℝ}, w ∈ ball x δ → w - x ≠ 0 → w ∈ Icc (0 : ℝ) 1 \ T := fun {w} hw hw0 =>
    ⟨hδI hw, fun h => hεT (ball_subset_ball hδε hw) ⟨h, fun e : w = x => hw0 (sub_eq_zero.2 e)⟩⟩
  have hn₁ := hne ht₁ fun h => by simp [h] at hopp
  have hn₂ := hne ht₂ fun h => by simp [h] at hopp
  have key : ∀ w ∈ ball x δ ∩ (Icc 0 1 \ T), AreSidesJoined K (F w) (F t₁) := fun w hw => by
    have hw0 : w - x ≠ 0 := fun e => hw.2.2 (sub_eq_zero.1 e ▸ hx)
    rcases lt_trichotomy ((w - x) * (t₁ - x)) 0 with hneg | h0 | hpos
    · refine (hside hw.1 ht₂ ?_).trans hK (hgood _ hn₂).2 (hgood _ hn₂).1 hcross.symm
      nlinarith [mul_pos_of_neg_of_neg hneg hopp, sq_nonneg (t₁ - x)]
    · exact absurd h0 (mul_ne_zero hw0 fun h => by simp [h] at hopp)
    · exact hside hw.1 ht₁ hpos
  exact (key u hu).trans hK (hgood _ hn₁).2 (hgood _ hn₁).1 (key v hv).symm

/-- Any two sides relative to a knot are joined by moves keeping it and bends off it. -/
theorem eqvGen_isSideStep [ConnectedSpace M.carrier]
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    (a b : {U : Set M.carrier // IsKnotSide K U}) : Relation.EqvGen (IsSideStep K) a b := by
  have hnode : ∀ a : {U : Set M.carrier // IsKnotSide K U}, ∃ f U₀,
      IsMorseFunction (𝓡 3) f ∧ IsKnotHeight K f ∧ IsKnotSplittingSet K f U₀.1 ∧
        IsSideStep K U₀ a := fun a => by
    obtain ⟨f, V, hm, hf, hV, hVa⟩ := a.2.exists_isKnotSplittingSet hK
    exact ⟨f, ⟨V, a.2.of_isFlowMovableKeeping hVa.symm⟩, hm, hf, hV, .inl hVa⟩
  obtain ⟨f, U₀, hfm, hfk, hU₀, ha⟩ := hnode a
  obtain ⟨g, V₀, hgm, hgk, hV₀, hb⟩ := hnode b
  suffices AreSidesJoined K f g from
    ((Relation.EqvGen.rel _ _ ha).symm.trans _ _ _ (this U₀ V₀ hU₀ hV₀)).trans _ _ _
      (.rel _ _ hb)
  obtain ⟨F, hF, hF0, hF1, hk, T, hT, hm, hbirth⟩ :=
    exists_generic_knotHeight_path hK.isImmersion.contMDiff hfm hgm hfk hgk
  choose δ hδ hloc using fun x => eventually_areSidesJoined hK hF hk hT hm hbirth x
  -- near every time there is a Morse one
  have hex : ∀ x ∈ Icc (0 : ℝ) 1, ∀ W : Set ℝ, IsOpen W → x ∈ W →
      (W ∩ (Icc 0 1 \ T)).Nonempty := by
    intro x hx W hWo hxW
    have hinf : (W ∩ Ioo 0 1).Nonempty := mem_closure_iff.1
      (show x ∈ closure (Ioo (0 : ℝ) 1) by rwa [closure_Ioo zero_ne_one]) W hWo hxW
    obtain ⟨y, hy, hyT⟩ := ((hWo.inter isOpen_Ioo).mem_nhds hinf.some_mem |>
      infinite_of_mem_nhds _).exists_notMem_finset T
    exact ⟨y, hy.1, Ioo_subset_Icc_self hy.2, hyT⟩
  choose! w hw using fun x hx => hex x hx (ball x (δ x)) isOpen_ball (mem_ball_self (hδ x))
  have hgood : ∀ t ∈ Icc (0 : ℝ) 1 \ T, IsMorseFunction (𝓡 3) (F t) ∧ IsKnotHeight K (F t) :=
    fun t ht => ⟨hm t ht.1 ht.2, hk t ht.1⟩
  have key := isPreconnected_Icc.induction₂ (fun x y => AreSidesJoined K (F (w x)) (F (w y)))
    (fun x hx => ?_) (fun x y z _ hy _ h h' => h.trans hK (hgood _ (hw y hy).2).2
      (hgood _ (hw y hy).2).1 h') (fun x y _ _ h => h.symm)
    (left_mem_Icc.2 (zero_le_one' ℝ)) (right_mem_Icc.2 (zero_le_one' ℝ))
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have e0 := hloc 0 0 ⟨mem_ball_self (hδ 0), h0, fun h => (hT h).1.false⟩ _ (hw 0 h0)
    have e1 := hloc 1 _ (hw 1 h1) 1 ⟨mem_ball_self (hδ 1), h1, fun h => (hT h).2.false⟩
    rw [hF0] at e0
    rw [hF1] at e1
    exact (e0.trans hK (hgood _ (hw 0 h0).2).2 (hgood _ (hw 0 h0).2).1 key).trans hK
      (hgood _ (hw 1 h1).2).2 (hgood _ (hw 1 h1).2).1 e1
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hδ x))] with y hy hxy
  obtain ⟨t, ⟨htx, hty⟩, ht⟩ :=
    hex y hy (ball x (δ x) ∩ ball y (δ y)) (isOpen_ball.inter isOpen_ball)
      ⟨hxy, mem_ball_self (hδ y)⟩
  exact (hloc x _ (hw x hx) t ⟨htx, ht⟩).trans hK (hgood t ht).2 (hgood t ht).1
    (hloc y t ⟨hty, ht⟩ _ (hw y hy))

end FloerAnalysis.MOV

end
