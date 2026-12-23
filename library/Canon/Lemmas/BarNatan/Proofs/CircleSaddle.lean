/-
A circle beside a strand is joined with it by a saddle.
-/
import Canon.Lemmas.BarNatan.DiskCob3.AddDisc
import Canon.Lemmas.BarNatan.DiskCob3.CrossingLines
import Canon.Lemmas.BarNatan.DiskCob3.Plug
import Canon.Lemmas.BarNatan.DiskCob3.Strand
import Canon.Lemmas.BarNatan.Proofs.DiscsSaddle

/-!
# A circle and a strand joined by a saddle

## Main results

* `BarNatan.DiskCob3.AddsDisc.exists_saddle`
-/

open Set Metric Topology CategoryTheory AlgebraicTopology
open FurtherNotions (pieces pieces_image)
open BarNatan.Underlying (border)

noncomputable section

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (stack curtain)

variable {B B₀ : Set ℂ} {S S' T T' : DiskCob3 B} {S₀ T₀ : DiskCob3 B₀} {C : Set (ℂ × ℝ)}
  {k g : ℂ ≃ₜ ℂ} {a : ℝ} {R D : Set ℂ}

theorem plug_reverse (hS : Plugs g R S₀ S) (hT : Plugs g R T₀ T) (f : S₀ ⟶ T₀) :
    plug hT hS (reverse f) = reverse (plug hS hT f) := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_homMk f
  have : plugSurface g R (flip ⁻¹' C) = flip ⁻¹' plugSurface g R C := by
    ext ⟨z, t⟩
    change _ ∨ z ∈ R ∧ (0 ≤ t ∧ t ≤ 1) ↔ _ ∨ z ∈ R ∧ (0 ≤ 1 - t ∧ 1 - t ≤ 1)
    refine or_congr_right (and_congr_right' ?_)
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  simp only [reverse_homMk, plug_homMk, this]

/-- A saddle can be placed in a disc in which a smoothing is that of a crossing. -/
theorem exists_saddleAt (ha : a ^ 2 = 1) (hk : k '' closedBall 0 1 ⊆ ball 0 1)
    (h : ∀ w, ‖w‖ ≤ 1 → (k w ∈ T.curve ↔ crossingFun (-a) w = 0)) :
    ∃ (T' : DiskCob3 B) (C : Set (ℂ × ℝ)), SaddleAt T T' C k a := by
  obtain ⟨t, ht, ht'⟩ : ∃ t, crossingLevel true t = -a ∧ crossingLevel true (!t) = a := by
    rcases eq_or_eq_neg_of_sq_eq_sq a 1 (by rw [ha, one_pow]) with rfl | rfl
    exacts [⟨false, by simp [crossingLevel], by simp [crossingLevel]⟩,
      ⟨true, by simp [crossingLevel], by simp [crossingLevel]⟩]
  have hT : Plugs k (T.curve \ k '' ball 0 1) (crossing true t) T := by
    refine ⟨hk, disjoint_sdiff_left, ?_⟩
    ext z
    obtain ⟨w, rfl⟩ := k.surjective z
    rw [mem_union, mem_sdiff, k.injective.mem_set_image, k.injective.mem_set_image]
    refine ⟨fun hw => ?_, fun hw => hw.elim (fun hw => hw.1) fun hw => (h w hw.1).2 (ht ▸ hw.2)⟩
    by_cases hw1 : w ∈ ball 0 1
    · have hw2 := (mem_ball_zero_iff.1 hw1).le
      exact .inr ⟨hw2, ht ▸ (h w hw2).1 hw⟩
    · exact .inl ⟨hw, hw1⟩
  obtain ⟨T', hT'⟩ := hT.exists_plugs (crossing true (!t))
  have hC := hT.isCobordism hT' (isCobordism_crossing true t (!t))
  have hc : ∀ {w : ℂ} (c c' : ℝ), 1 ≤ ‖w‖ → crossingFun c w = crossingFun c' w := fun c c' hw => by
    rw [crossingFun_of_lt (by linarith), crossingFun_of_lt (by linarith)]
  refine ⟨T', _, hC, ha, hk, fun w s hw hs => ?_, fun z s hz => ?_⟩
  · rw [mem_plugSurface, k.symm_apply_apply, ht, ht']
    refine ⟨fun h1 => h1.elim (fun h1 => h1.2) fun h1 => ?_, fun h1 => .inl ⟨⟨?_, hs⟩, h1⟩⟩
    · have h2 : 1 ≤ ‖w‖ := by simpa using hT.notMem h1.1
      rw [hc _ (-a) h2, ← h w hw]
      exact h1.1.1
    · exact mem_closedBall_zero_iff.2 hw
  · rw [mem_plugSurface, ht, ht', mem_sdiff]
    refine ⟨fun h1 => h1.elim (fun h1 => ⟨?_, h1.1.2⟩) fun h1 => ⟨h1.1.1, h1.2⟩,
      fun h1 => .inr ⟨⟨h1.1, hz⟩, h1.2⟩⟩
    obtain ⟨w, rfl⟩ := k.surjective z
    rw [k.symm_apply_apply] at h1
    rw [k.injective.mem_set_image, mem_ball_zero_iff, not_lt] at hz
    rw [h w (mem_closedBall_zero_iff.1 h1.1.1), hc _ _ hz]
    exact h1.2

/-- A saddle in a plugged cobordism. -/
theorem SaddleAt.plug {S₀' : DiskCob3 B₀} (h : SaddleAt S₀ S₀' C k a) (hS : Plugs g R S₀ S)
    (hS' : Plugs g R S₀' S') : SaddleAt S S' (plugSurface g R C) (k.trans g) a where
  isCobordism := hS.isCobordism hS' h.isCobordism
  sq_eq_one := h.sq_eq_one
  image_subset := by
    rw [image_trans]
    exact (image_mono (h.image_subset.trans ball_subset_closedBall)).trans hS.image_subset
  inside w t hw ht := by
    rw [← h.inside w t hw ht, mem_plugSurface, Homeomorph.trans_apply, g.symm_apply_apply]
    refine or_iff_left fun h1 => disjoint_left.1 hS.disjoint h1.1 ?_
    exact mem_image_of_mem g (h.image_subset (mem_image_of_mem k (mem_closedBall_zero_iff.2 hw)))
  outside z t hz := by
    obtain ⟨u, rfl⟩ := g.surjective z
    rw [image_trans, g.injective.mem_set_image] at hz
    rw [mem_plugSurface, hS.mem_iff, g.symm_apply_apply, h.outside u t hz, or_and_right]

theorem SaddleAt.mem_top (h : SaddleAt S S' C k a) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    k w ∈ S.curve ↔ crossingFun (-a) w = 0 := by
  obtain ⟨ε, hε, htop⟩ := h.isCobordism.exists_top
  rw [← htop (k w) 1 (by linarith) le_rfl, h.inside w 1 hw (by simp), ramp_of_ge (by norm_num)]

section Cancel

variable (h : AddsDisc S T D) (hC : SaddleAt T T' C k a)

include h hC

/-- A circle is born, and a saddle joins it with the rest of the smoothing.  Each component of this
surface reaches the top. -/
theorem exists_mem_top {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ ≤ 1) (h₁ : k w₁ ∈ S.curve) (hw₂ : ‖w₂‖ ≤ 1)
    (h₂ : k w₂ ∈ frontier D) {p : ℂ × ℝ} (hp : p ∈ stack (birthSurface S.curve D) C) :
    ∃ z, (z, (1 : ℝ)) ∈ connectedComponentIn (stack (birthSurface S.curve D) C) p := by
  set F := stack (birthSurface S.curve D) C
  have hF : F = lower.symm '' C ∪ upper.symm '' birthSurface S.curve D := stack_eq_union _ _
  have key : ∀ {X : Set (ℂ × ℝ)} {p q : ℂ × ℝ}, IsPreconnected X → X ⊆ F → p ∈ X → q ∈ X →
      (∃ z, (z, (1 : ℝ)) ∈ connectedComponentIn F q) →
      ∃ z, (z, (1 : ℝ)) ∈ connectedComponentIn F p := fun hX hXF hp hq hz => by
    rwa [connectedComponentIn_eq (hX.subset_connectedComponentIn hp hXF hq)]
  have hS : S.curve ⊆ T.curve := h.curve_eq ▸ subset_union_left
  have hD : frontier D ⊆ T.curve := h.curve_eq ▸ subset_union_right
  -- the strands
  have hup : ∀ z ∈ S.curve, ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      ∃ z', (z', (1 : ℝ)) ∈ connectedComponentIn F (z, t) := fun z hz t ht => by
    have h1 : {z} ×ˢ Icc (1 / 2 : ℝ) 1 ⊆ F := by
      rintro ⟨_, s⟩ ⟨rfl, hs⟩
      exact EmbeddedCob3.mem_stack.2 (.inr (.inl ⟨hz, by linarith [hs.1], by linarith [hs.2]⟩))
    exact ⟨z, (isPreconnected_singleton.prod isPreconnected_Icc).subset_connectedComponentIn
      ⟨rfl, ht⟩ h1 ⟨rfl, by norm_num⟩⟩
  -- the saddle
  have hsad : ∀ w t, (w, t) ∈ saddle a →
      ∃ z', (z', (1 : ℝ)) ∈ connectedComponentIn F (lower.symm (k w, t)) := fun w t hw => by
    obtain ⟨e, -⟩ := isBallPair_saddle hC.sq_eq_one
    have := isConnected_iff_connectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isConnected (nonempty_closedBall.2 zero_le_one))
    have h1 : IsConnected (saddle a) := isConnected_iff_connectedSpace.2
      (e.symm.surjective.connectedSpace e.symm.continuous)
    have h2 : (w₁, (1 : ℝ)) ∈ saddle a := by
      refine ⟨EmbeddedCob3.mem_solidCylinder.2 ⟨hw₁, zero_le_one, le_rfl⟩, ?_⟩
      change crossingFun (ramp a (-a) 1) w₁ = 0
      rw [ramp_of_ge (by norm_num), ← hC.mem_top hw₁]
      exact hS h₁
    refine key (h1.isPreconnected.image (fun p : ℂ × ℝ => lower.symm (k p.1, p.2))
      (by fun_prop)) ?_ (mem_image_of_mem _ hw) (mem_image_of_mem _ h2) (hup _ h₁ _ (by norm_num))
    rw [hF]
    rintro _ ⟨⟨v, s⟩, hv, rfl⟩
    have h3 := EmbeddedCob3.mem_solidCylinder.1 hv.1
    exact .inl (mem_image_of_mem _ ((hC.inside v s h3.1 h3.2).2 hv.2))
  -- the disc
  have hbowl : ∀ p ∈ frontier D ×ˢ Icc (0 : ℝ) (1 / 2) ∪ D ×ˢ {1 / 2},
      ∃ z', (z', (1 : ℝ)) ∈ connectedComponentIn F (upper.symm p) := fun p hp => by
    obtain ⟨e⟩ := h.nonempty_bowl_homeomorph
    have := isConnected_iff_connectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isConnected (nonempty_closedBall.2 zero_le_one))
    have h1 := isConnected_iff_connectedSpace.2
      (e.symm.surjective.connectedSpace e.symm.continuous)
    have h2 : (w₂, (1 : ℝ)) ∈ saddle a := by
      refine ⟨EmbeddedCob3.mem_solidCylinder.2 ⟨hw₂, zero_le_one, le_rfl⟩, ?_⟩
      change crossingFun (ramp a (-a) 1) w₂ = 0
      rw [ramp_of_ge (by norm_num), ← hC.mem_top hw₂]
      exact hD h₂
    have h3 : (k w₂, (0 : ℝ)) ∈ frontier D ×ˢ Icc (0 : ℝ) (1 / 2) ∪ D ×ˢ {1 / 2} :=
      .inl ⟨h₂, le_rfl, by norm_num⟩
    refine key (h1.isPreconnected.image upper.symm upper.symm.continuous.continuousOn) ?_
      (mem_image_of_mem _ hp) (mem_image_of_mem _ h3) ?_
    · rw [hF]
      exact (image_mono subset_union_right).trans subset_union_right
    · have := hsad w₂ 1 h2
      rwa [upper_symm_apply, zero_add]
  rw [hF] at hp
  rcases hp with ⟨⟨z, t⟩, hp, rfl⟩ | ⟨⟨z, t⟩, hp | hp, rfl⟩
  · have ht := (hC.isCobordism.subset_solidCylinder hp).2
    by_cases hz : z ∈ k '' closedBall 0 1
    · obtain ⟨w, hw, rfl⟩ := hz
      exact hsad w t ⟨⟨hw, ht⟩, (hC.inside w t (mem_closedBall_zero_iff.1 hw) ht).1 hp⟩
    · have hz' : z ∉ k '' ball 0 1 := fun h' => hz (image_mono ball_subset_closedBall h')
      have h1 : z ∈ T.curve := ((hC.outside z t hz').1 hp).1
      refine key (isPreconnected_singleton.prod isPreconnected_Icc (s := {z})
        (t := Icc (0 : ℝ) (1 / 2))) ?_ ⟨rfl, ?_⟩ (q := (z, 1 / 2)) ⟨rfl, by norm_num⟩ ?_
      · rintro ⟨_, s⟩ ⟨rfl, hs⟩
        exact EmbeddedCob3.mem_stack.2 (.inl ((hC.outside _ _ hz').2
          ⟨h1, by linarith [hs.1], by linarith [hs.2]⟩))
      · rw [lower_symm_apply]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · rw [h.curve_eq] at h1
        refine h1.elim (fun h1 => hup z h1 _ (by norm_num)) fun h1 => ?_
        have := hbowl (z, 0) (.inl ⟨h1, le_rfl, by norm_num⟩)
        rwa [upper_symm_apply, zero_add, mul_one, ← one_div] at this
  · refine hup z hp.1 _ (show 2⁻¹ * (t + 1) ∈ Icc (1 / 2 : ℝ) 1 from ?_)
    exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  · exact hbowl _ hp

/-- **A circle that is born beside a smoothing without circles** and joined with it by a saddle
leaves nothing behind when the saddle is undone and the circle dies. -/
theorem birth_saddle_saddle_death (hB : B.Finite) (hB1 : ∀ b ∈ B, ‖b‖ = 1) (hS : S.IsCircleFree)
    {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ ≤ 1) (h₁ : k w₁ ∈ S.curve) (hw₂ : ‖w₂‖ ≤ 1) (h₂ : k w₂ ∈ frontier D) :
    h.birth ≫ homMk C hC.isCobordism ≫ reverse (homMk C hC.isCobordism) ≫ h.death = 𝟙 S := by
  have hF : IsCobordism S T' (stack (birthSurface S.curve D) C) :=
    h.isCobordism_birth.stack hC.isCobordism
  have e1 : h.birth ≫ homMk C hC.isCobordism = homMk _ hF := homMk_comp_homMk _ _
  have e2 : reverse (homMk C hC.isCobordism) ≫ h.death = homMk _ hF.reverse := by
    rw [← h.reverse_birth, ← reverse_comp, e1, reverse_homMk]
  rw [← Category.assoc, e1, e2, homMk_comp_homMk, id_eq_discs hB hS, homMk_eq_discs]
  -- the Euler characteristics
  have fS := (eulerCharacteristic_eq_sum hB hB1 (isCobordism_curtain S)).1
  have hadd : ∀ {X Y : Set (ℂ × ℝ)}, IsCompact X → IsCompact Y → Disjoint X Y →
      (∃ N, IsHomologyFinite X N) → (∃ N, IsHomologyFinite Y N) →
      eulerCharacteristic ↥(X ∪ Y) = eulerCharacteristic X + eulerCharacteristic Y := by
    intro X Y hX hY hXY fX fY
    have := (Underlying.eulerCharacteristic_biUnion (s := Finset.univ)
      (K := fun b : Bool => cond b X Y) (fun b _ => by cases b; exacts [hY, hX])
      (fun b _ b' _ hb => by cases b <;> cases b' <;> first | exact absurd rfl hb | exact hXY |
        exact hXY.symm) fun b _ => by cases b; exacts [fY, fX]).2
    have e : (⋃ b ∈ (Finset.univ : Finset Bool), cond b X Y) = X ∪ Y := by simp [union_eq_iUnion]
    rwa [e, Fintype.sum_bool] at this
  obtain ⟨γ, hγ⟩ := h.isDisc
  have hDc : IsCompact D := hγ ▸ (isCompact_closedBall 0 1).image γ.continuous
  have hfc : IsCompact (frontier D) := hDc.of_isClosed_subset isClosed_frontier h.frontier_subset
  have hd : ∀ {X : Set (ℂ × ℝ)}, X ⊆ D ×ˢ univ → Disjoint (curtain S.curve) X := fun hX =>
    disjoint_left.2 fun p hp hp' => disjoint_left.1 h.disjoint hp.1 (hX hp').1
  have e3 : eulerCharacteristic (birthSurface S.curve D) =
      eulerCharacteristic (curtain S.curve) + 1 := by
    obtain ⟨e⟩ := h.nonempty_bowl_homeomorph
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    have := e.contractibleSpace
    have f1 := BordismB.eulerCharacteristic_eq_one_of_contractibleSpace
      ↥(frontier D ×ˢ Icc (0 : ℝ) (1 / 2) ∪ D ×ˢ {1 / 2})
    rw [birthSurface, hadd (isCobordism_curtain S).isCompact
      ((hfc.prod isCompact_Icc).union (hDc.prod isCompact_singleton)) (hd ?_) fS
      ⟨_, isHomologyFinite_of_contractibleSpace⟩, f1]
    exact union_subset (prod_mono h.frontier_subset (subset_univ _))
      (prod_mono le_rfl (subset_univ _))
  have e4 : eulerCharacteristic (curtain T.curve) = eulerCharacteristic (curtain S.curve) := by
    have hJ : Jordan.IsJordanCurve (frontier D) := by
      rw [← hγ, ← γ.image_frontier, frontier_closedBall _ one_ne_zero]
      exact (Jordan.isJordanCurve_sphere one_pos).image γ
    have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    obtain ⟨f1, f2⟩ := Supplements.MarkedRegion.eulerCharacteristic_jordanCurve hJ
    obtain ⟨f3, f4⟩ := f1.prod_of_contractibleSpace (Y := Icc (0 : ℝ) 1)
    have f5 := f3.of_homeomorph (Homeomorph.Set.prod (frontier D) (Icc (0 : ℝ) 1)).symm
    have f6 : eulerCharacteristic ↥(frontier D ×ˢ Icc (0 : ℝ) 1) = 0 :=
      (eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.prod _ _)).trans (f4.trans f2)
    have f7 : curtain T.curve = curtain S.curve ∪ frontier D ×ˢ Icc (0 : ℝ) 1 := by
      rw [h.curve_eq]
      exact union_prod
    rw [f7, hadd (isCobordism_curtain S).isCompact (hfc.prod isCompact_Icc)
      (hd (prod_mono h.frontier_subset (subset_univ _))) fS ⟨_, f5⟩, f6, add_zero]
  have e5 := hC.eulerCharacteristic_eq hB hB1
  have e6 := hC.reverse.eulerCharacteristic_eq hB hB1
  have e7 : eulerCharacteristic ↥(flip ⁻¹' C) = eulerCharacteristic C :=
    eulerCharacteristic_eq_of_homeomorph (flip.subtype fun _ => Iff.rfl)
  have e8 := eulerCharacteristic_stack hB hB1 h.isCobordism_birth hC.isCobordism
  have e9 : eulerCharacteristic ↥(flip ⁻¹' stack (birthSurface S.curve D) C) =
      eulerCharacteristic ↥(stack (birthSurface S.curve D) C) :=
    eulerCharacteristic_eq_of_homeomorph (flip.subtype fun _ => Iff.rfl)
  have e10 := eulerCharacteristic_stack hB hB1 hF hF.reverse
  -- the components
  have hb : ∀ P ∈ pieces (stack (birthSurface S.curve D) C), ∃ q ∈ border P, 0 < q.2 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨z, hz⟩ := exists_mem_top h hC hw₁ h₁ hw₂ h₂ hp
    exact ⟨_, ⟨hz, fun h' => h'.2.2.false⟩, one_pos⟩
  obtain ⟨m, h3, h4⟩ := exists_ncard_pieces_rim hB hB1 (hF.stack hF.reverse)
    (border_nonempty_stack hF hF.reverse (fun P hP => (hb P hP).imp fun _ h' => h'.1) fun P hP => by
      rw [← flip.image_symm, pieces_image] at hP
      obtain ⟨Q, hQ, rfl⟩ := hP
      obtain ⟨⟨z, t⟩, hq, hq'⟩ := hb Q hQ
      have e : flip.symm (z, t) = (z, 1 - t) := by
        rw [flip.symm_apply_eq, flip_apply, sub_sub_cancel]
      refine ⟨_, ⟨mem_image_of_mem _ hq.1, fun h' => hq.2 ?_⟩, ?_⟩ <;> rw [e] at *
      · exact ⟨h'.1, by linarith [h'.2.2], by linarith [h'.2.1]⟩
      · exact sub_lt_self 1 hq')
  have hd0 : IsDiscs (curtain S.curve) :=
    (homMk_eq_discs hB (isCobordism_curtain S)).1 (id_eq_discs hB hS)
  obtain ⟨m₀, h5, h6⟩ := exists_ncard_pieces_rim hB hB1 (isCobordism_curtain S) fun P hP =>
    border_nonempty_of_homeomorph hB hB1 (isCobordism_curtain S) hP (hd0 P hP).some
  rw [h6.2 hd0] at h5
  exact h4.1 (by omega)

end Cancel

theorem mem_rays_pair {w : ℂ} : w ∈ rays {1, -1} ↔ w.im = 0 := by
  constructor
  · rintro ⟨b, rfl | rfl, h⟩ <;> rw [h] <;> simp
  · intro h
    have h1 := Complex.abs_re_eq_norm.2 h
    rcases le_total 0 w.re with h2 | h2
    · exact ⟨1, by simp, Complex.ext (by simp [← h1, abs_of_nonneg h2]) (by simp [h])⟩
    · exact ⟨-1, by simp, Complex.ext (by simp [← h1, abs_of_nonpos h2]) (by simp [h])⟩

/-- **A circle beside a strand is joined with it by a saddle**, and then there is no handle. -/
theorem AddsDisc.exists_saddle (h : AddsDisc S T D) (hg : IsStrand S g) (hD : D ⊆ g '' ball 0 1) :
    ∃ (S' : DiskCob3 B) (C : Set (ℂ × ℝ)) (k : ℂ ≃ₜ ℂ) (a : ℝ) (w : ℂ) (hC : SaddleAt T S' C k a),
      k '' closedBall 0 1 ⊆ g '' ball 0 1 ∧ ‖w‖ < 1 ∧ k w ∈ S.curve ∧ k (-w) ∈ frontier D ∧
        h.birth ≫ homMk C hC.isCobordism ≫ reverse (homMk C hC.isCobordism) ≫ h.death = 𝟙 S := by
  have hB₀ : ({1, -1} : Set ℂ).Finite := by simp
  have hB₀' : ({1, -1} : Set ℂ) ⊆ sphere 0 1 := by
    rintro _ (rfl | rfl) <;> simp
  obtain ⟨E, ⟨γ, hγ⟩, rfl⟩ : ∃ E, (∃ γ : ℂ ≃ₜ ℂ, γ '' closedBall 0 1 = E) ∧ g '' E = D := by
    obtain ⟨γ, rfl⟩ := h.isDisc
    refine ⟨_, ⟨γ.trans g.symm, rfl⟩, ?_⟩
    rw [← image_comp]
    exact image_congr fun w _ => g.apply_symm_apply (γ w)
  have hE : E ⊆ ball 0 1 := (image_subset_image_iff g.injective).1 hD
  -- the strand in the window
  obtain ⟨S₀, -, hS₀⟩ := exists_plugs_of_radial S hB₀ hB₀' hg.image_subset
    ⟨0, one_pos, fun w _ hw => by rw [hg.mem_iff w (mem_closedBall_zero_iff.2 hw), mem_rays_pair]⟩
  have hS₀c : ∀ w, w ∈ S₀.curve ↔ ‖w‖ ≤ 1 ∧ w.im = 0 := fun w => by
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · have hw1 := S₀.subset_closedBall hw
      refine ⟨mem_closedBall_zero_iff.1 hw1, (hg.mem_iff w hw1).1 (hS₀.mem_iff.2 (.inl ?_))⟩
      rwa [g.symm_apply_apply]
    · rcases hw.1.eq_or_lt with hw1 | hw1
      · rw [S₀.mem_curve_iff_of_norm_eq_one hw1]
        obtain ⟨b, hb, h1⟩ := mem_rays_pair.2 hw.2
        rwa [h1, hw1, Complex.ofReal_one, one_mul]
      · have h1 := hS₀.mem_iff.1 ((hg.mem_iff w (mem_closedBall_zero_iff.2 hw.1)).2 hw.2)
        rw [g.symm_apply_apply] at h1
        exact h1.resolve_right fun h2 => h2.2 (mem_image_of_mem g (mem_ball_zero_iff.2 hw1))
  have hfree : S₀.IsCircleFree := by
    refine ⟨{S₀.curve}, finite_singleton _, pairwiseDisjoint_singleton _ _,
      (sUnion_singleton _).symm, ?_⟩
    rintro _ rfl
    refine ⟨((-1 : ℝ) : ℂ), ((1 : ℝ) : ℂ), ?_, by simp, by simp, fun w hw => ?_⟩
    · convert Jordan.IsArc.of_Icc (γ := ((↑) : ℝ → ℂ)) (show (-1 : ℝ) < 1 by norm_num)
        Complex.continuous_ofReal.continuousOn Complex.ofReal_injective.injOn
      ext w
      rw [hS₀c]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨w.re, abs_le.1 ((Complex.abs_re_le_norm w).trans h1), Complex.ext rfl h2.symm⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨by rw [Complex.norm_real]; exact abs_le.2 ht, Complex.ofReal_im t⟩
    · rcases ((hS₀c w).1 hw).1.eq_or_lt with h1 | h1
      · rcases (S₀.mem_curve_iff_of_norm_eq_one h1).1 hw with rfl | rfl <;> simp
      · exact .inl (mem_ball_zero_iff.2 h1)
  -- the circle in the window
  have hE0 : ∀ z ∈ E, z.im ≠ 0 := fun z hz h1 => by
    refine disjoint_left.1 h.disjoint ?_ (mem_image_of_mem g hz)
    exact (hg.mem_iff z (ball_subset_closedBall (hE hz))).2 h1
  obtain ⟨T₀, h₀⟩ : ∃ T₀, AddsDisc S₀ T₀ E := by
    subst hγ
    exact exists_addsDisc S₀ γ hE (disjoint_left.2 fun z hz hz' => hE0 z hz' ((hS₀c z).1 hz).2)
  have hT₀ : Plugs g (S.curve \ g '' ball 0 1) T₀ T := ⟨hg.image_subset, hS₀.disjoint, by
    rw [h.curve_eq, h₀.curve_eq, image_union, g.image_frontier, ← union_assoc, ← hS₀.curve_eq]⟩
  -- the saddle
  obtain ⟨k, hk, hkc, w, hw, hw1, hw2⟩ := exists_hole ⟨γ, hγ⟩ hE hE0
  obtain ⟨S₀', C, hC⟩ := exists_saddleAt (T := T₀) (a := -1) (by norm_num) hk fun w hw => by
    rw [neg_neg, hkc w hw, h₀.curve_eq, mem_union, hS₀c, and_iff_right]
    exact (mem_ball_zero_iff.1 (hk (mem_image_of_mem k (mem_closedBall_zero_iff.2 hw)))).le
  obtain ⟨S', hS'⟩ := hS₀.exists_plugs S₀'
  have hkw : ‖k w‖ ≤ 1 :=
    (mem_ball_zero_iff.1 (hk (mem_image_of_mem k (mem_closedBall_zero_iff.2 hw.le)))).le
  refine ⟨S', plugSurface g (S.curve \ g '' ball 0 1) C, k.trans g, -1, w, hC.plug hT₀ hS', ?_, hw,
    (hg.mem_iff _ (mem_closedBall_zero_iff.2 hkw)).2 hw1, ?_, ?_⟩
  · rw [image_trans]
    exact image_mono hk
  · rw [← g.image_frontier]
    exact mem_image_of_mem g hw2
  · have key := birth_saddle_saddle_death h₀ hC hB₀
      (fun b hb => mem_sphere_zero_iff_norm.1 (hB₀' hb)) hfree hw.le ((hS₀c _).2 ⟨hkw, hw1⟩)
      ((norm_neg w).trans_le hw.le) hw2
    have := congrArg (DiskCob3.plug hS₀ hS₀) key
    rw [plug_id, plug_comp hS₀ hT₀ hS₀, plug_comp hT₀ hS' hS₀, plug_comp hS' hT₀ hS₀, plug_reverse,
      plug_birth, plug_death, plug_homMk] at this
    exact this

end BarNatan.DiskCob3
