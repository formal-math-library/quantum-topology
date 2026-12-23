/-
Joining a trivial piece to a neighbour across a sphere.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.BallChart
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Capping

/-!
# Merging a trivial piece

Two pieces that face each other across a bicollared sphere, one of them trivial, have together
with the sphere the capping of the other: the trivial piece is shrunk into the ball round the cap
point, and the map of the other piece is kept away from the sphere.

* `KneserMilnor.exists_merge`
-/

open Set Metric Filter Topology TopManifold

noncomputable section

namespace KneserMilnor

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : E3) 1)

private theorem norm_smul_S2 {s : ℝ} (hs : 0 ≤ s) (u : S2) : ‖s • (u : E3)‖ = s := by
  rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_of_nonneg hs]

private theorem smul_S2_inj {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') {u u' : S2}
    (h : s • (u : E3) = s' • (u' : E3)) : s = s' ∧ u = u' := by
  have h1 : s = s' := by
    have := congrArg norm h
    rwa [norm_smul_S2 hs.le, norm_smul_S2 hs'.le] at this
  subst h1
  exact ⟨rfl, Subtype.ext (smul_right_injective E3 hs.ne' h)⟩

/-- The radius given to the level `t` of the collar in the merged chart. -/
private def mergeRadius (t : ℝ) : ℝ :=
  if t ≤ 0 then (2 * (1 - t))⁻¹ else max t ((1 + t) / 2)

private theorem mergeRadius_pos (t : ℝ) : 0 < mergeRadius t := by
  unfold mergeRadius
  split_ifs with h
  · exact inv_pos.2 (by linarith)
  · exact lt_max_of_lt_right (by linarith)

private theorem mergeRadius_of_one_le {t : ℝ} (h : 1 ≤ t) : mergeRadius t = t := by
  rw [mergeRadius, if_neg (by linarith), max_eq_left (by linarith)]

private theorem mergeRadius_of_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    mergeRadius t = (1 + t) / 2 := by
  unfold mergeRadius
  split_ifs with h'
  · rw [le_antisymm h' h.1]; norm_num
  · exact max_eq_right (by linarith [h.2])

private theorem continuous_mergeRadius : Continuous mergeRadius := by
  refine continuous_if_le continuous_id continuous_const ?_ ?_ ?_
  · refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
    have h : t ≤ 0 := ht
    linarith
  · exact Continuous.continuousOn (by fun_prop)
  · intro t ht
    have h : t = 0 := ht
    subst h
    norm_num

private theorem strictMono_mergeRadius : StrictMono mergeRadius := by
  intro a b hab
  unfold mergeRadius
  split_ifs with ha hb hb
  · exact inv_strictAnti₀ (by linarith) (by linarith)
  · refine lt_max_of_lt_right ?_
    have : (2 * (1 - a))⁻¹ ≤ 2⁻¹ := by gcongr; linarith
    linarith
  · linarith
  · exact max_lt (lt_max_of_lt_left hab) (lt_max_of_lt_right (by linarith))

/-- Space shrunk into the ball of radius one half. -/
private def shrink (z : E3) : E3 := (2 * (1 + ‖z‖))⁻¹ • z

private theorem norm_shrink (z : E3) : ‖shrink z‖ = ‖z‖ / (2 * (1 + ‖z‖)) := by
  rw [shrink, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]

private theorem norm_shrink_lt (z : E3) : ‖shrink z‖ < 1 / 2 := by
  rw [norm_shrink, div_lt_iff₀ (by positivity)]
  linarith

private theorem shrink_unshrink {w : E3} (hw : ‖w‖ < 1 / 2) :
    shrink ((2 / (1 - 2 * ‖w‖)) • w) = w := by
  have h : 0 < 1 - 2 * ‖w‖ := by linarith
  rw [shrink, norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
  conv_rhs => rw [← one_smul ℝ w]
  congr 1
  field_simp
  ring

private theorem injective_shrink : Function.Injective shrink := fun z z' h => by
  have hn := congrArg norm h
  rw [norm_shrink, norm_shrink, div_eq_div_iff (by positivity) (by positivity)] at hn
  have hzz : ‖z‖ = ‖z'‖ := by linarith
  rw [shrink, shrink, hzz] at h
  exact smul_right_injective E3 (inv_ne_zero (by positivity)) h

private theorem isOpenEmbedding_shrink : IsOpenEmbedding shrink := by
  refine .of_continuous_injective_isOpenMap ?_ injective_shrink fun U hU => ?_
  · exact ((continuous_const.mul (continuous_const.add continuous_norm)).inv₀
      fun z => ne_of_gt (show (0 : ℝ) < 2 * (1 + ‖z‖) by positivity)).smul continuous_id
  · have : shrink '' U = ball 0 (1 / 2) ∩ (fun w : E3 => (2 / (1 - 2 * ‖w‖)) • w) ⁻¹' U := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨mem_ball_zero_iff.2 (norm_shrink_lt z), ?_⟩
        rw [mem_preimage, injective_shrink (shrink_unshrink (norm_shrink_lt z))]
        exact hz
      · rintro ⟨hw, hwU⟩
        exact ⟨_, hwU, shrink_unshrink (mem_ball_zero_iff.1 hw)⟩
    rw [this]
    refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_ball hU
    refine (continuousOn_const.div (continuous_const.sub (continuous_const.mul continuous_norm)).continuousOn fun w hw h => ?_).smul continuousOn_id
    have := mem_ball_zero_iff.1 hw
    simp only [Pi.sub_apply, Pi.mul_apply] at h
    linarith

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem exists_pieceEnd [T2Space X] [CompactSpace Y] (hY : IsTopologicalManifold 3 Y)
    {P : Set X} {e : X → Y} (he : IsPuncturing P e) {c : S2 × ℝ → X} (hc : IsOpenEmbedding c)
    (hcP : ∀ u t, 0 < t → c (u, t) ∈ P) (hS : Disjoint P (range fun u => c (u, 0))) :
    ∃ p ∉ e '' P, ∃ i : E3 → Y, IsOpenEmbedding i ∧ i 0 = p ∧
      ∀ (u : S2) (t : ℝ), 0 < t → i (t • (u : E3)) = e (c (u, t)) := by
  let f : (univ ×ˢ Ioi (0 : ℝ) : Set (S2 × ℝ)) → P := fun q => ⟨c q.1, hcP _ _ q.2.2⟩
  have hf : IsOpenEmbedding f := by
    have h := hc.comp (isOpen_univ.prod (isOpen_Ioi (a := (0 : ℝ)))).isOpenEmbedding_subtypeVal
    refine ⟨(h.isEmbedding.codRestrict P fun q => hcP _ _ q.2.2 :), ?_⟩
    rw [show range f = (Subtype.val : P → X) ⁻¹' range (c ∘ Subtype.val) from ?_]
    · exact h.isOpen_range.preimage continuous_subtype_val
    ext x
    exact ⟨fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩, fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩
  have hcl : closure ((fun q => e (c q)) '' univ ×ˢ Ioc 0 1) ⊆
      (fun q => e (c q)) '' univ ×ˢ Ioc 0 1 ∪ (e '' P)ᶜ := by
    intro y hy
    by_cases hyP : y ∈ e '' P
    swap
    · exact .inr hyP
    obtain ⟨x, hx, rfl⟩ := hyP
    have hx' : (⟨x, hx⟩ : P) ∈ closure (Subtype.val ⁻¹' (c '' univ ×ˢ Ioc 0 1)) := by
      rw [he.1.isInducing.closure_eq_preimage_closure_image, mem_preimage, domRestrict_eq,
        image_comp, Subtype.image_preimage_coe, inter_eq_right.2
          (image_subset_iff.2 fun q hq => hcP _ _ hq.2.1), ← image_comp]
      exact hy
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, Subtype.image_preimage_coe,
      mem_preimage] at hx'
    obtain ⟨⟨u, t⟩, ⟨-, ht⟩, htx⟩ : x ∈ c '' univ ×ˢ Icc 0 1 :=
      closure_minimal (inter_subset_right.trans (image_mono
        (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)))
        ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed hx'
    exact .inl ⟨(u, t), ⟨trivial, lt_of_le_of_ne ht.1 fun h => disjoint_left.1 hS hx
      ⟨u, by rw [h]; exact htx⟩, ht.2⟩, congrArg e htx⟩
  exact exists_endChart hY (ψ := fun q => e (c q)) (he.1.comp hf) he.2 (disjoint_left.2 fun y ⟨q, hq, hqy⟩ hy =>
    hy ⟨c q, hcP _ _ hq.2, hqy⟩) hcl

/-- A trivial piece joined to a piece across a sphere has the capping of that piece. -/
theorem exists_merge [T2Space X] [CompactSpace Y] (hY : IsTopologicalManifold 3 Y)
    {P Q : Set X} (hPo : IsOpen P) (hQo : IsOpen Q) (hPQ : Disjoint P Q) {e : X → Y}
    (he : IsPuncturing P e) (hQ : IsTrivialPiece Q) {c : S2 × ℝ → X} (hc : IsOpenEmbedding c)
    (hcP : ∀ u t, 0 < t → c (u, t) ∈ P) (hcQ : ∀ u t, t < 0 → c (u, t) ∈ Q)
    (hSP : Disjoint P (range fun u => c (u, 0))) (hSQ : Disjoint Q (range fun u => c (u, 0))) :
    ∃ e' : X → Y, IsPuncturing (P ∪ Q ∪ range c) e' ∧
      ∃ V ⊆ P, IsOpen V ∧ V.Nonempty ∧ EqOn e' e V := by
  classical
  have := hY.t2Space
  obtain ⟨u₀⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨p, hpZ, ip, hip, hip0, hipc⟩ := exists_pieceEnd hY he hc hcP hSP
  obtain ⟨eQ, heQ⟩ := hQ
  let r : S2 × ℝ ≃ₜ S2 × ℝ := (Homeomorph.refl S2).prodCongr (Homeomorph.neg ℝ)
  obtain ⟨q, hqZ, iq, hiq, hiq0, hiqc⟩ := exists_pieceEnd
    (Y := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) .of_chartedSpace_euclideanSpace heQ
    (hc.comp r.isOpenEmbedding) (fun u t ht => hcQ u (-t) (neg_neg_of_pos ht)) (by simpa [r] using hSQ)
  obtain ⟨Θ, hΘs, hΘt, hΘi⟩ := exists_sphere_homeomorph_inversion hiq
  have hJsrc : ∀ x ∈ Q, eQ x ∈ Θ.source := fun x hx => by
    rw [hΘs]
    exact fun h => hqZ ⟨x, hx, h.trans hiq0⟩
  have hJc : ∀ u t, t ∈ Ioo (-1 : ℝ) 0 → Θ (eQ (c (u, t))) = (-t)⁻¹ • (u : E3) := by
    intro u t ht
    have ht' : 0 < -t := neg_pos.2 ht.2
    have h := hiqc u (-t) ht'
    rw [show (c ∘ r) (u, -t) = c (u, t) from congrArg c (Prod.ext rfl (neg_neg t))] at h
    rw [← h, hΘi _ (fun h0 => ht'.ne' (by simpa [h0] using (norm_smul_S2 ht'.le u).symm))
      (by rw [norm_smul_S2 ht'.le]; linarith [ht.1])]
    rw [EuclideanGeometry.inversion, dist_zero_right, norm_smul_S2 ht'.le, vsub_eq_sub,
      vadd_eq_add, sub_zero, add_zero, smul_smul]
    congr 1
    field_simp
  let C := hc.toOpenPartialHomeomorph c
  have hCc : ∀ q, C.symm (c q) = q := fun q => hc.toOpenPartialHomeomorph_left_inv c
  let G : S2 × ℝ → E3 := fun q => mergeRadius q.2 • (q.1 : E3)
  let A : X → Y := fun x => ip (shrink (Θ (eQ x)))
  let B : X → Y := fun x => ip (G (C.symm x))
  let e' : X → Y := fun x => if x ∈ Q then A x else if x ∈ c '' univ ×ˢ Icc 0 1 then B x else e x
  have hA : ∀ x ∈ Q, e' x = A x := fun x hx => if_pos hx
  have hB : ∀ u t, -1 < t → e' (c (u, t)) = B (c (u, t)) := by
    intro u t ht
    rcases lt_or_ge t 0 with h | h
    · rw [hA _ (hcQ u t h)]
      show ip (shrink (Θ (eQ (c (u, t))))) = ip (G (C.symm (c (u, t))))
      have ht' : 0 < -t := neg_pos.2 h
      rw [hJc u t ⟨ht, h⟩, hCc, shrink, norm_smul_S2 (by positivity), smul_smul]
      congr 2
      simp only [mergeRadius, if_pos h.le]
      rw [← mul_inv]
      congr 1
      rw [mul_assoc, add_mul, one_mul, inv_mul_cancel₀ ht'.ne']
      ring
    · have hnQ : c (u, t) ∉ Q := fun hx => by
        rcases h.lt_or_eq with h' | h'
        · exact disjoint_left.1 hPQ (hcP u t h') hx
        · exact disjoint_left.1 hSQ hx ⟨u, by rw [h']⟩
      by_cases hs : c (u, t) ∈ c '' univ ×ˢ Icc 0 1
      · simp only [e', if_neg hnQ, if_pos hs]
      · have ht1 : 1 < t := not_le.1 fun h' => hs ⟨(u, t), ⟨trivial, h, h'⟩, rfl⟩
        simp only [e', if_neg hnQ, if_neg hs, B, G, hCc, mergeRadius_of_one_le ht1.le]
        exact (hipc u t (by linarith)).symm
  have hrest : ∀ x ∈ P, x ∉ c '' univ ×ˢ Icc 0 1 → e' x = e x := fun x hx hs => by
    simp only [e', if_neg (disjoint_left.1 hPQ hx), if_neg hs]
  set W := P ∪ Q ∪ range c
  have hcov : ∀ x ∈ W, x ∈ Q ∨ (∃ u t, t ∈ Icc (0 : ℝ) 1 ∧ c (u, t) = x) ∨
      x ∈ P ∧ x ∉ c '' univ ×ˢ Icc 0 1 := by
    intro x hx
    by_cases hs : x ∈ c '' univ ×ˢ Icc 0 1
    · obtain ⟨⟨u, t⟩, ⟨-, ht⟩, h⟩ := hs
      exact .inr (.inl ⟨u, t, ht, h⟩)
    rcases hx with (hx | hx) | ⟨⟨u, t⟩, rfl⟩
    · exact .inr (.inr ⟨hx, hs⟩)
    · exact .inl hx
    · rcases lt_trichotomy t 0 with h | rfl | h
      · exact .inl (hcQ u t h)
      · exact absurd ⟨(u, 0), ⟨trivial, by simp⟩, rfl⟩ hs
      · exact .inr (.inr ⟨hcP u t h, hs⟩)
  have hWo : IsOpen W := (hPo.union hQo).union hc.isOpen_range
  -- the values on the three parts
  have hvQ : ∀ x ∈ Q, ∃ w, ‖w‖ < 1 / 2 ∧ e' x = ip w := fun x hx =>
    ⟨_, norm_shrink_lt _, hA x hx⟩
  have hvS : ∀ u t, t ∈ Icc (0 : ℝ) 1 → e' (c (u, t)) = ip (mergeRadius t • (u : E3)) :=
    fun u t ht => (hB u t (by linarith [ht.1])).trans (by simp only [B, G, hCc])
  have hvP : ∀ x ∈ P, x ∉ c '' univ ×ˢ Icc 0 1 → ∀ w : E3, ‖w‖ ≤ 1 → e x ≠ ip w := by
    intro x hx hs w hw h
    rcases eq_or_ne w 0 with rfl | hw0
    · exact hpZ ⟨x, hx, h.trans hip0⟩
    · set u : S2 := ⟨‖w‖⁻¹ • w, by simp [norm_smul, norm_ne_zero_iff.2 hw0]⟩
      have hw1 : ‖w‖ • (u : E3) = w := smul_inv_smul₀ (norm_ne_zero_iff.2 hw0) w
      have hpos := norm_pos_iff.2 hw0
      rw [← hw1, hipc u _ hpos] at h
      exact hs ⟨(u, ‖w‖), ⟨trivial, hpos.le, hw⟩, (he.injOn hx (hcP _ _ hpos) h).symm⟩
  have hle1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ mergeRadius t ∧ mergeRadius t ≤ 1 := fun t ht => by
    rw [mergeRadius_of_mem ht]
    constructor <;> linarith [ht.1, ht.2]
  have hinj : InjOn e' W := by
    intro x hx y hy h
    rcases hcov x hx with hxQ | ⟨u, t, ht, rfl⟩ | ⟨hxP, hxs⟩ <;>
      rcases hcov y hy with hyQ | ⟨v, s, hs, rfl⟩ | ⟨hyP, hys⟩
    · rw [hA x hxQ, hA y hyQ] at h
      exact heQ.injOn hxQ hyQ (Θ.injOn (hJsrc x hxQ) (hJsrc y hyQ)
        (injective_shrink (hip.injective h)))
    · obtain ⟨w, hw, he1⟩ := hvQ x hxQ
      rw [he1, hvS v s hs] at h
      rw [hip.injective h, norm_smul_S2 (mergeRadius_pos s).le] at hw
      linarith [(hle1 s hs).1]
    · obtain ⟨w, hw, he1⟩ := hvQ x hxQ
      rw [he1, hrest y hyP hys] at h
      exact absurd h.symm (hvP y hyP hys w (by linarith))
    · obtain ⟨w, hw, he1⟩ := hvQ y hyQ
      rw [he1, hvS u t ht] at h
      rw [← hip.injective h, norm_smul_S2 (mergeRadius_pos t).le] at hw
      linarith [(hle1 t ht).1]
    · rw [hvS u t ht, hvS v s hs] at h
      obtain ⟨h1, rfl⟩ := smul_S2_inj (mergeRadius_pos t) (mergeRadius_pos s) (hip.injective h)
      rw [strictMono_mergeRadius.injective h1]
    · rw [hvS u t ht, hrest y hyP hys] at h
      refine absurd h.symm (hvP y hyP hys _ ?_)
      rw [norm_smul_S2 (mergeRadius_pos t).le]
      exact (hle1 t ht).2
    · obtain ⟨w, hw, he1⟩ := hvQ y hyQ
      rw [he1, hrest x hxP hxs] at h
      exact absurd h (hvP x hxP hxs w (by linarith))
    · rw [hvS v s hs, hrest x hxP hxs] at h
      refine absurd h (hvP x hxP hxs _ ?_)
      rw [norm_smul_S2 (mergeRadius_pos s).le]
      exact (hle1 s hs).2
    · rw [hrest x hxP hxs, hrest y hyP hys] at h
      exact he.injOn hxP hyP h
  have hGc : Continuous G := (continuous_mergeRadius.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)
  have hGi : Function.Injective G := fun a b h => by
    obtain ⟨h1, h2⟩ := smul_S2_inj (mergeRadius_pos _) (mergeRadius_pos _) h
    exact Prod.ext h2 (strictMono_mergeRadius.injective h1)
  have hGo : IsOpenMap G := fun U hU => by
    have hP := Schoenflies.isOpenEmbedding_exp_smul (E := E3)
    have : Nonempty (S2 × ℝ) := ⟨(u₀, 0)⟩
    let R := hP.toOpenPartialHomeomorph _
    rw [show G '' U = (fun z => G (R.symm z)) '' (R '' U) from by
      rw [image_image]; exact image_congr fun q _ => by simp only [R,
        IsOpenEmbedding.toOpenPartialHomeomorph_apply,
        IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]]
    refine Brouwer.isOpen_image_of_injOn (hP.isOpenMap U hU) (hGc.comp_continuousOn
      (R.continuousOn_symm.mono ?_)) fun a ha b hb h => R.symm.injOn ?_ ?_ (hGi h)
    · exact image_subset_iff.2 fun q _ => R.map_source (mem_univ q)
    · obtain ⟨q, -, rfl⟩ := ha; exact R.map_source (mem_univ q)
    · obtain ⟨q, -, rfl⟩ := hb; exact R.map_source (mem_univ q)
  set T := c '' (univ : Set S2) ×ˢ Ioi (-1)
  set R' := P \ c '' (univ : Set S2) ×ˢ Icc 0 1
  have hTo : IsOpen T := hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)
  have hR'o : IsOpen R' :=
    hPo.sdiff ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  have hCT : ∀ x ∈ T, x ∈ C.target := fun x hx => by
    simpa [C] using (image_subset_range c _ hx : x ∈ range c)
  have hTB : EqOn e' B T := by rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩; exact hB u t ht
  have hparts : ∀ x ∈ W, x ∈ Q ∨ x ∈ T ∨ x ∈ R' := fun x hx => by
    rcases hcov x hx with h | ⟨u, t, ht, rfl⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨(u, t), ⟨trivial, mem_Ioi.2 (by linarith [ht.1])⟩, rfl⟩)
    · exact .inr (.inr h)
  have hJ : ContinuousOn A Q := hip.continuous.comp_continuousOn
    (isOpenEmbedding_shrink.continuous.comp_continuousOn
      (Θ.continuousOn.comp heQ.continuousOn hJsrc))
  have hcont : ContinuousOn e' W := by
    intro x hx
    rcases hparts x hx with h | h | h
    · exact ((hJ.congr fun y hy => hA y hy).continuousAt (hQo.mem_nhds h)).continuousWithinAt
    · exact (((hip.continuous.comp hGc).comp_continuousOn
        (C.continuousOn_symm.mono hCT) |>.congr hTB).continuousAt
          (hTo.mem_nhds h)).continuousWithinAt
    · exact (((he.continuousOn.mono sdiff_subset).congr fun y hy => hrest y hy.1 hy.2).continuousAt
        (hR'o.mem_nhds h)).continuousWithinAt
  have hopen : ∀ V ⊆ W, IsOpen V → IsOpen (e' '' V) := by
    intro V hVW hV
    have hV3 : e' '' V = A '' (V ∩ Q) ∪ B '' (V ∩ T) ∪ e '' (V ∩ R') := by
      rw [← image_congr fun x (hx : x ∈ V ∩ Q) => hA x hx.2,
        ← image_congr fun x (hx : x ∈ V ∩ T) => hTB hx.2,
        ← image_congr fun x (hx : x ∈ V ∩ R') => hrest x hx.2.1 hx.2.2, ← image_union,
        ← image_union, ← inter_union_distrib_left, ← inter_union_distrib_left]
      congr 1
      refine (inter_eq_left.2 fun x hx => ?_).symm
      rcases hparts x (hVW hx) with h | h | h
      exacts [.inl (.inl h), .inl (.inr h), .inr h]
    rw [hV3]
    refine ((?_ : IsOpen _).union ?_).union
      (he.isOpen_image (fun x hx => hx.2.1) (hV.inter hR'o))
    · rw [show A '' (V ∩ Q) = ip '' (shrink '' (Θ '' (eQ '' (V ∩ Q)))) by simp [image_image, A]]
      exact hip.isOpenMap _ (isOpenEmbedding_shrink.isOpenMap _ (Θ.isOpen_image_of_subset_source
        (heQ.isOpen_image inter_subset_right (hV.inter hQo))
        (image_subset_iff.2 fun x hx => hJsrc x hx.2)))
    · rw [show B '' (V ∩ T) = ip '' (G '' (C.symm '' (V ∩ T))) by simp [image_image, B]]
      exact hip.isOpenMap _ (hGo _ (C.isOpen_image_symm_of_subset_target (hV.inter hTo)
        fun x hx => hCT x hx.2))
  refine ⟨e', ⟨.of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.1 hcont)
    (injOn_iff_injective.1 hinj) fun V hV => ?_, ?_⟩, R', sdiff_subset, hR'o,
    ⟨c (u₀, 2), hcP _ _ two_pos, fun ⟨q, hq, hqc⟩ => ?_⟩, fun x hx => hrest x hx.1 hx.2⟩
  · rw [domRestrict_eq, image_comp]
    exact hopen _ (fun x ⟨z, _, hz⟩ => hz ▸ z.2) (hWo.isOpenMap_subtype_val V hV)
  · refine (he.2.union ((heQ.2.image Θ).image fun z => ip (shrink z))).subset fun y hy => ?_
    by_contra h
    rw [mem_union, not_or, notMem_compl_iff] at h
    obtain ⟨⟨x, hx, rfl⟩, hQZ⟩ := h
    apply hy
    by_cases hs : x ∈ c '' univ ×ˢ Icc 0 1
    swap
    · exact ⟨x, .inl (.inl hx), hrest x hx hs⟩
    obtain ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩ := hs
    have ht0 : 0 < t := ht.1.lt_of_ne fun h => disjoint_left.1 hSP hx ⟨u, by rw [h]⟩
    rw [← hipc u t ht0] at hQZ ⊢
    rcases le_or_gt (1 / 2) t with h2 | h2
    · refine ⟨c (u, 2 * t - 1), .inr ⟨_, rfl⟩, ?_⟩
      have h1 : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      rw [hvS u _ h1, mergeRadius_of_mem h1]
      ring_nf
    · set z := (2 / (1 - 2 * ‖t • (u : E3)‖)) • (t • (u : E3))
      have hz : shrink z = t • (u : E3) :=
        shrink_unshrink (by rwa [norm_smul_S2 ht0.le])
      obtain ⟨w, hw, hwz⟩ : z ∈ Θ '' Θ.source := by
        rw [show (Θ : _ → E3) '' Θ.source = Θ.target from Θ.toPartialEquiv.image_source_eq_target,
          hΘt]
        trivial
      by_cases hwZ : w ∈ eQ '' Q
      · obtain ⟨x', hx', rfl⟩ := hwZ
        refine ⟨x', .inl (.inr hx'), ?_⟩
        rw [hA x' hx']
        simp only [A, hwz, hz]
      · exact absurd ⟨z, ⟨w, hwZ, hwz⟩, congrArg ip hz⟩ hQZ
  · have := hc.injective hqc
    rw [this] at hq
    norm_num at hq

end KneserMilnor
