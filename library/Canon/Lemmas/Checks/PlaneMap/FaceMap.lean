import Canon.Lemmas.Checks.PlaneMap.Slit

/-!
# The faces of a drawing as images of the disc

A face of a drawing of a connected graph is the image of the open unit disc under a map of the
closed disc that follows the boundary walk of the face along the unit circle, at constant speed.
A new edge across a face cuts such a face in two, and a new edge with one end in the face slits it.

## Main definitions and results

* `Checks.PlaneMap.IsFaceMap`: the maps of the disc that belong to a boundary walk.
* `Checks.PlaneMap.IsFaceMap.exists_chord`: a new edge between two corners of a face.
* `Checks.PlaneMap.IsFaceMap.exists_slit`: a new edge from a corner of a face into the face.
-/

open Set Metric Topology Jordan

namespace Checks.PlaneMap

variable {D : Type*} {γ : D → ℝ → ℂ}

/-- The map `F` of the closed unit disc has the boundary walk `w`, a list of edges with a direction:
it is injective on the open disc, whose image does not meet the image of the circle, and follows the
edges of `w` one after the other along the unit circle, beginning at the point `1`.  The edge `d` is
the curve `γ d` on the interval from `0` to `1`. -/
structure IsFaceMap (γ : D → ℝ → ℂ) (w : List D) (F : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn F (closedBall 0 1)
  injOn : InjOn F (ball 0 1)
  disjoint : Disjoint (F '' ball 0 1) (F '' sphere 0 1)
  apply_turn : ∀ i (hi : i < w.length), ∀ t ∈ Icc (0 : ℝ) 1,
    F (turn ((i + t) / w.length)) = γ w[i] t

namespace IsFaceMap

variable {u v w : List D} {F : ℂ → ℂ}

/-- A face map after a map of the disc that embeds the open disc. -/
theorem comp (hF : IsFaceMap γ w F) {H : ℂ → ℂ} (hH : ContinuousOn H (closedBall 0 1))
    (hinj : InjOn H (ball 0 1)) (hball : MapsTo H (ball 0 1) (ball 0 1))
    (hdisj : Disjoint (H '' ball 0 1) (H '' sphere 0 1)) {w' : List D}
    (hw' : ∀ i (hi : i < w'.length), ∀ t ∈ Icc (0 : ℝ) 1,
      F (H (turn ((i + t) / w'.length))) = γ w'[i] t) : IsFaceMap γ w' (F ∘ H) := by
  have hcl : MapsTo H (closedBall 0 1) (closedBall 0 1) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hH ⊢
    exact hball.closure_of_continuousOn hH
  refine ⟨hF.continuousOn.comp hH hcl, hF.injOn.comp hinj hball, ?_, hw'⟩
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
  rcases (mem_closedBall_zero_iff.1 (hcl (sphere_subset_closedBall hz'))).lt_or_eq with h1 | h1
  · have h2 := hF.injOn (mem_ball_zero_iff.2 h1) (hball hz) h
    exact hdisj.le_bot ⟨mem_image_of_mem H hz, h2 ▸ mem_image_of_mem H hz'⟩
  · have h2 : F (H z') = F (H z) := h
    exact hF.disjoint.le_bot ⟨mem_image_of_mem F (hball hz), h2 ▸
      mem_image_of_mem F (mem_sphere_zero_iff_norm.2 h1)⟩

/-- The boundary walk of a face may begin at any of its corners. -/
theorem exists_append_comm (hF : IsFaceMap γ (u ++ v) F) :
    ∃ F', IsFaceMap γ (v ++ u) F' ∧ F' '' ball 0 1 = F '' ball 0 1 := by
  set r : ℝ := u.length / (u ++ v).length with hr
  have hnorm : ∀ z, ‖turn r * z‖ = ‖z‖ := fun z => by rw [norm_mul, norm_turn, one_mul]
  have hne : turn r ≠ 0 := fun h => by
    have h1 := norm_turn r
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have himg : (fun z => turn r * z) '' ball 0 1 = ball 0 1 := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [mem_ball_zero_iff, hnorm, ← mem_ball_zero_iff]
    · intro hw
      refine ⟨(turn r)⁻¹ * w, ?_, mul_inv_cancel_left₀ hne w⟩
      rwa [mem_ball_zero_iff, norm_mul, norm_inv, norm_turn, inv_one, one_mul,
        ← mem_ball_zero_iff]
  refine ⟨F ∘ fun z => turn r * z, hF.comp (by fun_prop)
    (fun z _ z' _ h => mul_left_cancel₀ hne h)
    (fun z hz => by rwa [mem_ball_zero_iff, hnorm, ← mem_ball_zero_iff]) ?_ fun i hi t ht => ?_,
    by rw [image_comp, himg]⟩
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
    have h1 := congrArg norm h
    simp only [hnorm] at h1
    rw [mem_sphere_zero_iff_norm.1 hz'] at h1
    exact (mem_ball_zero_iff.1 hz).ne h1.symm
  · have hn : 0 < ((u ++ v).length : ℝ) := by
      rw [List.length_append] at hi ⊢
      exact_mod_cast (Nat.zero_le i).trans_lt (by omega)
    have hlen : (v ++ u).length = (u ++ v).length := by simp [add_comm]
    rw [hlen, ← turn_add, hr, ← add_div]
    rcases lt_or_ge i v.length with h | h
    · have h2 := hF.apply_turn (u.length + i) (by simpa using h) t ht
      rw [List.getElem_append_right (by omega)] at h2
      rw [List.getElem_append_left h, ← add_assoc]
      push_cast at h2
      simpa using h2
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have hj : j < u.length := by
        rw [List.length_append] at hi
        omega
      have h2 := hF.apply_turn j (by simp; omega) t ht
      rw [List.getElem_append_left hj] at h2
      rw [List.getElem_append_right h]
      have h3 : ((u.length : ℝ) + ((v.length + j : ℕ) + t)) / (u ++ v).length =
          (j + t) / (u ++ v).length + 1 := by
        rw [div_add_one hn.ne']
        congr 1
        push_cast [List.length_append]
        ring
      rw [h3, turn_add_one, h2]
      simp

/-- A new edge across a face, between two of its corners, cuts the face in two. -/
theorem exists_chord (hF : IsFaceMap γ (u ++ v) F) (hu : u ≠ []) (hv : v ≠ []) {c : ℝ → ℂ}
    (hc : ContinuousOn c (Icc 0 1)) (hinj : InjOn c (Icc 0 1))
    (h0 : c 0 = turn (u.length / (u ++ v).length)) (h1 : c 1 = 1)
    (hball : ∀ t ∈ Ioo (0 : ℝ) 1, c t ∈ ball (0 : ℂ) 1) {a b : D}
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, γ b t = F (c t))
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, γ a t = F (c (1 - t))) :
    ∃ F₁ F₂, IsFaceMap γ (u ++ [b]) F₁ ∧ IsFaceMap γ (v ++ [a]) F₂ ∧
      Disjoint (F₁ '' ball 0 1) (F₂ '' ball 0 1) ∧
      F '' ball 0 1 = F₁ '' ball 0 1 ∪ F₂ '' ball 0 1 ∪ F '' (c '' Ioo 0 1) := by
  have hk : 0 < (u.length : ℝ) := by exact_mod_cast List.length_pos_iff.2 hu
  have hl : 0 < (v.length : ℝ) := by exact_mod_cast List.length_pos_iff.2 hv
  have hn : ((u ++ v).length : ℝ) = u.length + v.length := by simp
  have hn0 : 0 < (u.length : ℝ) + v.length := by linarith
  rw [hn] at h0
  set r : ℝ := u.length / (u.length + v.length) with hr
  have hr1 : r + v.length / (u.length + v.length) = 1 := by
    rw [hr, ← add_div, div_self hn0.ne']
  have hr0 : 0 < r := by positivity
  have hr2 : r < 1 := by
    have h2 : 0 < (v.length : ℝ) / (u.length + v.length) := by positivity
    linarith
  have hcut := isCut_chord hr0 hr2 hc hinj h0 h1 hball
  have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have himgc : (fun t => c (1 - t)) '' Icc 0 1 = c '' Icc 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨1 - t, hm ht, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨1 - t, hm ht, by simp only [sub_sub_cancel]⟩
  obtain ⟨H₁, hH₁, hinj₁, himg₁, h₁u, h₁b⟩ := exists_chord_map (a := 0) hk
    (n := u.length + v.length) (by linarith) hc hinj (by rw [h0, zero_add]) (by rw [h1, turn_zero])
    hball
  obtain ⟨H₂, hH₂, hinj₂, himg₂, h₂v, h₂a⟩ := exists_chord_map (a := r) hl
    (n := u.length + v.length) (by linarith) (c := fun t => c (1 - t)) (hc.comp (by fun_prop) hm)
    (fun s hs t ht h => by linarith [hinj (hm hs) (hm ht) h]) (by rw [hr1, sub_zero, h1, turn_one])
    (by rw [sub_self, h0]) fun t ht => hball _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [zero_add] at himg₁
  rw [hr1, himgc] at himg₂
  have hdisj : ∀ H : ℂ → ℂ, InjOn H (closedBall 0 1) →
      Disjoint (H '' ball 0 1) (H '' sphere 0 1) := by
    intro H hH
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
    have h2 := hH (sphere_subset_closedBall hz') (ball_subset_closedBall hz) h
    rw [h2, mem_sphere_zero_iff_norm] at hz'
    exact (mem_ball_zero_iff.1 hz).ne hz'
  have hin : inside (sphere (0 : ℂ) 1) = ball 0 1 := inside_sphere one_pos
  refine ⟨F ∘ H₁, F ∘ H₂, hF.comp hH₁ (hinj₁.mono ball_subset_closedBall) ?_ (hdisj H₁ hinj₁) ?_,
    hF.comp hH₂ (hinj₂.mono ball_subset_closedBall) ?_ (hdisj H₂ hinj₂) ?_, ?_, ?_⟩
  · intro z hz
    exact hin ▸ hcut.inside_left_subset (himg₁ ▸ mem_image_of_mem H₁ hz)
  · intro i hi t ht
    rw [List.length_append, List.length_singleton] at hi ⊢
    push_cast
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · have hi' : ((i : ℝ) + t) ≤ u.length := by
        have h2 : (i : ℝ) + 1 ≤ u.length := by exact_mod_cast h
        linarith [ht.2]
      have h2 := hF.apply_turn i (by simp; omega) t ht
      rw [List.getElem_append_left h, hn] at h2
      rw [h₁u _ ⟨by linarith [ht.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)], hi'⟩, zero_add, h2,
        List.getElem_append_left h]
    · rw [h₁b t ht, ← hb t ht]
      simp
  · intro z hz
    exact hin ▸ hcut.inside_right_subset (himg₂ ▸ mem_image_of_mem H₂ hz)
  · intro i hi t ht
    rw [List.length_append, List.length_singleton] at hi ⊢
    push_cast
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · have hi' : ((i : ℝ) + t) ≤ v.length := by
        have h2 : (i : ℝ) + 1 ≤ v.length := by exact_mod_cast h
        linarith [ht.2]
      have h2 := hF.apply_turn (u.length + i) (by simpa using h) t ht
      rw [List.getElem_append_right (by omega), hn] at h2
      rw [h₂v _ ⟨by linarith [ht.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)], hi'⟩,
        List.getElem_append_left h, hr, ← add_div, ← add_assoc]
      push_cast at h2
      simpa using h2
    · rw [h₂a t ht, ← ha t ht]
      simp
  · rw [image_comp, image_comp, himg₁, himg₂, disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
    have h2 := hF.injOn (hin ▸ hcut.inside_right_subset hz') (hin ▸ hcut.inside_left_subset hz) h
    exact hcut.disjoint_inside.le_bot ⟨hz, h2 ▸ hz'⟩
  · have hL : c '' Icc 0 1 \ {1, turn r} = c '' Ioo 0 1 := by
      ext z
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hz⟩
        refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
        · rintro rfl
          exact hz (Or.inr h0)
        · rintro rfl
          exact hz (Or.inl h1)
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, ?_⟩
        have h2 := mem_ball_zero_iff.1 (hball t ht)
        rintro (h | h)
        · rw [h, norm_one] at h2
          exact lt_irrefl _ h2
        · rw [h, norm_turn] at h2
          exact lt_irrefl _ h2
    rw [image_comp, image_comp, himg₁, himg₂, ← image_union, ← image_union, ← hL, ← hcut.inside_eq,
      hin]

/-- A new edge from a corner of a face into the face slits it. -/
theorem exists_slit (hF : IsFaceMap γ w F) (hw : w ≠ []) {c : ℝ → ℂ}
    (hc : ContinuousOn c (Icc 0 1)) (hinj : InjOn c (Icc 0 1)) (h0 : c 0 = 1)
    (hball : ∀ t ∈ Ioc (0 : ℝ) 1, c t ∈ ball (0 : ℂ) 1) {a b : D}
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, γ a t = F (c t))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, γ b t = F (c (1 - t))) :
    ∃ F', IsFaceMap γ (w ++ [a, b]) F' ∧
      F' '' ball 0 1 = F '' (ball 0 1 \ c '' Icc 0 1) := by
  have hn : 0 < (w.length : ℝ) := by exact_mod_cast List.length_pos_iff.2 hw
  have hn2 : 0 < (w.length : ℝ) + 2 := by linarith
  obtain ⟨H, hH, hHinj, himg, h1, h2, h3⟩ := exists_slit_map hn hc hinj h0 hball
  have hHball : MapsTo H (ball 0 1) (ball 0 1) := fun z hz => by
    have h := mem_image_of_mem H hz
    rw [himg] at h
    exact h.1
  refine ⟨F ∘ H, hF.comp hH hHinj hHball ?_
    fun i hi t ht => ?_, by rw [image_comp, himg]⟩
  · rw [himg, disjoint_left]
    rintro _ ⟨hz, hz'⟩ ⟨z', hz'', rfl⟩
    obtain ⟨s, hs, rfl⟩ := exists_turn_eq 0 hz''
    rw [zero_add] at hs
    have hs' : s = s * (w.length + 2) / (w.length + 2) := (mul_div_cancel_right₀ s hn2.ne').symm
    have hs0 : 0 ≤ s * ((w.length : ℝ) + 2) := mul_nonneg hs.1 hn2.le
    have hs1 : s * ((w.length : ℝ) + 2) < w.length + 2 := by nlinarith [hs.2]
    set x := s * ((w.length : ℝ) + 2) with hx
    rcases le_or_gt x w.length with h4 | h4
    · rw [hs', h1 x ⟨hs0, h4⟩, mem_ball_zero_iff, norm_turn] at hz
      exact lt_irrefl _ hz
    rcases le_or_gt x (w.length + 1) with h5 | h5
    · refine hz' ⟨x - w.length, ⟨by linarith, by linarith⟩, ?_⟩
      rw [← h2 _ ⟨by linarith, by linarith⟩, add_sub_cancel, ← hs']
    · refine hz' ⟨1 - (x - (w.length + 1)), ⟨by linarith, by linarith⟩, ?_⟩
      rw [← h3 _ ⟨by linarith, by linarith⟩, add_sub_cancel, ← hs']
  · have hlen : (w ++ [a, b]).length = w.length + 2 := by simp
    rw [hlen] at hi ⊢
    push_cast
    rcases lt_or_ge i w.length with h | h
    · have hi' : ((i : ℝ) + t) ≤ w.length := by
        have h4 : (i : ℝ) + 1 ≤ w.length := by exact_mod_cast h
        linarith [ht.2]
      rw [h1 _ ⟨by linarith [ht.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)], hi'⟩,
        hF.apply_turn i h t ht, List.getElem_append_left h]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hj with rfl | rfl
      · have e : ((w.length + 0 : ℕ) : ℝ) = w.length := by simp
        rw [e, h2 t ht, ← ha t ht]
        simp
      · push_cast
        rw [h3 t ht, ← hb t ht]
        simp

end IsFaceMap

end Checks.PlaneMap
