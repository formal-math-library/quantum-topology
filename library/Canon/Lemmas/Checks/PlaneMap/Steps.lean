import Canon.Lemmas.Checks.PlaneMap.Cellular
import Canon.Lemmas.Checks.PlaneMap.NewEdge
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# The steps of the construction of a cellular drawing

A cellular drawing grows by one edge at a time: the new edge crosses a face from one corner to
another, or it begins at a corner of a face and ends inside the face.

## Main results

* `Checks.PlaneMap.IsCellular.exists_chord`: an edge between two corners of a face.
* `Checks.PlaneMap.IsCellular.exists_slit`: an edge with one end in a face.
-/

open Set Metric Topology Equiv

namespace Checks.PlaneMap

variable {D : Type*}

/-- The chord between two points of the unit circle. -/
theorem exists_segment {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hne : z ≠ w) :
    ∃ c : ℝ → ℂ, Continuous c ∧ Function.Injective c ∧ c 0 = z ∧ c 1 = w ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, c t ∈ ball (0 : ℂ) 1 := by
  refine ⟨AffineMap.lineMap z w, AffineMap.lineMap_continuous, AffineMap.lineMap_injective ℝ hne,
    AffineMap.lineMap_apply_zero z w, AffineMap.lineMap_apply_one z w, fun t ht => ?_⟩
  have h := strictConvex_closedBall ℝ (0 : ℂ) 1 (mem_closedBall_zero_iff.2 hz.le)
    (mem_closedBall_zero_iff.2 hw.le) hne (sub_pos.2 ht.2) ht.1 (sub_add_cancel 1 t)
  rw [interior_closedBall _ one_ne_zero] at h
  rwa [AffineMap.lineMap_apply_module]

namespace IsFaceMap

variable {γ : D → ℝ → ℂ} {w : List D} {F : ℂ → ℂ} {d : D} {l : List D}

/-- A face map takes a point of the open disc and another point of the closed disc to different
points. -/
theorem eq_of_eq (hF : IsFaceMap γ w F) {z z' : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hz' : z' ∈ closedBall (0 : ℂ) 1) (h : F z = F z') : z' = z := by
  rcases (mem_closedBall_zero_iff.1 hz').lt_or_eq with h1 | h1
  · exact (hF.injOn hz (mem_ball_zero_iff.2 h1) h).symm
  · exact absurd (mem_image_of_mem F hz) fun h2 => hF.disjoint.le_bot
      ⟨h2, h ▸ mem_image_of_mem F (mem_sphere_zero_iff_norm.2 h1)⟩

/-- The boundary of a face does not meet the face. -/
theorem notMem (hF : IsFaceMap γ w F) (hd : d ∈ w) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ d t ∉ F '' ball 0 1 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  rw [← hF.apply_turn i hi t ht]
  exact fun h => hF.disjoint.le_bot ⟨h, mem_image_of_mem F (turn_mem_sphere _)⟩

/-- The first corner of a face is the value of the face map at the point `1`. -/
theorem apply_one (hF : IsFaceMap γ (d :: l) F) : F 1 = γ d 0 := by
  have h := hF.apply_turn 0 (by simp) 0 ⟨le_rfl, zero_le_one⟩
  rwa [Nat.cast_zero, add_zero, zero_div, turn_zero] at h

end IsFaceMap

namespace IsCellular

variable {α σ : Perm D} {o a x y : D} {S : Set D} {γ : D → ℝ → ℂ} {Φ : Set (List D × Set ℂ)}

/-- The turn keeps the darts that are drawn. -/
theorem apply_mem (h : IsCellular α σ o S γ Φ) {d : D} (hd : d ∈ S) : σ d ∈ S := by
  by_contra h1
  exact h1 ((σ.injective (h.apply_eq _ h1)).symm ▸ hd)

/-- A dart and the next one about its vertex begin at the same point. -/
theorem apply_zero (h : IsCellular α σ o S γ Φ) {d : D} (hd : d ∈ S) : γ (σ d) 0 = γ d 0 :=
  ((h.vertex d hd _ (h.apply_mem hd)).2 ⟨1, by simp⟩).symm

/-- The face with the dart `d` on its boundary, seen from `d`. -/
theorem exists_face_cons (h : IsCellular α σ o S γ Φ) {d : D} (hd : d ∈ S) (hdo : d ≠ o) :
    ∃ f ∈ Φ, ∃ l, IsWalk (σ * α) (d :: l) ∧ (∀ e, e ∈ f.1 ↔ e ∈ d :: l) ∧
      ∃ F, IsFaceMap γ (d :: l) F ∧ F '' ball 0 1 = f.2 := by
  obtain ⟨f, hf, hdf⟩ := h.exists_face d hd hdo
  obtain ⟨u, v, huv⟩ := List.append_of_mem hdf
  obtain ⟨F, hF, hF2⟩ := h.map f hf
  have hw := h.walk f hf
  rw [huv] at hF hw
  obtain ⟨F', hF', hF2'⟩ := hF.exists_append_comm
  refine ⟨f, hf, v ++ u, hw.append_comm, fun e => ?_, F', hF', hF2'.trans hF2⟩
  rw [huv]
  simp only [List.mem_append, List.mem_cons]
  tauto

/-- A cellular drawing is extended by an edge between two corners of a face. -/
theorem exists_chord [Finite D] [DecidableEq D] (h : IsCellular α σ o S γ Φ)
    (hα : ∀ d, α (α d) = d) (ha : a ∉ S) (hne : α a ≠ a) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hxo : σ x ≠ o) (hyo : σ y ≠ o) (hφ : (σ * α).SameCycle (σ x) (σ y)) :
    ∃ γ' Φ', IsCellular α (σ * swap x a * swap y (α a)) o (insert a (insert (α a) S)) γ' Φ' := by
  obtain ⟨f, hf, l, hw, hfl, F, hF, hF2⟩ := h.exists_face_cons (h.apply_mem hx) hxo
  have hyl : σ y ∈ l := by
    have h1 := List.mem_cons.1 (hw.mem_of_sameCycle (List.mem_cons_self ..) hφ)
    exact h1.resolve_left fun h2 => hxy (σ.injective h2.symm)
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hyl
  have hb : α a ∉ S := fun hb => ha (hα a ▸ h.flip_mem _ hb)
  -- the chord
  have hF0 := hF
  rw [← List.cons_append] at hF
  set r : ℝ := (σ x :: u).length / (σ x :: u ++ σ y :: v).length with hr
  have hr0 : 0 < r := by
    rw [hr, List.length_append, List.length_cons, List.length_cons]
    positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by rw [List.length_append, List.length_cons]; positivity)]
    exact_mod_cast (by simp : (σ x :: u).length < (σ x :: u ++ σ y :: v).length)
  have hr2 : turn r ≠ 1 := by
    rw [← turn_zero]
    intro h1
    exact hr0.ne' (injOn_turn 0 ⟨hr0.le, by simpa using hr1⟩ ⟨le_rfl, by simp⟩ h1)
  obtain ⟨c, hc, hcinj, hc0, hc1, hcball⟩ := exists_segment (norm_turn r) norm_one hr2
  have hFr : F (turn r) = γ (σ y) 0 := by
    have h1 := hF.apply_turn (σ x :: u).length (by simp) 0 ⟨le_rfl, zero_le_one⟩
    rw [add_zero, ← hr, List.getElem_append_right le_rfl] at h1
    simpa using h1
  have hsymm : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsymm' : ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcl : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ closedBall (0 : ℂ) 1 := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h1
    · rw [hc0]
      exact sphere_subset_closedBall (turn_mem_sphere r)
    rcases ht.2.eq_or_lt with rfl | h2
    · rw [hc1]
      exact mem_closedBall_zero_iff.2 norm_one.le
    · exact ball_subset_closedBall (hcball t ⟨h1, h2⟩)
  -- the new curves
  set γ' : D → ℝ → ℂ := Function.update (Function.update γ (α a) fun t => F (c t)) a
    fun t => F (c (1 - t)) with hγ'
  have hγa : ∀ t, γ' a t = F (c (1 - t)) := fun t => by rw [hγ', Function.update_self]
  have hγb : ∀ t, γ' (α a) t = F (c t) := fun t => by
    rw [hγ', Function.update_of_ne hne, Function.update_self]
  have hγS : ∀ d ∈ S, γ' d = γ d := fun d hd => by
    rw [hγ', Function.update_of_ne (ne_of_mem_of_not_mem hd ha),
      Function.update_of_ne (ne_of_mem_of_not_mem hd hb)]
  have hfS : ∀ d ∈ σ x :: (u ++ σ y :: v), d ∈ S := fun d hd => (h.mem f hf d ((hfl d).2 hd)).1
  obtain ⟨F₁, F₂, hF₁, hF₂, hdisj, himg⟩ := (hF.congr fun d hd => hγS d (hfS d hd)).exists_chord
    (by simp) (by simp) hc.continuousOn hcinj.injOn hc0 hc1 hcball
    (fun t _ => hγb t) fun t _ => hγa t
  have hax : a ≠ x := (ne_of_mem_of_not_mem hx ha).symm
  have hay : a ≠ y := (ne_of_mem_of_not_mem hy ha).symm
  have hbx : α a ≠ x := (ne_of_mem_of_not_mem hx hb).symm
  have hby : α a ≠ y := (ne_of_mem_of_not_mem hy hb).symm
  set τ := σ * swap x a * swap y (α a) with hτ
  have hτx : τ x = a := by
    rw [hτ, Perm.mul_apply, swap_apply_of_ne_of_ne hxy hbx.symm, Perm.mul_apply, swap_apply_left,
      h.apply_eq a ha]
  have hτy : τ y = α a := by
    rw [hτ, Perm.mul_apply, swap_apply_left, Perm.mul_apply, swap_apply_of_ne_of_ne hbx hne,
      h.apply_eq _ hb]
  have hτa : τ a = σ x := by
    rw [hτ, Perm.mul_apply, swap_apply_of_ne_of_ne hay hne.symm, Perm.mul_apply, swap_apply_right]
  have hτb : τ (α a) = σ y := by
    rw [hτ, Perm.mul_apply, swap_apply_right, Perm.mul_apply,
      swap_apply_of_ne_of_ne hxy.symm hay.symm]
  have hτd : ∀ d, d ≠ x → d ≠ y → d ≠ a → d ≠ α a → τ d = σ d := fun d h1 h2 h3 h4 => by
    rw [hτ, Perm.mul_apply, swap_apply_of_ne_of_ne h2 h4, Perm.mul_apply,
      swap_apply_of_ne_of_ne h1 h3]
  have hτS : ∀ d ∈ S, α d ≠ x → α d ≠ y → τ (α d) = σ (α d) := fun d hd h1 h2 =>
    hτd _ h1 h2 (ne_of_mem_of_not_mem (h.flip_mem d hd) ha)
      (ne_of_mem_of_not_mem (h.flip_mem d hd) hb)
  refine ⟨γ', _, h.extend
    (N := {(σ x :: u ++ [α a], F₁ '' ball 0 1), (σ y :: v ++ [a], F₂ '' ball 0 1)})
    hα hf ha ?_ ?_ ?_ hγS ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro d hd
    simp only [mem_insert_iff, not_or] at hd
    rw [hτd d (ne_of_mem_of_not_mem hx hd.2.2).symm (ne_of_mem_of_not_mem hy hd.2.2).symm hd.1
      hd.2.1, h.apply_eq d hd.2.2]
  · rw [hτS o h.outer_mem (fun h1 => hxo (h1 ▸ h.outer)) (fun h1 => hyo (h1 ▸ h.outer)), h.outer]
  · intro d hd hdf
    refine hτS d hd (fun h1 => hdf ?_) (fun h1 => hdf ?_)
    · rw [h1, hfl]
      simp
    · rw [h1, hfl]
      simp
  · refine (hF.continuousOn.comp (hc.continuousOn.comp (f := fun t : ℝ => 1 - t) (by fun_prop)
      hsymm) fun t ht => hcl _ (hsymm t ht)).congr fun t _ => hγa t
  · intro t
    rw [hγb, hγa, sub_sub_cancel]
  · intro s hs t ht hst
    rw [hγa, hγa] at hst
    linarith [hcinj (hF.eq_of_eq (hcball _ (hsymm' s hs)) (hcl _ (hsymm t ht)) hst)]
  · intro t ht
    rw [hγa, ← hF2]
    exact mem_image_of_mem F (hcball _ (hsymm' t ht))
  · intro t ht
    rw [hγa]
    rcases ht.1.eq_or_lt with rfl | h1
    · exact Or.inr ⟨σ x, h.apply_mem hx, by rw [sub_zero, hc1, hF0.apply_one]⟩
    rcases ht.2.eq_or_lt with rfl | h2
    · exact Or.inr ⟨σ y, h.apply_mem hy, by rw [sub_self, hc0, hFr]⟩
    · exact Or.inl (hF2 ▸ mem_image_of_mem F (hcball _ (hsymm' t ⟨h1, h2⟩)))
  · have h1 : ∀ d ∈ insert a (insert (α a) S), ∃ e ∈ S, γ' d 0 = γ e 0 ∧
        (if (if d = α a then y else d) = a then x else (if d = α a then y else d)) = e := by
      rintro d (rfl | rfl | hd)
      · exact ⟨x, hx, by rw [hγa, sub_zero, hc1, hF0.apply_one, h.apply_zero hx],
          by simp [hne.symm]⟩
      · exact ⟨y, hy, by rw [hγb, hc0, hFr, h.apply_zero hy], by simp [hay.symm]⟩
      · exact ⟨d, hd, by rw [hγS d hd], by
          rw [if_neg (ne_of_mem_of_not_mem hd hb), if_neg (ne_of_mem_of_not_mem hd ha)]⟩
    intro d hd e he
    obtain ⟨d', hd', hd1, hd2⟩ := h1 d hd
    obtain ⟨e', he', he1, he2⟩ := h1 e he
    rw [hd1, he1, hτ, sameCycle_mul_swap_iff _ hby.symm,
      sameCycle_mul_swap_iff (h.apply_eq a ha) hax.symm, hd2, he2, h.vertex d' hd' e' he']
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hbx hne, h.apply_eq _ hb]
  · have hsub : F₁ '' ball 0 1 ∪ F₂ '' ball 0 1 ⊆ f.2 := by
      rw [← hF2, himg]
      exact subset_union_left
    have hw1 : IsWalk (σ * α) (σ x :: u ++ σ y :: v) := hw
    have hw2 : IsWalk (σ * α) (σ y :: v ++ σ x :: u) := hw1.append_comm
    have hkey : ∀ d ∈ S, (σ * α) d ≠ σ x → (σ * α) d ≠ σ y → (τ * α) d = (σ * α) d :=
      fun d hd h1 h2 => hτS d hd (fun h3 => h1 (by rw [Perm.mul_apply, h3]))
        fun h3 => h2 (by rw [Perm.mul_apply, h3])
    rintro g (rfl | rfl)
    · refine ⟨hw1.insert_cut (fun h1 => hb (hfS _ (by simp at h1 ⊢; tauto))) (fun d hd h1 => ?_)
        (fun d hd h1 => ?_) (by rw [Perm.mul_apply, hα, hτa]), ⟨F₁, hF₁, rfl⟩,
        subset_union_left.trans hsub, fun d hd => ?_, fun t ht => ?_⟩
      · exact hkey d (hfS d (by simp at hd ⊢; tauto)) (hw1.apply_ne hd) h1
      · rw [Perm.mul_apply] at h1 ⊢
        rw [σ.injective h1, hτy]
      · rw [hfl]
        simp at hd ⊢
        tauto
      · rw [hγa, ← hγb]
        exact hF₁.notMem (by simp) (hsymm t ht)
    · refine ⟨hw2.insert_cut (fun h1 => ha (hfS _ (by simp at h1 ⊢; tauto))) (fun d hd h1 => ?_)
        (fun d hd h1 => ?_) (by rw [Perm.mul_apply, hτb]), ⟨F₂, hF₂, rfl⟩,
        subset_union_right.trans hsub, fun d hd => ?_, fun t ht => ?_⟩
      · exact hkey d (hfS d (by simp at hd ⊢; tauto)) h1 (hw2.apply_ne hd)
      · rw [Perm.mul_apply] at h1 ⊢
        rw [σ.injective h1, hτx]
      · rw [hfl]
        simp at hd ⊢
        tauto
      · exact hF₂.notMem (by simp) ht
  · rintro d (hd | rfl | rfl)
    · rw [hfl, ← List.cons_append, List.mem_append] at hd
      rcases hd with hd | hd
      · exact ⟨_, Or.inl rfl, List.mem_append_left _ hd⟩
      · exact ⟨_, Or.inr rfl, List.mem_append_left _ hd⟩
    · exact ⟨_, Or.inr rfl, by simp⟩
    · exact ⟨_, Or.inl rfl, by simp⟩
  · have h1 : (σ x :: u ++ [α a]).Disjoint (σ y :: v ++ [a]) := by
      have h2 : (σ x :: u).Disjoint (σ y :: v) := List.disjoint_of_nodup_append hw.1
      intro d hd hd'
      rw [List.mem_append, List.mem_singleton] at hd hd'
      rcases hd with hd | rfl <;> rcases hd' with hd' | hd'
      · exact h2 hd hd'
      · exact ha (hfS _ (by simp at hd ⊢; subst hd'; tauto))
      · exact hb (hfS _ (by simp at hd' ⊢; tauto))
      · exact hne hd'
    rintro g (rfl | rfl) g' (rfl | rfl) hgg
    · exact absurd rfl hgg
    · exact ⟨h1, hdisj⟩
    · exact ⟨h1.symm, hdisj.symm⟩
    · exact absurd rfl hgg

/-- A cellular drawing is extended by an edge from a corner of a face into this face. -/
theorem exists_slit [Finite D] [DecidableEq D] (h : IsCellular α σ o S γ Φ)
    (hα : ∀ d, α (α d) = d) (ha : a ∉ S) (hne : α a ≠ a) (hx : x ∈ S) (hxo : σ x ≠ o) :
    ∃ γ' Φ', IsCellular α (σ * swap x a) o (insert a (insert (α a) S)) γ' Φ' := by
  obtain ⟨f, hf, l, hw, hfl, F, hF, hF2⟩ := h.exists_face_cons (h.apply_mem hx) hxo
  have hb : α a ∉ S := fun hb => ha (hα a ▸ h.flip_mem _ hb)
  -- the new curves
  set c : ℝ → ℂ := fun t => 1 - t / 2 with hc
  have hcc : Continuous c := by
    rw [hc]
    fun_prop
  have hcinj : Function.Injective c := fun s t hst => by
    have h1 : (s : ℂ) = t := by
      simp only [hc] at hst
      linear_combination (-2) * hst
    exact_mod_cast h1
  have hc0 : c 0 = 1 := by simp [hc]
  have hcball : ∀ t ∈ Ioc (0 : ℝ) 1, c t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    have h1 : c t = ((1 - t / 2 : ℝ) : ℂ) := by simp [hc]
    rw [mem_ball_zero_iff, h1, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcl : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ closedBall (0 : ℂ) 1 := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h1
    · rw [hc0]
      exact mem_closedBall_zero_iff.2 norm_one.le
    · exact ball_subset_closedBall (hcball t ⟨h1, ht.2⟩)
  set γ' : D → ℝ → ℂ := Function.update (Function.update γ (α a) fun t => F (c (1 - t))) a
    fun t => F (c t) with hγ'
  have hγa : ∀ t, γ' a t = F (c t) := fun t => by rw [hγ', Function.update_self]
  have hγb : ∀ t, γ' (α a) t = F (c (1 - t)) := fun t => by
    rw [hγ', Function.update_of_ne hne, Function.update_self]
  have hγS : ∀ d ∈ S, γ' d = γ d := fun d hd => by
    rw [hγ', Function.update_of_ne (ne_of_mem_of_not_mem hd ha),
      Function.update_of_ne (ne_of_mem_of_not_mem hd hb)]
  have hfS : ∀ d ∈ σ x :: l, d ∈ S := fun d hd => (h.mem f hf d ((hfl d).2 hd)).1
  obtain ⟨F', hF', himg⟩ := (hF.congr fun d hd => hγS d (hfS d hd)).exists_slit (by simp)
    hcc.continuousOn hcinj.injOn hc0 hcball (fun t _ => hγa t) fun t _ => hγb t
  -- the new turn
  have hax : a ≠ x := (ne_of_mem_of_not_mem hx ha).symm
  have hbx : α a ≠ x := (ne_of_mem_of_not_mem hx hb).symm
  set τ := σ * swap x a with hτ
  have hτx : τ x = a := by rw [hτ, Perm.mul_apply, swap_apply_left, h.apply_eq a ha]
  have hτa : τ a = σ x := by rw [hτ, Perm.mul_apply, swap_apply_right]
  have hτd : ∀ d, d ≠ x → d ≠ a → τ d = σ d := fun d h1 h2 => by
    rw [hτ, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have hτb : τ (α a) = α a := by rw [hτd _ hbx hne, h.apply_eq _ hb]
  have hτS : ∀ d ∈ S, α d ≠ x → τ (α d) = σ (α d) := fun d hd h1 =>
    hτd _ h1 (ne_of_mem_of_not_mem (h.flip_mem d hd) ha)
  have hsub : F' '' ball 0 1 ⊆ f.2 := by
    rw [← hF2, himg]
    exact image_mono sdiff_subset
  have hFb : F (c 1) ∈ f.2 := hF2 ▸ mem_image_of_mem F (hcball 1 ⟨one_pos, le_rfl⟩)
  refine ⟨γ', _, h.extend (N := {(σ x :: l ++ [a, α a], F' '' ball 0 1)})
    hα hf ha ?_ ?_ ?_ hγS ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro d hd
    simp only [mem_insert_iff, not_or] at hd
    rw [hτd d (ne_of_mem_of_not_mem hx hd.2.2).symm hd.1, h.apply_eq d hd.2.2]
  · rw [hτS o h.outer_mem (fun h1 => hxo (h1 ▸ h.outer)), h.outer]
  · intro d hd hdf
    refine hτS d hd fun h1 => hdf ?_
    rw [h1, hfl]
    simp
  · exact (hF.continuousOn.comp hcc.continuousOn hcl).congr fun t _ => hγa t
  · intro t
    rw [hγb, hγa]
  · intro s hs t ht hst
    rw [hγa, hγa] at hst
    exact hcinj (hF.eq_of_eq (hcball _ (Ioo_subset_Ioc_self hs)) (hcl _ ht) hst)
  · intro t ht
    rw [hγa, ← hF2]
    exact mem_image_of_mem F (hcball _ (Ioo_subset_Ioc_self ht))
  · intro t ht
    rw [hγa]
    rcases ht.1.eq_or_lt with rfl | h1
    · exact Or.inr ⟨σ x, h.apply_mem hx, by rw [hc0, hF.apply_one]⟩
    · exact Or.inl (hF2 ▸ mem_image_of_mem F (hcball _ ⟨h1, ht.2⟩))
  · have h1 : ∀ d ∈ insert a S, ∃ e ∈ S, γ' d 0 = γ e 0 ∧ (if d = a then x else d) = e := by
      rintro d (rfl | hd)
      · exact ⟨x, hx, by rw [hγa, hc0, hF.apply_one, h.apply_zero hx], by simp⟩
      · exact ⟨d, hd, by rw [hγS d hd], by rw [if_neg (ne_of_mem_of_not_mem hd ha)]⟩
    have h2 : ∀ d ∈ insert a S, γ' d 0 ≠ γ' (α a) 0 ∧ ¬τ.SameCycle d (α a) := by
      intro d hd
      obtain ⟨e, he, hde, -⟩ := h1 d hd
      refine ⟨fun h3 => ?_, fun h3 => ?_⟩
      · rw [hγb, sub_zero, hde] at h3
        exact h.edge f hf e he 0 ⟨le_rfl, zero_le_one⟩ (h3 ▸ hFb)
      · rcases hd with rfl | hd
        · exact hne (h3.symm.eq_of_left hτb)
        · exact hb (h3.symm.eq_of_left hτb ▸ hd)
    have h3 : ∀ d ∈ insert a (insert (α a) S), d = α a ∨ d ∈ insert a S := by
      rintro d (rfl | rfl | hd)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hd)
    intro d hd e he
    rcases h3 d hd with rfl | hd' <;> rcases h3 e he with rfl | he'
    · exact iff_of_true rfl Perm.SameCycle.rfl
    · exact iff_of_false (h2 e he').1.symm fun h4 => (h2 e he').2 h4.symm
    · exact iff_of_false (h2 d hd').1 (h2 d hd').2
    · obtain ⟨d', hd', hd1, hd2⟩ := h1 d hd'
      obtain ⟨e', he', he1, he2⟩ := h1 e he'
      rw [hd1, he1, hτ, sameCycle_mul_swap_iff (h.apply_eq a ha) hax.symm, hd2, he2,
        h.vertex d' hd' e' he']
  · rintro g rfl
    refine ⟨hw.insert_pair (fun h1 => ha (hfS a h1)) (fun h1 => hb (hfS _ h1)) hne.symm
      (fun d hd h1 => ?_) (fun d hd h1 => ?_) (by rw [Perm.mul_apply, hτb])
      (by rw [Perm.mul_apply, hα, hτa]), ⟨F', hF', rfl⟩, hsub, fun d hd => ?_, fun t ht =>
      hF'.notMem (by simp) ht⟩
    · exact hτS d (hfS d hd) fun h3 => h1 (by rw [Perm.mul_apply, h3])
    · rw [Perm.mul_apply] at h1 ⊢
      rw [σ.injective h1, hτx]
    · rw [hfl]
      simp at hd ⊢
      tauto
  · intro d hd
    rw [hfl] at hd
    exact ⟨_, rfl, by simp at hd ⊢; tauto⟩
  · rintro g rfl g' rfl hgg
    exact absurd rfl hgg

end IsCellular

end Checks.PlaneMap
