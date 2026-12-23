import Canon.Lemmas.Checks.PlaneMap.Steps

/-!
# Connected maps of genus zero have cellular drawings

A connected combinatorial map grows from one of its edges by one edge at a time.  If the map has
genus zero, each step is the drawing of an edge in one of the faces, so that the map has a cellular
drawing.

## Main results

* `Checks.PlaneMap.Grown`: the parts of a map that grow from an edge.
* `Checks.PlaneMap.exists_isCellular`: a connected map of genus zero has a cellular drawing.
-/

open Set Metric Topology Equiv CombinatorialMapB

namespace Checks.PlaneMap

variable {D : Type*} {α σ : Perm D} {o : D} {S : Set D}

/-- The parts of the map with turn `σ` and flip `α` that grow from the edge of the dart `o` by one
edge at a time, each new edge with an end at a vertex that is already there. -/
inductive Grown (α σ : Perm D) (o : D) : Set D → Prop
  | base : Grown α σ o {o, α o}
  | step {T : Set D} {a d : D} (hT : Grown α σ o T) (ha : a ∉ T) (hd : d ∈ T)
      (had : σ.SameCycle a d) : Grown α σ o (insert a (insert (α a) T))

namespace Grown

/-- The edge of the dart `o` is there from the beginning. -/
theorem mem (h : Grown α σ o S) : o ∈ S ∧ α o ∈ S := by
  induction h with
  | base => exact ⟨Or.inl rfl, Or.inr rfl⟩
  | step _ _ _ _ ih => exact ⟨Or.inr (Or.inr ih.1), Or.inr (Or.inr ih.2)⟩

/-- Whole edges are added. -/
theorem flip_mem (h : Grown α σ o S) (hα : ∀ d, α (α d) = d) {d : D} (hd : d ∈ S) : α d ∈ S := by
  induction h with
  | base =>
    rcases hd with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (hα o)
  | step _ _ _ _ ih =>
    rcases hd with rfl | rfl | hd
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (hα _)
    · exact Or.inr (Or.inr (ih hd))

/-- What grows from an edge is connected. -/
theorem rel (h : Grown α σ o S) (r : Setoid D) (h1 : ∀ d, r d (α d))
    (h2 : ∀ d ∈ S, ∀ e ∈ S, σ.SameCycle d e → r d e) {d : D} (hd : d ∈ S) : r d o := by
  induction h generalizing d with
  | base =>
    rcases hd with rfl | rfl
    · exact r.refl _
    · exact r.symm (h1 o)
  | @step T a e _ _ he hae ih =>
    have h3 : ∀ d ∈ T, r d o := fun d hd => ih (fun d hd e he => h2 d (Or.inr (Or.inr hd)) e
      (Or.inr (Or.inr he))) hd
    have h4 : r a o := r.trans (h2 a (Or.inl rfl) e (Or.inr (Or.inr he)) hae) (h3 e he)
    rcases hd with rfl | rfl | hd
    · exact h4
    · exact r.trans (r.symm (h1 a)) h4
    · exact h3 d hd

/-- A connected map grows from each of its edges. -/
theorem univ [Finite D] (hα : ∀ d, α (α d) = d)
    (h : ∀ d, (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) d o) : Grown α σ o univ := by
  obtain ⟨S, hS, hmax⟩ := (Set.toFinite {S | Grown α σ o S}).exists_maximal ⟨_, base⟩
  replace hS : Grown α σ o S := hS
  have h1 : ∀ a d, σ.SameCycle a d → d ∈ S → a ∈ S := by
    intro a d had hd
    by_contra ha
    exact ha (hmax (hS.step ha hd had) (fun e he => Or.inr (Or.inr he)) (Or.inl rfl))
  have h2 : S = Set.univ := by
    refine eq_univ_of_forall fun d => ?_
    exact (sup_rel_iff_of_closed (P := (· ∈ S))
      (fun d => ⟨h1 _ _ ⟨1, by simp⟩, h1 _ _ ⟨-1, by simp⟩⟩)
      (fun d => ⟨fun h3 => hα d ▸ hS.flip_mem hα h3, hS.flip_mem hα⟩) (h d)).2 hS.mem.1
  exact h2 ▸ hS

end Grown

/-- The edge of the unit circle is a cellular drawing. -/
theorem exists_isCellular_base (hα : ∀ d, α (α d) = d) (hne : α o ≠ o) (ho : σ (α o) = o)
    (ho' : σ o = α o) (h : ∀ d ∉ ({o, α o} : Set D), σ d = d) :
    ∃ γ Φ, IsCellular α σ o {o, α o} γ Φ := by
  classical
  set γ : D → ℝ → ℂ := fun d t => if d = o then turn (1 - t) else turn t with hγ
  have hγo : ∀ t, γ o t = turn (1 - t) := fun t => if_pos rfl
  have hγα : ∀ t, γ (α o) t = turn t := fun t => if_neg hne
  have hsymm : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hturn : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, turn s = turn t → t = s := by
    intro s hs t ht hst
    rcases ht.2.eq_or_lt with rfl | h1
    · rw [turn_one, ← turn_zero] at hst
      exact absurd (injOn_turn 0 ⟨hs.1.le, by simpa using hs.2⟩ ⟨le_rfl, by simp⟩ hst) hs.1.ne'
    · exact injOn_turn 0 ⟨ht.1, by simpa using h1⟩ ⟨hs.1.le, by simpa using hs.2⟩ hst.symm
  have hnorm : ∀ d t, ‖γ d t‖ = 1 := by
    intro d t
    by_cases hd : d = o <;> simp [hγ, hd]
  refine ⟨γ, {([α o], ball 0 1)}, ?_, h, Or.inl rfl, ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro d (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl (hα o)
  · rintro d (rfl | rfl)
    · exact ((continuous_turn.comp (by fun_prop : Continuous fun t : ℝ => 1 - t)).congr
        fun t => (hγo t).symm).continuousOn
    · exact (continuous_turn.congr fun t => (hγα t).symm).continuousOn
  · rintro d (rfl | rfl) t
    · rw [hγα, hγo, sub_sub_cancel]
    · rw [hα, hγα, hγo]
  · rintro d (rfl | rfl) e (rfl | rfl) s hs t ht hst
    · rw [hγo, hγo] at hst
      have h1 := hturn (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ (hsymm t ht) hst
      exact Or.inl ⟨rfl, by linarith⟩
    · rw [hγo, hγα] at hst
      exact Or.inr ⟨rfl, hturn (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ t ht hst⟩
    · rw [hγo, hγα] at hst
      have h1 := hturn s hs _ (hsymm t ht) hst
      exact Or.inr ⟨(hα _).symm, by linarith⟩
    · rw [hγα, hγα] at hst
      exact Or.inl ⟨rfl, hturn s hs t ht hst⟩
  · have h1 : σ.SameCycle o (α o) := ⟨1, by simpa using ho'⟩
    have h2 : ∀ d, γ d 0 = 1 := fun d => by by_cases hd : d = o <;> simp [hγ, hd]
    intro d hd e he
    rw [h2 d, h2 e]
    refine iff_of_true rfl ?_
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl
    · exact Perm.SameCycle.rfl
    · exact h1
    · exact h1.symm
    · exact Perm.SameCycle.rfl
  · rintro f rfl
    rw [isWalk_cons]
    simp [hα, ho']
  · rintro f rfl
    refine ⟨id, ⟨continuousOn_id, injOn_id _, ?_, fun i hi t ht => ?_⟩, by simp⟩
    · rw [image_id, image_id, disjoint_left]
      exact fun z hz hz' => (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hz')
    · have hi' : i = 0 := by simpa using hi
      subst hi'
      simp [hγα]
  · rintro f rfl d hd
    rw [List.mem_singleton] at hd
    exact ⟨Or.inr hd, hd ▸ hne⟩
  · rintro d (rfl | rfl) hdo
    · exact absurd rfl hdo
    · exact ⟨_, rfl, by simp⟩
  · rintro f rfl g rfl hfg
    exact absurd rfl hfg
  · rintro f rfl d - t - h1
    exact (mem_ball_zero_iff.1 h1).ne (hnorm d t)

/-- What grows from the edge of the dart `o` in a map has a cellular drawing, if its turn, which
skips the other darts, gives it genus zero and the map has no loops besides `o`. -/
theorem Grown.exists_isCellular [Finite D] [DecidableEq D] (hα : ∀ d, α (α d) = d)
    (hne : ∀ d, α d ≠ d) (hloop : ∀ d, σ.SameCycle d (α d) → d = o ∨ d = α o) (hS : Grown α σ o S)
    {τ : Perm D} (hτ : ∀ d ∉ S, τ d = d) (hτo : τ (α o) = o)
    (hcyc : ∀ d ∈ S, ∀ e ∈ S, τ.SameCycle d e ↔ σ.SameCycle d e) (hg : IsGenusZero τ α) :
    ∃ γ Φ, IsCellular α τ o S γ Φ := by
  induction hS generalizing τ with
  | base =>
    refine exists_isCellular_base hα (hne o) hτo ?_ hτ
    by_cases h1 : τ o ∈ ({o, α o} : Set D)
    · rcases h1 with h1 | h1
      · exact absurd (τ.injective (hτo.trans h1.symm)) (hne o)
      · exact h1
    · exact absurd (τ.injective (hτ _ h1)) fun h2 => h1 (Or.inl h2)
  | @step T a d hT ha hd had ih =>
    have hb : α a ∉ T := fun hb => ha (hα a ▸ hT.flip_mem hα hb)
    have haS : a ∈ insert a (insert (α a) T) := Or.inl rfl
    have hbS : α a ∈ insert a (insert (α a) T) := Or.inr (Or.inl rfl)
    have hTS : ∀ e ∈ T, e ∈ insert a (insert (α a) T) := fun e he => Or.inr (Or.inr he)
    have hSS : ∀ e, e ≠ a → e ≠ α a → e ∉ T → e ∉ insert a (insert (α a) T) := by
      rintro e h1 h2 h3 (h4 | h4 | h4)
      exacts [h1 h4, h2 h4, h3 h4]
    -- the dart `α a` is taken out, then the dart `a`
    set y := τ⁻¹ (α a) with hy
    have hτy : τ y = α a := τ.apply_symm_apply _
    set τ₁ := τ * swap y (α a) with hτ₁
    have h₁b : τ₁ (α a) = α a := by rw [hτ₁, Perm.mul_apply, swap_apply_right, hτy]
    set x := τ₁⁻¹ a with hx
    have hτx : τ₁ x = a := τ₁.apply_symm_apply _
    set τ₂ := τ₁ * swap x a with hτ₂
    have h₂a : τ₂ a = a := by rw [hτ₂, Perm.mul_apply, swap_apply_right, hτx]
    have e₁ : τ = τ₁ * swap y (α a) := by rw [hτ₁, mul_assoc, swap_mul_self, mul_one]
    have e₂ : τ₁ = τ₂ * swap x a := by rw [hτ₂, mul_assoc, swap_mul_self, mul_one]
    have hxb : x ≠ α a := fun h1 => hne a (by rw [← h₁b, ← h1, hτx])
    have h₂b : τ₂ (α a) = α a := by
      rw [hτ₂, Perm.mul_apply, swap_apply_of_ne_of_ne hxb.symm (hne a), h₁b]
    have hc₁ : ∀ u w, u ≠ α a → w ≠ α a → (τ.SameCycle u w ↔ τ₁.SameCycle u w) := by
      intro u w hu hw
      rw [e₁]
      exact sameCycle_mul_swap_iff_of_ne h₁b hu hw
    have hc₂ : ∀ u w, u ≠ a → w ≠ a → (τ₁.SameCycle u w ↔ τ₂.SameCycle u w) := by
      intro u w hu hw
      rw [e₂]
      exact sameCycle_mul_swap_iff_of_ne h₂a hu hw
    have h₁ : ∀ e, e ≠ y → e ≠ α a → τ₁ e = τ e := fun e h1 h2 => by
      rw [hτ₁, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
    have h₂ : ∀ e, e ≠ x → e ≠ a → τ₂ e = τ₁ e := fun e h1 h2 => by
      rw [hτ₂, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
    have h₁f : ∀ e, e ≠ a → e ∉ T → τ₁ e = e := by
      intro e h1 h2
      rcases eq_or_ne e (α a) with rfl | h3
      · exact h₁b
      · have h4 := hτ e (hSS e h1 h3 h2)
        rw [h₁ e (fun h5 => h3 (by rw [← h4, h5, hτy])) h3, h4]
    have h₂f : ∀ e ∉ T, τ₂ e = e := by
      intro e h2
      rcases eq_or_ne e a with rfl | h3
      · exact h₂a
      · have h4 := h₁f e h3 h2
        rw [h₂ e (fun h5 => h3 (by rw [← h4, h5, hτx])) h3, h4]
    have hαo : α o ∈ T := hT.mem.2
    have ho : o ∈ T := hT.mem.1
    have h₁o : τ₁ (α o) = o := by
      rw [h₁ _ (fun h1 => hb (by rwa [← hτy, ← h1, hτo])) (ne_of_mem_of_not_mem hαo hb), hτo]
    have hxo : x ≠ α o := fun h1 => ha (by rwa [← hτx, h1, h₁o])
    have hyo : y ≠ α o := fun h1 => hb (by rwa [← hτy, h1, hτo])
    have h₂o : τ₂ (α o) = o := by rw [h₂ _ hxo.symm (ne_of_mem_of_not_mem hαo ha), h₁o]
    have hg₁ : IsGenusZero τ₁ α := hg.mul_swap_inv_self hα (α a)
    have hg₂ : IsGenusZero τ₂ α := hg₁.mul_swap_inv_self hα a
    have hcyc₂ : ∀ u ∈ T, ∀ w ∈ T, τ₂.SameCycle u w ↔ σ.SameCycle u w := fun u hu w hw => by
      rw [← hc₂ u w (ne_of_mem_of_not_mem hu ha) (ne_of_mem_of_not_mem hw ha),
        ← hc₁ u w (ne_of_mem_of_not_mem hu hb) (ne_of_mem_of_not_mem hw hb),
        hcyc u (hTS u hu) w (hTS w hw)]
    obtain ⟨γ, Φ, hγ⟩ := ih h₂f h₂o hcyc₂ hg₂
    -- the dart before `a`
    have hab : ¬τ.SameCycle a (α a) := fun h1 => by
      rcases hloop a ((hcyc a haS _ hbS).1 h1) with rfl | rfl
      exacts [ha ho, ha hαo]
    have hxT : x ∈ T := by
      by_contra h1
      have h2 : τ₁ a = a := by
        rcases eq_or_ne x a with h2 | h2
        · exact h2 ▸ hτx
        · exact absurd ((h₁f x h2 h1).symm.trans hτx) h2
      have h3 := (hc₁ a d (hne a).symm (ne_of_mem_of_not_mem hd hb)).1
        ((hcyc a haS d (hTS d hd)).2 had)
      exact ha (h3.eq_of_left h2 ▸ hd)
    have hxo' : τ₂ x ≠ o := fun h1 => hxo (τ₂.injective (h1.trans h₂o.symm))
    rcases eq_or_ne y (α a) with hyb | hyb
    · rw [e₁, hyb, swap_self, ← Perm.one_def, mul_one, e₂]
      exact hγ.exists_slit hα ha (hne a) hxT hxo'
    have hya : y ≠ a := fun h1 => hab ⟨1, by rw [zpow_one, ← h1, hτy, h1]⟩
    have hyT : y ∈ T := by
      by_contra h1
      exact hyb ((hτ y (hSS y hya hyb h1)).symm.trans hτy)
    have hyx : x ≠ y := by
      intro h1
      have h2 : τ.SameCycle x a := (hc₁ x a hxb (hne a).symm).2 ⟨1, by rw [zpow_one, hτx]⟩
      have h3 : τ.SameCycle x (α a) := ⟨1, by rw [zpow_one, h1, hτy]⟩
      exact hab (h2.symm.trans h3)
    rw [e₁, e₂]
    refine hγ.exists_chord hα ha (hne a) hxT hyT hyx hxo' (fun h1 => hyo (τ₂.injective
      (h1.trans h₂o.symm))) (sameCycle_face hα rfl (hne a).symm h₂a h₂b
      (ne_of_mem_of_not_mem hxT ha) hxb (ne_of_mem_of_not_mem hyT ha) hyb (e₂ ▸ hg₁)
      (e₂ ▸ e₁ ▸ hg) ?_)
    have hrel : ∀ e ∈ T, (Perm.SameCycle.setoid τ₂ ⊔ Perm.SameCycle.setoid α) e o := fun e he =>
      hT.rel _ (fun e => sup_rel_apply_right τ₂ α e) (fun u hu w hw huw =>
        (le_sup_left : Perm.SameCycle.setoid τ₂ ≤ _) ((hcyc₂ u hu w hw).2 huw)) he
    exact Setoid.trans' _ (hrel x hxT) (Setoid.symm' _ (hrel y hyT))

/-- A connected map of genus zero in which the dart `o` is followed by itself around a face, and
which has no other loops, has a cellular drawing inside the unit circle. -/
theorem exists_isCellular [Finite D] [DecidableEq D] (hα : ∀ d, α (α d) = d) (hne : ∀ d, α d ≠ d)
    (ho : σ (α o) = o) (hloop : ∀ d, σ.SameCycle d (α d) → d = o ∨ d = α o)
    (hconn : ∀ d, (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) d o)
    (hg : IsGenusZero σ α) : ∃ γ Φ, IsCellular α σ o univ γ Φ :=
  (Grown.univ hα hconn).exists_isCellular hα hne hloop (fun d hd => absurd (mem_univ d) hd) ho
    (fun _ _ _ _ => Iff.rfl) hg

end Checks.PlaneMap
