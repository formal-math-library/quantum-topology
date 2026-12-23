/-
Rigidity of strip diagrams.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Strips
import Canon.Lemmas.DefectTQFT.Gray.FaceIsotopy

/-!
# Deforming a symmetry of a strip diagram to the identity

A map of the square `(x, t) ↦ (a (x, t), b t)` that increases in `x` and in `t` and keeps a strip
diagram fixes the levels, carries markers to markers and fixes the finitely many special points
of every level. So in each strip the face isotopy applies, and on each level the straight blend;
these agree and give one piecewise affine family of maps keeping the diagram.

## Main definitions and results

* `DefectTQFT.IsStripSymmetry`.
* `DefectTQFT.exists_strip_isotopy`.
-/

open Set Filter Topology

noncomputable section

universe u

namespace DefectTQFT

/-- An increasing map of the line that carries a finite set into itself fixes it. -/
theorem eq_self_of_mapsTo_finite {f : ℝ → ℝ} (hf : StrictMono f) {S : Set ℝ} (hS : S.Finite)
    (hm : MapsTo f S S) {x : ℝ} (hx : x ∈ S) : f x = x := by
  classical
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hsub : f '' (S ∩ Iio x) ⊂ S ∩ Iio x :=
      ⟨image_subset_iff.2 fun y hy => ⟨hm hy.1, (hf hy.2).trans h⟩, fun hc => by
        obtain ⟨y, hy, he⟩ := hc ⟨hm hx, h⟩
        exact absurd (hf.injective he) (ne_of_lt hy.2)⟩
    have := Set.ncard_lt_ncard hsub (hS.inter_of_left _)
    rw [ncard_image_of_injective _ hf.injective] at this
    exact lt_irrefl _ this
  · have hsub : f '' (S ∩ Ioi x) ⊂ S ∩ Ioi x :=
      ⟨image_subset_iff.2 fun y hy => ⟨hm hy.1, h.trans (hf hy.2)⟩, fun hc => by
        obtain ⟨y, hy, he⟩ := hc ⟨hm hx, h⟩
        exact absurd (hf.injective he) (ne_of_gt hy.2)⟩
    have := Set.ncard_lt_ncard hsub (hS.inter_of_left _)
    rw [ncard_image_of_injective _ hf.injective] at this
    exact lt_irrefl _ this

/-- An increasing map of `0, …, N` into itself is the identity. -/
theorem eq_self_of_strictMono_fin {N : ℕ} {g : Fin N → Fin N} (hg : StrictMono g) (k : Fin N) :
    g k = k :=
  congrArg (fun e : Fin N ≃o Fin N => e k) (Subsingleton.elim
    (hg.orderIsoOfSurjective g (Finite.surjective_of_injective hg.injective)) (OrderIso.refl _))

variable {L : Fin 4 → Type u} {d : ℝ → ℝ → Σ i, L i} {a : ℝ × ℝ → ℝ} {b : ℝ → ℝ}

/-- A map of the square that increases in both coordinates and keeps the diagram, continued to
the plane. -/
structure IsStripSymmetry (d : ℝ → ℝ → Σ i, L i) (a : ℝ × ℝ → ℝ) (b : ℝ → ℝ) : Prop where
  pa_fst : IsPiecewiseAffine a
  pa_snd : IsPiecewiseAffine b
  strictMono_fst : ∀ t, StrictMono fun x => a (x, t)
  strictMono_snd : StrictMono b
  fst_outside : ∀ x t, x ≤ 0 ∨ 1 ≤ x → a (x, t) = x
  fst_clamp : ∀ x t, a (x, max 0 (min 1 t)) = a (x, t)
  snd_outside : ∀ t, t ≤ 0 ∨ 1 ≤ t → b t = t
  keeps : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, d (a (x, t)) (b t) = d x t

variable {m : ℕ} {s : ℕ → ℝ} {N : ℕ → ℕ} {p : ℕ → ℕ → ℝ → ℝ}

namespace IsStrips

/-- The levels increase. -/
theorem level_le (h : IsStrips d m s N p) : ∀ {i j : ℕ}, i ≤ j → j ≤ m → s i ≤ s j := by
  intro i j hij
  induction hij with
  | refl => exact fun _ => le_rfl
  | step h' ih => exact fun hj => (ih (Nat.le_of_succ_le hj)).trans (h.level_lt _ hj).le

/-- The levels lie in the unit interval. -/
theorem level_mem (h : IsStrips d m s N p) {l : ℕ} (hl : l ≤ m) : s l ∈ Icc (0 : ℝ) 1 :=
  ⟨h.level_zero.symm.le.trans (h.level_le (Nat.zero_le l) hl),
    (h.level_le hl le_rfl).trans h.level_last.le⟩

/-- Every point of the unit interval is a level or lies inside a strip. -/
theorem exists_level_or_mem (h : IsStrips d m s N p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ j ≤ m, t ≤ s j → (∃ l ≤ m, t = s l) ∨ ∃ l < m, t ∈ Ioo (s l) (s (l + 1)) := by
  intro j hj htj
  induction j with
  | zero => exact .inl ⟨0, hj, le_antisymm htj (h.level_zero.le.trans ht.1)⟩
  | succ j ih =>
    rcases eq_or_lt_of_le htj with he | hlt
    · exact .inl ⟨_, hj, he⟩
    by_cases hc : t ≤ s j
    · exact ih (Nat.le_of_succ_le hj) hc
    · exact .inr ⟨j, hj, not_le.1 hc, hlt⟩

/-- Inside a strip the special heights are the inner markers. -/
theorem ncard_special (h : IsStrips d m s N p) {l : ℕ} (hl : l < m) {t : ℝ}
    (ht : t ∈ Ioo (s l) (s (l + 1))) : {x | (d x t).1 ≠ 3}.ncard + 1 = N l := by
  have hN : 0 < N l := by
    by_contra hN
    have := h.marker_last l hl t
    rw [Nat.eq_zero_of_not_pos hN, h.marker_zero l hl] at this
    exact zero_ne_one this
  have hm : StrictMono fun i : Fin (N l + 1) => p l i t :=
    Fin.strictMono_iff_lt_succ.2 fun i => h.marker_lt l hl t ht i i.2
  have he : {x | (d x t).1 ≠ 3} = (fun k => p l k t) '' Ioo 0 (N l) := by
    ext x
    simp only [mem_ofPred_eq, h.special_iff l hl t ht x, mem_image, mem_Ioo]
    exact ⟨fun ⟨k, h0, h1, e⟩ => ⟨k, ⟨h0, h1⟩, e.symm⟩, fun ⟨k, ⟨h0, h1⟩, e⟩ => ⟨k, h0, h1, e.symm⟩⟩
  rw [he, InjOn.ncard_image fun i hi j hj e => congrArg Fin.val
    (hm.injective (a₁ := ⟨i, hi.2.trans (Nat.lt_succ_self _)⟩)
      (a₂ := ⟨j, hj.2.trans (Nat.lt_succ_self _)⟩) e), ← Finset.coe_Ioo, ncard_coe_finset,
    Nat.card_Ioo]
  omega

/-- A symmetry keeps the number of markers of the strips that it carries into one another. -/
theorem count_eq (h : IsStrips d m s N p) (hs : IsStripSymmetry d a b) {i j : ℕ} (hi : i < m)
    (hj : j < m) {t : ℝ} (ht : t ∈ Ioo (s i) (s (i + 1))) (hbt : b t ∈ Ioo (s j) (s (j + 1))) :
    N i = N j := by
  have ht01 : t ∈ Icc (0 : ℝ) 1 :=
    ⟨(h.level_mem hi.le).1.trans ht.1.le, ht.2.le.trans (h.level_mem hi).2⟩
  have hsurj : Function.Surjective fun x => a (x, t) :=
    (hs.pa_fst.continuous.comp (continuous_id.prodMk continuous_const)).surjective
      (Filter.tendsto_id.congr' ((Filter.eventually_ge_atTop 1).mono fun x hx =>
        (hs.fst_outside x t (.inr hx)).symm))
      (Filter.tendsto_id.congr' ((Filter.eventually_le_atBot 0).mono fun x hx =>
        (hs.fst_outside x t (.inl hx)).symm))
  rw [← h.ncard_special hi ht, ← h.ncard_special hj hbt,
    ← ncard_image_of_injective _ (hs.strictMono_fst t).injective]
  congr 2
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  simp only [(hs.strictMono_fst t).injective.mem_set_image, mem_ofPred_eq, hs.keeps x t ht01]

/-- A symmetry fixes every level. -/
theorem snd_level (h : IsStrips d m s N p) (hs : IsStripSymmetry d a b) {l : ℕ} (hl : l ≤ m) :
    b (s l) = s l := by
  refine eq_self_of_mapsTo_finite hs.strictMono_snd (S := s '' Iic m)
    ((finite_Iic m).image s) ?_ ⟨l, hl, rfl⟩
  rintro _ ⟨i, hi, rfl⟩
  by_cases h0 : i = 0
  · exact ⟨0, mem_Iic.2 (Nat.zero_le _), by rw [h0, h.level_zero, hs.snd_outside 0 (.inl le_rfl)]⟩
  by_cases hm : i = m
  · exact ⟨m, mem_Iic.2 le_rfl, by rw [hm, h.level_last, hs.snd_outside 1 (.inr le_rfl)]⟩
  have hb : b (s i) ∈ Icc (0 : ℝ) 1 := by
    have hm := hs.strictMono_snd.monotone
    constructor
    · exact (hs.snd_outside 0 (.inl le_rfl)).symm.le.trans (hm (h.level_mem hi).1)
    · exact (hm (h.level_mem hi).2).trans (hs.snd_outside 1 (.inr le_rfl)).le
  rcases h.exists_level_or_mem hb m le_rfl (hb.2.trans h.level_last.ge) with ⟨j, hj, e⟩ | ⟨j, hj, e⟩
  · exact ⟨j, hj, e.symm⟩
  · rcases h.exists_jump i (Nat.pos_of_ne_zero h0) (lt_of_le_of_ne hi hm) with ⟨x, hx⟩ | hne
    · refine absurd ?_ (h.no_line j hj _ e (a (x, s i)))
      rw [hs.keeps x _ (h.level_mem hi), hx]
    · -- the strips next to the level go into one strip
      have hi' : i < m := lt_of_le_of_ne hi hm
      have near : ∀ᶠ t in 𝓝 (s i), b t ∈ Ioo (s j) (s (j + 1)) :=
        hs.pa_snd.continuous.continuousAt (isOpen_Ioo.mem_nhds e)
      have h₁ : s (i - 1) < s i := by
        have := h.level_lt (i - 1) (by omega)
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at this
      obtain ⟨t, ht, hbt⟩ :=
        ((eventually_mem_set.2 (Ioo_mem_nhdsLT h₁)).and
            (near.filter_mono nhdsWithin_le_nhds)).exists
      obtain ⟨t', ht', hbt'⟩ :=
        ((eventually_mem_set.2 (Ioo_mem_nhdsGT (h.level_lt i hi'))).and
            (near.filter_mono nhdsWithin_le_nhds)).exists
      refine absurd ((h.count_eq hs (by omega) hj ?_ hbt).trans
        (h.count_eq hs hi' hj ht' hbt').symm) hne
      rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]

/-- A symmetry carries markers to markers. -/
theorem keeps_marker (h : IsStrips d m s N p) (hs : IsStripSymmetry d a b) {l : ℕ} (hl : l < m)
    {k : ℕ} (hk : k ≤ N l) :
    EqOn (fun t => a (p l k t, t)) (fun t => p l k (b t)) (Icc (s l) (s (l + 1))) := by
  classical
  have key : EqOn (fun t => a (p l k t, t)) (fun t => p l k (b t)) (Ioo (s l) (s (l + 1))) := by
    intro t ht
    have hl0 := (h.level_mem hl.le).1
    have hl1 := (h.level_mem hl).2
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hl0.trans ht.1.le, ht.2.le.trans hl1⟩
    have hbt : b t ∈ Ioo (s l) (s (l + 1)) :=
      ⟨(h.snd_level hs hl.le).symm.trans_lt (hs.strictMono_snd ht.1),
        (hs.strictMono_snd ht.2).trans_eq (h.snd_level hs hl)⟩
    have hmono : ∀ {t'}, t' ∈ Ioo (s l) (s (l + 1)) →
        StrictMono fun i : Fin (N l + 1) => p l i t' := fun ht' =>
      Fin.strictMono_iff_lt_succ.2 fun i => h.marker_lt l hl _ ht' i i.2
    have hex : ∀ i : Fin (N l + 1), ∃ j : Fin (N l + 1), a (p l i t, t) = p l j (b t) := by
      intro i
      by_cases h0 : (i : ℕ) = 0
      · exact ⟨i, by rw [h0, h.marker_zero l hl, h.marker_zero l hl,
          hs.fst_outside _ _ (.inl le_rfl)]⟩
      by_cases hN : (i : ℕ) = N l
      · exact ⟨i, by rw [hN, h.marker_last l hl, h.marker_last l hl,
          hs.fst_outside _ _ (.inr le_rfl)]⟩
      obtain ⟨j, -, hj, e⟩ := (h.special_iff l hl _ hbt _).1 (by
        rw [hs.keeps _ _ ht01]
        exact (h.special_iff l hl t ht _).2 ⟨i, Nat.pos_of_ne_zero h0, by omega, rfl⟩)
      exact ⟨⟨j, by omega⟩, e⟩
    choose g hg using hex
    have hgm : StrictMono g := fun i j hij => by
      rw [← (hmono hbt).lt_iff_lt, ← hg, ← hg]
      exact hs.strictMono_fst t (hmono ht hij)
    have := hg ⟨k, by omega⟩
    rwa [eq_self_of_strictMono_fin hgm] at this
  have hp := (h.pa_marker l hl k hk).continuous
  refine key.of_subset_closure ?_ ?_ Ioo_subset_Icc_self ?_
  · exact (hs.pa_fst.continuous.comp (hp.prodMk continuous_id)).continuousOn
  · exact (hp.comp hs.pa_snd.continuous).continuousOn
  · rw [closure_Ioo (h.level_lt l hl).ne]

/-- A symmetry fixes the special points of each level. -/
theorem fst_special (h : IsStrips d m s N p) (hs : IsStripSymmetry d a b) {l : ℕ} (hl : l ≤ m)
    {x : ℝ} (hx : x = 0 ∨ x = 1 ∨ (d x (s l)).1 ≠ 3) : a (x, s l) = x := by
  rcases hx with rfl | rfl | hx
  · exact hs.fst_outside _ _ (.inl le_rfl)
  · exact hs.fst_outside _ _ (.inr le_rfl)
  · refine eq_self_of_mapsTo_finite (hs.strictMono_fst (s l)) (h.finite_special l hl)
      (fun y hy => ?_) hx
    have e := hs.keeps y _ (h.level_mem hl)
    rw [h.snd_level hs hl] at e
    simpa only [mem_ofPred_eq, e] using hy

/-- Points between a point and its image at a level carry the same label. -/
theorem keeps_level (h : IsStrips d m s N p) (hs : IsStripSymmetry d a b) {l : ℕ} (hl : l ≤ m)
    (t x : ℝ) : d (blend 1 t x (a (x, s l))) (s l) = d x (s l) := by
  refine h.eq_of_position_level l hl _ _ fun y => ?_
  have hy := h.fst_special hs hl y.2
  have hm : StrictMono fun x => blend 1 t x (a (x, s l)) :=
    blend_strictMono 1 t strictMono_id (hs.strictMono_fst _)
  have e : blend 1 t (y : ℝ) (a (y, s l)) = y := by rw [hy, blend_self]
  dsimp only
  constructor
  · conv_lhs => rw [← e]
    exact hm.le_iff_le
  · conv_lhs => rw [← e]
    exact hm.le_iff_le

end IsStrips

/-- A symmetry of a strip diagram is joined to the identity by a piecewise affine family keeping
the diagram, each member increasing and onto along every level, the levels following the blend. -/
theorem exists_strip_isotopy (h : IsStrips d m s N p) (hs : IsStripSymmetry d a b) :
    ∃ A : ℝ × (Fin 2 → ℝ) → ℝ, IsFacePath a b A ∧
      ∀ x e, e 0 ∈ Icc (0 : ℝ) 1 → d (A (x, e)) (levelBlend b e) = d x (e 0) := by
  suffices H : ∀ l ≤ m, ∃ A : ℝ × (Fin 2 → ℝ) → ℝ, IsPiecewiseAffine A ∧
      (∀ e, StrictMono fun x => A (x, e)) ∧ (∀ e, Function.Surjective fun x => A (x, e)) ∧
      (∀ x e, x ≤ 0 ∨ 1 ≤ x → A (x, e) = x) ∧
      (∀ x t, A (x, ![t, 0]) = x) ∧ (∀ x, ∀ t ≤ s l, A (x, ![t, 1]) = a (x, t)) ∧
      (∀ x e, e 0 ≤ 0 → A (x, e) = blend 1 (e 1) x (a (x, e 0))) ∧
      (∀ x e, s l ≤ e 0 → A (x, e) = blend 1 (e 1) x (a (x, s l))) ∧
      ∀ x e, e 0 ∈ Icc (0 : ℝ) (s l) → d (A (x, e)) (levelBlend b e) = d x (e 0) by
    obtain ⟨A, hA, hm, hS, ho, h0, h1, hlo, hhi, hk⟩ := H m le_rfl
    rw [h.level_last] at h1 hhi hk
    have top : ∀ x t, 1 ≤ t → a (x, t) = a (x, 1) := fun x t ht => by
      rw [← hs.fst_clamp x t, min_eq_left ht, max_eq_right zero_le_one]
    refine ⟨A, ⟨hA, hm, hS, ho, h0, fun x t => ?_, fun x e he => ?_,
      hs.pa_snd, hs.strictMono_snd, hs.snd_outside⟩, hk⟩
    · rcases le_total t 1 with ht | ht
      · exact h1 x t ht
      · rw [hhi x ![t, 1] ht, top x t ht]
        exact blend_one _ _ _
    · rcases he with he | he
      · exact hlo x e he
      · rw [hhi x e he, top x _ he]
  have bound : ∀ x t, |x - a (x, t)| ≤ 1 := fun x t =>
    abs_sub_le_one_of_fixed_outside (hs.strictMono_fst t) (fun y hy => hs.fst_outside y t hy) x
  intro l hl
  induction l with
  | zero =>
    refine ⟨fun z => blend 1 (z.2 1) z.1 (a (z.1, 0)),
      IsPiecewiseAffine.blend 1 (IsPiecewiseAffine.snd.apply 1) IsPiecewiseAffine.fst
        (hs.pa_fst.comp (IsPiecewiseAffine.fst.prodMk (IsPiecewiseAffine.const _))),
      fun e => blend_strictMono 1 _ strictMono_id (hs.strictMono_fst _), fun e => ?_,
      fun x e hx => by simp [hs.fst_outside x _ hx, blend_self],
      fun x t => blend_zero (bound _ _), fun x t ht => ?_, fun x e he => ?_,
      fun x e _ => by rw [h.level_zero], fun x e he => ?_⟩
    · have out : ∀ x, x ≤ 0 ∨ 1 ≤ x → x = blend 1 (e 1) x (a (x, 0)) := fun x hx => by
        rw [hs.fst_outside x _ hx, blend_self]
      exact ((IsPiecewiseAffine.blend 1 (IsPiecewiseAffine.const _) IsPiecewiseAffine.id
        (hs.pa_fst.comp (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const _)))).continuous
        ).surjective
        (Filter.tendsto_id.congr' ((Filter.eventually_ge_atTop 1).mono fun x hx => out x (.inr hx)))
        (Filter.tendsto_id.congr' ((Filter.eventually_le_atBot 0).mono fun x hx => out x (.inl hx)))
    · rw [h.level_zero] at ht
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, blend_one]
      rw [← hs.fst_clamp x t, max_eq_left ((min_le_right _ _).trans ht)]
    · simp only
      rw [← hs.fst_clamp x (e 0), max_eq_left ((min_le_right _ _).trans he)]
    · rw [h.level_zero] at he
      have he0 : e 0 = 0 := le_antisymm he.2 he.1
      have := h.keeps_level hs (Nat.zero_le m) (e 1) x
      rw [h.level_zero] at this
      simpa [levelBlend, he0, hs.snd_outside 0 (.inl le_rfl), blend_self] using this
  | succ l ih =>
    obtain ⟨A, hA, hm, hS, ho, hz, h1, hlo, hhi, hk⟩ := ih (Nat.le_of_succ_le hl)
    have hlm : l < m := hl
    set u := s l
    set v := s (l + 1)
    have huv : u < v := h.level_lt l hlm
    have hu := h.level_mem hlm.le
    have hv := h.level_mem (l := l + 1) hl
    set c : ℝ → ℝ := fun t => max u (min v t) with hc
    have c_mem : ∀ t, c t ∈ Icc u v := fun t =>
      ⟨le_max_left _ _, max_le huv.le (min_le_left _ _)⟩
    have c_of : ∀ t ∈ Icc u v, c t = t := fun t ht => by
      simp only [hc, min_eq_right ht.2, max_eq_right ht.1]
    have c_clamp : ∀ t, c (max 0 (min 1 t)) = c t := fun t => by
      simp only [hc]
      rcases le_total t 0 with h0 | h0
      · rw [max_eq_left ((min_le_right _ _).trans h0),
          max_eq_left ((min_le_right _ _).trans hu.1),
          max_eq_left ((min_le_right _ _).trans (h0.trans hu.1))]
      rcases le_total 1 t with h1 | h1
      · rw [min_eq_left h1, max_eq_right zero_le_one, min_eq_left hv.2, min_eq_left (hv.2.trans h1)]
      · rw [min_eq_right h1, max_eq_right h0]
    set b' : ℝ → ℝ := fun t => b (c t) + (t - c t) with hb'
    have bu : b u = u := h.snd_level hs hlm.le
    have bv : b v = v := h.snd_level hs (l := l + 1) hl
    have b_mem : ∀ t ∈ Icc u v, b t ∈ Icc u v := fun t ht =>
      ⟨bu.symm.le.trans (hs.strictMono_snd.monotone ht.1),
        (hs.strictMono_snd.monotone ht.2).trans bv.le⟩
    have b'_out : ∀ t, t ≤ u ∨ v ≤ t → b' t = t := fun t ht => by
      rcases ht with ht | ht
      · simp only [hb', show c t = u from max_eq_left ((min_le_right _ _).trans ht), bu]; ring
      · simp only [hb', show c t = v by simp [hc, min_eq_left ht, huv.le], bv]; ring
    have b'_mid : ∀ t ∈ Icc u v, b' t = b t := fun t ht => by simp [hb', c_of t ht]
    have hcpa : IsPiecewiseAffine c := (IsPiecewiseAffine.const u).max
      ((IsPiecewiseAffine.const v).min IsPiecewiseAffine.id)
    have hface : FaceSymmetry (N l) (fun k t => p l k (c t)) (fun z => a (z.1, c z.2)) b' := by
      refine ⟨fun k hk => (h.pa_marker l hlm k hk).comp hcpa,
        fun k _ t => by simp only [c_clamp], fun t => h.marker_zero l hlm _,
        fun t => h.marker_last l hlm _,
        fun k hk t => h.marker_le l hlm _ (c_mem t) k hk,
        hs.pa_fst.comp (IsPiecewiseAffine.fst.prodMk (hcpa.comp IsPiecewiseAffine.snd)),
        (hs.pa_snd.comp hcpa).add (IsPiecewiseAffine.id.sub hcpa),
        fun t => hs.strictMono_fst (c t), fun t t' htt => ?_,
        fun x t hx => hs.fst_outside x _ hx, fun t ht => b'_out t ?_, fun k hk t => ?_,
        fun k hk t t' ht' => ?_⟩
      · have h1 : c t ≤ c t' := max_le_max le_rfl (min_le_min le_rfl htt.le)
        have h2 : t - c t ≤ t' - c t' := by
          simp only [hc]
          grind
        rcases h1.eq_or_lt with e | e
        · simp only [hb', e]; linarith
        · have := hs.strictMono_snd e
          simp only [hb']; linarith
      · rcases ht with ht | ht
        · exact .inl (ht.trans hu.1)
        · exact .inr (hv.2.trans ht)
      · show a (p l k (c t), c t) = p l k (c (b' t))
        rw [show a (p l k (c t), c t) = p l k (b (c t)) from h.keeps_marker hs hlm hk (c_mem t)]
        congr 1
        by_cases ht : t ∈ Icc u v
        · rw [b'_mid t ht, c_of t ht, c_of _ (b_mem t ht)]
        · have ht' : t ≤ u ∨ v ≤ t := by
            by_contra hn
            rw [not_or, not_le, not_le] at hn
            exact ht ⟨hn.1.le, hn.2.le⟩
          rw [b'_out t ht']
          rcases ht' with ht' | ht'
          · simp only [show c t = u from max_eq_left ((min_le_right _ _).trans ht'), bu]
          · simp only [show c t = v by simp [hc, min_eq_left ht', huv.le], bv]
      · by_cases ht : t ∈ Ioo u v
        · have hbt : b' t ∈ Ioo u v := by
            rw [b'_mid t (Ioo_subset_Icc_self ht)]
            exact ⟨bu.symm.trans_lt (hs.strictMono_snd ht.1),
              (hs.strictMono_snd ht.2).trans_eq bv⟩
          have ht'' : t' ∈ Ioo u v := ordConnected_Ioo.uIcc_subset ht hbt ht'
          simp only [c_of _ (Ioo_subset_Icc_self ht), c_of _ (Ioo_subset_Icc_self ht'')]
          exact iff_of_false (h.marker_lt l hlm t ht k hk).ne (h.marker_lt l hlm t' ht'' k hk).ne
        · have : b' t = t := b'_out t (by
            by_contra hn
            rw [not_or, not_le, not_le] at hn
            exact ht hn)
          rw [this, uIcc_self, mem_singleton_iff] at ht'
          rw [ht']
    obtain ⟨B, hB, hBm, hBs, hBo, hB0, hB1, hBk, hBe⟩ := exists_face_isotopy hface
    have agree : ∀ z : ℝ × (Fin 2 → ℝ), z.2 0 = u → A z = B z := by
      rintro ⟨x, e⟩ he
      replace he : e 0 = u := he
      rw [hhi x e he.ge, hBe x e (by rw [he]; exact b'_out u (.inl le_rfl))]
      simp only [he, c_of u ⟨le_rfl, huv.le⟩]
    refine ⟨fun z => if z.2 0 ≤ u then A z else B z,
      IsPiecewiseAffine.if_le hA hB ((continuous_apply 0).comp continuous_snd) continuous_const
        agree, fun e => ?_, fun e => ?_, fun x e hx => ?_, fun x t => ?_, fun x t ht => ?_,
      fun x e he => ?_, fun x e he => ?_, fun x e he => ?_⟩
    · by_cases he : e 0 ≤ u <;> simp only [he, if_true, if_false]
      exacts [hm e, hBm e]
    · by_cases he : e 0 ≤ u <;> simp only [he, if_true, if_false]
      exacts [hS e, hBs e]
    · simp only
      split_ifs
      exacts [ho x e hx, hBo x e hx]
    · simp only
      split_ifs
      exacts [hz x t, hB0 x t]
    · show (if (![t, 1] : Fin 2 → ℝ) 0 ≤ u then _ else _) = _
      by_cases h' : t ≤ u
      · rw [if_pos (show (![t, 1] : Fin 2 → ℝ) 0 ≤ u from h')]
        exact h1 x t h'
      · rw [if_neg (show ¬(![t, 1] : Fin 2 → ℝ) 0 ≤ u from h'), hB1]
        simp only [c_of t ⟨(not_le.1 h').le, ht⟩]
    · show (if e 0 ≤ u then _ else _) = _
      rw [if_pos (he.trans hu.1)]
      exact hlo x e he
    · show (if e 0 ≤ u then _ else _) = _
      rw [if_neg (not_le.2 (huv.trans_le he))]
      rw [hBe x e (b'_out _ (.inr he))]
      simp only [show c (e 0) = v by simp [hc, min_eq_left he, huv.le]]
    · by_cases h' : e 0 ≤ u
      · simp only [if_pos h']
        exact hk x e ⟨he.1, h'⟩
      simp only [if_neg h']
      rcases eq_or_lt_of_le he.2 with h'' | h''
      · have : levelBlend b e = v := by simp [levelBlend, h'', bv, blend_self, v]
        rw [hBe x e (by rw [h'']; exact b'_out v (.inr le_rfl)), this, h'']
        simp only [c_of v ⟨huv.le, le_rfl⟩]
        exact h.keeps_level hs (l := l + 1) hl _ _
      · have ht : e 0 ∈ Ioo u v := ⟨not_le.1 h', h''⟩
        have hlb : levelBlend b' e = levelBlend b e := by
          simp [levelBlend, b'_mid _ (Ioo_subset_Icc_self ht)]
        have hbt : b (e 0) ∈ Ioo u v :=
          ⟨bu.symm.trans_lt (hs.strictMono_snd ht.1), (hs.strictMono_snd ht.2).trans_eq bv⟩
        have hL : levelBlend b e ∈ Ioo u v :=
          ordConnected_Ioo.uIcc_subset ht hbt (blend_mem_uIcc _ _ _ _)
        refine h.eq_of_position l hlm _ hL _ ht _ _ fun k => ?_
        have hkk := hBk k (Nat.le_of_lt_succ k.2) e
        simp only [hlb, c_of _ (Ioo_subset_Icc_self ht), c_of _ (Ioo_subset_Icc_self hL)] at hkk
        dsimp only
        rw [← hkk]
        exact ⟨(hBm e).le_iff_le, (hBm e).le_iff_le⟩

end DefectTQFT

end
