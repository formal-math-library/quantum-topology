import Canon.Lemmas.DefectTQFT.Gray.Blend
import Canon.Lemmas.DefectTQFT.Gray.FibreInverse
import Canon.Lemmas.DefectTQFT.Gray.Rigid.Alexander

/-!
# Rigidity of parallel lines in a rectangle

A piecewise affine homeomorphism of the plane, the identity outside an open rectangle, that keeps
finitely many vertical lines is joined to the identity through such homeomorphisms. First the
motion along each line is undone in a band around it; what then remains fixes the lines and is
undone in each of the rectangles between them by the Alexander trick.

## Main definitions and results

* `DefectTQFT.IsLineTrack g C a b T`: the track `T` joins the identity to `g` through maps that
  are the identity outside `(a, b) × (0, 1)` and keep the lines at `C`.
* `DefectTQFT.IsLineTrack.apply_fst_eq_iff`: the stages keep the complement of the lines.
* `DefectTQFT.exists_lineTrack`: rigidity.
-/

open Set

noncomputable section

namespace DefectTQFT

/-- The track `T` joins the identity to `g` through homeomorphisms of the plane that are the
identity outside `(a, b) × (0, 1)` and keep the vertical lines through `C`. -/
structure IsLineTrack (g : ℝ × ℝ → ℝ × ℝ) (C : Set ℝ) (a b : ℝ)
    (T : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)) : Prop where
  isPiecewiseAffine : IsPiecewiseAffine T
  isPiecewiseAffine_symm : IsPiecewiseAffine T.symm
  time : ∀ z, (T z).2 = z.2
  start : ∀ p, ∀ s ≤ 0, T (p, s) = (p, s)
  stop : ∀ p s, 1 ≤ s → T (p, s) = (g p, s)
  outside : ∀ p : ℝ × ℝ, p.1 ∉ Ioo a b ∨ p.2 ∉ Ioo 0 1 → ∀ s, T (p, s) = (p, s)
  lines : ∀ c ∈ C, ∀ y s, (T ((c, y), s)).1.1 = c

namespace IsLineTrack

variable {g h : ℝ × ℝ → ℝ × ℝ} {C C' : Set ℝ} {a b a' b' : ℝ}
  {T S : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)}

/-- Two tracks follow one another. -/
theorem trans (hT : IsLineTrack g C a b T) (hS : IsLineTrack h C a b S) :
    IsLineTrack (fun p => h (g p)) C a b (T.trans S) where
  isPiecewiseAffine := hS.isPiecewiseAffine.comp hT.isPiecewiseAffine
  isPiecewiseAffine_symm := hT.isPiecewiseAffine_symm.comp hS.isPiecewiseAffine_symm
  time z := (hS.time _).trans (hT.time z)
  start p s hs := by
    show S (T (p, s)) = _
    rw [hT.start p s hs, hS.start p s hs]
  stop p s hs := by
    show S (T (p, s)) = _
    rw [hT.stop p s hs, hS.stop _ s hs]
  outside p hp s := by
    show S (T (p, s)) = _
    rw [hT.outside p hp s, hS.outside p hp s]
  lines c hc y s := by
    show (S (T ((c, y), s))).1.1 = c
    have e : T ((c, y), s) = ((c, (T ((c, y), s)).1.2), s) :=
      Prod.ext (Prod.ext (hT.lines c hc y s) rfl) (hT.time _)
    rw [e]
    exact hS.lines c hc _ s

/-- A track in a smaller rectangle keeping more lines. -/
theorem mono (hT : IsLineTrack g C a b T) (ha : a' ≤ a) (hb : b ≤ b')
    (hC : ∀ c ∈ C', c ∈ C ∨ c ∉ Ioo a b) : IsLineTrack g C' a' b' T where
  __ := hT
  outside p hp s := hT.outside p (hp.imp_left fun h h' =>
    h ⟨lt_of_le_of_lt ha h'.1, lt_of_lt_of_le h'.2 hb⟩) s
  lines c hc y s := by
    rcases hC c hc with h | h
    · exact hT.lines c h y s
    · rw [hT.outside (c, y) (.inl h) s]

/-- Every stage carries each line onto itself. -/
theorem apply_fst_eq_iff (hT : IsLineTrack g C a b T) {c : ℝ} (hc : c ∈ C) (p : ℝ × ℝ) (s : ℝ) :
    (T (p, s)).1.1 = c ↔ p.1 = c := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · let f : ℝ → ℝ := fun y => (T ((c, y), s)).1.2
    have hout : ∀ y, y ∉ Ioo (0 : ℝ) 1 → f y = y := fun y hy => by
      simp only [f, hT.outside (c, y) (.inr hy) s]
    have hf : Function.Surjective f :=
      (continuous_snd.comp (continuous_fst.comp (T.continuous.comp
        ((continuous_const.prodMk continuous_id).prodMk continuous_const)))).surjective
        (Filter.tendsto_id.congr' ((Filter.eventually_ge_atTop 1).mono fun y hy =>
          (hout y fun h => absurd h.2 (not_lt.2 hy)).symm))
        (Filter.tendsto_id.congr' ((Filter.eventually_le_atBot 0).mono fun y hy =>
          (hout y fun h => absurd h.1 (not_lt.2 hy)).symm))
    obtain ⟨y, hy⟩ := hf (T (p, s)).1.2
    have : T ((c, y), s) = T (p, s) :=
      Prod.ext (Prod.ext ((hT.lines c hc y s).trans h.symm) hy)
        ((hT.time _).trans (hT.time (p, s)).symm)
    exact (congrArg (fun z => z.1.1) (T.injective this)).symm
  · rw [show p = (c, p.2) from Prod.ext h rfl]
    exact hT.lines c hc p.2 s

end IsLineTrack

/-- Next to a fixed line a homeomorphism that is the identity far away keeps both sides. -/
theorem apply_fst_le_iff_of_fixed {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {a b c : ℝ}
    (hfix : ∀ p : ℝ × ℝ, p.1 ∉ Ioo a b → g p = p) (hc : ∀ y, g (c, y) = (c, y)) (hc' : c ∈ Icc a b)
    (p : ℝ × ℝ) : (g p).1 ≤ c ↔ p.1 ≤ c := by
  have key : ∀ x y : ℝ, x ≠ c → ((g (x, y)).1 < c ↔ x < c) := by
    intro x y hx
    have hne : ∀ r : ℝ, r ≠ c → (g (r, y)).1 ≠ c := fun r hr h => hr (by
      have e : g (r, y) = g (c, (g (r, y)).2) := by rw [hc, ← h]
      exact congrArg Prod.fst (g.injective e))
    have hcont : Continuous fun r => (g (r, y)).1 :=
      continuous_fst.comp (g.continuous.comp (continuous_id.prodMk continuous_const))
    rcases lt_or_gt_of_ne hx with h | h
    · refine iff_of_true ?_ h
      by_contra hn
      have h0 : (g (min (a - 1) x, y)).1 < c := by
        rw [hfix (min (a - 1) x, y) fun hh => by linarith [hh.1, min_le_left (a - 1) x]]
        linarith [hc'.1, min_le_left (a - 1) x]
      obtain ⟨r, hr, e⟩ := intermediate_value_Icc (min_le_right (a - 1) x) hcont.continuousOn
        (show c ∈ Icc (g (min (a - 1) x, y)).1 (g (x, y)).1 from ⟨h0.le, not_lt.1 hn⟩)
      exact hne r (hr.2.trans_lt h).ne e
    · refine iff_of_false (fun hlt => ?_) h.not_gt
      have h0 : c < (g (max (b + 1) x, y)).1 := by
        rw [hfix (max (b + 1) x, y) fun hh => by linarith [hh.2, le_max_left (b + 1) x]]
        linarith [hc'.2, le_max_left (b + 1) x]
      obtain ⟨r, hr, e⟩ := intermediate_value_Icc (le_max_right (b + 1) x) hcont.continuousOn
        (show c ∈ Icc (g (x, y)).1 (g (max (b + 1) x, y)).1 from ⟨hlt.le, h0.le⟩)
      exact hne r (h.trans_le hr.1).ne' e
  obtain ⟨x, y⟩ := p
  rcases eq_or_ne x c with rfl | hx
  · simp [hc]
  · have hne : (g (x, y)).1 ≠ c := fun h => hx (by
      have e : g (x, y) = g (c, (g (x, y)).2) := by rw [hc, ← h]
      exact congrArg Prod.fst (g.injective e))
    simp only [le_iff_lt_or_eq, hne, hx, or_false]
    exact key x y hx

/-- The half of a homeomorphism on one side of a fixed line. -/
theorem exists_half {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hg : IsPiecewiseAffine g)
    (hg' : IsPiecewiseAffine g.symm) {a b c : ℝ}
    (hfix : ∀ p : ℝ × ℝ, p.1 ∉ Ioo a b → g p = p) (hc : ∀ y, g (c, y) = (c, y))
    (hc' : c ∈ Icc a b) :
    ∃ l r : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPiecewiseAffine l ∧ IsPiecewiseAffine l.symm ∧
      IsPiecewiseAffine r ∧ IsPiecewiseAffine r.symm ∧
      (∀ p, l p = if p.1 ≤ c then g p else p) ∧ (∀ p, r p = if p.1 ≤ c then p else g p) ∧
      ∀ p, r (l p) = g p := by
  have side := apply_fst_le_iff_of_fixed hfix hc hc'
  have hc'' : ∀ y, g.symm (c, y) = (c, y) := fun y => by rw [g.symm_apply_eq, hc]
  have side' : ∀ p, (g.symm p).1 ≤ c ↔ p.1 ≤ c := fun p => by
    rw [← side (g.symm p), g.apply_symm_apply]
  have glue : ∀ (u v : (ℝ × ℝ) → ℝ × ℝ), IsPiecewiseAffine u → IsPiecewiseAffine v →
      (∀ y, u (c, y) = v (c, y)) →
      IsPiecewiseAffine fun p : ℝ × ℝ => if p.1 ≤ c then u p else v p := fun u v hu hv h =>
    IsPiecewiseAffine.if_le hu hv continuous_fst continuous_const fun p hp => by
      rw [show p = (c, p.2) from Prod.ext hp rfl]
      exact h p.2
  have l₁ := glue g (fun p => p) hg IsPiecewiseAffine.id hc
  have l₂ := glue g.symm (fun p => p) hg' IsPiecewiseAffine.id hc''
  have r₁ := glue (fun p => p) g IsPiecewiseAffine.id hg fun y => (hc y).symm
  have r₂ := glue (fun p => p) g.symm IsPiecewiseAffine.id hg' fun y => (hc'' y).symm
  refine ⟨{ toFun := fun p => if p.1 ≤ c then g p else p
            invFun := fun p => if p.1 ≤ c then g.symm p else p
            left_inv := fun p => by
              by_cases h : p.1 ≤ c
              · simp [h, (side p).2 h]
              · simp [h]
            right_inv := fun p => by
              by_cases h : p.1 ≤ c
              · simp [h, (side' p).2 h]
              · simp [h]
            continuous_toFun := l₁.continuous
            continuous_invFun := l₂.continuous },
          { toFun := fun p => if p.1 ≤ c then p else g p
            invFun := fun p => if p.1 ≤ c then p else g.symm p
            left_inv := fun p => by
              by_cases h : p.1 ≤ c
              · simp [h]
              · simp [h, mt (side p).1 h]
            right_inv := fun p => by
              by_cases h : p.1 ≤ c
              · simp [h]
              · simp [h, mt (side' p).1 h]
            continuous_toFun := r₁.continuous
            continuous_invFun := r₂.continuous },
    l₁, l₂, r₁, r₂, fun _ => rfl, fun _ => rfl, fun p => ?_⟩
  show (if (if p.1 ≤ c then g p else p).1 ≤ c then (if p.1 ≤ c then g p else p)
    else g (if p.1 ≤ c then g p else p)) = g p
  by_cases h : p.1 ≤ c <;> simp [h, side p]

/-- A homeomorphism that fixes the lines is undone strip by strip. -/
theorem exists_lineTrack_of_fixed (C : Finset ℝ) :
    ∀ {a b : ℝ}, a ≤ b → ↑C ⊆ Icc a b → ∀ (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), IsPiecewiseAffine g →
      IsPiecewiseAffine g.symm → (∀ p : ℝ × ℝ, p.1 ∉ Ioo a b ∨ p.2 ∉ Ioo 0 1 → g p = p) →
      (∀ c ∈ C, ∀ y, g (c, y) = (c, y)) → ∃ T, IsLineTrack g C a b T := by
  induction C using Finset.strongInduction with
  | _ C ih =>
    intro a b hab hC g hg hg' hfix hlines
    rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · obtain ⟨T, hT, hT', htime, hstart, hstop, hout⟩ := exists_alexanderTrack g hg hg'
        (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1))
        ((convex_Icc a b).prod (convex_Icc 0 1)) ⟨(a, 0), ⟨le_rfl, hab⟩, le_rfl, zero_le_one⟩
        fun x hx => hfix x (by
          simp only [mem_prod, not_and_or] at hx
          exact hx.imp (fun h h' => h (Ioo_subset_Icc_self h'))
            fun h h' => h (Ioo_subset_Icc_self h'))
      refine ⟨T, hT, hT', htime, hstart, hstop, fun p hp s => ?_, fun c hc => absurd hc (by simp)⟩
      by_cases hK : p ∈ Icc a b ×ˢ Icc (0 : ℝ) 1
      · -- a point of the sides is the limit of points outside
        have hcl : p ∈ closure (Icc a b ×ˢ Icc (0 : ℝ) 1)ᶜ := by
          rw [closure_compl, mem_compl_iff, interior_prod_eq, interior_Icc, interior_Icc,
            mem_prod, not_and_or]
          exact hp
        exact closure_minimal (fun q hq => hout q hq s)
          (isClosed_eq (T.continuous.comp (continuous_id.prodMk continuous_const))
            (continuous_id.prodMk continuous_const)) hcl
      · exact hout p hK s
    · have hcm := hC hc
      have hfix₁ : ∀ p : ℝ × ℝ, p.1 ∉ Ioo a b → g p = p := fun p hp => hfix p (.inl hp)
      obtain ⟨l, r, hl, hl', hr, hr', el, er, hrl⟩ := exists_half hg hg' hfix₁ (hlines c hc) hcm
      have sub : C.erase c ⊂ C := Finset.erase_ssubset hc
      let C₁ := (C.erase c).filter fun x => x < c
      let C₂ := (C.erase c).filter fun x => c < x
      have h₁ : C₁ ⊂ C := lt_of_le_of_lt (Finset.filter_subset _ _) sub
      have h₂ : C₂ ⊂ C := lt_of_le_of_lt (Finset.filter_subset _ _) sub
      obtain ⟨S, hS⟩ := ih C₁ h₁ (b := c) hcm.1
        (fun x hx => by
          simp only [C₁, Finset.coe_filter, Finset.mem_erase, mem_ofPred_eq] at hx
          exact ⟨(hC hx.1.2).1, hx.2.le⟩) l hl hl'
        (fun p hp => by
          rw [el]
          split_ifs with h
          · rcases hp with hp | hp
            · rcases eq_or_lt_of_le h with e | e
              · rw [show p = (c, p.2) from Prod.ext e rfl]
                exact hlines c hc p.2
              · exact hfix₁ p fun hh => hp ⟨hh.1, e⟩
            · exact hfix p (.inr hp)
          · rfl)
        fun x hx y => by
          simp only [C₁, Finset.mem_filter, Finset.mem_erase] at hx
          rw [el, if_pos hx.2.le, hlines x hx.1.2]
      obtain ⟨R, hR⟩ := ih C₂ h₂ (a := c) hcm.2
        (fun x hx => by
          simp only [C₂, Finset.coe_filter, Finset.mem_erase, mem_ofPred_eq] at hx
          exact ⟨hx.2.le, (hC hx.1.2).2⟩) r hr hr'
        (fun p hp => by
          rw [er]
          split_ifs with h
          · rfl
          · rcases hp with hp | hp
            · exact hfix₁ p fun hh => hp ⟨not_le.1 h, hh.2⟩
            · exact hfix p (.inr hp))
        fun x hx y => by
          simp only [C₂, Finset.mem_filter, Finset.mem_erase] at hx
          rw [er, if_neg hx.2.not_ge, hlines x hx.1.2]
      have key : ∀ x ∈ C, (x ∈ C₁ ∨ x ∉ Ioo a c) ∧ (x ∈ C₂ ∨ x ∉ Ioo c b) := fun x hx => by
        simp only [C₁, C₂, Finset.mem_filter, Finset.mem_erase, mem_Ioo]
        constructor
        · by_cases h : x < c
          · exact .inl ⟨⟨h.ne, hx⟩, h⟩
          · exact .inr fun h' => h h'.2
        · by_cases h : c < x
          · exact .inl ⟨⟨h.ne', hx⟩, h⟩
          · exact .inr fun h' => h h'.1
      have hT := (hS.mono le_rfl hcm.2 fun x hx => (key x hx).1).trans
        (hR.mono hcm.1 le_rfl fun x hx => (key x hx).2)
      exact ⟨_, funext hrl ▸ hT⟩

/-- An increasing motion along one vertical line, spread in a band around it. -/
theorem exists_bandTrack {ρ : ℝ → ℝ} (hρ : IsPiecewiseAffine ρ) (hmono : StrictMono ρ)
    (hout : ∀ y, y ∉ Ioo (0 : ℝ) 1 → ρ y = y) {a b c w : ℝ} (hw : 0 < w) (ha : a ≤ c - w)
    (hb : c + w ≤ b) {C : Set ℝ} :
    ∃ (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (T : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)),
      IsPiecewiseAffine h ∧ IsPiecewiseAffine h.symm ∧ IsLineTrack h C a b T ∧
      (∀ p, (h p).1 = p.1) ∧ (∀ y, h (c, y) = (c, ρ y)) ∧
      ∀ p : ℝ × ℝ, w ≤ |p.1 - c| → h p = p := by
  have hρ01 : ∀ y, |ρ y - y| ≤ 1 := fun y => by
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · have h₀ := hmono hy.1
      have h₁ := hmono hy.2
      rw [hout 0 (by simp)] at h₀
      rw [hout 1 (by simp)] at h₁
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2]
    · simp [hout y hy]
  let f : ℝ × (ℝ × ℝ) → ℝ := fun q =>
    blend 1 (max (|q.2.1 - c| * w⁻¹) (1 - q.2.2)) (ρ q.1) q.1
  have px : IsPiecewiseAffine fun q : ℝ × (ℝ × ℝ) => q.2.1 - c :=
    (IsPiecewiseAffine.fst.comp IsPiecewiseAffine.snd).sub (IsPiecewiseAffine.const c)
  have pt : IsPiecewiseAffine fun q : ℝ × (ℝ × ℝ) => max (|q.2.1 - c| * w⁻¹) (1 - q.2.2) := by
    refine IsPiecewiseAffine.max ?_ ((IsPiecewiseAffine.const 1).sub
      (IsPiecewiseAffine.snd.comp IsPiecewiseAffine.snd))
    simpa only [abs_eq_max_neg] using (px.max px.neg).mul_const w⁻¹
  have pf : IsPiecewiseAffine f :=
    IsPiecewiseAffine.blend 1 pt (hρ.comp IsPiecewiseAffine.fst) IsPiecewiseAffine.fst
  have mf : ∀ e, StrictMono fun y => f (y, e) := fun e _ _ h =>
    blend_lt_blend (hmono h) h
  have of : ∀ y e, y ∉ Ioo (0 : ℝ) 1 → f (y, e) = y := fun y e hy => by
    simp only [f, hout y hy, blend_self]
  have sf : ∀ e, Function.Surjective fun y => f (y, e) := fun e =>
    (pf.continuous.comp (continuous_id.prodMk continuous_const)).surjective
      (Filter.tendsto_id.congr' ((Filter.eventually_ge_atTop 1).mono fun y hy =>
        (of y e fun h => absurd h.2 (not_lt.2 hy)).symm))
      (Filter.tendsto_id.congr' ((Filter.eventually_le_atBot 0).mono fun y hy =>
        (of y e fun h => absurd h.1 (not_lt.2 hy)).symm))
  have still : ∀ y x s, w ≤ |x - c| ∨ s ≤ 0 → f (y, x, s) = y := fun y x s h => by
    have ht : 1 ≤ max (|x - c| * w⁻¹) (1 - s) := by
      rcases h with h | h
      · refine le_max_of_le_left ?_
        rwa [← div_eq_mul_inv, le_div_iff₀ hw, one_mul]
      · exact le_max_of_le_right (by linarith)
    simp only [f, blend, max_eq_right (show (1 : ℝ) * (1 - max (|x - c| * w⁻¹) (1 - s)) ≤ 0 by
      linarith)]
    simp
  obtain ⟨F, hF, hF', eF, eF'⟩ := exists_fibreHomeomorph pf mf sf
  -- swap the first coordinate into the parameter
  let σ : ((ℝ × ℝ) × ℝ) ≃ₜ (ℝ × (ℝ × ℝ)) :=
    { toFun := fun z => (z.1.2, z.1.1, z.2)
      invFun := fun q => ((q.2.1, q.1), q.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have pσ : IsPiecewiseAffine σ := (IsPiecewiseAffine.snd.comp IsPiecewiseAffine.fst).prodMk
    ((IsPiecewiseAffine.fst.comp IsPiecewiseAffine.fst).prodMk IsPiecewiseAffine.snd)
  have pσ' : IsPiecewiseAffine σ.symm :=
    ((IsPiecewiseAffine.fst.comp IsPiecewiseAffine.snd).prodMk IsPiecewiseAffine.fst).prodMk
      (IsPiecewiseAffine.snd.comp IsPiecewiseAffine.snd)
  let T := σ.trans (F.trans σ.symm)
  have eT : ∀ z, T z = ((z.1.1, f (z.1.2, z.1.1, z.2)), z.2) := fun z => by
    show σ.symm (F (σ z)) = _
    rw [eF]
    rfl
  have eT' : ∀ z, (T.symm z).2 = z.2 ∧ (T.symm z).1.1 = z.1.1 := fun z => by
    show (F.symm (σ z)).2.2 = z.2 ∧ (F.symm (σ z)).2.1 = z.1.1
    rw [eF']
    exact ⟨rfl, rfl⟩
  -- the last stage
  let h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p => (T (p, 1)).1
      invFun := fun p => (T.symm (p, 1)).1
      left_inv := fun p => by
        show (T.symm ((T (p, 1)).1, 1)).1 = p
        rw [show ((T (p, 1)).1, (1 : ℝ)) = T (p, 1) from Prod.ext rfl (by rw [eT]),
          T.symm_apply_apply]
      right_inv := fun p => by
        show (T ((T.symm (p, 1)).1, 1)).1 = p
        rw [show ((T.symm (p, 1)).1, (1 : ℝ)) = T.symm (p, 1) from Prod.ext rfl (eT' (p, 1)).1.symm,
          T.apply_symm_apply]
      continuous_toFun :=
        continuous_fst.comp (T.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_invFun :=
        continuous_fst.comp (T.symm.continuous.comp (continuous_id.prodMk continuous_const)) }
  have pT : IsPiecewiseAffine T := pσ'.comp (hF.comp pσ)
  have pT' : IsPiecewiseAffine T.symm := pσ'.comp (hF'.comp pσ)
  refine ⟨h, T, IsPiecewiseAffine.fst.comp
      (pT.comp (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const 1))),
    IsPiecewiseAffine.fst.comp
      (pT'.comp (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const 1))),
    ⟨pT, pT', fun z => by rw [eT], fun p s hs => by rw [eT, still _ _ _ (.inr hs)],
      fun p s hs => ?_, fun p hp s => ?_, fun x _ y s => by rw [eT]⟩,
    fun p => by show (T (p, 1)).1.1 = _; rw [eT], fun y => ?_, fun p hp => ?_⟩
  · show _ = ((T (p, 1)).1, s)
    rw [eT, eT]
    refine Prod.ext (Prod.ext rfl ?_) rfl
    simp only [f]
    have h0 : 0 ≤ |p.1 - c| * w⁻¹ := by positivity
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  · rw [eT]
    rcases hp with hp | hp
    · rw [still _ _ _ (.inl ?_)]
      rcases not_and_or.1 hp with hp | hp
      · exact le_abs.2 (.inr (by linarith [not_lt.1 hp]))
      · exact le_abs.2 (.inl (by linarith [not_lt.1 hp]))
    · rw [of _ _ hp]
  · show (T ((c, y), 1)).1 = _
    rw [eT]
    simp [f, blend_zero (hρ01 y)]
  · show (T (p, 1)).1 = p
    rw [eT, still _ _ _ (.inl hp)]

/-- A homeomorphism of the plane, the identity outside `(0, 1) × (0, 1)`, that keeps finitely
many vertical lines is joined to the identity by a track of such homeomorphisms. -/
theorem exists_lineTrack (C : Finset ℝ) (hC : ↑C ⊆ Ioo (0 : ℝ) 1) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hg : IsPiecewiseAffine g) (hg' : IsPiecewiseAffine g.symm)
    (hfix : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → g p = p)
    (hlines : ∀ c ∈ C, ∀ y, (g (c, y)).1 = c) : ∃ T, IsLineTrack g C 0 1 T := by
  suffices ∀ (k : ℕ) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), IsPiecewiseAffine g → IsPiecewiseAffine g.symm →
      (∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → g p = p) →
      (∀ c ∈ C, ∀ y, (g (c, y)).1 = c) → ∀ F ⊆ C, C.card ≤ F.card + k →
      (∀ c ∈ F, ∀ y, g (c, y) = (c, y)) → ∃ T, IsLineTrack g C 0 1 T from
    this C.card g hg hg' hfix hlines ∅ (Finset.empty_subset C) (by simp) fun c hc => by simp at hc
  intro k
  induction k with
  | zero =>
    intro g hg hg' hfix hlines F hF hcard hfixed
    obtain rfl := Finset.eq_of_subset_of_card_le hF (by simpa using hcard)
    exact exists_lineTrack_of_fixed F zero_le_one (fun x hx => Ioo_subset_Icc_self (hC hx)) g hg
      hg' hfix hfixed
  | succ k ih =>
    intro g hg hg' hfix hlines F hF hcard hfixed
    by_cases hFC : C ⊆ F
    · exact ih g hg hg' hfix hlines F hF
        ((Finset.card_le_card hFC).trans (Nat.le_add_right _ _)) hfixed
    obtain ⟨c, hc, hcF⟩ := Finset.not_subset.1 hFC
    let ρ : ℝ → ℝ := fun y => (g (c, y)).2
    have eg : ∀ y, g (c, y) = (c, ρ y) := fun y => Prod.ext (hlines c hc y) rfl
    have hρ : IsPiecewiseAffine ρ := IsPiecewiseAffine.snd.comp
      (hg.comp ((IsPiecewiseAffine.const c).prodMk IsPiecewiseAffine.id))
    have hρout : ∀ y, y ∉ Ioo (0 : ℝ) 1 → ρ y = y := fun y hy => by
      simp only [ρ, hfix (c, y) (.inr hy)]
    have hρmono : StrictMono ρ := by
      refine (hρ.continuous.strictMono_of_inj fun y y' e => ?_).resolve_right fun hanti => ?_
      · exact congrArg Prod.snd (g.injective ((eg y).trans ((congrArg (Prod.mk c) e).trans
          (eg y').symm)))
      · have := hanti zero_lt_one
        rw [hρout 0 (by simp), hρout 1 (by simp)] at this
        linarith
    -- a band free of other lines
    have hc01 := hC hc
    obtain ⟨w, hw, hw₀, hw₁, hwC⟩ : ∃ w, 0 < w ∧ 0 ≤ c - w ∧ c + w ≤ 1 ∧
        ∀ x ∈ C.erase c, w ≤ |x - c| := by
      let S := insert c (insert (1 - c) ((C.erase c).image fun x => |x - c|))
      have hS : S.Nonempty := Finset.insert_nonempty _ _
      refine ⟨S.min' hS, ?_, ?_, ?_, fun x hx => Finset.min'_le _ _ (by
        simp only [S, Finset.mem_insert, Finset.mem_image]
        exact .inr (.inr ⟨x, hx, rfl⟩))⟩
      · refine (Finset.lt_min'_iff _ hS).2 fun x hx => ?_
        simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hx
        rcases hx with rfl | rfl | ⟨y, ⟨hy, -⟩, rfl⟩
        · exact hc01.1
        · linarith [hc01.2]
        · exact abs_pos.2 (sub_ne_zero.2 hy)
      · linarith [Finset.min'_le S c (Finset.mem_insert_self _ _)]
      · linarith [Finset.min'_le S (1 - c) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))]
    obtain ⟨h, S, hh, hh', hS, hfst, hline, hfar⟩ :=
      exists_bandTrack hρ hρmono hρout hw hw₀ hw₁ (C := (C : Set ℝ))
    -- what remains fixes one more line
    have hfix' : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → h p = p := fun p hp =>
      (congrArg Prod.fst (hS.stop p 1 le_rfl)).symm.trans (congrArg Prod.fst (hS.outside p hp 1))
    obtain ⟨T, hT⟩ := ih (g.trans h.symm) (hh'.comp hg) (hg'.comp hh)
      (fun p hp => by
        show h.symm (g p) = p
        rw [h.symm_apply_eq, hfix p hp, hfix' p hp])
      (fun x hx y => by
        show (h.symm (g (x, y))).1 = x
        rw [← hfst (h.symm (g (x, y))), h.apply_symm_apply, hlines x hx y])
      (insert c F) (Finset.insert_subset hc hF)
      (by rw [Finset.card_insert_of_notMem hcF]; omega)
      fun x hx y => by
        show h.symm (g (x, y)) = _
        rw [h.symm_apply_eq]
        rcases Finset.mem_insert.1 hx with rfl | hx
        · rw [eg, hline]
        · rw [hfixed x hx y, hfar (x, y) (hwC x (Finset.mem_erase.2
            ⟨fun e => hcF (e ▸ hx), hF hx⟩))]
    refine ⟨T.trans S, ?_⟩
    have := hT.trans hS
    simpa only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply] using this

end DefectTQFT

end
