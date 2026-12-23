/-
The weight of a disc depends only on its class.
-/
import Canon.Lemmas.KnotContact.WeightUnique

/-!
# Weights of classes of discs

* `ContactCurves.ConormalDGA.isSame_refl`, `ContactCurves.ConormalDGA.isSame_symm`,
  `ContactCurves.ConormalDGA.isSame_trans`: being the same disc is an equivalence relation.
* `ContactCurves.ConormalDGA.exists_hasArcClasses_of_isSame`: equal discs have the same arc
  classes.
* `ContactCurves.ConormalDGA.hasFramedWeight_of_isSame`: equal discs have the same weights, so
  with `KnotContact.hasFramedWeight_eq` the monomial of a class of discs is well defined.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace ContactCurves.ConormalDGA

open KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space}

/-- Every disc is the same as itself. -/
theorem isSame_refl (D : ConeDisc K J) : D.IsSame D :=
  ⟨1, one_pos, 0, 1, one_pos, rfl, rfl, fun i => ⟨rfl, by simp⟩, fun z _ => by simp⟩

/-- Being the same disc is symmetric. -/
theorem isSame_symm {D E : ConeDisc K J} (h : D.IsSame E) : E.IsSame D := by
  obtain ⟨a, ha, b, c, hc, e, ht, hi, hf⟩ := h
  have hne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  refine ⟨a⁻¹, inv_pos.2 ha, -(b / a), c⁻¹, inv_pos.2 hc, e.symm, ht.symm, fun i => ?_,
    fun z hz => ?_⟩
  · obtain ⟨h1, h3⟩ := hi (Fin.cast e.symm i)
    simp only [Fin.cast_cast, Fin.cast_eq_self] at h1 h3
    exact ⟨h1.symm, by rw [h3]; field_simp; ring⟩
  · set w : ℂ := ((a⁻¹ : ℝ) : ℂ) * z + ((-(b / a) : ℝ) : ℂ) with hw
    have hzw : (a : ℂ) * w + b = z := by
      rw [hw]
      push_cast
      field_simp
      ring
    have hm : w ∈ puncturedHalf E.puncture := by
      refine ⟨by simpa [hw] using mul_nonneg (inv_pos.2 ha).le hz.1, fun i he => ?_⟩
      refine hz.2 (Fin.cast e.symm i) ?_
      rw [(hi (Fin.cast e.symm i)).2, ← hzw, he]
      simp
    rw [hf w hm, hzw]
    simp [smul_smul, hc.ne']

/-- The same discs: transitivity. -/
theorem isSame_trans {D E F : ConeDisc K J} (h : D.IsSame E) (h' : E.IsSame F) :
    D.IsSame F := by
  obtain ⟨a, ha, b, c, hc, e, ht, hi, hf⟩ := h
  obtain ⟨a', ha', b', c', hc', e', ht', hi', hf'⟩ := h'
  refine ⟨a * a', mul_pos ha ha', a * b' + b, c' * c, mul_pos hc' hc, e.trans e', ht.trans ht',
    fun i => ⟨(hi' (Fin.cast e i)).1.trans (hi i).1, ?_⟩, fun z hz => ?_⟩
  · rw [(hi i).2, (hi' (Fin.cast e i)).2]
    simp only [Fin.cast_cast]
    ring
  · have hm : (a' : ℂ) * z + b' ∈ puncturedHalf E.puncture := by
      refine ⟨by simpa using mul_nonneg ha'.le hz.1, fun i he => hz.2 (Fin.cast e' i) ?_⟩
      rw [(hi' i).2] at he
      push_cast at he
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha'.ne') (add_right_cancel he)
    rw [hf' z hz, hf _ hm]
    simp only [smul_smul]
    push_cast
    ring_nf

/-- The direction of a covector does not change under positive scaling. -/
theorem direction_smul {c : ℝ} (hc : 0 < c) (x : Phase) :
    direction (x.1, c • x.2) = direction x := by
  rw [direction, direction, norm_smul, Real.norm_of_nonneg hc.le, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- A line map of positive slope keeps the ends and the sides of each point. -/
theorem tendsto_lineMap {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    Tendsto (fun s => a * s + b) atTop atTop ∧ Tendsto (fun s => a * s + b) atBot atBot ∧
      Tendsto (fun s => a * s + b) (𝓝[<] x) (𝓝[<] (a * x + b)) ∧
      Tendsto (fun s => a * s + b) (𝓝[>] x) (𝓝[>] (a * x + b)) := by
  have hc : ContinuousAt (fun s => a * s + b) x := by fun_prop
  refine ⟨tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha),
    tendsto_atBot_add_const_right _ b (tendsto_id.const_mul_atBot ha),
    tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩,
    tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩⟩
  all_goals
    refine eventually_nhdsWithin_of_forall fun s hs => ?_
    simp only [mem_Iio, mem_Ioi] at hs ⊢
    nlinarith

/-- A disc after an affine map of the domain and a scaling of the covectors. -/
private theorem affine_disc {k : ℕ} {x x' : Fin k → ℝ} {u u' : ℂ → Phase} {a b c : ℝ} (ha : 0 < a)
    (hc : 0 < c) (hx : ∀ i, x i = a * x' i + b)
    (hu : ∀ z ∈ puncturedHalf x', u' z = ((u (a * z + b)).1, c • (u (a * z + b)).2)) :
    (∀ z ∈ puncturedHalf x', (a : ℂ) * z + b ∈ puncturedHalf x ∧
      direction (u' z) = direction (u ((a : ℂ) * z + b))) ∧
    ∀ s : ℝ, (∀ i, s ≠ x' i) → (∀ i, a * s + b ≠ x i) ∧
      (u' s).1 = (u ((a * s + b : ℝ) : ℂ)).1 ∧
      direction (u' s) = direction (u ((a * s + b : ℝ) : ℂ)) := by
  have hne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hpt : ∀ z ∈ puncturedHalf x', (u' z).1 = (u ((a : ℂ) * z + b)).1 ∧
      direction (u' z) = direction (u ((a : ℂ) * z + b)) := fun z hz => by
    rw [hu z hz]
    exact ⟨rfl, direction_smul hc _⟩
  refine ⟨fun z hz => ⟨⟨by simpa using mul_nonneg ha.le hz.1, fun i e => hz.2 i
    (mul_left_cancel₀ hne ?_)⟩, (hpt z hz).2⟩, fun s hs => ⟨fun i e => hs i
      (mul_left_cancel₀ ha.ne' (add_right_cancel (e.trans (hx i)))), ?_⟩⟩
  · rw [hx i] at e
    push_cast at e
    exact add_right_cancel e
  · have h := hpt s ⟨by simp, fun i e => hs i (Complex.ofReal_inj.1 e)⟩
    push_cast
    exact h

/-- Equal discs have the same arc classes. -/
theorem exists_hasArcClasses_of_isSame {D D' : ConeDisc K J} (h : D.IsSame D')
    {hN : IsSeifertNormal K N} {path : ∀ c, CappingCoord K N c} {A : Fin (D.arity + 1) → Fin 2 → ℤ}
    (hA : D.HasArcTurns hN path A) :
    ∃ A', D'.HasArcTurns hN path A' ∧ List.ofFn A' = List.ofFn A ∧
      ∀ l, ∑ j, A' j l = ∑ j, A j l := by
  obtain ⟨k, x, hx, u, p, q, hu1, hu2, hu3, hu4, hu5, hu6, hu7⟩ := D
  obtain ⟨k', x', hx', u', p', q', v1, v2, v3, v4, v5, v6, v7⟩ := D'
  obtain ⟨a, ha, b, c, hc, hk, hp, hi, hf⟩ := h
  simp only at hk hp
  subst hk hp
  simp only [Fin.cast_eq_self] at hi hf
  obtain rfl : q' = q := funext fun i => (hi i).1
  have hreal := (affine_disc ha hc (fun i => (hi i).2) hf).2
  obtain ⟨lift, top, bot, left, right, hl, ht, hb, hlr, hA⟩ := hA
  dsimp only at hl hlr hA
  refine ⟨A, ⟨fun s => lift (a * s + b), top, bot, left, right, fun s hs => ?_,
    ht.comp (tendsto_lineMap ha b 0).1, hb.comp (tendsto_lineMap ha b 0).2.1, fun i => ?_, hA⟩,
    rfl, fun l => rfl⟩
  · obtain ⟨h1, h2, h3⟩ := hreal s hs
    have h := hl _ h1
    refine ⟨h.1.comp (f := fun t => a * t + b) (x := s) (by fun_prop), ?_⟩
    rw [h2, h3]
    exact h.2
  · have h := hlr i
    rw [(hi i).2] at h
    exact ⟨h.1.comp (tendsto_lineMap ha b (x' i)).2.2.1,
      h.2.comp (tendsto_lineMap ha b (x' i)).2.2.2⟩

/-- Equal discs have the same weights. -/
theorem hasFramedWeight_of_isSame {D D' : ConeDisc K J} (h : D.IsSame D')
    {hN : IsSeifertNormal K N} {path : ∀ c, FramedPath K N c} {m : Fin 3 → ℤ}
    (hm : D.HasFramedWeight hN path m) : D'.HasFramedWeight hN path m := by
  obtain ⟨⟨A, hA, hmA⟩, hm⟩ := hm
  obtain ⟨A', hA', -, hsum⟩ := exists_hasArcClasses_of_isSame h hA
  refine ⟨⟨A', hA', fun l => (hmA l).trans (hsum l).symm⟩, ?_⟩
  clear hA hA' hmA hsum A A'
  obtain ⟨k, x, hx, u, p, q, hu1, hu2, hu3, hu4, hu5, hu6, hu7⟩ := D
  obtain ⟨k', x', hx', u', p', q', v1, v2, v3, v4, v5, v6, v7⟩ := D'
  obtain ⟨a, ha, b, c, hc, hk, hp, hi, hf⟩ := h
  simp only at hk hp
  subst hk hp
  simp only [Fin.cast_eq_self] at hi hf
  obtain rfl : q' = q := funext fun i => (hi i).1
  have hne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hup : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ ((a : ℂ) * z + b).im := fun z hz => by
    simpa using mul_nonneg ha.le hz
  obtain ⟨hpt, hreal⟩ := affine_disc ha hc (fun i => (hi i).2) hf
  obtain ⟨e, L, top, bot, left, right, ⟨he1, ⟨e₀, he2⟩, he3⟩, hL, ht, hb, hlr, hm⟩ := hm
  dsimp only at he1 he2 he3 hL hlr hm
  refine ⟨fun z => e ((a : ℂ) * z + b), fun s => L (a * s + b), top, bot, left, right,
    ⟨?_, ⟨e₀, he2.comp ?_⟩, fun z hz => ?_⟩, fun s hs => ?_,
    ht.comp (tendsto_lineMap ha b 0).1, hb.comp (tendsto_lineMap ha b 0).2.1, fun i => ?_, hm⟩
  · exact he1.comp (by fun_prop) fun z hz => hup z hz
  · refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
    · exact ((Homeomorph.addRight (b : ℂ)).isClosedEmbedding.tendsto_cocompact.comp
        (Homeomorph.mulLeft₀ (a : ℂ) hne).isClosedEmbedding.tendsto_cocompact).mono_left inf_le_left
    · exact eventually_inf_principal.2 (Eventually.of_forall fun z hz => hup z hz)
  · rw [(hpt z hz).2]
    exact he3 _ (hpt z hz).1
  · obtain ⟨h1, h2, h3⟩ := hreal s hs
    have h := hL _ h1
    refine ⟨h.1.comp (f := fun t => a * t + b) (x := s) (by fun_prop), ?_⟩
    simp only [h2, h3]
    rw [show (a : ℂ) * (s : ℂ) + b = ((a * s + b : ℝ) : ℂ) by push_cast; rfl]
    exact h.2
  · have h := hlr i
    rw [(hi i).2] at h
    exact ⟨h.1.comp (tendsto_lineMap ha b (x' i)).2.2.1,
      h.2.comp (tendsto_lineMap ha b (x' i)).2.2.2⟩

end ContactCurves.ConormalDGA

end
