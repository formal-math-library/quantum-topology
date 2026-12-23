/-
The collar over the plane of a second site.
-/
import Canon.DGGPR.StateSpace.Proofs.Linking.Comm

/-!
# The collar over a second plane

A move in the window of a site fixes a figure with a finger at a site with a disjoint plane.
The window of a site is lowered under any given height by such a move, and figures with the same
part in the collar over the plane and the same capping at that site are equal.

## Main definitions

* `FieldTheoryResults.DGGPR.planeBelow`: the collar over a plane below a height.

## Main results

* `FieldTheoryResults.DGGPR.map_eq_self_of_window`: window moves fix fingers at disjoint planes.
* `FieldTheoryResults.DGGPR.exists_lowering`: the lowering of space.
* `FieldTheoryResults.DGGPR.eq_of_capped_eq_of_planeBelow`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold DGGPR DGGPR.Finger

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-- A diffeomorphism of space with compact support which lowers everything near the axis up to
`shortTop` below height `d`, keeping the plane part. -/
theorem exists_lowering {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ (T : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (K : Set E3), IsCompact K ∧
      (∀ p ∈ K, p 2 ∈ Icc (d / 2) moveTop) ∧ (∀ p ∉ K, T p = p) ∧
      ∀ p : E3, ‖planePart p‖ ≤ 2 → 0 ≤ p 2 → p 2 ≤ shortTop →
        planePart (T p) = planePart p ∧ 0 ≤ T p 2 ∧ T p 2 ≤ d := by
  have h5 := five_le_shortTop
  obtain ⟨f, hf, hfd, hfix, hfc⟩ := exists_lineSqueeze (a := d / 2) (d := d) (c := shortTop)
    (b := moveTop) (half_lt_self hd) (by linarith) shortTop_lt_moveTop
  obtain ⟨χ, hχs, hχ, hχ1, hχ0, -⟩ := Canon.exists_plateau (a' := -3) (a := -2) (b := 2) (b' := 3)
    (by norm_num) (by norm_num)
  set ρ : E3 → ℝ := fun q => χ (q 0) * χ (q 1) with hρ
  have hin : ∀ t, χ t ≠ 0 → t ∈ Icc (-3 : ℝ) 3 := fun t ht => by
    by_contra h
    simp only [mem_Icc, not_and_or, not_le] at h
    exact ht (hχ0 t (h.imp le_of_lt le_of_lt))
  set K : Set E3 := {q | ∀ i, q i ∈ Icc ((![-3, -3, d / 2] : Fin 3 → ℝ) i)
    ((![3, 3, moveTop] : Fin 3 → ℝ) i)}
  obtain ⟨T, hT, -, hTK⟩ := exists_blend (Diffeomorph.refl (𝓡 3) E3 ∞) 2 (ρ := ρ) (by fun_prop)
    (fun q => ⟨mul_nonneg (hχ _).1 (hχ _).1, mul_le_one₀ (hχ _).2 (hχ _).1 (hχ _).2⟩)
    (fun q s => by simp [hρ]) hf hfd (isCompact_box _ _) fun q hq hfq => by
      show q ∈ K
      intro i
      fin_cases i
      exacts [hin _ (left_ne_zero_of_mul hq), hin _ (right_ne_zero_of_mul hq),
        ⟨(not_le.1 fun h => hfq (hfix _ (Or.inl h))).le,
          (not_le.1 fun h => hfq (hfix _ (Or.inr h))).le⟩]
  rw [show (Diffeomorph.refl (𝓡 3) E3 ∞ : E3 → E3) '' K = K from image_id K] at hTK
  refine ⟨T, K, isCompact_box _ _, fun p hp => by simpa using hp 2, hTK, fun p hp h0 ht => ?_⟩
  have hc : ∀ i : Fin 2, |planePart p i| ≤ 2 := fun i =>
    (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le _ i).trans hp)
  have h1 : ρ p = 1 := by
    rw [hρ]
    simp only [hχ1 _ (abs_le.1 (by simpa using hc 0) : p 0 ∈ Icc (-2 : ℝ) 2),
      hχ1 _ (abs_le.1 (by simpa using hc 1) : p 1 ∈ Icc (-2 : ℝ) 2), mul_one]
  have e : T p = p + (f (p 2) - p 2) • EuclideanSpace.single 2 1 := by
    have h := hT p
    rw [h1, one_mul] at h
    exact h
  have hf0 : 0 ≤ f (p 2) := by
    refine le_trans ?_ ((strictMono_of_deriv_pos hfd).monotone h0)
    rw [hfix 0 (Or.inl (half_pos hd).le)]
  exact ⟨by rw [e]; ext i; fin_cases i <;> simp, by simpa [e] using hf0,
    by simpa [e] using hfc _ ht⟩

variable {C : Type u} [Category.{v} C] {R S : DecoratedSurface C}
  {W : BordismB R.surface S.surface}

/-- The collar over the plane of a site below a height. -/
abbrev planeBelow (W : BordismB R.surface S.surface) (τ : Site S) (L : ℝ) : Set W.carrier :=
  W.outCollar '' {q | halfLineCoord q.1 < L ∧ q.2 ∈ range τ.plane}

/-- A map which fixes what is off a closed set keeps a figure which does not come there. -/
theorem map_eq_self_of_eq_off {Φ : BordismFigure C W.carrier} {Z : Set W.carrier}
    (hZ : IsClosed Z) {e : W.carrier → W.carrier} (he : ∀ w ∉ Z, e w = w)
    (h₁ : ∀ z ∈ Φ.1, z.1 ∉ Z) (h₂ : ∀ w ∈ Φ.2, Disjoint (range w.1) Z) : Φ.map e = Φ := by
  refine Prod.ext ?_ ?_
  · refine (image_congr fun z hz => ?_).trans (image_id _)
    refine BordismFigure.map_point_eq_self _ ?_
    filter_upwards [hZ.isOpen_compl.mem_nhds (h₁ z hz)] with x hx using he x hx
  · refine (image_congr fun w hw => ?_).trans (image_id _)
    refine Prod.ext (funext fun a => ?_) rfl
    exact he _ (disjoint_left.1 (h₂ w hw) (mem_range_self a))

/-- **A move in a window fixes a finger at a disjoint plane.** -/
theorem map_eq_self_of_window (σ τ : Site S) (hd : ∀ a a', σ.plane a ≠ τ.plane a') {L M : ℝ}
    {Φ : BordismFigure C W.carrier} (hΦ : MatchesBelow W Φ L (cleanRibbons σ W L))
    {K : Set E3} (hK : IsCompact K) (hKh : ∀ p ∈ K, 0 ≤ p 2 ∧ p 2 ≤ M) (hML : M < L)
    {e : W.carrier → W.carrier} (he : ∀ w ∉ τ.outWindow W '' K, e w = w) : Φ.map e = Φ := by
  have hlow : τ.outWindow W '' K ⊆ collarBelow W L := by
    rintro _ ⟨p, hp, rfl⟩
    exact (τ.outWindow_mem_iff (hKh p hp).1).2 ((hKh p hp).2.trans_lt hML)
  refine map_eq_self_of_eq_off ((hK.image (τ.continuous_outWindow W)).isClosed) he
    (fun z hz hzK => ?_) fun w hw => (hΦ.2 w hw).mono_right hlow
  have hz' := hΦ.1.subset ⟨hz, hlow hzK⟩
  obtain ⟨p, -, e'⟩ := hzK
  rcases hz' with h | h
  · obtain ⟨m, hm, t, -, ht⟩ := fst_of_mem_straightRibbons h
    exact τ.plane_ne hm _ (congrArg Prod.snd (W.injective_outCollar (e'.trans ht)))
  · obtain ⟨b, -, hb, -⟩ := fst_of_mem_archBand h
    exact hd _ _ (congrArg Prod.snd (W.injective_outCollar (e'.trans hb))).symm

/-- **Figures are known from their capping and their part over the plane.** -/
theorem eq_of_capped_eq_of_planeBelow (τ : Site S) {Φ Φ' : BordismFigure C W.carrier}
    (hzone : {z ∈ Φ.1 | z.1 ∈ planeBelow W τ 4} = {z ∈ Φ'.1 | z.1 ∈ planeBelow W τ 4})
    (h : capped W τ Φ = capped W τ Φ') : Φ = Φ' := by
  refine Prod.ext ?_ (congrArg Prod.snd h :)
  suffices key : ∀ {Ψ Ψ' : BordismFigure C W.carrier},
      {z ∈ Ψ.1 | z.1 ∈ planeBelow W τ 4} = {z ∈ Ψ'.1 | z.1 ∈ planeBelow W τ 4} →
      capped W τ Ψ = capped W τ Ψ' → Ψ.1 ⊆ Ψ'.1 from
    (key hzone h).antisymm (key hzone.symm h.symm)
  intro Ψ Ψ' hz e z hzΨ
  by_cases hzU : z.1 ∈ planeBelow W τ 4
  · exact (hz.subset ⟨hzΨ, hzU⟩).1
  have hlegs : legsBelow W τ ⊆ planeBelow W τ 4 := image_mono fun q ⟨hq, top, hq'⟩ =>
    ⟨hq.trans (by norm_num), hq' ▸ mem_range_self _⟩
  have h1 : z ∈ (capped W τ Ψ).1 := Or.inl ⟨hzΨ, fun hl => hzU (hlegs hl)⟩
  rw [e] at h1
  rcases h1 with h1 | h1
  · exact h1.1
  · obtain ⟨b, hb, hzb, -⟩ := fst_of_mem_archBand h1
    refine absurd ⟨_, ⟨?_, mem_range_self _⟩, hzb.symm⟩ hzU
    show halfLineCoord (halfLineMk (arch b 2)) < 4
    rw [halfLineCoord_mk_of_nonneg (le_trans (by norm_num) (two_thirds_le_arch_height b))]
    exact lt_trans (show arch b 2 < 1 from hb) (by norm_num)

end FieldTheoryResults.DGGPR

end
