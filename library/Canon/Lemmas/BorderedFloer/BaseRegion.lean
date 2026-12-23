/-
The region of the base point of a bordered diagram in its codes.
-/
import Canon.Lemmas.BorderedFloer.ClosedDiagram
import Canon.Lemmas.Manifold3.CrossingChart

/-!
# The region of the base point

In two charts about the crossing of two loops in which the loops end on the positive axes the first
quarters meet.  So the base point of a bordered diagram is in the region that a code of the diagram
takes for that of the base point.

## Main results

* `BorderedFloer.nonempty_cornerSet_inter`: the first quarters meet.
* `BorderedFloer.IsBorderedDiagram.mem_region`: the region of the base point.
-/

open Set Metric Filter Topology HeegaardFloer

noncomputable section

namespace BorderedFloer

variable {M : Type*} [TopologicalSpace M] {S : Set M} {l : Fin 2 → Circle → M}

/-- A real function without zeros on a convex set is positive if it is at one point. -/
private theorem pos_of_pos {K : Set ℂ} (hK : Convex ℝ K) {f : ℂ → ℝ} (hf : ContinuousOn f K)
    (h0 : ∀ z ∈ K, f z ≠ 0) {w : ℂ} (hw : w ∈ K) (hfw : 0 < f w) {z : ℂ} (hz : z ∈ K) : 0 < f z := by
  by_contra! h
  obtain ⟨v, hv, h⟩ := hK.isPreconnected.intermediate_value hz hw hf ⟨h, hfw.le⟩
  exact h0 v hv h

/-- **The first quarters of two charts meet** if two loops cross in both and end on the positive
axes. -/
theorem nonempty_cornerSet_inter (hl : ∀ s, Continuous (l s) ∧ range (l s) ⊆ S) {p : M}
    (hl1 : ∀ s, l s 1 = p) {c e : OpenPartialHomeomorph S ℂ}
    (hc : Manifold3.IsCrossingChart S (range (l 0)) (range (l 1)) p c)
    (he : Manifold3.IsCrossingChart S (range (l 0)) (range (l 1)) p e)
    (hcl : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      (∃ r ∈ Ioo (0 : ℝ) 1, l 0 (Circle.exp (2 * Real.pi * -t)) = ((c.symm (r : ℂ) : S) : M)) ∧
      ∃ r ∈ Ioo (0 : ℝ) 1,
        l 1 (Circle.exp (2 * Real.pi * -t)) = ((c.symm (r * Complex.I) : S) : M))
    (hel : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      (∃ r ∈ Ioo (0 : ℝ) 1, l 0 (Circle.exp (2 * Real.pi * -t)) = ((e.symm (r : ℂ) : S) : M)) ∧
      ∃ r ∈ Ioo (0 : ℝ) 1,
        l 1 (Circle.exp (2 * Real.pi * -t)) = ((e.symm (r * Complex.I) : S) : M)) :
    (cornerSet c 0 ∩ cornerSet e 0).Nonempty := by
  obtain ⟨hct, hc0, hcx⟩ := hc
  obtain ⟨het, he0, hex⟩ := he
  have h0c : (0 : ℂ) ∈ c.target := hct ▸ mem_ball_self one_pos
  have h0e : (0 : ℂ) ∈ e.target := het ▸ mem_ball_self one_pos
  have h0 : c.symm 0 = e.symm 0 := Subtype.ext (hc0.trans he0.symm)
  -- the change of charts near the centre
  obtain ⟨δ, hδ, hδe⟩ := Metric.eventually_nhds_iff_ball.1
    (((c.continuousAt_symm h0c).eventually_mem
      (e.open_source.mem_nhds (h0 ▸ e.map_target h0e))).and (isOpen_ball.eventually_mem (hct ▸ h0c)))
  let φ : ℂ → ℂ := fun z => e (c.symm z)
  have hφ : ContinuousOn φ (ball 0 δ) := e.continuousOn.comp
    (c.continuousOn_symm.mono fun z hz => hct ▸ (hδe z hz).2) fun z hz => (hδe z hz).1
  have hφ1 : ∀ z ∈ ball (0 : ℂ) δ, φ z ∈ ball (0 : ℂ) 1 ∧ e.symm (φ z) = c.symm z := fun z hz =>
    ⟨het ▸ e.map_source (hδe z hz).1, e.left_inv (hδe z hz).1⟩
  have hφ0 : ∀ z ∈ ball (0 : ℂ) δ, ((φ z).im = 0 ↔ z.im = 0) ∧ ((φ z).re = 0 ↔ z.re = 0) :=
    fun z hz => by
      obtain ⟨h1, h2⟩ := hφ1 z hz
      rw [← (hex _ h1).1, ← (hex _ h1).2, h2, (hcx z (hδe z hz).2).1, (hcx z (hδe z hz).2).2]
      exact ⟨Iff.rfl, Iff.rfl⟩
  -- a late point of each loop is on a positive axis of both charts
  have hlim : ∀ s, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ ball (0 : ℂ) 1,
      l s (Circle.exp (2 * Real.pi * -t)) = ((c.symm z : S) : M) → z ∈ ball (0 : ℂ) δ := fun s => by
    let γ : ℝ → S := fun t => ⟨l s (Circle.exp (2 * Real.pi * -t)), (hl s).2 ⟨_, rfl⟩⟩
    have hγ : Continuous γ := ((hl s).1.comp (by fun_prop)).subtype_mk _
    have hγ0 : γ 0 = c.symm 0 := Subtype.ext (by simp [γ, hl1, hc0])
    have hs : γ 0 ∈ c.source := hγ0 ▸ c.map_target h0c
    have hc' : ContinuousAt (fun t => c (γ t)) 0 :=
      ContinuousAt.comp (f := γ) (c.continuousAt hs) hγ.continuousAt
    filter_upwards [nhdsWithin_le_nhds (hc'.eventually_mem (isOpen_ball.mem_nhds (by
      rw [hγ0, c.right_inv h0c]
      exact mem_ball_self hδ)))] with t ht z hz he
    rwa [show γ t = c.symm z from Subtype.ext he, c.right_inv (hct ▸ hz)] at ht
  obtain ⟨ε, hε, hcl⟩ := hcl
  obtain ⟨ε', hε', hel⟩ := hel
  have hI : ∀ {η : ℝ}, 0 < η → ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 η := fun h => Ioo_mem_nhdsGT h
  obtain ⟨t, ht, ht', h1, h2⟩ := ((hI hε).and ((hI hε').and ((hlim 0).and (hlim 1)))).exists
  obtain ⟨⟨r, hr, hrc⟩, r', hr', hrc'⟩ := hcl t ht
  obtain ⟨⟨ρ, hρ, hρe⟩, ρ', hρ', hρe'⟩ := hel t ht'
  have hb : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 → (x : ℂ) ∈ ball (0 : ℂ) 1 ∧
      (x : ℂ) * Complex.I ∈ ball (0 : ℂ) 1 := fun {x} hx => by
    simpa [abs_of_pos hx.1] using hx.2
  have hval : ∀ {z w : ℂ} {y : M}, w ∈ ball (0 : ℂ) 1 → y = ((c.symm z : S) : M) →
      y = ((e.symm w : S) : M) → φ z = w := fun {z w y} hw h h' =>
    (congrArg e (show c.symm z = e.symm w from Subtype.ext (h.symm.trans h'))).trans
      (e.right_inv (het.symm ▸ hw))
  have hre : ∀ z ∈ ball (0 : ℂ) δ ∩ ({z | 0 < z.re} ∩ {z | 0 ≤ z.im}), 0 < (φ z).re := fun z hz =>
    pos_of_pos ((convex_ball 0 δ).inter ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_ge 0)))
      (Complex.continuous_re.comp_continuousOn (hφ.mono inter_subset_left))
      (fun z hz h => hz.2.1.ne' ((hφ0 z hz.1).2.1 h)) (w := r)
      ⟨h1 _ (hb hr).1 hrc, by simpa using hr.1, by simp⟩
      (by simpa [hval (hb hρ).1 hrc hρe] using hρ.1) hz
  have him : ∀ z ∈ ball (0 : ℂ) δ ∩ ({z | 0 ≤ z.re} ∩ {z | 0 < z.im}), 0 < (φ z).im := fun z hz =>
    pos_of_pos ((convex_ball 0 δ).inter ((convex_halfSpace_re_ge 0).inter (convex_halfSpace_im_gt 0)))
      (Complex.continuous_im.comp_continuousOn (hφ.mono inter_subset_left))
      (fun z hz h => hz.2.2.ne' ((hφ0 z hz.1).1.1 h)) (w := r' * Complex.I)
      ⟨h2 _ (hb hr').2 hrc', by simp, by simpa using hr'.1⟩
      (by simpa [hval (hb hρ').2 hrc' hρe'] using hρ'.1) hz
  have hz : (⟨δ / 3, δ / 3⟩ : ℂ) ∈ ball (0 : ℂ) δ := by
    refine mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_)
    simp only [abs_of_pos (by positivity : 0 < δ / 3)]
    linarith
  have h3 : 0 < δ / 3 := by positivity
  have hsec : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → 0 < z.re → 0 < z.im → z ∈ sector 0 := fun h h' h'' =>
    ⟨mem_ball_zero_iff.1 h, by simpa using h', by simpa using h''⟩
  exact ⟨_, ⟨_, hsec (hδe _ hz).2 h3 h3, rfl⟩, _, hsec (hφ1 _ hz).1 (hre _ ⟨hz, h3, h3.le⟩)
    (him _ ⟨hz, h3.le, h3⟩), congrArg Subtype.val (hφ1 _ hz).2⟩

variable {m g : ℕ} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M}
  {e : OpenPartialHomeomorph S ℂ} {z : M} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph S ℂ} {w : M}

/-- **The base point of a diagram is in the region of the base point of each of its codes.** -/
theorem IsBorderedDiagram.mem_region (hd : IsBorderedDiagram S a b l e z)
    (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w) :
    z ∈ region S (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) w := by
  obtain ⟨⟨-, hp, -⟩, -, hc, hends, -, -, hw, -⟩ := h
  obtain ⟨h1, h2, h3⟩ := hc p₀
  obtain ⟨x, hx, hx'⟩ := nonempty_cornerSet_inter (fun s => ⟨(hd.loops.1 s).1.continuous,
    (hd.loops.1 s).2.1⟩) (fun s => by fin_cases s; exacts [rfl, hd.loops.2.2])
    ⟨h1, h2.trans hp, fun y hy => by simpa using And.intro (h3 y hy).1 (h3 y hy).2.1⟩
    hd.isCrossingChart hends hd.ends
  have hsec : sector 0 ⊆ ball (0 : ℂ) 1 := Manifold3.sector_subset_ball 0
  rw [region, connectedComponentIn_eq (hw hx)]
  refine ((Manifold3.convex_sector 0).isPreconnected.image _ (continuous_subtype_val.comp_continuousOn
    (e.continuousOn_symm.mono (hd.isCrossingChart.1 ▸ hsec)))).subset_connectedComponentIn hx' ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨(e.symm y).2, fun hyT => hyT.elim (fun hyA => ?_) (hd.notMem_upper (hsec hy))⟩
    exact ((hd.mem_lower_iff (hsec hy)).1 hyA).elim (Manifold3.im_ne_zero_of_mem_sector hy)
      (Manifold3.re_ne_zero_of_mem_sector hy)
  · obtain ⟨θ, hθ, rfl⟩ := hd.basepoint
    refine ⟨_, ⟨?_, ?_, ?_⟩, rfl⟩
    · rw [norm_div, Complex.norm_exp_ofReal_mul_I]
      norm_num
    · simpa [Complex.exp_ofReal_mul_I_re] using Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    · simpa [Complex.exp_ofReal_mul_I_im] using Real.sin_pos_of_pos_of_lt_pi hθ.1
        (by linarith [hθ.2, Real.pi_pos])

end BorderedFloer
