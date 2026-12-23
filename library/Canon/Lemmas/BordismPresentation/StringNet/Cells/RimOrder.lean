import Canon.Lemmas.BordismPresentation.StringNet.Cells.Cone

/-!
# The rim runs counterclockwise about every inner point

Points of the rim at increasing times follow each other counterclockwise seen from every point of
the open square.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet

/-- The rim is counterclockwise about each inner point. -/
theorem ccw_rim {q : ℂ} (hq : q ∈ openUnitSquare) {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hc : c < 1) : Ccw q (rim a) (rim b) (rim c) := by
  let T : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < 1}
  have hT : IsPreconnected T := by
    refine Convex.isPreconnected fun p hp r hr u v hu hv huv => ?_
    obtain ⟨p1, p2, p3, p4⟩ := hp
    obtain ⟨r1, r2, r3, r4⟩ := hr
    simp only [T, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul]
    rcases eq_or_lt_of_le hu with rfl | hu
    · obtain rfl : v = 1 := by linarith
      simp [r1, r2, r3, r4]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · positivity
      · linarith [mul_lt_mul_of_pos_left p2 hu, mul_le_mul_of_nonneg_left r2.le hv]
      · linarith [mul_lt_mul_of_pos_left p3 hu, mul_le_mul_of_nonneg_left r3.le hv]
      · linarith [mul_lt_mul_of_pos_left p4 hu, mul_le_mul_of_nonneg_left r4.le hv]
  have hm : (fun p : ℝ × ℝ × ℝ => (rim p.1, rim p.2.1, rim p.2.2)) '' T ⊆
      {x | Ccw q x.1 x.2.1 x.2.2} ∪ {x | Ccw q x.1 x.2.2 x.2.1} := by
    rintro - ⟨⟨x, y, z⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
    have hne : ∀ {s t : ℝ}, 0 ≤ s → s < t → t < 1 →
        ¬ SameRay ℝ (rim s - q) (rim t - q) := fun h h' h'' =>
      not_sameRay ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm |>.inter
          ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm))
        (show q ∈ interior unitSquare by rwa [interior_unitSquare])
        (rim_mem_frontier ⟨h, by linarith⟩) (rim_mem_frontier ⟨by linarith, h''.le⟩)
        fun e => h'.ne (rim_injOn ⟨h, by linarith⟩ ⟨by linarith, h''⟩ e)
    exact CcwVec.total (hne h1 h2 (h3.trans h4)) (hne (h1.trans h2.le) h3 h4)
      (hne h1 (h2.trans h3) h4)
  have hopen : ∀ f g h : ℂ × ℂ × ℂ → ℂ, Continuous f → Continuous g → Continuous h →
      IsOpen {x | Ccw q (f x) (g x) (h x)} := by
    intro f g h hf hg hh
    have hp : ∀ {f g : ℂ × ℂ × ℂ → ℂ}, Continuous f → Continuous g →
        IsOpen {x | 0 < cross (f x - q) (g x - q)} := fun hf hg =>
      isOpen_lt continuous_const (by unfold cross; fun_prop)
    simp only [Ccw, CcwVec, ofPred_or, ofPred_and]
    exact ((hp hf hg).inter (hp hg hh)).union
      (((hp hg hh).inter (hp hh hf)).union ((hp hh hf).inter (hp hf hg)))
  have h₁ := hopen (fun x => x.1) (fun x => x.2.1) (fun x => x.2.2) (by fun_prop) (by fun_prop)
    (by fun_prop)
  have h₂ := hopen (fun x => x.1) (fun x => x.2.2) (fun x => x.2.1) (by fun_prop) (by fun_prop)
    (by fun_prop)
  have hcont : Continuous fun p : ℝ × ℝ × ℝ => (rim p.1, rim p.2.1, rim p.2.2) := by
    have := continuous_rim
    fun_prop
  refine (hT.image _ hcont.continuousOn).subset_left_of_subset_union h₁ h₂
    (disjoint_left.2 fun x hx hx' => hx.asymm hx') hm ?_ ⟨(a, b, c), ⟨ha, hab, hbc, hc⟩, rfl⟩
  -- one triple: three corners
  refine ⟨_, ⟨(0, 1 / 4, 1 / 2), ⟨le_rfl, by norm_num, by norm_num, by norm_num⟩, rfl⟩, ?_⟩
  refine ccw_of_cross ?_ ?_ <;> norm_num [rim, cross] <;>
    linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]

end BordismPresentation.StringNets
