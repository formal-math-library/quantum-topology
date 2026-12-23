/-
The middle circle and the two halves of the torus summand as sets.
-/
import Canon.Lemmas.FloerAnalysis.Stab.NeckHalves

/-!
# The middle circle and the halves of the torus summand

The points of the old piece on the middle circle are those of the circle of the neck.  The torus
piece without the middle circle and the upper coordinate circle consists of two halves, and
without the lower coordinate circle as well of the two halves over the slit plane.

## Main results

* `FloerAnalysis.Stab.Neck.oldMap_mem_middleSet_iff`: the middle circle in the old piece.
* `FloerAnalysis.Stab.Neck.newMap_mem_middleSet`: the middle circle in the torus.
* `FloerAnalysis.Stab.Neck.exists_torusHalf`: the torus piece off the middle circle.
* `FloerAnalysis.Stab.Neck.torusHalf_notMem`: the halves avoid the circles.
-/

open Set Metric Topology Real Function
open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab.Neck

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] (N : Neck S)

/-- The middle circle in the old piece. -/
theorem oldMap_mem_middleSet_iff {x : S} (hx : x ∈ (oldMap N.coords).source) :
    oldMap N.coords x ∈ N.middleSet ↔ x ∈ N.band '' sphere 0 1 := by
  constructor
  · rintro (⟨W, ⟨hW, hn⟩, he⟩ | ⟨V, ⟨hV, hn⟩, he⟩)
    · exact ⟨W, mem_sphere_zero_iff_norm.2 hn,
        (oldMap N.coords).injOn (N.band_mem_oldMap_source hW) hx he⟩
    · obtain ⟨-, W, hW, rfl, hWV⟩ :=
        N.exists_band_of_eq_torusPiece hx (N.torusSide_subset hV).1 he.symm
      exact ⟨W, mem_sphere_zero_iff_norm.2
        ((N.norm_of_eq hW (N.torusSide_subset hV).1 hWV).2.1.2 hn), rfl⟩
  · rintro ⟨W, hW, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hW
    exact Or.inl ⟨W, ⟨N.mem_bandSide_of_band_mem (mem_annulus_of_norm_eq_one hW) hx, hW⟩, rfl⟩

/-- The middle circle in the torus, away from the point opposite to the origin. -/
theorem newMap_mem_middleSet {y : AngleTorus} (hy : y ∈ (newMap N.coords).source)
    (hy3 : y ∉ (chartAt ℂ torusCenter).symm '' closedBall 0 3)
    (h : newMap N.coords y ∈ N.middleSet) : ∃ t, y = AngleTorus.mk (Circle.exp π) t := by
  rcases h with ⟨W, ⟨hW, -⟩, he⟩ | ⟨V, ⟨hV, hn⟩, he⟩
  · refine absurd ?_ hy3
    obtain ⟨-, -, hyT, -⟩ :=
      coord_of_oldMap_eq_newMap N.coords (N.band_mem_oldMap_source hW) hy he
    obtain ⟨hs, hlt⟩ := (mem_scaledChart_source _ 0 _ _).1 hyT
    rw [sub_zero, norm_mul, Complex.norm_ofNat] at hlt
    exact ⟨chartAt ℂ torusCenter y, mem_closedBall_zero_iff.2 (by linarith),
      (chartAt ℂ torusCenter).left_inv hs⟩
  · have he' : N.bend (stripMap V) = N.bend y := by
      rw [N.bend_eq_self y hy3]
      exact (newMap N.coords).injOn (N.bend_mem_newMap_source (N.torusSide_subset hV).1) hy he
    refine ⟨Circle.exp (π - V.arg), ?_⟩
    rw [← N.bend.injective he', stripMap, hn, Real.log_one, sub_zero]

/-- Every point of the torus piece off the middle circle and the upper coordinate circle is in a
half, over the slit plane if it is off the lower coordinate circle too. -/
theorem exists_torusHalf {p : ModelSurface N.coords} (hp : p ∈ (newMap N.coords).target)
    (hmid : p ∉ N.middleSet) (hup : p ∉ range (newMap N.coords ∘ torusUpper)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ p ∈ N.torusHalf s univ ∧
      (p ∉ range (newMap N.coords ∘ torusLower) → p ∈ N.torusHalf s Complex.slitPlane) := by
  set y := N.bend.symm ((newMap N.coords).symm p) with hy
  set a := ((y.1 / Circle.exp π : Circle) : ℂ).arg with ha
  set b := ((y.2 / Circle.exp π : Circle) : ℂ).arg with hb
  have h1 : Circle.exp (π + a) = y.1 := by
    rw [Circle.exp_add, Circle.exp_arg, mul_div_cancel]
  have h2 : Circle.exp (π + b) = y.2 := by
    rw [Circle.exp_add, Circle.exp_arg, mul_div_cancel]
  set V := Complex.exp (-(a + b * Complex.I)) with hV
  have hstrip : stripMap V = y := by
    rw [hV, stripMap_exp]
    refine Prod.ext ?_ ?_
    · show Circle.exp _ = _
      rw [← h1]; congr 1; simp
    · show Circle.exp _ = _
      rw [← h2]; congr 1; simp
  have hp' : N.torusPiece V = p := by
    rw [torusPiece, hstrip, hy, N.bend.apply_symm_apply, (newMap N.coords).right_inv hp]
  have hlog : Real.log ‖V‖ = -a := by rw [hV, Complex.norm_exp, Real.log_exp]; simp
  have haI := (⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩ : a ∈ Ioc (-π) π)
  have hapi : a ≠ π := fun h => hup ⟨y.2, by
    have hy1 : y = AngleTorus.mk 1 y.2 :=
      Prod.ext (by show y.1 = 1; rw [← h1, h, ← two_mul, Circle.exp_two_pi]) rfl
    rw [comp_apply, torusUpper, ← N.bend_eq_self _ (mk_notMem_disc y.2).2, ← hy1, hy,
      N.bend.apply_symm_apply, (newMap N.coords).right_inv hp]⟩
  have habs : |Real.log ‖V‖| < π := by
    rw [hlog, abs_neg]; exact abs_lt.2 ⟨haI.1, lt_of_le_of_ne haI.2 hapi⟩
  have hVs : V ∈ N.stripSide := N.mem_stripSide_of_bend_mem (Complex.exp_ne_zero _)
    (by linarith) (by
      rw [hstrip, hy, N.bend.apply_symm_apply]
      exact (newMap N.coords).map_target hp)
  have hlog0 : Real.log ‖V‖ ≠ 0 := by
    intro h0
    have hn : ‖V‖ = 1 := by
      rw [← Real.exp_log (norm_pos_iff.2 hVs.1), h0, Real.exp_zero]
    refine hmid (Or.inr ⟨V, ⟨⟨?_, ?_, hVs.2.2⟩, hn⟩, hp'⟩)
    · rw [hn]; exact Real.exp_lt_one_iff.2 (by norm_num)
    · rw [hn]; exact Real.one_lt_exp_iff.2 (by linarith [Real.pi_pos])
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * Real.log ‖V‖ ∧
      s * Real.log ‖V‖ < π := by
    rcases hlog0.lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, by linarith, by linarith [(abs_lt.1 habs).1]⟩
    · exact ⟨1, Or.inl rfl, by linarith, by linarith [(abs_lt.1 habs).2]⟩
  refine ⟨s, hs, ⟨V, ⟨⟨⟨hVs.1, hs1, hs2⟩, trivial⟩, hVs⟩, hp'⟩, fun hlow =>
    ⟨V, ⟨⟨⟨hVs.1, hs1, hs2⟩, ?_⟩, hVs⟩, hp'⟩⟩
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun harg => hlow ⟨y.1, ?_⟩, hVs.1⟩
  have hy1 : stripMap V = AngleTorus.mk y.1 1 := by
    refine Prod.ext (show (stripMap V).1 = y.1 by rw [hstrip]) ?_
    show Circle.exp _ = (1 : Circle)
    rw [harg, sub_self, Circle.exp_zero]
  rw [comp_apply, torusLower, ← N.bend_eq_self (AngleTorus.mk y.1 1) (mk_notMem_disc y.1).1,
    ← hy1]
  exact hp'

/-- The halves avoid the middle circle and the coordinate circles, and meet the old piece in the
band halves. -/
theorem torusHalf_notMem {s : ℝ} (hs : s = 1 ∨ s = -1) {A : Set ℂ} {p : ModelSurface N.coords}
    (hp : p ∈ N.torusHalf s A) :
    p ∉ N.middleSet ∧ p ∉ range (newMap N.coords ∘ torusUpper) ∧
      (A ⊆ Complex.slitPlane → p ∉ range (newMap N.coords ∘ torusLower)) ∧
      (∀ x ∈ (oldMap N.coords).source, oldMap N.coords x = p → x ∈ N.bandHalf s) ∧
      (∀ s' A', p ∈ N.torusHalf s' A' → (s' = 1 ∨ s' = -1) → s' = s) := by
  obtain ⟨V, ⟨⟨⟨hV0, h1, h2⟩, hVA⟩, hVs⟩, rfl⟩ := hp
  have habs : |Real.log ‖V‖| < π := by
    rcases hs with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith [Real.pi_pos]
  have hne : ‖V‖ ≠ 1 := fun h => by rw [h, Real.log_one, mul_zero] at h1; exact lt_irrefl _ h1
  have hband : ∀ x ∈ (oldMap N.coords).source, oldMap N.coords x = N.torusPiece V →
      x ∈ N.bandHalf s ∧ x ∉ N.band '' sphere 0 1 := by
    intro x hx he
    obtain ⟨-, W, hW, rfl, hWV⟩ := N.exists_band_of_eq_torusPiece hx hVs he
    obtain ⟨n1, n2, n3⟩ := N.norm_of_eq hW hVs hWV
    have hWA : W ∈ annulus := ⟨hW.1, hW.2.1⟩
    have hW0 := (abs_log_lt_of_mem_annulus hWA).1
    refine ⟨⟨W, ⟨hWA, ?_⟩, rfl⟩, fun ⟨W', hW', he'⟩ => hne (n2.1 ?_)⟩
    · rcases hs with rfl | rfl
      · rw [one_mul] at h1 ⊢
        exact Real.log_neg (norm_pos_iff.2 hW0) (n1.2 ((Real.log_pos_iff (norm_nonneg V)).1 h1))
      · rw [neg_one_mul, neg_pos] at h1
        rw [neg_one_mul, neg_lt_zero]
        exact Real.log_pos (n3.2 ((Real.log_neg_iff (norm_pos_iff.2 hV0)).1 h1))
    · rw [mem_sphere_zero_iff_norm] at hW'
      rw [← N.injOn_band (mem_annulus_of_norm_eq_one hW') hWA he', hW']
  have hmk : ∀ y, y ∉ (chartAt ℂ torusCenter).symm '' closedBall 0 3 →
      y ∈ (newMap N.coords).source → newMap N.coords y = N.torusPiece V → stripMap V = y :=
    fun y hy hys he => N.bend.injective
      (((newMap N.coords).injOn (N.bend_mem_newMap_source hVs) hys he.symm).trans
        (N.bend_eq_self y hy).symm)
  have hsrc : ∀ y, y ∉ (chartAt ℂ torusCenter).symm '' closedBall 0 3 →
      y ∈ (newMap N.coords).source := fun y hy => by
    rw [newMap_source _ N.coords_target]
    refine notMem_small_disc torusCoordinates fun hyT => hy ?_
    obtain ⟨hcs, hlt⟩ := (mem_scaledChart_source _ 0 _ _).1 hyT
    rw [sub_zero, norm_mul, Complex.norm_ofNat] at hlt
    exact ⟨_, mem_closedBall_zero_iff.2 (by linarith), (chartAt ℂ torusCenter).left_inv hcs⟩
  refine ⟨?_, ?_, fun hA => ?_, fun x hx he => (hband x hx he).1, ?_⟩
  · rintro (⟨W, ⟨hW, hn⟩, he⟩ | ⟨V', ⟨hV', hn⟩, he⟩)
    · exact (hband _ (N.band_mem_oldMap_source hW) he).2 ⟨W, mem_sphere_zero_iff_norm.2 hn, rfl⟩
    · refine hne ((congrArg (‖·‖) (N.eq_of_torusPiece_eq hVs (N.torusSide_subset hV').1 ?_
        he.symm)).trans hn)
      rw [hn, Real.log_one, zero_sub, abs_neg]
      linarith [Real.pi_pos]
  · rintro ⟨t, ht⟩
    have h := congrArg Prod.fst (hmk _ (mk_notMem_disc t).2 (hsrc _ (mk_notMem_disc t).2) ht)
    change Circle.exp (π - Real.log ‖V‖) = 1 at h
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h
    have ha := abs_lt.1 habs
    have k1 : (0 : ℝ) < k := by nlinarith [Real.two_pi_pos]
    have k2 : (k : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
    have k1' : (0 : ℤ) < k := by exact_mod_cast k1
    have k2' : k < 1 := by exact_mod_cast k2
    omega
  · rintro ⟨t, ht⟩
    have h := congrArg Prod.snd (hmk _ (mk_notMem_disc t).1 (hsrc _ (mk_notMem_disc t).1) ht)
    change Circle.exp (π - V.arg) = 1 at h
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h
    have ha1 := Complex.neg_pi_lt_arg V
    have ha2 := Complex.arg_le_pi V
    have ha3 := Complex.slitPlane_arg_ne_pi (hA hVA)
    have k1 : (0 : ℝ) < k := by nlinarith [Real.two_pi_pos, lt_of_le_of_ne ha2 ha3]
    have k2 : (k : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
    have k1' : (0 : ℤ) < k := by exact_mod_cast k1
    have k2' : k < 1 := by exact_mod_cast k2
    omega
  · rintro s' A' ⟨V', ⟨⟨⟨-, e1, e2⟩, -⟩, hV's⟩, he⟩ hs'
    obtain rfl := N.eq_of_torusPiece_eq hV's hVs (by
      rw [abs_lt]
      rcases hs' with rfl | rfl <;> constructor <;>
        linarith [(abs_lt.1 habs).1, (abs_lt.1 habs).2, Real.pi_pos]) he
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
      first | rfl | (exfalso; linarith)

end FloerAnalysis.Stab.Neck

end
