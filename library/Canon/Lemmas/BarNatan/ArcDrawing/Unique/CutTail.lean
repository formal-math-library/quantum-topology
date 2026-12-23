/-
Cutting a disc open along an arc.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Unique.DiscTail
import Canon.Lemmas.Jordan.LineGerm

/-!
# Cutting a disc open along a tail

A disc inside a Jordan curve is joined to the curve by an arc, its tail.  Whatever lies between the
disc and the curve and misses the tail lies in a disc that misses both.

## Main results

* `RefinedNotions.exists_isJordanCurve_of_tail`: the disc between them.
-/

open Set Metric Topology Jordan

namespace RefinedNotions

/-- **An annulus cut open.**  In coordinates of an annulus a compact set that misses one fibre lies
in a rectangle. -/
theorem exists_isJordanCurve_of_annulus {A K : Set ℂ} {G : ℂ → Circle × ℝ} {ζ₁ : Circle}
    (hA : IsCompact A) (hG : ContinuousOn G A) (hGi : InjOn G A)
    (hGA : G '' A = univ ×ˢ Icc 0 1) (hK : IsCompact K) (hKA : K ⊆ A)
    (hKζ : ∀ z ∈ K, (G z).1 ≠ ζ₁) : ∃ J₁, IsJordanCurve J₁ ∧
      (∀ z ∈ inside J₁, z ∈ A ∧ (G z).2 ∈ Ioo (0 : ℝ) 1 ∧ (G z).1 ≠ ζ₁) ∧ K ⊆ cell J₁ ∧
      ∀ z ∈ K, (G z).2 ∈ Ioo (0 : ℝ) 1 → z ∈ inside J₁ := by
  have hπ := Real.pi_pos
  -- the angles near that of the fibre do not occur
  obtain ⟨δ, hδ, hδπ, hδK⟩ : ∃ δ > 0, δ < Real.pi ∧
      ∀ z ∈ K, ∀ θ : ℝ, |θ| ≤ δ → (G z).1 ≠ ζ₁ * Circle.exp θ := by
    have hcl : IsClosed ((fun z => (G z).1) '' K) :=
      (hK.image_of_continuousOn (continuous_fst.comp_continuousOn (hG.mono hKA))).isClosed
    have hc : Continuous fun θ : ℝ => ζ₁ * Circle.exp θ := by fun_prop
    have h0 : (fun θ : ℝ => ζ₁ * Circle.exp θ) ⁻¹' ((fun z => (G z).1) '' K)ᶜ ∈ 𝓝 (0 : ℝ) := by
      refine hc.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds ?_)
      rintro ⟨z, hz, h⟩
      exact hKζ z hz (by simpa using h)
    obtain ⟨δ, hδ, h⟩ := nhds_basis_closedBall.mem_iff.1 h0
    refine ⟨min δ 1, lt_min hδ one_pos,
      (min_le_right _ _).trans_lt (one_lt_two.trans_le Real.two_le_pi), fun z hz θ hθ hzθ =>
        h (?_ : θ ∈ closedBall 0 δ) ⟨z, hz, hzθ⟩⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact hθ.trans (min_le_left _ _)
  set r : ℝ := 2 * Real.pi - 2 * δ with hr
  have hr0 : 0 < r := by linarith
  have hexp : ∀ {θ θ' : ℝ}, |θ - θ'| < 2 * Real.pi → Circle.exp θ = Circle.exp θ' → θ = θ' :=
    fun {θ θ'} h he => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      have h1 : |(m : ℝ)| < 1 := by
        rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
        exact (mul_lt_iff_lt_one_left (by positivity)).1 h
      have h2 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      simpa [h2] using hm
  -- the rectangle
  let E : ℂ → Circle × ℝ := fun w => (ζ₁ * Circle.exp (δ + w.re * r), w.im)
  have hEc : Continuous E := by fun_prop
  have hEi : InjOn E unitSquare := fun w hw w' hw' h => by
    have h1 := mul_left_cancel (congrArg Prod.fst h)
    have h2 : |w.re - w'.re| ≤ 1 := abs_le.2
      ⟨by linarith [hw.1, hw'.2.1], by linarith [hw.2.1, hw'.1]⟩
    have h3 := hexp (by
      rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos hr0]
      nlinarith) h1
    exact Complex.ext (mul_right_cancel₀ hr0.ne' (add_left_cancel h3)) (congrArg Prod.snd h)
  have hEA : MapsTo E unitSquare (G '' A) := fun w hw => by
    rw [hGA]
    exact ⟨mem_univ _, hw.2.2.1, hw.2.2.2⟩
  set f : ℂ → ℂ := fun w => Function.invFunOn G A (E w) with hf
  have hGf : ∀ w ∈ unitSquare, G (f w) = E w := fun w hw => Function.invFunOn_eq (hEA hw)
  have hfA : ∀ w ∈ unitSquare, f w ∈ A := fun w hw => Function.invFunOn_mem (hEA hw)
  have hfc : ContinuousOn f unitSquare :=
    (continuousOn_invFunOn hA hG hGi).comp hEc.continuousOn hEA
  have hfi : InjOn f unitSquare := fun w hw w' hw' h =>
    hEi hw hw' (by rw [← hGf w hw, h, hGf w' hw'])
  have hQ : cell (frontier unitSquare) = unitSquare := inside_union_frontier_unitSquare
  obtain ⟨hJ, hcell⟩ := image_cell_eq isJordanCurve_frontier_unitSquare (f := f) (by rwa [hQ])
    (by rwa [hQ])
  rw [hQ] at hcell
  have hin : inside (f '' frontier unitSquare) = f '' interior unitSquare := by
    have h1 : inside (f '' frontier unitSquare) =
        cell (f '' frontier unitSquare) \ f '' frontier unitSquare := by
      rw [cell, union_sdiff_right, (disjoint_inside _).sdiff_eq_left]
    rw [h1, ← hcell, ← hfi.image_sdiff_subset isClosed_unitSquare.frontier_subset,
      self_sdiff_frontier]
  -- the points of the compact set in the rectangle
  have hKw : ∀ z ∈ K, ∃ x ∈ Ioo (0 : ℝ) 1, f ⟨x, (G z).2⟩ = z := fun z hz => by
    obtain ⟨θ, hθ, hθz⟩ : ∃ θ ∈ Ioo δ (2 * Real.pi - δ), (G z).1 = ζ₁ * Circle.exp θ := by
      have h1 : (G z).1 = ζ₁ * Circle.exp (Complex.arg ((ζ₁⁻¹ * (G z).1 : Circle) : ℂ)) := by
        rw [Circle.exp_arg, mul_inv_cancel_left]
      set θ := Complex.arg ((ζ₁⁻¹ * (G z).1 : Circle) : ℂ)
      have h2 := Complex.neg_pi_lt_arg ((ζ₁⁻¹ * (G z).1 : Circle) : ℂ)
      have h3 := Complex.arg_le_pi ((ζ₁⁻¹ * (G z).1 : Circle) : ℂ)
      have h4 : δ < |θ| := not_le.1 fun h => hδK z hz θ h h1
      rcases lt_abs.1 h4 with h5 | h5
      · exact ⟨θ, ⟨h5, by linarith⟩, h1⟩
      · exact ⟨θ + 2 * Real.pi, ⟨by linarith, by linarith⟩, by rw [Circle.exp_add_two_pi, h1]⟩
    refine ⟨(θ - δ) / r, ⟨div_pos (by linarith [hθ.1]) hr0, (div_lt_one hr0).2 ?_⟩, ?_⟩
    · linarith [hθ.2]
    · have h1 : E ⟨(θ - δ) / r, (G z).2⟩ = G z := by
        refine Prod.ext ?_ rfl
        simp only [E]
        rw [div_mul_cancel₀ _ hr0.ne', add_sub_cancel, hθz]
      rw [hf]
      simp only [h1]
      exact hGi.leftInvOn_invFunOn (hKA hz)
  have hKt : ∀ z ∈ K, (G z).2 ∈ Icc (0 : ℝ) 1 := fun z hz =>
    (hGA ▸ mem_image_of_mem G (hKA hz) : G z ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1).2
  refine ⟨_, hJ, fun z hz => ?_, fun z hz => ?_, fun z hz hz' => ?_⟩
  · rw [hin, interior_unitSquare] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hw' : w ∈ unitSquare := ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
    rw [hGf w hw']
    refine ⟨hfA w hw', hw.2.2, fun h => ?_⟩
    have h1 : Circle.exp (δ + w.re * r) = Circle.exp 0 := by
      rw [Circle.exp_zero]
      exact mul_eq_left.1 h
    have h2 : 0 < δ + w.re * r := add_pos hδ (mul_pos hw.1 hr0)
    refine h2.ne' (hexp ?_ h1)
    rw [sub_zero, abs_of_pos h2]
    nlinarith [hw.2.1]
  · obtain ⟨x, hx, hxz⟩ := hKw z hz
    rw [← hcell, ← hxz]
    exact mem_image_of_mem f ⟨hx.1.le, hx.2.le, (hKt z hz).1, (hKt z hz).2⟩
  · obtain ⟨x, hx, hxz⟩ := hKw z hz
    rw [hin, ← hxz, interior_unitSquare]
    exact mem_image_of_mem f ⟨hx.1, hx.2, hz'.1, hz'.2⟩

/-- **Cutting a disc open along a tail.**  Inside the Jordan curve `J` lies a disc, joined to `J` by
an arc.  A compact set between the disc and `J` that misses the arc lies in the cell of a Jordan
curve whose inside contains no point of the disc and of the arc. -/
theorem exists_isJordanCurve_of_tail {h : ℂ ≃ₜ ℂ} {J s K : Set ℂ} {m q : ℂ} (hJ : IsJordanCurve J)
    (hh : h '' closedBall 0 1 ⊆ inside J) (hm : ‖m‖ = 1) (hq : q ∈ J) (hs : IsArc s (h m) q)
    (hsJ : s ⊆ inside J \ h '' closedBall 0 1 ∪ {h m, q}) (hK : IsCompact K)
    (hKJ : K ⊆ cell J \ h '' ball 0 1) (hKs : Disjoint K s) :
    ∃ J₁, IsJordanCurve J₁ ∧ inside J₁ ⊆ inside J \ (h '' closedBall 0 1 ∪ s) ∧ K ⊆ cell J₁ ∧
      K ∩ (inside J \ h '' closedBall 0 1) ⊆ inside J₁ := by
  obtain ⟨G, hG, hGi, hGA, hGh, hGJ, ζ₁, -, hGs⟩ := exists_tailCoordinates hJ hh hm hq hs hsJ
  have hJh : ∀ z ∈ J, z ∉ h '' closedBall 0 1 := fun z hz hz' => (hh hz').1 hz
  have hsub : h '' ball 0 1 ⊆ h '' closedBall 0 1 := image_mono ball_subset_closedBall
  have hJA : J ⊆ cell J \ h '' ball 0 1 := fun z hz => ⟨Or.inr hz, fun h' => hJh z hz (hsub h')⟩
  have hSA : ∀ ζ : Circle, h ζ ∈ cell J \ h '' ball 0 1 := fun ζ =>
    ⟨Or.inl (hh (mem_image_of_mem h (by simp [ζ.norm_coe]))), by
      simp [h.injective.mem_set_image, ζ.norm_coe]⟩
  have hsA : s ⊆ cell J \ h '' ball 0 1 := fun z hz => by
    rcases hsJ hz with h1 | rfl | rfl
    · exact ⟨Or.inl h1.1, fun h' => h1.2 (hsub h')⟩
    · exact hSA ⟨m, by simpa [Submonoid.unitSphere] using hm⟩
    · exact hJA hq
  have hGK : ∀ z ∈ K, G z ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 := fun z hz =>
    hGA ▸ mem_image_of_mem G (hKJ hz)
  obtain ⟨J₁, hJ₁, hin, hcell, hK₁⟩ := exists_isJordanCurve_of_annulus (ζ₁ := ζ₁)
    (hJ.isCompact_cell.diff (h.isOpenMap _ isOpen_ball)) hG hGi hGA hK hKJ fun z hz h1 => by
      have h2 : G z ∈ G '' s := by
        rw [hGs]
        exact ⟨h1, (hGK z hz).2⟩
      obtain ⟨y, hy, hyz⟩ := h2
      exact disjoint_left.1 hKs hz (hGi (hsA hy) (hKJ hz) hyz ▸ hy)
  refine ⟨J₁, hJ₁, fun z hz => ?_, hcell, fun z hz => hK₁ z hz.1 ?_⟩
  · obtain ⟨hzA, ht, hζ⟩ := hin z hz
    refine ⟨hzA.1.resolve_right fun h1 => ?_, ?_⟩
    · have h2 : G z ∈ (univ : Set Circle) ×ˢ {(1 : ℝ)} := hGJ ▸ mem_image_of_mem G h1
      exact ht.2.ne h2.2
    · rintro (⟨w, hw, rfl⟩ | h1)
      · have hw1 : ‖w‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hw)
          (not_lt.1 fun h1 => hzA.2 (mem_image_of_mem h (mem_ball_zero_iff.2 h1)))
        have h2 := congrArg Prod.snd (hGh ⟨w, by simpa [Submonoid.unitSphere] using hw1⟩)
        exact ht.1.ne' h2
      · have h2 : G z ∈ ({ζ₁} : Set Circle) ×ˢ Icc (0 : ℝ) 1 := hGs ▸ mem_image_of_mem G h1
        exact hζ h2.1
  · obtain ⟨h1, h2, h3⟩ := hz
    have h4 := (hGK z h1).2
    refine ⟨h4.1.lt_of_ne fun h5 => h3 ?_, h4.2.lt_of_ne fun h5 => ?_⟩
    · have h6 : G z = ((G z).1, 0) := Prod.ext rfl h5.symm
      rw [hGi (hKJ h1) (hSA (G z).1) (h6.trans (hGh _).symm)]
      exact mem_image_of_mem h (by simp [(G z).1.norm_coe])
    · have h6 : G z ∈ G '' J := by
        rw [hGJ]
        exact ⟨mem_univ _, h5⟩
      obtain ⟨y, hy, hyz⟩ := h6
      exact h2.1 (hGi (hJA hy) (hKJ h1) hyz ▸ hy)

end RefinedNotions
