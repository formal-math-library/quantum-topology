/-
Bordered diagrams on a closed surface are bordered pointed Heegaard diagrams with a disc filled in.
-/
import Canon.Lemmas.BorderedFloer.PointedDiagram.Proofs.Interlaced
import Canon.Lemmas.BorderedFloer.PointedDiagram.Outside

/-!
# Bordered diagrams and bordered pointed Heegaard diagrams

The bordered Heegaard diagrams with torus boundary drawn on a closed surface, with loops through the
centre of a disc, are the diagrams of Lipshitz, Ozsváth and Thurston on the surface with boundary.

## Main results

* `BorderedFloer.isBorderedPointedDiagram_iff`
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace BorderedFloer

variable {F M X : Type*} [TopologicalSpace F] [TopologicalSpace M] [TopologicalSpace X] {S : Set M}
  {g : ℕ} {a : Fin g → Circle → F} {b : Fin (g + 1) → Circle → F} {c : Fin 2 → I → F}
  {u : Circle → F}

/-- An arc whose ends are opposite is closed up to a diameter. -/
theorem FilledArcs.mem_union_iff {E : ℂ → X} {j : F → X} {τ : Fin 4 ≃ Fin 2 × Fin 2}
    (h : FilledArcs E j c τ) {k k' : Fin 4}
    (hv' : (-Complex.I) ^ (k' : ℕ) = -(-Complex.I) ^ (k : ℕ))
    (hk : ∀ m, (τ m).1 = (τ k).1 ↔ m = k ∨ m = k') (z : ℂ) :
    E z ∈ E '' segment ℝ ((-Complex.I) ^ (k : ℕ)) ((-Complex.I) ^ (k' : ℕ)) ∪
      j '' range (c (τ k).1) ↔ ∃ r : ℝ, z = r * (-Complex.I) ^ (k : ℕ) := by
  obtain ⟨v, hv⟩ : ∃ v, (-Complex.I) ^ (k : ℕ) = v := ⟨_, rfl⟩
  have hn : ‖v‖ = 1 := by simp [← hv]
  rw [hv] at hv'
  rw [hv', hv, mem_union, h.isOpenEmbedding.injective.mem_set_image]
  constructor
  · rintro (⟨p, q, -, -, -, rfl⟩ | hz)
    · refine ⟨p - q, ?_⟩
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, Complex.real_smul]
    · have h1 : 1 ≤ ‖z‖ := not_lt.1 fun hlt =>
        h.range_eq.subset (image_subset_range _ _ hz) ⟨z, mem_ball_zero_iff.2 hlt, rfl⟩
      obtain ⟨m, hm, hzm⟩ := (h.mem_iff _ z h1).1 hz
      rcases (hk m).1 hm with rfl | rfl
      exacts [⟨‖z‖, hv ▸ hzm⟩, ⟨-‖z‖, by rw [hv'] at hzm; simpa using hzm⟩]
  · rintro ⟨r, rfl⟩
    have hr : ‖(r * v : ℂ)‖ = |r| := by simp [hn]
    rcases le_or_gt |r| 1 with h1 | h1
    · have := abs_le.1 h1
      refine .inl ⟨(1 + r) / 2, (1 - r) / 2, by linarith, by linarith, by ring, ?_⟩
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, Complex.real_smul]
      congr 2
      ring
    · refine .inr ((h.mem_iff _ _ (hr ▸ h1.le)).2 ?_)
      rw [hr]
      rcases abs_choice r with h2 | h2
      · exact ⟨k, rfl, by rw [h2, hv]⟩
      · exact ⟨k', (hk k').2 (.inr rfl), by rw [h2, hv']; simp⟩

/-- **A disc filled in** makes a bordered pointed Heegaard diagram a bordered diagram on a given
closed surface. -/
theorem IsBorderedPointedDiagram.exists_isBorderedDiagram
    (hS : Nonempty (S ≃ₜ frontier (Manifold3.handlebody (g + 1))))
    (h : IsBorderedPointedDiagram a b c u) :
    ∃ (e : OpenPartialHomeomorph S ℂ) (l : Fin 2 → Circle → M) (f : F → M),
      IsDiscFilling S e u f ∧
      (∃ τ : Equiv.Perm (Fin 2), ∀ s, f '' range (c s) = range (l (τ s)) ∩ range f) ∧
      IsBorderedDiagram S (fun i => f ∘ a i) (fun i => f ∘ b i) l e (f (u 1)) := by
  obtain ⟨θ₀⟩ := hS
  obtain ⟨θ₁⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard (g + 1)
  have := θ₀.symm.t2Space
  have hX : Surface.IsOfType S (g + 1) 0 0 := Surface.isOfType_of_homeomorph_standard (θ₀.trans θ₁)
  obtain ⟨E, j, ψ, τ, hE, hj, hjr, hψ, hψ1, hju, hend, hfib, hoff⟩ := h.exists_plane (θ₀.trans θ₁)
  have hA : FilledArcs E j c τ := ⟨hE, hj, hjr, fun s => (h.arcs.1 s).1, h.arcs.2, hend, hfib⟩
  have hoffa : ∀ z i, E z ∉ j '' range (a i) := fun z i hz =>
    hoff z (image_mono ((subset_iUnion _ i).trans subset_union_left) hz)
  have hoffb : ∀ z i, E z ∉ j '' range (b i) := fun z i hz =>
    hoff z (image_mono ((subset_iUnion _ i).trans subset_union_right) hz)
  obtain ⟨h02, h31, h03⟩ := hA.fst_eq hX ⟨fun i => (h.lower.1 i).1, h.lower.2⟩
    (fun i s => (h.arcs.1 s).2.2 i) hoffa h.connected.2
  obtain ⟨γ, hγ, hγr, hγj, hγ0⟩ := hA.exists_loop (by decide : (0 : Fin 4) ≠ 2) h02
  obtain ⟨γ', hγ', hγr', hγj', hγ0'⟩ := hA.exists_loop (by decide : (3 : Fin 4) ≠ 1) h31
  -- the chart of the disc
  let e : OpenPartialHomeomorph S ℂ := (hE.toOpenPartialHomeomorph E).symm.trans squeeze
  have he : ∀ z, e.symm z = E (squeeze.symm z) := fun z => rfl
  have het : e.target = ball 0 1 := by
    simp [e, squeeze]
  have hplane : ∀ z, plane e z = E z := fun z => by
    rw [plane, he, squeeze.left_inv (mem_univ z)]
  have hf : IsDiscFilling S e u (fun x => (j x : M)) := by
    refine ⟨IsEmbedding.subtypeVal.comp hj, ?_, ψ, hψ, fun w => ?_⟩
    · ext x
      rw [mem_borderedSurface_iff]
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨(j y).2, fun ⟨z, hz, hzy⟩ => hjr.subset (mem_range_self y) ⟨z, hz, ?_⟩⟩
        rw [← hplane, hzy]
      · rintro ⟨hx, hxE⟩
        obtain ⟨y, hy⟩ := hjr.symm.subset (show (⟨x, hx⟩ : S) ∈ (E '' ball 0 1)ᶜ from
          fun ⟨z, hz, hzx⟩ => hxE ⟨z, hz, by rw [hplane, hzx]⟩)
        exact ⟨y, congrArg Subtype.val hy⟩
    · rw [hju, he, ← squeeze_circle, squeeze.left_inv (mem_univ _)]
  -- the loops
  let l : Fin 2 → Circle → M := ![fun w => γ w, fun w => γ' w]
  have hl : ∀ s, IsEmbedding (l s) := Fin.forall_fin_two.2
    ⟨IsEmbedding.subtypeVal.comp hγ, IsEmbedding.subtypeVal.comp hγ'⟩
  have hlr : ∀ x : S, ((x : M) ∈ range (l 0) ↔ x ∈ range γ) ∧
      ((x : M) ∈ range (l 1) ↔ x ∈ range γ') := fun x =>
    ⟨⟨fun ⟨w, hw⟩ => ⟨w, Subtype.ext hw⟩, fun ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩⟩,
      ⟨fun ⟨w, hw⟩ => ⟨w, Subtype.ext hw⟩, fun ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩⟩⟩
  let ρ : Equiv.Perm (Fin 2) := Equiv.ofBijective ![(τ 0).1, (τ 3).1]
    (Finite.injective_iff_bijective.1 fun i i' hi => by
      fin_cases i <;> fin_cases i'
      exacts [rfl, absurd hi h03, absurd hi.symm h03, rfl])
  have hmem : ∀ i y, (j y : M) ∈ range (l i) ↔ y ∈ range (c (ρ i)) := fun i y => by
    fin_cases i
    exacts [((hlr (j y)).1).trans (hγj y), ((hlr (j y)).2).trans (hγj' y)]
  -- the loops in the disc
  have hz0 : ∀ z, E z ∈ range γ ↔ z.im = 0 := fun z => by
    rw [hγr, hA.mem_union_iff (by simp) (fun m => by
      fin_cases m
      exacts [by simp, by simpa using fun h => h03 (h.symm.trans h31.symm), by simp [h02],
        by simpa using Ne.symm h03])]
    exact ⟨fun ⟨r, hr⟩ => by simp [hr], fun h => ⟨z.re, Complex.ext (by simp) (by simp [h])⟩⟩
  have hI3 : (-Complex.I) ^ ((3 : Fin 4) : ℕ) = Complex.I := by simp [pow_succ]
  have hz1 : ∀ z, E z ∈ range γ' ↔ z.re = 0 := fun z => by
    rw [hγr', hA.mem_union_iff (by rw [hI3]; simp) (fun m => by
      fin_cases m
      exacts [by simpa using h03, by simp [h31], by simpa using fun h => h03 (h02.trans h),
        by simp]), hI3]
    exact ⟨fun ⟨r, hr⟩ => by simp [hr], fun h => ⟨z.im, Complex.ext (by simp [h]) (by simp)⟩⟩
  have hes : ∀ {x : S} {z}, x = E z → x ∈ e.source := fun {x z} hx => by
    subst hx
    simp [e, squeeze]
  have hse : ∀ {x : S}, x ∈ e.source → ∃ z, E z = x := fun {x} hx => by
    simpa [e, squeeze] using hx
  have hoff : ∀ {δ : Circle → F}, (∀ z, E z ∉ j '' range δ) →
      range ((fun x => (j x : M)) ∘ δ) ⊆ S \ (↑) '' e.source := by
    rintro δ hδ _ ⟨w, rfl⟩
    refine ⟨(j (δ w)).2, fun ⟨x, hx, hxw⟩ => ?_⟩
    obtain ⟨z, rfl⟩ := hse hx
    exact hδ z ⟨_, ⟨w, rfl⟩, Subtype.ext hxw.symm⟩
  have hdisj : ∀ {δ δ' : Circle → F}, Disjoint (range δ) (range δ') →
      Disjoint (range ((fun x => (j x : M)) ∘ δ)) (range ((fun x => (j x : M)) ∘ δ')) := fun h => by
    rw [range_comp, range_comp]
    exact (disjoint_image_iff hf.isEmbedding.injective).2 h
  have hcov : ∀ x : S, (∃ z, E z = x) ∨ ∃ y, j y = x := fun x => by
    by_cases hx : x ∈ range E
    · exact .inl hx
    · exact .inr (hjr.symm.subset fun ⟨z, _, hz⟩ => hx ⟨z, hz⟩)
  have hcd : ∀ {y}, y ∈ range (c (ρ 0)) → y ∉ range (c (ρ 1)) := fun {y} h0 h1 => by
    have h2 := disjoint_left.1 h.arcs.2
    generalize hρ0 : ρ 0 = s, hρ1 : ρ 1 = s' at h0 h1
    have h3 : s ≠ s' := hρ0 ▸ hρ1 ▸ ρ.injective.ne (by decide)
    fin_cases s <;> fin_cases s'
    exacts [h3 rfl, h2 h0 h1, h2 h1 h0, h3 rfl]
  have hA' : ∀ x, ((j x : S) : M) ∈ (⋃ i, range ((fun x => (j x : M)) ∘ a i)) ∪ ⋃ s, range (l s) ↔
      x ∈ (⋃ i, range (a i)) ∪ ⋃ s, range (c s) := fun x => by
    simp only [mem_union, mem_iUnion, hmem, range_comp, hf.isEmbedding.injective.mem_set_image]
    exact or_congr_right (ρ.surjective.exists (p := fun s => x ∈ range (c s))).symm
  have hB' : ∀ x, ((j x : S) : M) ∈ ⋃ i, range ((fun x => (j x : M)) ∘ b i) ↔
      x ∈ ⋃ i, range (b i) := fun x => by
    simp only [mem_iUnion, range_comp, hf.isEmbedding.injective.mem_set_image]
  have hγ1 : γ 1 = E 0 := by
    rw [hγ0 1 (by simp)]
    simp
  have hγ1' : γ' 1 = E 0 := by
    rw [hγ0' 1 (by simp), hI3]
    simp
  refine ⟨e, l, fun x => j x, hf, ⟨ρ.symm, fun s => ?_⟩, ⟨θ₀⟩, ⟨fun i =>
    ⟨hf.isEmbedding.comp (h.upper.1 i).1, hoff fun z => hoffb z i⟩, fun i i' hi =>
    hdisj (h.upper.2 hi)⟩, ⟨fun i => ⟨hf.isEmbedding.comp (h.lower.1 i).1, hoff fun z => hoffa z i⟩,
    fun i i' hi => hdisj (h.lower.2 hi)⟩, ⟨fun s => ⟨hl s, ?_, fun i => ?_⟩, ?_, ?_⟩,
    ⟨het, ?_, fun z hz => ?_⟩, ⟨1 / 4, by norm_num, fun t ht => ?_⟩, ?_, fun y hy => ?_,
    (hf.isConnected_sdiff_iff hB').2 h.connected.1, (hf.isConnected_sdiff_iff hA').2 h.connected.2⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hmem _ y).2 (by rwa [ρ.apply_symm_apply]), y, rfl⟩
    · rintro ⟨hx, y, rfl⟩
      exact ⟨y, by simpa using (hmem _ y).1 hx, rfl⟩
  · fin_cases s <;> rintro _ ⟨w, rfl⟩
    exacts [(γ w).2, (γ' w).2]
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, rfl⟩ hx
    exact disjoint_left.1 ((h.arcs.1 _).2.2 i) ⟨w, rfl⟩ ((hmem s _).1 hx)
  · ext x
    constructor
    · rintro ⟨⟨w, rfl⟩, hx⟩
      rcases hcov (γ w) with ⟨z, hz⟩ | ⟨y, hy⟩
      · have h0 := (hz0 z).1 (hz ▸ mem_range_self w)
        have h1 := (hz1 z).1 (hz ▸ (hlr (γ w)).2.1 hx)
        have h2 : z = 0 := Complex.ext h1 h0
        exact congrArg Subtype.val (hz.symm.trans (h2 ▸ hγ1.symm))
      · refine absurd ((hmem 1 y).1 (hy ▸ hx)) (hcd ((hmem 0 y).1 ?_))
        rw [hy]
        exact ⟨w, rfl⟩
    · rintro rfl
      exact ⟨⟨1, rfl⟩, 1, congrArg Subtype.val (hγ1'.trans hγ1.symm)⟩
  · exact congrArg Subtype.val (hγ1'.trans hγ1.symm)
  · rw [he, show squeeze.symm 0 = 0 from smul_zero _]
    exact congrArg Subtype.val hγ1.symm
  · have h0 : (1 - ‖z‖)⁻¹ ≠ 0 := (inv_pos.2 (by linarith [mem_ball_zero_iff.1 hz])).ne'
    have h1 : squeeze.symm z = (1 - ‖z‖)⁻¹ • z := rfl
    rw [(hlr _).1, (hlr _).2, he, hz0, hz1, h1, Complex.smul_im, Complex.smul_re, smul_eq_zero,
      smul_eq_zero, or_iff_right h0, or_iff_right h0]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have h0 : 0 < Real.sin (2 * Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi
      (by have := ht.1; positivity) (by nlinarith [ht.2, Real.pi_pos])
    have h1 : (Circle.exp (2 * Real.pi * -t) : ℂ).im = -Real.sin (2 * Real.pi * t) := by
      rw [mul_neg, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    have h2 : 0 ≤ (Circle.exp (2 * Real.pi * -t) : ℂ).re := by
      rw [mul_neg, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [ht.1, Real.pi_pos])
        (by nlinarith [ht.2, Real.pi_pos])
    generalize Circle.exp (2 * Real.pi * -t) = w, Real.sin (2 * Real.pi * t) = r at h0 h1 h2
    have h3 : ∀ v : ℂ, ‖v‖ = 1 → E (r * v) = e.symm (((1 + r)⁻¹ * r : ℝ) * v) := fun v hv => by
      rw [← squeeze.left_inv (mem_univ (r * v : ℂ)), ← he, squeeze_apply, norm_mul, hv, mul_one,
        Complex.norm_real, Real.norm_of_nonneg h0.le, Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul]
    have h4 : (1 + r)⁻¹ * r ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, by rw [inv_mul_lt_one₀ (by positivity)]; linarith⟩
    refine ⟨⟨_, h4, congrArg Subtype.val ?_⟩, ⟨_, h4, congrArg Subtype.val ?_⟩⟩
    · rw [hγ0 w h2, h1, ← mul_one (((1 + r)⁻¹ * r : ℝ) : ℂ), ← h3 1 norm_one]
      congr 1
      simp
      ring
    · rw [hγ0' w h2, h1, hI3, ← h3 _ Complex.norm_I]
      congr 1
      simp
      ring
  · refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, congrArg Subtype.val ?_⟩
    rw [hju, hψ1, ← Circle.exp_neg, neg_neg, ← squeeze.left_inv (mem_univ (Circle.exp _ : ℂ)), ← he,
      squeeze_circle, Circle.coe_exp]
  · obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hy.2
    have hw : b i w ∉ range u := disjoint_left.1 (h.upper.1 i).2 ⟨w, rfl⟩
    let Φ : OpenPartialHomeomorph (univ : Set F) S :=
      (Homeomorph.Set.univ F).transOpenPartialHomeomorph (hf.interiorHomeomorph het)
    exact exists_isCrossingChart Φ (x := ⟨b i w, mem_univ _⟩) hw
      (fun x _ => ⟨(hA' x).symm, (hB' x).symm⟩) (h.transverse _ ⟨(hA' _).1 hy.1, (hB' _).1 hy.2⟩)

/-- **Bordered Heegaard diagrams with torus boundary.**  The curves on the surface `F` are a
bordered pointed Heegaard diagram if and only if they are, up to the numbering of the two arcs, what
is left of a bordered diagram on the closed surface `S` when its disc is taken out. -/
theorem isBorderedPointedDiagram_iff
    (hS : Nonempty (S ≃ₜ frontier (Manifold3.handlebody (g + 1)))) (hc : ∀ s, IsEmbedding (c s)) :
    IsBorderedPointedDiagram a b c u ↔
      ∃ (e : OpenPartialHomeomorph S ℂ) (l : Fin 2 → Circle → M) (f : F → M),
        IsDiscFilling S e u f ∧
        (∃ τ : Equiv.Perm (Fin 2), ∀ s, f '' range (c s) = range (l (τ s)) ∩ range f) ∧
        IsBorderedDiagram S (fun i => f ∘ a i) (fun i => f ∘ b i) l e (f (u 1)) :=
  ⟨fun h => h.exists_isBorderedDiagram hS, fun ⟨_, _, _, hf, ⟨_, hτ⟩, h⟩ =>
    hf.isBorderedPointedDiagram hc hτ h⟩

end BorderedFloer
