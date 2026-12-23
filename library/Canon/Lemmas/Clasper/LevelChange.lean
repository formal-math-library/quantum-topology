/-
Changes of the levels of a thickened manifold, and the laws of composition of string links in
vertical position up to equivalence of links.
-/
import Canon.Lemmas.Clasper.VerticalStringLinkStack
import Canon.Lemmas.Skein.PieceReparam
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Changes of levels

A smooth function with derivative bounded below by a positive number that fixes `0` and `1`
gives a diffeomorphism of `[0, 1]`, joined to the identity by such diffeomorphisms, and so an
ambient isotopy `(y, t) ↦ (y, H_s t)` of `S × [0, 1]` that fixes the end points of string links.
With suitable functions it carries a string link in vertical position onto its stack with the
trivial string link, and one bracketing of a stack of three onto the other.

## Main results

* `Clasper.VerticalStringLink.equivalent_of_levelChange`
* `Clasper.VerticalStringLink.equivalent_stack_trivial_right`,
  `Clasper.VerticalStringLink.equivalent_stack_trivial_left`,
  `Clasper.VerticalStringLink.equivalent_stack_assoc`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- A smooth function that fixes `0` and `1` and grows at least at a positive rate gives a
diffeomorphism of the interval `[0, 1]`. -/
theorem exists_diffeomorph_Icc_of_le_sub {H : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hH : ContDiff ℝ ∞ H) (h : ∀ x y, x ≤ y → c * (y - x) ≤ H y - H x) (h0 : H 0 = 0)
    (h1 : H 1 = 1) :
    ∃ D : Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1, ∀ u, (D u : ℝ) = H u := by
  have hd := Skein.PieceLink.deriv_pos_of_le_sub hc hH h
  have hm : StrictMono H := strictMono_of_deriv_pos hd
  have hs : Surjective H := by
    intro z
    have hlo : H (min ((z - H 0) / c) 0) ≤ z := by
      have := h (min ((z - H 0) / c) 0) 0 (min_le_right _ _)
      have h2 : min ((z - H 0) / c) 0 ≤ (z - H 0) / c := min_le_left _ _
      rw [le_div_iff₀ hc] at h2
      linarith
    have hhi : z ≤ H (max ((z - H 0) / c) 0) := by
      have := h 0 (max ((z - H 0) / c) 0) (le_max_right _ _)
      have h2 : (z - H 0) / c ≤ max ((z - H 0) / c) 0 := le_max_left _ _
      rw [div_le_iff₀ hc] at h2
      linarith
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc ((min_le_right _ _).trans (le_max_right _ _))
      hH.continuous.continuousOn ⟨hlo, hhi⟩
    exact ⟨u, hu⟩
  let e : ℝ ≃ₜ ℝ := (hm.orderIsoOfSurjective H hs).toHomeomorph
  have he : ∀ u, e u = H u := fun _ => rfl
  have hinv : ContDiff ℝ ∞ e.symm := by
    refine Homeomorph.contDiff_symm_deriv e (f' := deriv H) (fun x => (hd x).ne') (fun x => ?_) hH
    exact ((hH.differentiable (by simp)) x).hasDerivAt
  have mem : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → H u ∈ Icc (0 : ℝ) 1 := fun {u} hu =>
    ⟨h0 ▸ hm.monotone hu.1, h1 ▸ hm.monotone hu.2⟩
  have mem' : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → e.symm u ∈ Icc (0 : ℝ) 1 := fun {u} hu => by
    refine ⟨hm.le_iff_le.1 ?_, hm.le_iff_le.1 ?_⟩
    · rw [h0, ← he, e.apply_symm_apply]; exact hu.1
    · rw [h1, ← he, e.apply_symm_apply]; exact hu.2
  refine ⟨⟨⟨fun u => ⟨H u, mem u.2⟩, fun u => ⟨e.symm u, mem' u.2⟩,
    fun u => Subtype.ext (e.symm_apply_apply u),
    fun u => Subtype.ext (e.apply_symm_apply u)⟩, ?_, ?_⟩, fun _ => rfl⟩
  · rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨(hH.continuous.comp continuous_subtype_val).subtype_mk _,
      hH.contMDiff.comp contMDiff_subtypeVal_Icc⟩
  · rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨(hinv.continuous.comp continuous_subtype_val).subtype_mk _,
      hinv.contMDiff.comp contMDiff_subtypeVal_Icc⟩

/-- A smooth function that is one affine function up to `a` and a second, lower, one from `b`
on, when the first is below the second between `a` and `b`. -/
theorem exists_blend {f₀ f₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) {c a b : ℝ}
    (hf₀ : ∀ x y, x ≤ y → c * (y - x) ≤ f₀ y - f₀ x)
    (hf₁ : ∀ x y, x ≤ y → c * (y - x) ≤ f₁ y - f₁ x) (hab : a < b)
    (hle : ∀ z ∈ Icc a b, f₀ z ≤ f₁ z) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x y, x ≤ y → c * (y - x) ≤ f y - f x) ∧
      (∀ x, x ≤ a → f x = f₀ x) ∧ ∀ x, b ≤ x → f x = f₁ x := by
  let S : ℝ → ℝ := fun x => Real.smoothTransition ((x - a) / (b - a))
  have hS0 : ∀ x, x ≤ a → S x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hS1 : ∀ x, b ≤ x → S x = 1 := fun x hx => Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  have hSm : Monotone S := fun x y hxy => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))
  refine ⟨fun x => (1 - S x) * f₀ x + S x * f₁ x, ?_, fun x y hxy =>
    Skein.PieceLink.le_blend_sub hf₀ hf₁ hSm (fun x => Real.smoothTransition.nonneg _)
      (fun x => Real.smoothTransition.le_one _) hS0 hS1 hab.le hle hxy, fun x hx => ?_,
    fun x hx => ?_⟩
  · have hSc : ContDiff ℝ ∞ S :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    exact ((contDiff_const.sub hSc).mul h₀).add (hSc.mul h₁)
  · simp only [hS0 x hx]; ring
  · simp only [hS1 x hx]; ring

namespace VerticalStringLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H'} {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] {n : ℕ}
  {x : Fin n ↪ I.interior S}

/-- Beyond some level below `1` a string link in vertical position is vertical, and the heights
of its points outside the vertical collar at the top stay below that level. -/
theorem exists_level_top (γ : VerticalStringLink I x) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ i t, 0 ≤ t → t ≤ 1 →
      (c ≤ t → γ.strand i t = x i ∧ γ.height i t = t) ∧
      (γ.height i t ≤ c ∨ γ.strand i t = x i ∧ γ.height i t = t ∧ c ≤ t) := by
  obtain ⟨ε, hε, hε2, hcol⟩ := γ.exists_collar
  have hb : BddAbove (⋃ i, γ.height i '' Icc 0 (1 - ε)) :=
    (isCompact_iUnion fun i => isCompact_Icc.image (γ.contDiff_height i).continuous).bddAbove
  have hlt : ∀ i, ∃ m < 1, ∀ t ∈ Icc (0 : ℝ) (1 - ε), γ.height i t ≤ m := by
    intro i
    obtain ⟨t₀, ht₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 - ε)).exists_isMaxOn
        (nonempty_Icc.2 (by linarith))
      (γ.contDiff_height i).continuous.continuousOn
    refine ⟨γ.height i t₀, ?_, fun t ht => hmax ht⟩
    rcases eq_or_lt_of_le ht₀.1 with h | h
    · rw [γ.height_of_nonpos i h.ge]; linarith [ht₀.2]
    · exact (γ.height_mem_Ioo i h (by linarith [ht₀.2])).2
  choose m hm1 hm using hlt
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨1 / 2, by norm_num, by norm_num, fun i => isEmptyElim i⟩
  refine ⟨max (1 - ε) (Finset.univ.sup' Finset.univ_nonempty m), lt_max_of_lt_left (by linarith),
    max_lt (by linarith) ((Finset.sup'_lt_iff _).2 fun i _ => hm1 i), fun i t h0 h1 => ⟨fun hc =>
      hcol i t (Or.inr ((le_max_left _ _).trans hc)), ?_⟩⟩
  by_cases hc : max (1 - ε) (Finset.univ.sup' Finset.univ_nonempty m) ≤ t
  · obtain ⟨e1, e2⟩ := hcol i t (Or.inr ((le_max_left _ _).trans hc))
    exact Or.inr ⟨e1, e2, hc⟩
  · left
    rcases le_or_gt t (1 - ε) with ht | ht
    · exact (hm i t ⟨h0, ht⟩).trans ((Finset.le_sup' m (Finset.mem_univ i)).trans
          (le_max_right _ _))
    · rw [(hcol i t (Or.inr ht.le)).2]; exact (not_le.1 hc).le

/-- Below some positive level a string link in vertical position is vertical, and the heights of
its points outside the vertical collar at the bottom stay above that level. -/
theorem exists_level_bottom (γ : VerticalStringLink I x) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ i t, 0 ≤ t → t ≤ 1 →
      (t ≤ c → γ.strand i t = x i ∧ γ.height i t = t) ∧
      (c ≤ γ.height i t ∨ γ.strand i t = x i ∧ γ.height i t = t ∧ t ≤ c) := by
  obtain ⟨ε, hε, hε2, hcol⟩ := γ.exists_collar
  have hlt : ∀ i, ∃ m > 0, ∀ t ∈ Icc ε (1 : ℝ), m ≤ γ.height i t := by
    intro i
    obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := ε) (b := (1 : ℝ))).exists_isMinOn
        (nonempty_Icc.2 (by linarith))
      (γ.contDiff_height i).continuous.continuousOn
    exact ⟨γ.height i t₀, γ.height_pos i (hε.trans_le ht₀.1), fun t ht => hmin ht⟩
  choose m hm1 hm using hlt
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨1 / 2, by norm_num, by norm_num, fun i => isEmptyElim i⟩
  refine ⟨min ε (Finset.univ.inf' Finset.univ_nonempty m), lt_min hε
    ((Finset.lt_inf'_iff _).2 fun i _ => hm1 i), (min_le_left _ _).trans_lt (by linarith),
    fun i t h0 h1 => ⟨fun hc => hcol i t (Or.inl (hc.trans (min_le_left _ _))), ?_⟩⟩
  by_cases hc : t ≤ min ε (Finset.univ.inf' Finset.univ_nonempty m)
  · obtain ⟨e1, e2⟩ := hcol i t (Or.inl (hc.trans (min_le_left _ _)))
    exact Or.inr ⟨e1, e2, hc⟩
  · left
    rcases le_or_gt ε t with ht | ht
    · exact ((min_le_right _ _).trans (Finset.inf'_le m (Finset.mem_univ i))).trans
          (hm i t ⟨ht, h1⟩)
    · rw [(hcol i t (Or.inl ht.le)).2]; exact (not_le.1 hc).le

variable [FiniteDimensional ℝ E] [T2Space S] [IsManifold I ∞ S]

/-- **A change of levels is an equivalence.**  Let `H` fix `0` and `1` and grow at least at a
positive rate, and let each strand of `δ` at the parameter `H u` be over the point of the strand
of `γ` at `u`, at the image under `H` of its height.  Then the links of `γ` and `δ` are
equivalent, by the ambient isotopy through the changes of levels `(1 - s) u + s H u`. -/
theorem equivalent_of_levelChange {γ δ : VerticalStringLink I x} {H : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hH : ContDiff ℝ ∞ H) (h : ∀ x y, x ≤ y → c * (y - x) ≤ H y - H x) (h0 : H 0 = 0)
    (h1 : H 1 = 1)
    (hs : ∀ i u, 0 ≤ u → u ≤ 1 → δ.strand i (H u) = γ.strand i u ∧
      δ.height i (H u) = H (γ.height i u)) :
    γ.toStringLink.Equivalent δ.toStringLink := by
  let r : ℝ → ℝ := Real.smoothTransition
  let G : ℝ → ℝ → ℝ := fun s u => (1 - r s) * u + r s * H u
  have hr0 : ∀ s, 0 ≤ r s := Real.smoothTransition.nonneg
  have hr1 : ∀ s, r s ≤ 1 := Real.smoothTransition.le_one
  have hG : ∀ s, ∃ D : Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1, ∀ u, (D u : ℝ) = G s u :=
    fun s => exists_diffeomorph_Icc_of_le_sub (H := G s) (c := min c 1) (lt_min hc one_pos)
      ((contDiff_const.mul contDiff_id).add (contDiff_const.mul hH))
      (fun y z hyz => by
        have h2 := h y z hyz
        have h3 : min c 1 * (z - y) ≤ c * (z - y) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
        have h4 : min c 1 * (z - y) ≤ 1 * (z - y) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        show min c 1 * (z - y) ≤ ((1 - r s) * z + r s * H z) - ((1 - r s) * y + r s * H y)
        nlinarith [mul_le_mul_of_nonneg_left (h3.trans h2) (hr0 s),
          mul_le_mul_of_nonneg_left (h4.trans_eq (one_mul _))
            (show 0 ≤ 1 - r s by linarith [hr1 s])])
      (by show (1 - r s) * 0 + r s * H 0 = 0; rw [h0]; ring)
      (by show (1 - r s) * 1 + r s * H 1 = 1; rw [h1]; ring)
  choose D hD using hG
  have hD0 : ∀ u, D 0 u = u := fun u => Subtype.ext (by
    rw [hD]; show (1 - r 0) * (u : ℝ) + r 0 * H u = u
    rw [show r 0 = 0 from Real.smoothTransition.zero]; ring)
  have hD1 : ∀ u, (D 1 u : ℝ) = H u := fun u => by
    rw [hD]; show (1 - r 1) * (u : ℝ) + r 1 * H u = H u
    rw [show r 1 = 1 from Real.smoothTransition.one]; ring
  refine ⟨fun s => (Diffeomorph.refl I S ∞).prodCongr (D s), ?_, ?_, ?_, fun i => ?_,
    fun j => j.elim0⟩
  · have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × S × unitInterval => G p.1 (p.2.2 : ℝ) := by
      have hu : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
          fun p : ℝ × S × unitInterval => (p.2.2 : ℝ) :=
        contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_snd)
      have hGc : ContDiff ℝ ∞ fun q : ℝ × ℝ => G q.1 q.2 :=
        ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
          contDiff_snd).add
          ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hH.comp contDiff_snd))
      exact hGc.comp_contMDiff (g := fun q : ℝ × ℝ => G q.1 q.2) (contMDiff_fst.prodMk_space hu)
    refine (contMDiff_fst.comp contMDiff_snd).prodMk ?_
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    have he : (fun p : ℝ × S × unitInterval => (D p.1 p.2.2 : ℝ)) =
        fun p => G p.1 (p.2.2 : ℝ) := funext fun p => hD _ _
    constructor
    · refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
      show Continuous fun p : ℝ × S × unitInterval => (D p.1 p.2.2 : ℝ)
      rw [he]
      exact hsm.continuous
    · show ContMDiff _ _ ∞ fun p : ℝ × S × unitInterval => (D p.1 p.2.2 : ℝ)
      rw [he]
      exact hsm
  · ext p
    · rfl
    · exact congrArg Subtype.val (hD0 p.2)
  · rintro s ⟨i, b⟩
    refine Prod.ext rfl (Subtype.ext ?_)
    show (D s (if b then 1 else 0) : ℝ) = ((if b then 1 else 0 : unitInterval) : ℝ)
    rw [hD]
    cases b
    · show (1 - r s) * 0 + r s * H 0 = 0; rw [h0]; ring
    · show (1 - r s) * 1 + r s * H 1 = 1; rw [h1]; ring
  · have hz : ∀ v : unitInterval, H (((D 1).symm v : unitInterval) : ℝ) = v := fun v => by
      rw [← hD1, (D 1).apply_symm_apply]
    refine ⟨(D 1).symm, ?_, fun t => ?_⟩
    · refine (D 1).injective ?_
      exact ((D 1).apply_symm_apply _).trans (Subtype.ext ((hD1 _).trans h0).symm)
    · obtain ⟨e1, e2⟩ := hs i _ ((D 1).symm t).2.1 ((D 1).symm t).2.2
      rw [hz] at e1 e2
      refine Prod.ext e1 (Subtype.ext ?_)
      show ((δ.toStringLink.arc i t).2 : ℝ) = (D 1 (γ.toStringLink.arc i ((D 1).symm t)).2 : ℝ)
      rw [hD1, coe_toStringLink_arc_snd, coe_toStringLink_arc_snd]
      exact e2

/-- The link of a string link in vertical position is equivalent to the link of its stack with
the trivial string link above it. -/
theorem equivalent_stack_trivial_right (γ : VerticalStringLink I x) :
    γ.toStringLink.Equivalent
      (stack (1 / 2) one_half_pos one_half_lt_one γ (trivial x)).toStringLink := by
  obtain ⟨c, hc0, hc1, hc⟩ := γ.exists_level_top
  obtain ⟨H, hH, hrate, hlow, hhigh⟩ := exists_blend (f₀ := fun u => u / 2) (f₁ := fun u => u)
    (contDiff_id.div_const 2) contDiff_id (c := 1 / 2) (fun x y hxy => by linarith)
    (fun x y hxy => by linarith) hc1 (fun z hz => by linarith [hz.1])
  refine equivalent_of_levelChange one_half_pos hH hrate
    (by rw [hlow 0 hc0.le]; norm_num) (hhigh 1 le_rfl) fun i u h0 h1 => ?_
  rw [stack_trivial_right, rescale_strand, rescale_height]
  obtain ⟨hv, hh⟩ := hc i u h0 h1
  rcases le_or_gt c u with hu | hu
  · obtain ⟨e1, e2⟩ := hv hu
    -- the squeezed strand is vertical there
    have hge : c ≤ (H u - 0) / (1 / 2) := by
      have := hrate c u hu
      rw [hlow c le_rfl] at this
      rw [le_div_iff₀ one_half_pos]
      linarith
    have hHu1 : H u ≤ 1 := by
      have := hrate u 1 h1
      rw [hhigh 1 le_rfl] at this
      linarith
    rcases le_or_gt ((H u - 0) / (1 / 2)) 1 with hle | hgt
    · obtain ⟨e3, e4⟩ := (hc i _ (hc0.le.trans hge) hle).1 hge
      rw [e3, e4, e1, e2]
      refine ⟨rfl, ?_⟩
      ring
    · rw [γ.strand_of_one_le i hgt.le, γ.height_of_one_le i hgt.le, e1, e2]
      refine ⟨rfl, ?_⟩
      ring
  · have hHu : H u = u / 2 := hlow u hu.le
    have e : (H u - 0) / (1 / 2) = u := by rw [hHu]; ring
    rw [e]
    refine ⟨rfl, ?_⟩
    rcases hh with hh | ⟨-, -, hcu⟩
    · rw [hlow _ hh]; ring
    · exact absurd hcu (not_le.2 hu)

/-- The link of a string link in vertical position is equivalent to the link of its stack with
the trivial string link below it. -/
theorem equivalent_stack_trivial_left (γ : VerticalStringLink I x) :
    γ.toStringLink.Equivalent
      (stack (1 / 2) one_half_pos one_half_lt_one (trivial x) γ).toStringLink := by
  obtain ⟨c, hc0, hc1, hc⟩ := γ.exists_level_bottom
  obtain ⟨H, hH, hrate, hlow, hhigh⟩ := exists_blend (f₀ := fun u => u)
    (f₁ := fun u => 1 / 2 + u / 2) contDiff_id (contDiff_const.add (contDiff_id.div_const 2))
    (c := 1 / 2) (fun x y hxy => by linarith) (fun x y hxy => by linarith) hc0
    (fun z hz => by linarith [hz.2])
  refine equivalent_of_levelChange one_half_pos hH hrate (hlow 0 le_rfl)
    (by rw [hhigh 1 hc1.le]; norm_num) fun i u h0 h1 => ?_
  rw [stack_trivial_left, rescale_strand, rescale_height]
  obtain ⟨hv, hh⟩ := hc i u h0 h1
  rcases le_or_gt u c with hu | hu
  · obtain ⟨e1, e2⟩ := hv hu
    have hle : (H u - 1 / 2) / (1 - 1 / 2) ≤ c := by
      have := hrate u c hu
      rw [hhigh c le_rfl] at this
      rw [div_le_iff₀ (by norm_num)]
      linarith
    rcases le_or_gt 0 ((H u - 1 / 2) / (1 - 1 / 2)) with hge | hlt
    · obtain ⟨e3, e4⟩ := (hc i _ hge (hle.trans hc1.le)).1 hle
      rw [e3, e4, e1, e2]
      refine ⟨rfl, ?_⟩
      ring
    · rw [γ.strand_of_nonpos i hlt.le, γ.height_of_nonpos i hlt.le, e1, e2]
      refine ⟨rfl, ?_⟩
      ring
  · have hHu : H u = 1 / 2 + u / 2 := hhigh u hu.le
    have e : (H u - 1 / 2) / (1 - 1 / 2) = u := by rw [hHu]; ring
    rw [e]
    refine ⟨rfl, ?_⟩
    rcases hh with hh | ⟨-, -, hcu⟩
    · rw [hhigh _ hh]; ring
    · exact absurd hcu (not_le.2 hu)

/-- **The two bracketings of a stack of three.**  The links of the two stacks of three string
links in vertical position are equivalent: a change of levels doubles the lowest quarter, shifts
the second one and halves the upper half, away from the vertical collars of the first two. -/
theorem equivalent_stack_assoc (γ γ' γ'' : VerticalStringLink I x) :
    (stack (1 / 2) one_half_pos one_half_lt_one (stack (1 / 2) one_half_pos one_half_lt_one γ γ')
        γ'').toStringLink.Equivalent
      (stack (1 / 2) one_half_pos one_half_lt_one γ
        (stack (1 / 2) one_half_pos one_half_lt_one γ' γ'')).toStringLink := by
  obtain ⟨c, hc0, hc1, hc⟩ := γ.exists_level_top
  obtain ⟨c', hc0', hc1', hc'⟩ := γ'.exists_level_top
  obtain ⟨f, hf, hfr, hflow, hfhigh⟩ := exists_blend (f₀ := fun u => 2 * u)
    (f₁ := fun u => u + 1 / 4) (contDiff_const.mul contDiff_id) (contDiff_id.add contDiff_const)
    (c := 1 / 2) (fun y z h => by linarith) (fun y z h => by linarith)
    (show c / 4 < 1 / 4 by linarith) (fun z hz => by linarith [hz.2])
  obtain ⟨H, hH, hr, hlow, hhigh⟩ := exists_blend (f₀ := f) (f₁ := fun u => (u + 1) / 2) hf
    ((contDiff_id.add contDiff_const).div_const 2) hfr (fun y z h => by linarith)
    (show 1 / 4 + c' / 4 < 1 / 2 by linarith)
    (fun z hz => by rw [hfhigh z (by linarith [hz.1])]; linarith [hz.2])
  have hmono : StrictMono H := fun y z h => by linarith [hr y z h.le]
  have H1 : ∀ v, v ≤ c / 4 → H v = 2 * v := fun v hv => by
    rw [hlow v (by linarith), hflow v hv]
  have H2 : ∀ v, 1 / 4 ≤ v → v ≤ 1 / 4 + c' / 4 → H v = v + 1 / 4 := fun v hv hv' => by
    rw [hlow v hv', hfhigh v hv]
  refine equivalent_of_levelChange one_half_pos hH hr (by rw [H1 0 (by linarith)]; ring)
    (by rw [hhigh 1 (by norm_num)]; norm_num) fun i u h0 h1 => ?_
  have q1 : H (1 / 4) = 1 / 2 := by rw [H2 _ le_rfl (by linarith)]; norm_num
  have q2 : H (1 / 2) = 3 / 4 := by rw [hhigh _ le_rfl]; norm_num
  simp only [stack_strand, stack_height, rescale_strand, rescale_height]
  have d1 : ∀ y : ℝ, (y - 1 / 2) / (1 - 1 / 2) = 2 * y - 1 := fun y => by ring
  have d2 : ∀ y : ℝ, (y - 0) / (1 / 2) = 2 * y := fun y => by ring
  simp only [d1, d2]
  rcases le_or_gt u (1 / 4) with hu | hu
  · -- the lowest quarter
    have hHu : H u ≤ 1 / 2 := q1 ▸ hmono.monotone hu
    simp only [if_pos (by linarith : u ≤ 1 / 2), if_pos (by linarith : 2 * u ≤ 1 / 2),
      if_pos hHu]
    rcases le_or_gt u (c / 4) with hA | hA
    · have e : 2 * H u = 2 * (2 * u) := by rw [H1 u hA]
      rw [e]
      refine ⟨rfl, ?_⟩
      have hle : γ.height i (2 * (2 * u)) ≤ c := by
        rcases (hc i (2 * (2 * u)) (by linarith) (by linarith)).2 with
          h | ⟨-, h, -⟩
        · exact h
        · rw [h]; linarith
      rw [H1 _ (by linarith)]; ring
    · have hlo : 2 * (c / 4) ≤ H u := by
        rw [← H1 _ le_rfl]; exact hmono.monotone hA.le
      obtain ⟨e1, e2⟩ := (hc i (2 * H u) (by linarith) (by linarith)).1 (by linarith)
      obtain ⟨e3, e4⟩ := (hc i (2 * (2 * u)) (by linarith) (by linarith)).1
        (by linarith)
      rw [e1, e2, e3, e4]
      refine ⟨rfl, ?_⟩
      ring_nf
  rcases le_or_gt u (1 / 2) with hu2 | hu2
  · -- the second quarter
    have hlo : 1 / 2 < H u := q1 ▸ hmono hu
    have hhi : H u ≤ 3 / 4 := q2 ▸ hmono.monotone hu2
    simp only [if_pos hu2, if_neg (by linarith : ¬ 2 * u ≤ 1 / 2), if_neg (not_le.2 hlo),
      if_pos (by linarith : 2 * H u - 1 ≤ 1 / 2)]
    rcases le_or_gt u (1 / 4 + c' / 4) with hC | hC
    · have e : 2 * (2 * H u - 1) =
          (2 * (2 * u) - 1) := by rw [H2 u hu.le hC]; ring
      rw [e]
      refine ⟨rfl, ?_⟩
      have hw0 : 0 ≤ (2 * (2 * u) - 1) := by linarith
      have hw1 : (2 * (2 * u) - 1) ≤ 1 := by linarith
      have hge := (γ'.height_mem_Icc i ⟨hw0, hw1⟩).1
      have hle : γ'.height i (2 * (2 * u) - 1) ≤ c' := by
        rcases (hc' i (2 * (2 * u) - 1) hw0 hw1).2 with h | ⟨-, h, -⟩
        · exact h
        · rw [h]; linarith
      rw [H2 _ (by linarith) (by linarith)]; ring
    · have hCu : 1 / 2 + c' / 4 ≤ H u := by
        have := hmono.monotone hC.le
        rw [H2 _ (by linarith) le_rfl] at this
        linarith
      obtain ⟨e1, e2⟩ := (hc' i (2 * (2 * H u - 1)) (by linarith)
        (by linarith)).1 (by linarith)
      obtain ⟨e3, e4⟩ := (hc' i (2 * (2 * u) - 1) (by linarith)
        (by linarith)).1 (by linarith)
      rw [e1, e2, e3, e4]
      refine ⟨rfl, ?_⟩
      ring_nf
  · -- the upper half
    have hHu : H u = (u + 1) / 2 := hhigh u hu2.le
    simp only [if_neg (not_le.2 hu2), if_neg (by linarith : ¬ H u ≤ 1 / 2),
      if_neg (by linarith : ¬ 2 * H u - 1 ≤ 1 / 2)]
    have e : 2 * (2 * H u - 1) - 1 = (2 * u - 1) := by
      rw [hHu]; ring
    rw [e]
    refine ⟨rfl, ?_⟩
    have hge := (γ''.height_mem_Icc i (t := (2 * u - 1))
      ⟨by linarith, by linarith⟩).1
    rw [hhigh _ (by linarith)]; ring

end VerticalStringLink

end Clasper
