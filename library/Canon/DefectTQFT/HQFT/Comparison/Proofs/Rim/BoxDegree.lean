/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.PathClasses
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Points

/-!
# Degrees of paths in a box

A box in a space runs through a subspace but for a strip in the plane through its middle.  Paths in
a star convex piece of the box have the same degree when they have the same ends, so the ways over
and under a slit differ by the meridian.

## Main definitions

* `FurtherProofs.HQFTComparison.upperBox`: the upper half of a box.
* `FurtherProofs.HQFTComparison.sidedBox`: a box without one half of the plane.

## Main results

* `FurtherProofs.HQFTComparison.deg_eq_of_mem_box`: paths in a star convex piece.
* `FurtherProofs.HQFTComparison.deg_over_slit`: the ways over and under a slit.
-/

open Set FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT (PathDegree)
open scoped unitInterval

universe w'

noncomputable section

namespace FurtherProofs.HQFTComparison

theorem convex_box : Convex ℝ box :=
  (convex_Icc (0 : ℝ) 1).prod ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1))

/-- The upper half of a box. -/
def upperBox : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ box ∧ 0 < p.2.2}

theorem convex_upperBox : Convex ℝ upperBox :=
  convex_box.inter (convex_halfSpace_gt (f := fun p : ℝ × ℝ × ℝ => p.2.2)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)

theorem starConvex_upperBox : StarConvex ℝ ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) upperBox :=
  convex_upperBox.starConvex ⟨⟨by norm_num, by norm_num, by norm_num⟩, one_pos⟩

theorem boxMix_mem_upperBox {p q : ℝ × ℝ × ℝ} (hp : p ∈ upperBox) (hq : q ∈ upperBox) (s : I) :
    boxMix p q s ∈ upperBox :=
  convex_upperBox hp hq (by linarith [s.2.2]) s.2.1 (by ring)

/-- A box without one half of the plane through its middle: there it keeps the places on the right
or on the left at the levels `T`. -/
def sidedBox (T : Set ℝ) (right : Bool) : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ box ∧ (p.2.2 ≠ 0 ∨ (bif right then 1 / 2 < p.1 else p.1 < 1 / 2) ∧ p.2.1 ∈ T)}

theorem starConvex_sidedBox {T : Set ℝ} (hT : StarConvex ℝ (1 / 2) T) (h : 1 / 2 ∈ T)
    (right : Bool) : StarConvex ℝ ((bif right then 1 else 0 : ℝ), (1 / 2 : ℝ), (0 : ℝ))
      (sidedBox T right) := by
  rintro p ⟨hp, hc⟩ a b ha hb hab
  refine ⟨convex_box ⟨by cases right <;> norm_num, by norm_num, by norm_num⟩ hp ha hb hab, ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero,
    zero_add]
  rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero] at hab
    subst hab
    exact .inr ⟨by cases right <;> norm_num, by simpa using h⟩
  rcases hc with hz | ⟨hs, ht⟩
  · exact .inl (mul_ne_zero hb.ne' hz)
  · refine .inr ⟨?_, hT ht ha hb.le hab⟩
    cases right <;> simp only [cond_true, cond_false] at hs ⊢ <;>
      nlinarith [mul_lt_mul_of_pos_left hs hb]

theorem upperBox_subset_sidedBox (T : Set ℝ) (right : Bool) : upperBox ⊆ sidedBox T right :=
  fun _ h => ⟨h.1, .inl h.2.ne'⟩

/-- The way up from the right end of a slit. -/
theorem boxMix_mem_sidedBox {T : Set ℝ} {t z z' : ℝ} (ht : t ∈ T) (ht' : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) (hz' : z' ∈ Icc (-1 : ℝ) 1) (s : I) :
    boxMix (1, t, z) (1, t, z') s ∈ sidedBox T true := by
  refine ⟨boxMix_mem ⟨by norm_num, ht', hz⟩ ⟨by norm_num, ht', hz'⟩ s, .inr ?_⟩
  simp only [boxMix, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    ← add_mul, sub_add_cancel, one_mul, cond_true]
  exact ⟨by norm_num, ht⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] {A : Set M} {G : Type w'} [Group G]
  (ν : PathDegree A G) {e : ℝ × ℝ × ℝ → M} (he : ContinuousOn e box) (hi : InjOn e box)

include he hi

/-- **Paths in a star convex piece of a box with the same ends have one degree.** -/
theorem deg_eq_of_mem_box {S : Set (ℝ × ℝ × ℝ)} {z₀ : ℝ × ℝ × ℝ} (hS : StarConvex ℝ z₀ S)
    (hbox : S ⊆ box) (hoff : ∀ p ∈ S, e p ∈ A) {u v u' v' : A} (p : Path u v) (q : Path u' v')
    (hu : u = u') (hv : v = v') (hp : ∀ t, (p t : M) ∈ e '' S) (hq : ∀ t, (q t : M) ∈ e '' S) :
    ν.deg p = ν.deg q := by
  subst hu hv
  have : ContractibleSpace S := hS.contractibleSpace ⟨_, (hp 0).choose_spec.1⟩
  have hcb : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have : CompactSpace box := isCompact_iff_compactSpace.1 hcb
  have hemb : Topology.IsEmbedding fun p : box => e p :=
    (he.domRestrict.isClosedEmbedding fun a b h => Subtype.ext (hi a.2 b.2 h)).isEmbedding
  let f : C(S, A) := ⟨fun y => ⟨e y, hoff _ y.2⟩, ((he.mono hbox).domRestrict).subtype_mk _⟩
  have lift : ∀ {a b : A} (r : Path a b), (∀ t, (r t : M) ∈ e '' S) →
      ∃ g : C(I, S), ∀ t, f (g t) = r t := fun {a b} r hr => by
    choose g hg using hr
    refine ⟨⟨fun t => ⟨g t, (hg t).1⟩, Continuous.subtype_mk ?_ _⟩, fun t =>
      Subtype.ext (hg t).2⟩
    have : Continuous fun t => (⟨g t, hbox (hg t).1⟩ : box) := by
      rw [hemb.continuous_iff]
      exact (continuous_subtype_val.comp r.continuous).congr fun t => (hg t).2.symm
    exact continuous_subtype_val.comp this
  obtain ⟨g, hg⟩ := lift p hp
  obtain ⟨g', hg'⟩ := lift q hq
  have key : ∀ (g : C(I, S)) (r : Path u v), (∀ t, f (g t) = r t) →
      ν.deg r = (potential ν f (g 0) (g 0))⁻¹ * potential ν f (g 0) (g 1) := fun g r h =>
    deg_eq_potential ν f (g 0) r ⟨g, rfl, rfl⟩ fun t => (h t).symm
  have inj : Function.Injective f := fun a b h =>
    Subtype.ext (hi (hbox a.2) (hbox b.2) (congrArg Subtype.val h))
  have e₀ : g 0 = g' 0 := inj ((hg 0).trans ((p.source.trans q.source.symm).trans (hg' 0).symm))
  have e₁ : g 1 = g' 1 := inj ((hg 1).trans ((p.target.trans q.target.symm).trans (hg' 1).symm))
  rw [key g p hg, key g' q hg', e₀, e₁]

/-- **Over a slit and back under it is the meridian**, seen from the left end. -/
theorem deg_over_slit {T : Set ℝ} (hT : StarConvex ℝ (1 / 2) T) (h : 1 / 2 ∈ T)
    (hoff : ∀ right, ∀ p ∈ sidedBox T right, e p ∈ A) {u v m : A} (q q' : Path u v)
    (hq : ∀ t, (q t : M) ∈ e '' sidedBox T false) (hq' : ∀ t, (q' t : M) ∈ e '' sidedBox T true)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ box) (hy₀ : y.2.2 < 0) (hv : (v : M) = e y) (c : Path u m)
    (hc : ∀ t, (c t : M) ∈ e '' upperBox) (l : Path m m)
    (hl : ∀ s : I, (l s : M) = e (meridianLoop s)) :
    ν.deg q = ν.deg c * ν.deg l * (ν.deg c)⁻¹ * ν.deg q' := by
  have mB : ((1 / 2 : ℝ), (1 / 2 : ℝ), (-1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have wide : ∀ right, ∀ p ∈ box, p.2.2 ≠ 0 → p ∈ sidedBox T right := fun _ p hp hz => ⟨hp, .inl hz⟩
  have hmer : ∀ s ∈ Icc (0 : ℝ) 1, ∀ right,
      (bif right then 1 / 2 ≤ s else s ≤ 1 / 2) → meridianLoop s ∈ sidedBox T right := by
    intro s hs right h'
    have h₁ := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    have h₂ := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * s))
    have h₃ := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * s))
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    any_goals simp only [meridianLoop]; linarith
    rcases eq_or_ne (Real.cos (2 * Real.pi * s)) 0 with hc | hc
    · refine .inr ⟨?_, h⟩
      cases right <;> simp only [cond_true, cond_false, meridianLoop] at h' ⊢
      · have : 0 ≤ Real.sin (2 * Real.pi * s) := Real.sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith [hs.1, Real.pi_pos]) (by nlinarith [Real.pi_pos])
        nlinarith
      · have : Real.sin (2 * Real.pi * s) ≤ 0 := by
          rw [← Real.sin_sub_two_pi]
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos, hs.2])
            (by nlinarith [Real.pi_pos])
        nlinarith
    · exact .inl hc
  -- the two halves of the loop
  let half : Fin 2 → I → I := fun i t => ⟨((i : ℕ) + t) / 2,
    by fin_cases i <;> simp <;> linarith [t.2.1],
    by fin_cases i <;> simp <;> linarith [t.2.2]⟩
  let bot : A := ⟨e (1 / 2, 1 / 2, -1), hoff true _ (wide _ _ mB (by norm_num))⟩
  have hlhalf : l (half 0 1) = bot := Subtype.ext <| by
    rw [hl]
    rw [show ((half 0 1 : I) : ℝ) = 1 / 2 by simp [half], meridianLoop,
      show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi]
    norm_num [bot]
  let L₁ : Path m bot := ⟨⟨fun t => l (half 0 t), by fun_prop⟩, by simp [half], hlhalf⟩
  let L₂ : Path bot m := ⟨⟨fun t => l (half 1 t), by fun_prop⟩,
    (congrArg l (Subtype.ext (by norm_num [half]))).trans hlhalf,
    (congrArg l (Subtype.ext (by norm_num [half]))).trans l.target⟩
  have hL : ν.deg l = ν.deg L₁ * ν.deg L₂ := by
    rw [← ν.deg_trans]
    refine ν.deg_eq_of_apply_eq _ _ fun t => ?_
    rw [Path.trans_apply]
    split_ifs with h
    · exact congrArg l (Subtype.ext (by simp [half]))
    · exact congrArg l (Subtype.ext (by simp [half]))
  -- down from the right end
  have dn : ∀ t : I, boxMix y (1 / 2, 1 / 2, -1) t ∈ box ∧
      (boxMix y (1 / 2, 1 / 2, -1) t).2.2 ≠ 0 := fun t => by
    refine ⟨boxMix_mem hy mB t, ne_of_lt ?_⟩
    simp only [boxMix, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith [t.2.2]
  let down : Path v bot :=
    { toFun := fun t =>
        ⟨e (boxMix y (1 / 2, 1 / 2, -1) t), hoff true _ (wide _ _ (dn t).1 (dn t).2)⟩
      continuous_toFun := (he.comp_continuous (by unfold boxMix; fun_prop)
        fun t => (dn t).1).subtype_mk _
      source' := Subtype.ext (by simp [boxMix, hv])
      target' := Subtype.ext (by simp [boxMix, bot]) }
  have hdn : ∀ right t, (down t : M) ∈ e '' sidedBox T right := fun _ t =>
    ⟨_, wide _ _ (dn t).1 (dn t).2, rfl⟩
  have hup : ∀ right t, (c t : M) ∈ e '' sidedBox T right := fun _ t => by
    obtain ⟨p, hp, h⟩ := hc t
    exact ⟨p, wide _ p hp.1 hp.2.ne', h⟩
  have hL₁ : ∀ t, (L₁ t : M) ∈ e '' sidedBox T false := fun t =>
    ⟨_, hmer _ (half 0 t).2 false (by simp [half]; linarith [t.2.2]), (hl (half 0 t)).symm⟩
  have hL₂ : ∀ t, (L₂ t : M) ∈ e '' sidedBox T true := fun t =>
    ⟨_, hmer _ (half 1 t).2 true (by simp [half]; linarith [t.2.1]), (hl (half 1 t)).symm⟩
  have k₁ : ν.deg q * ν.deg down = ν.deg c * ν.deg L₁ := by
    rw [← ν.deg_trans, ← ν.deg_trans]
    refine deg_eq_of_mem_box ν he hi (starConvex_sidedBox hT h false) (fun _ h => h.1) (hoff false)
      _ _ rfl rfl (fun t => ?_) fun t => ?_ <;>
    rw [Path.trans_apply] <;> split_ifs
    exacts [hq _, hdn _ _, hup _ _, hL₁ _]
  have k₂ : ν.deg q' * ν.deg down * ν.deg L₂ = ν.deg c := by
    rw [← ν.deg_trans, ← ν.deg_trans]
    refine deg_eq_of_mem_box ν he hi (starConvex_sidedBox hT h true) (fun _ h => h.1) (hoff true)
      _ _ rfl rfl (fun t => ?_) (hup true)
    rw [Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply]
      split_ifs
      exacts [hq' _, hdn _ _]
    · exact hL₂ _
  calc ν.deg q = ν.deg q * ν.deg down * ν.deg L₂ * (ν.deg q' * ν.deg down * ν.deg L₂)⁻¹ *
        ν.deg q' := by group
    _ = _ := by rw [k₁, k₂, hL]; group

end FurtherProofs.HQFTComparison

end
