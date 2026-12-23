import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Operations

/-!
# Labelled tangles with one more string

A string on the right of a labelled tangle in the standard box changes nothing in its list of
slices.

## Main results

* `Checks.BoxTangle.IsExtension.isotopic`: isotopic tangles stay isotopic.
* `Checks.BoxTangle.HasWord.extension`: the list of slices.
-/

open Set Filter Topology PlanarAlgebra LabelledBoxTangle FurtherNotions.PlanarIsotopy
open ShadedPlanar (Slice)

noncomputable section

namespace Checks.BoxTangle

universe u

variable {L : ℕ → Type u} {k : ℕ} {T T₁ : LabelledBoxTangle L k}
  {T' T₁' : LabelledBoxTangle L (k + 1)} {w : List (PlanarAlgebraB.Slice L)} {ι : Type}
  {f : ι → Sigma L} {c : ι → ℂ ≃ₜ ℂ} {A : Set ℂ}

/-- The line on the right edge of the standard `k`-box. -/
def rightLine (k : ℕ) : Set ℂ := {z | z.re = k + 1 ∧ z.im ∈ Icc 0 1}

/-- The tangle with one more string consists of the parts of the given one and of this string. -/
theorem IsExtension.consistsOf_iff (h : ConsistsOf T f c A) :
    T.IsExtension T' ↔ ConsistsOf T' f c (A ∪ rightLine k) := by
  obtain ⟨rfl, τ, hτ⟩ := h
  have h1 : ∀ i i', T'.boxLabel i' = T.boxLabel (τ i) ∧ T.IsImageBox id (τ i) T' i' ↔
      IsBoxOf T' i' (f i) (c i) := fun i i' => IsBoxOf.isImageBox_iff (a := .refl ℂ) (hτ i)
  constructor
  · rintro ⟨h2, σ, h3⟩
    exact ⟨h2, τ.trans σ, fun i => (h1 i _).1 (h3 (τ i))⟩
  · rintro ⟨h2, σ, h3⟩
    refine ⟨h2, τ.symm.trans σ, fun i => ?_⟩
    obtain ⟨i, rfl⟩ := τ.surjective i
    rw [Equiv.trans_apply, τ.symm_apply_apply]
    exact (h1 i _).2 (h3 i)

/-- **Isotopic tangles with one more string are isotopic.** -/
theorem IsExtension.isotopic [IsEmpty (L 0)] (h : T.IsExtension T') (h₁ : T₁.IsExtension T₁')
    (hT : T.Isotopic T₁) : T'.Isotopic T₁' := by
  obtain ⟨Φ, hΦ, h1⟩ := (ConsistsOf.self T).exists_of_isotopic hT
  obtain ⟨φ, h2, h3⟩ := exists_eqOn_standardBox (hΦ.boundary 1)
  refine (((IsExtension.consistsOf_iff (.self T)).1 h).isHomeomorphic
    ((IsExtension.consistsOf_iff h1).1 h₁) (fun i => T.chart_diffeo i.1)
    (fun i => isOrientedDiffeo_trans (T.chart_diffeo i.1) (hΦ.diffeo 1)) (fun z hz => ?_) ?_
    fun i z hz => h2 (i.2 ⟨z, hz, rfl⟩)).isotopic
  · refine h3 z fun h4 => hz.2 ?_
    rw [mem_interior_standardBox] at h4 ⊢
    exact ⟨⟨h4.1.1, by push_cast; linarith [h4.1.2]⟩, h4.2⟩
  · rw [image_union, image_congr fun z hz => h2 hz.2]
    refine congrArg _ ((image_congr fun z hz => h3 z fun h4 => ?_).trans (image_id' _))
    exact (mem_interior_standardBox.1 h4).1.2.ne hz.1

/-- **Every list of slices has a drawing to which a string can be added on the right.** -/
theorem exists_isExtension (hw : PlanarAlgebraB.Valid false k w k) :
    ∃ (T : LabelledBoxTangle L k) (T' : LabelledBoxTangle L (k + 1)),
      HasWord T w ∧ HasWord T' w ∧ T.IsExtension T' := by
  obtain ⟨n, f, x, v, S, rfl, hd, hm, h, hl⟩ := exists_isStorey_middle hw
  set a : ℝ := ((k : ℝ) + 1) / 2 with ha
  have ha' : (((k + 1 : ℕ) : ℝ) + 1) / 2 = a + 1 / 2 := by
    push_cast
    ring
  have h1 := h.const_add (-1 / 2)
  have hre : ∀ z : ℂ, (((-1 / 2 : ℝ) : ℂ) + z).re = z.re - 1 / 2 := fun z => by
    rw [Complex.add_re, Complex.ofReal_re]
    ring
  have h2 : IsBeside 0 {(k : ℝ) / 2} ((fun z : ℂ => ((-1 / 2 : ℝ) : ℂ) + z) '' S) := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := (abs_lt.1 (h.abs_re_lt z hz)).2
    have h2 : (((-1 / 2 : ℝ) : ℂ) + z).re < k / 2 := by
      rw [hre]
      linarith
    refine ⟨h2.ne, ?_⟩
    rw [ncard_eq_zero ((finite_singleton _).subset fun x hx => hx.1)]
    exact eq_empty_of_forall_notMem fun x hx => (hx.1 ▸ hx.2).not_gt h2
  have h3 := h1.union_lines (r' := a + 1 / 2) (finite_singleton _)
    (by rw [abs_of_neg (by norm_num)]; linarith)
    (fun x hx => abs_lt.2 ⟨by rw [hx]; linarith [k.cast_nonneg (α := ℝ)], by rw [hx]; linarith⟩) h2
  have h4 : (fun x : ℝ => -1 / 2 + x) '' places k ∪ {(k : ℝ) / 2} = places (k + 1) := by
    ext x
    constructor
    · rintro (⟨_, ⟨j, hj, rfl⟩, rfl⟩ | rfl)
      · exact ⟨j, hj.trans (lt_add_one k), by push_cast; ring⟩
      · exact ⟨k, lt_add_one k, by push_cast; ring⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact .inl ⟨_, ⟨j, hj, rfl⟩, by push_cast; ring⟩
      · exact .inr (by rw [mem_singleton_iff]; push_cast; ring)
  have h5 : x.map (Slice.shift 0) = x := (List.map_congr_left fun g _ => by
    cases g <;> simp [Slice.shift, Slice.setPos, Slice.pos]).trans (List.map_id x)
  rw [h4, h5, ← ha'] at h3
  have key := h3.eventually_exists_hasWord (by norm_num) (by norm_num) (hw.add_right 1) hd hm
  obtain ⟨l, ⟨hl, hz, hT⟩, hT'⟩ := (hl.and key).exists
  choose c _ hc using fun i => exists_box (v i + a) hl (f i).1
  obtain ⟨T, hTw, hT⟩ := hT c hc
  obtain ⟨T', hTw', hT'⟩ := hT' c fun i z => by
    rw [hc, ha']
    push_cast
    ring
  refine ⟨T, T', hTw, hTw', (IsExtension.consistsOf_iff hT).2 ?_⟩
  convert hT' using 1
  -- the boxes do not meet the new string
  ext z
  have h6 : z - ((((k + 1 : ℕ) : ℝ) + 1) / 2 : ℝ) ∈
      (fun z : ℂ => ((-1 / 2 : ℝ) : ℂ) + z) '' S ∪ lines {(k : ℝ) / 2} ↔
        z - a ∈ S ∨ z.re = k + 1 := by
    have h7 : z - ((((k + 1 : ℕ) : ℝ) + 1) / 2 : ℝ) = ((-1 / 2 : ℝ) : ℂ) + (z - a) := by
      rw [ha']
      push_cast
      ring
    rw [mem_union, h7, (add_right_injective _).mem_set_image, lines, mem_ofPred_eq,
      mem_singleton_iff, hre]
    refine or_congr Iff.rfl ?_
    simp only [Complex.sub_re, Complex.ofReal_re, ha]
    constructor <;> intro <;> linarith
  constructor
  · rintro (⟨⟨h7, h8⟩, h9⟩ | ⟨h7, h8⟩)
    · exact ⟨⟨h6.2 (.inl h7), ⟨h8.1.1, h8.1.2.trans (by push_cast; linarith)⟩, h8.2⟩, h9⟩
    · refine ⟨⟨h6.2 (.inr h7), ⟨by rw [h7]; positivity, by rw [h7]; push_cast; linarith⟩, h8⟩, ?_⟩
      rintro i ⟨w, hw, rfl⟩
      have h9 := (abs_lt.1 (hz i w (interior_subset hw)).1).2
      rw [hc, add_right_comm, Complex.add_re, Complex.ofReal_re] at h7
      linarith
  · rintro ⟨⟨h7, h8⟩, h9⟩
    rcases h6.1 h7 with h7 | h7
    · have h10 := (abs_lt.1 (h.abs_re_lt _ h7)).2
      rw [Complex.sub_re, Complex.ofReal_re] at h10
      exact .inl ⟨⟨h7, ⟨h8.1.1, by linarith⟩, h8.2⟩, h9⟩
    · exact .inr ⟨h7, h8.2⟩

/-- **A tangle with one more string belongs to the same list of slices.** -/
theorem HasWord.extension [IsEmpty (L 0)] (h : HasWord T w) (hw : PlanarAlgebraB.Valid false k w k)
    (h' : T.IsExtension T') : HasWord T' w :=
  let ⟨_, _, h3, h4, h5⟩ := exists_isExtension hw
  h4.of_isotopic (IsExtension.isotopic h' h5 (h.isotopic h3 hw))

end Checks.BoxTangle

end
