/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.SurfaceInSpace
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.LoopBox
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.LoopComplement

/-!
# The loops in the standard handlebody as a ribbon graph

The standard handlebody of genus `g` has a graph with one coupon of size `g` and one loop at
every input.  Off it the handlebody is the product of its surface and a half-open interval.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.modelLoops`: the graph.

## Main results

* `FieldTheoryResults.SurgeryHQFT.mem_support_modelLoops_iff`: read in space the graph is the support of
  the loops.
* `FieldTheoryResults.SurgeryHQFT.exists_modelLoops_retraction`: its complement is a collar of the surface.
-/

open Set Function Manifold SkeinStructure.GraphBasis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {g : ℕ} (hg : 0 < g)

include hg in
/-- The coupon is positive in radius and over the flat part. -/
theorem couponBox_flat {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < loopScale g (0 + (4 * (g : ℝ) - 1) * u) ∧
      planePoint ((loopScale g (0 + (4 * (g : ℝ) - 1) * u) : ℂ) *
        Complex.exp (((3 * Real.pi / 4 + Real.pi / 2 * t : ℝ) : ℂ) * Complex.I)) ∈ Model.flat g := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨hu₀, hu₁⟩ := hu
  obtain ⟨h₀, h₁⟩ := loopScale_mem hg (v := 0 + (4 * (g : ℝ) - 1) * u)
    ⟨by nlinarith, by nlinarith⟩
  have hpos : 0 < loopScale g (0 + (4 * (g : ℝ) - 1) * u) := by
    simp only [innerRadius] at h₀; linarith
  have hn : ‖(loopScale g (0 + (4 * (g : ℝ) - 1) * u) : ℂ) *
      Complex.exp (((3 * Real.pi / 4 + Real.pi / 2 * t : ℝ) : ℂ) * Complex.I)‖ =
      loopScale g (0 + (4 * (g : ℝ) - 1) * u) := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
  refine ⟨hpos, planePoint_mem_flat_of_re_nonpos ?_ ?_ ?_⟩
  · rw [re_polar]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.cos_nonpos_of_pi_div_two_le_of_le
      (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2]))
  · rw [hn]; simp only [innerRadius] at h₀; linarith
  · rw [hn]; linarith

/-- The scale over the places of an arc is near the radius of its loop. -/
theorem loopScale_arc {i : ℕ} (hi : i < g) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    loopScale g (4 * (i : ℝ) + 1 + 1 * u) = loopRadius i + (u - 1 / 2) / 20 := by
  rw [loopScale_place hi (by linarith [hu.1]) (by linarith [hu.2]), loopRadius]
  ring

/-- An arc is positive in radius and over the flat part. -/
theorem arcBox_flat {i : ℕ} (hi : i < g) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    0 < loopScale g (4 * (i : ℝ) + 1 + 1 * u) ∧
      planePoint ((loopScale g (4 * (i : ℝ) + 1 + 1 * u) : ℂ) *
        Complex.exp ((θ : ℂ) * Complex.I)) ∈ Model.flat g := by
  rw [loopScale_arc hi hu]
  have hpos : 0 < loopRadius i + (u - 1 / 2) / 20 := by
    simp only [loopRadius]
    linarith [hu.1, Nat.cast_nonneg (α := ℝ) i]
  refine ⟨hpos, planePoint_mem_flat_of_near hi ?_⟩
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hpos.le, add_sub_cancel_left, abs_le]
  constructor <;> linarith [hu.1, hu.2]

/-- The coupon in space. -/
def couponSpace (g : ℕ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  loopBox g 0 (4 * (g : ℝ) - 1) (3 * Real.pi / 4) (Real.pi / 2)

/-- The arc at the input `i` in space. -/
def arcSpace (g i : ℕ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  loopBox g (4 * (i : ℝ) + 1) 1 (-(3 * Real.pi / 4)) (3 * Real.pi / 2)

/-- A point of a box over the flat part below the sheets is in the handlebody. -/
theorem loopBox_mem_openSolid {a b c d : ℝ} {q : ℝ × ℝ × ℝ} (hz : q.2.2 ∈ Icc (-1 : ℝ) 1)
    (hf : planePoint ((loopScale g (a + b * q.1) : ℂ) *
      Complex.exp (((c + d * q.2.1 : ℝ) : ℂ) * Complex.I)) ∈ Model.flat g) :
    loopBox g a b c d q ∈ Model.openSolid g := by
  refine mem_openSolid_of_flat ?_ ?_
  · rw [← planePoint_planeCoord ((loopBox g a b c d q).1, (loopBox g a b c d q).2.1),
      planeCoord_loopBox]
    exact hf
  · have hH := sheetHeight_pos g
    show |sheetHeight g / 2 * q.2.2| < sheetHeight g
    rw [abs_mul, abs_of_pos (half_pos hH)]
    nlinarith [abs_le.2 ⟨hz.1, hz.2⟩]

include hg in
/-- The coupon in space is inside. -/
theorem couponSpace_mem {q : ℝ × ℝ × ℝ} (hq : q ∈ box) : couponSpace g q ∈ Model.openSolid g :=
  loopBox_mem_openSolid hq.2.2 (couponBox_flat hg hq.1 hq.2.1).2

/-- An arc in space is inside. -/
theorem arcSpace_mem {i : ℕ} (hi : i < g) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) :
    arcSpace g i q ∈ Model.openSolid g :=
  loopBox_mem_openSolid hq.2.2 (arcBox_flat hi hq.1 _).2

/-- The place of a port on the coupon. -/
theorem couponPlace (g i : ℕ) (hg : 0 < g) (s : ℝ) :
    0 + (4 * (g : ℝ) - 1) * portPlace g i s = 4 * (i : ℝ) + 1 + 1 * s := by
  have : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rw [portPlace, mul_div_cancel₀ _ (by linarith)]
  ring

/-- An arc and the coupon of one box meet only at the two ends of the arc. -/
theorem arc_coupon_space {i : ℕ} (hi : i < g) {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : arcSpace g i p = couponSpace g q) : p.2.1 = 1 ∨ p.2.1 = 0 := by
  have hg : 0 < g := (Nat.zero_le i).trans_lt hi
  obtain ⟨-, -, m, hm⟩ :=
    (loopBox_eq_iff (arcBox_flat hi hp.1 0).1 (couponBox_flat hg hq.1 hq.2.1).1).1 h
  obtain ⟨-, ⟨hp₀, hp₁⟩, -⟩ := hp
  obtain ⟨-, ⟨hq₀, hq₁⟩, -⟩ := hq
  have hpi := Real.pi_pos
  have hlt : (m : ℝ) < 1 := by nlinarith
  have hgt : (-2 : ℝ) < m := by nlinarith
  have hlt' : m < 1 := by exact_mod_cast hlt
  have hgt' : -2 < m := by exact_mod_cast hgt
  rcases (show m = 0 ∨ m = -1 by omega) with rfl | rfl
  · refine Or.inl (le_antisymm hp₁ ?_)
    push_cast at hm
    nlinarith
  · refine Or.inr (le_antisymm ?_ hp₀)
    push_cast at hm
    nlinarith

variable (p₀ : (Model.surface g).carrier)

/-- **The loops in the handlebody**: one coupon of size `g` with a loop at every input. -/
def modelLoops : RibbonGraph (modelBare g p₀).toCobordism where
  coupons := 1
  size _ := g
  size_pos _ := hg
  perm := 1
  coupon _ := Model.ofSpace g ∘ couponSpace g
  arc a := Model.ofSpace g ∘ arcSpace g a.2
  isBoxEmbedding_coupon _ := isBoxEmbedding_ofSpace_loopBox p₀
    (by have : (1 : ℝ) ≤ g := Nat.one_le_cast.2 hg
        linarith)
    (by positivity) (by linarith [Real.pi_pos]) fun _ hu _ ht => couponBox_flat hg hu ht
  isBoxEmbedding_arc a := isBoxEmbedding_ofSpace_loopBox p₀ one_pos (by positivity)
    (by linarith [Real.pi_pos]) fun _ hu _ _ => arcBox_flat a.2.2 hu _
  arc_start a := ⟨1, one_pos, fun s hs z hz t _ => by
    show Model.ofSpace g (arcSpace g a.2 (s, 1 + t, z)) =
      Model.ofSpace g (couponSpace g (portPlace g a.2 s, 3 * t, z))
    rw [arcSpace, couponSpace, loopBox, loopBox]
    simp only [couponPlace g a.2 hg s]
    rw [show -(3 * Real.pi / 4) + 3 * Real.pi / 2 * (1 + t) =
      3 * Real.pi / 4 + Real.pi / 2 * (3 * t) by ring]⟩
  arc_end a := ⟨1, one_pos, fun s hs z hz t _ => by
    show Model.ofSpace g (arcSpace g a.2 (s, t, z)) =
      Model.ofSpace g (couponSpace g (portPlace g a.2 s, 1 + 3 * t, z))
    rw [arcSpace, couponSpace, loopBox, loopBox]
    simp only [couponPlace g a.2 hg s]
    rw [show 3 * Real.pi / 4 + Real.pi / 2 * (1 + 3 * t) =
      -(3 * Real.pi / 4) + 3 * Real.pi / 2 * t + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]⟩
  coupon_disjoint c c' h := absurd (Subsingleton.elim c c') h
  arc_disjoint := by
    rintro ⟨c, i⟩ ⟨c', j⟩ hne
    rw [disjoint_left]
    rintro w ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    have he' := congrArg (Model.toSpace g) he
    change Model.toSpace g (Model.ofSpace g (arcSpace g j q)) =
      Model.toSpace g (Model.ofSpace g (arcSpace g i p)) at he'
    rw [Model.toSpace_ofSpace g (Model.openSolid_subset_solid g (arcSpace_mem j.2 hq)),
      Model.toSpace_ofSpace g (Model.openSolid_subset_solid g (arcSpace_mem i.2 hp))] at he'
    obtain ⟨e, -⟩ := (loopBox_eq_iff (arcBox_flat j.2 hq.1 0).1 (arcBox_flat i.2 hp.1 0).1).1 he'
    apply hne
    obtain rfl : c = c' := Subsingleton.elim (α := Fin 1) c c'
    have hij : (i : ℕ) = j := by
      obtain ⟨h₁, h₁'⟩ := hp.1
      obtain ⟨h₂, h₂'⟩ := hq.1
      have hlt : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) + 1 := by linarith
      have hgt : ((j : ℕ) : ℝ) < ((i : ℕ) : ℝ) + 1 := by linarith
      have hlt' : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast hlt
      have hgt' : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast hgt
      omega
    rw [Fin.ext hij]
  arc_coupon a c p hp q hq h := by
    have he' := congrArg (Model.toSpace g) h
    change Model.toSpace g (Model.ofSpace g (arcSpace g a.2 p)) =
      Model.toSpace g (Model.ofSpace g (couponSpace g q)) at he'
    rw [Model.toSpace_ofSpace g (Model.openSolid_subset_solid g (arcSpace_mem a.2.2 hp)),
      Model.toSpace_ofSpace g (Model.openSolid_subset_solid g (couponSpace_mem hg hq))] at he'
    exact (arc_coupon_space a.2.2 hp hq he').imp (fun h => ⟨h, Subsingleton.elim (α := Fin 1) _ _⟩)
      fun h => ⟨h, Subsingleton.elim (α := Fin 1) _ _⟩

/-- The point of a box with zero height is on the middle plane, with polar coordinates. -/
theorem loopBox_zero_eq {a b c d u t : ℝ} :
    loopBox g a b c d (u, t, 0) =
      ((polarPoint (loopScale g (a + b * u)) (c + d * t)).1,
        (polarPoint (loopScale g (a + b * u)) (c + d * t)).2, 0) := by
  simp [loopBox, polarPoint, planePoint, Complex.exp_re, Complex.exp_im]

include hg in
/-- The square of the coupon is the sector. -/
theorem exists_couponSpace_eq {r φ : ℝ} (hr : r ∈ Icc innerRadius (outerRadius g))
    (hφ : φ ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4)) :
    ∃ q ∈ (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} : Set (ℝ × ℝ × ℝ)),
      couponSpace g q = ((polarPoint r φ).1, (polarPoint r φ).2, 0) := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨v, ⟨hv₀, hv₁⟩, hv⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 4 * g - 1 by linarith)
    (contDiff_loopScale g).continuous.continuousOn
    (show r ∈ Icc (loopScale g 0) (loopScale g (4 * g - 1)) by
      rwa [loopScale_zero hg, loopScale_end hg])
  have hpi := Real.pi_pos
  refine ⟨(v / (4 * (g : ℝ) - 1), (φ - 3 * Real.pi / 4) / (Real.pi / 2), 0),
    ⟨⟨div_nonneg hv₀ (by linarith), (div_le_one (by linarith)).2 hv₁⟩,
      ⟨div_nonneg (by linarith [hφ.1]) (by positivity),
        (div_le_one (by positivity)).2 (by linarith [hφ.2])⟩, rfl⟩, ?_⟩
  rw [couponSpace, loopBox_zero_eq, zero_add, mul_div_cancel₀ _ (by linarith), hv,
    mul_div_cancel₀ _ (by positivity), add_sub_cancel]

/-- Points inside are read in space where they are. -/
theorem toSpace_comp_ofSpace {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ × ℝ}
    (h : f q ∈ Model.openSolid g) : Model.toSpace g ((Model.ofSpace g ∘ f) q) = f q :=
  Model.toSpace_ofSpace g (Model.openSolid_subset_solid g h)

/-- **Read in space the graph is the support of the loops.** -/
theorem mem_support_modelLoops_iff (w : (Model.bordism g).carrier) :
    w ∈ (modelLoops hg p₀).support ↔ Model.toSpace g w ∈ loopSupport g := by
  have hbox : ∀ {u t : ℝ}, u ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → (u, t, (0 : ℝ)) ∈ box :=
    fun hu ht => ⟨hu, ht, by norm_num⟩
  have hpi := Real.pi_pos
  constructor
  · rintro (h | h) <;> obtain ⟨c, hc⟩ := mem_iUnion.1 h
    · obtain ⟨⟨u, t, z⟩, ⟨hu, ht, rfl : z = 0⟩, rfl⟩ := hc
      show Model.toSpace g (Model.ofSpace g (couponSpace g (u, t, 0))) ∈ loopSupport g
      rw [Model.toSpace_ofSpace g
        (Model.openSolid_subset_solid g (couponSpace_mem hg (hbox hu ht))), couponSpace,
        loopBox_zero_eq]
      have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
      have hpos := (couponBox_flat hg hu ht).1
      refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
      · rw [norm_planeCoord_polarPoint hpos.le]
        exact loopScale_mem hg ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      · rw [planeCoord_polarPoint,
          show -((loopScale g (0 + (4 * (g : ℝ) - 1) * u) : ℂ) * Complex.exp
              (((3 * Real.pi / 4 + Real.pi / 2 * t : ℝ) : ℂ) * Complex.I)) =
            (loopScale g (0 + (4 * (g : ℝ) - 1) * u) : ℂ) * Complex.exp
              (((-(Real.pi / 4) + Real.pi / 2 * t : ℝ) : ℂ) * Complex.I) by
            rw [show 3 * Real.pi / 4 + Real.pi / 2 * t =
              -(Real.pi / 4) + Real.pi / 2 * t + Real.pi by ring,
              Complex.ofReal_add (-(Real.pi / 4) + Real.pi / 2 * t),
              add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
            ring,
          arg_polar hpos ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, abs_le]
        exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    · obtain ⟨⟨u, t, z⟩, ⟨rfl : u = 1 / 2, ht, rfl : z = 0⟩, rfl⟩ := hc
      let i : Fin g := c.2
      have hu : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
      show Model.toSpace g (Model.ofSpace g (arcSpace g i (1 / 2, t, 0))) ∈ loopSupport g
      rw [Model.toSpace_ofSpace g
        (Model.openSolid_subset_solid g (arcSpace_mem i.2 (hbox hu ht))), arcSpace, loopBox_zero_eq]
      refine ⟨rfl, Or.inl ⟨i, i.2, ?_⟩⟩
      rw [norm_planeCoord_polarPoint (arcBox_flat i.2 hu 0).1.le, loopScale_arc i.2 hu]
      ring
  · rintro ⟨hz, h⟩
    obtain ⟨p, hp⟩ : ∃ p, Model.toSpace g w = p := ⟨_, rfl⟩
    rw [hp] at hz h
    suffices hs : (∃ q ∈ (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} : Set (ℝ × ℝ × ℝ)), couponSpace g q = p) ∨
        ∃ i < g, ∃ t ∈ Icc (0 : ℝ) 1, arcSpace g i (1 / 2, t, 0) = p by
      rcases hs with ⟨⟨u, t, z⟩, ⟨hu, ht, rfl : z = 0⟩, he⟩ | ⟨i, hi, t, ht, he⟩
      · refine Or.inl (mem_iUnion.2 ⟨(0 : Fin 1), (u, t, 0), ⟨hu, ht, rfl⟩, ?_⟩)
        exact Model.injective_toSpace g ((toSpace_comp_ofSpace
          (couponSpace_mem hg (hbox hu ht))).trans (he.trans hp.symm))
      · refine Or.inr (mem_iUnion.2 ⟨⟨(0 : Fin 1), ⟨i, hi⟩⟩, (1 / 2, t, 0), ⟨rfl, ht, rfl⟩, ?_⟩)
        exact Model.injective_toSpace g ((toSpace_comp_ofSpace (f := arcSpace g i)
          (arcSpace_mem hi (hbox (by norm_num) ht))).trans (he.trans hp.symm))
    set v := planeCoord (p.1, p.2.1) with hv
    have hp' : ((polarPoint ‖v‖ (Complex.arg v)).1, (polarPoint ‖v‖ (Complex.arg v)).2,
        (0 : ℝ)) = p := by rw [hv, polarPoint_arg, ← hz]
    have hsector : ‖v‖ ∈ Icc innerRadius (outerRadius g) → 3 * Real.pi / 4 ≤ |Complex.arg v| →
        ∃ q ∈ (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} : Set (ℝ × ℝ × ℝ)), couponSpace g q = p := by
      intro hr ha
      obtain ⟨a₁, a₂⟩ := Complex.arg_mem_Ioc v
      rcases le_abs.1 ha with h' | h'
      · rw [← hp']
        exact exists_couponSpace_eq hg hr ⟨h', by linarith⟩
      · obtain ⟨q, hq, he⟩ := exists_couponSpace_eq hg hr
          (φ := Complex.arg v + 2 * Real.pi) ⟨by linarith, by linarith⟩
        refine ⟨q, hq, he.trans ?_⟩
        rw [← hp', show polarPoint ‖v‖ (Complex.arg v + 2 * Real.pi) =
          polarPoint ‖v‖ (Complex.arg v) by
            rw [polarPoint, polarPoint, Complex.ofReal_add, add_mul, Complex.exp_add]
            push_cast
            rw [Complex.exp_two_pi_mul_I, mul_one]]
    rcases h with ⟨i, hi, hr⟩ | ⟨hr, ha⟩
    · rcases le_or_gt |Complex.arg v| (3 * Real.pi / 4) with hle | hlt
      · refine Or.inr ⟨i, hi, (Complex.arg v + 3 * Real.pi / 4) / (3 * Real.pi / 2), ?_, ?_⟩
        · exact ⟨div_nonneg (by linarith [(abs_le.1 hle).1]) (by positivity),
            (div_le_one (by positivity)).2 (by linarith [(abs_le.1 hle).2])⟩
        · rw [arcSpace, loopBox_zero_eq, mul_div_cancel₀ _ (by positivity),
            loopScale_arc hi (by norm_num), ← hp', hr]
          norm_num
      · exact Or.inl (hsector (hr ▸ Ioo_subset_Icc_self (loopRadius_mem hi)) hlt.le)
    · refine Or.inl (hsector hr ?_)
      have hv0 := ne_zero_of_mem_radii g hr
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨b₁, b₂⟩ := abs_le.1 ha
      obtain ⟨c₁, c₂⟩ := abs_lt.1 hlt
      rcases le_or_gt 0 v.im with him | him
      · rcases eq_or_lt_of_le him with h0 | h0
        · rcases lt_trichotomy v.re 0 with hre | hre | hre
          · rw [Complex.arg_eq_pi_iff.2 ⟨hre, h0.symm⟩] at c₂
            linarith
          · exact hv0 (Complex.ext hre h0.symm)
          · rw [Complex.arg_eq_pi_iff.2 ⟨by simpa using hre, by simp [← h0]⟩] at b₂
            linarith
        · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h0] at b₁
          linarith
      · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him] at b₂
        linarith

/-- **The complement of the loops is a collar**: it is the product of the surface and `[0, 1)`,
with the surface at the bottom. -/
theorem exists_modelLoops_retraction :
    ∃ h : ↥(modelLoops hg p₀).supportᶜ ≃ₜ (Model.surface g).carrier × Ico (0 : ℝ) 1,
      ∀ m hm, h ⟨(modelBare g p₀).incl₁ m, hm⟩ = (m, ⟨0, le_rfl, zero_lt_one⟩) := by
  obtain ⟨e, he⟩ := exists_homeomorph_loop_compl hg
  let τ : (Model.bordism g).carrier ≃ₜ Model.solid g :=
    (Model.isEmbedding_toSpace g).toHomeomorph.trans
      (Homeomorph.setCongr (Model.range_toSpace g))
  let a : ↥(modelLoops hg p₀).supportᶜ ≃ₜ {p : Model.solid g // p.1 ∉ loopSupport g} :=
    τ.subtype fun w => not_congr (mem_support_modelLoops_iff hg p₀ w)
  refine ⟨a.trans (e.trans ((surfaceHomeomorph g).symm.prodCongr (Homeomorph.refl _))),
    fun m hm => ?_⟩
  show Prod.map (surfaceHomeomorph g).symm id (e (a _)) = _
  rw [he _ (surfaceHomeomorph g m) rfl]
  exact Prod.ext ((surfaceHomeomorph g).symm_apply_apply m) rfl

end FieldTheoryResults.SurgeryHQFT

end
