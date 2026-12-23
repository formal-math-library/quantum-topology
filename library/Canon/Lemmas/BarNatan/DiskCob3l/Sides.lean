/-
A handle on one side of a strand is a tube on the other side.
-/
import Canon.Lemmas.BarNatan.DiskCob3.AddDisc
import Canon.Lemmas.BarNatan.DiskCob3l.Splits
import Canon.Lemmas.Topology.ConvexPush

/-!
# The two sides of a strand

A circle that splits off a strand and merges with it again leaves a handle on the curtain over the
strand.  The handle and what lies under it form a block on the curtain, and under the handle a
tunnel leads through the block, along the curtain.  When the block is pushed in, the tunnel becomes
a tube on the other side of the curtain.

## Main results

* `BarNatan.DiskCob3.AddsDisc.exists_tube_eq`
-/

open Set Metric Topology CategoryTheory

noncomputable section

namespace BarNatan.DiskCob3

open EmbeddedCob3 (stack curtain)

/-- A surface in a window, seen through a smaller window. -/
theorem windowSurface_comp_isOpenEmbedding {S : Set ℂ} {φ κ : ℂ → ℂ} (hφ : φ.Injective)
    (hκ : IsOpenEmbedding κ) {V W : Set (ℂ × ℝ)} (h : ∀ w t, (κ w, t) ∈ V ↔ (w, t) ∈ W)
    (h' : ∀ w ∉ range κ, ∀ t, (w, t) ∈ frontier V ↔ φ w ∈ S) :
    windowSurface S (φ ∘ κ) W = windowSurface S φ V := by
  have hr : ∀ z ∉ range φ, z ∉ range (φ ∘ κ) := fun z hz h1 => hz (range_comp_subset_range _ _ h1)
  ext ⟨z, t⟩
  by_cases hz : z ∈ range φ
  · obtain ⟨w, rfl⟩ := hz
    rw [apply_mem_windowSurface hφ]
    by_cases hw : w ∈ range κ
    · obtain ⟨w, rfl⟩ := hw
      have hκ' : IsOpenEmbedding (Prod.map κ (id : ℝ → ℝ)) := hκ.prodMap .id
      rw [← Function.comp_apply (f := φ), apply_mem_windowSurface (hφ.comp hκ.injective),
        show W = Prod.map κ id ⁻¹' V from ext fun x => (h x.1 x.2).symm,
        ← hκ'.isOpenMap.preimage_frontier_eq_frontier_preimage hκ'.continuous]
      rfl
    · rw [mem_windowSurface_of_notMem fun h1 => hw ?_, h' w hw]
      obtain ⟨v, hv⟩ := h1
      exact ⟨v, hφ hv⟩
  · rw [mem_windowSurface_of_notMem hz, mem_windowSurface_of_notMem (hr z hz)]

/-- A closed set with the closure of its complement has the same boundary. -/
theorem frontier_eq_frontier {M : Type*} [TopologicalSpace M] {V W : Set M}
    (h : closure Vᶜ = W) (h' : closure Wᶜ = V) : frontier V = frontier W := by
  have hV : IsClosed V := h' ▸ isClosed_closure
  have hW : IsClosed W := h ▸ isClosed_closure
  rw [frontier_eq_closure_inter_closure, frontier_eq_closure_inter_closure, h, h', hV.closure_eq,
    hW.closure_eq, inter_comm]

/-- The closure of a set that contains a product of three sets. -/
theorem mem_closure_of_prod_subset (X Y Z : Set ℝ) {V : Set (ℂ × ℝ)} {x : ℂ × ℝ}
    (h₁ : x.1.re ∈ closure X) (h₂ : x.1.im ∈ closure Y) (h₃ : x.2 ∈ closure Z)
    (h : (X ×ℂ Y) ×ˢ Z ⊆ V) : x ∈ closure V := by
  refine closure_mono h ?_
  rw [closure_prod_eq, Complex.closure_reProdIm]
  exact ⟨⟨h₁, h₂⟩, h₃⟩

/-- The strip between two lines, without the tube between them, has the same boundary as the sides
together with the tube. -/
theorem frontier_strip {a b : ℝ} (hab : a < b) :
    frontier {x : ℂ × ℝ | |x.1.re| ≤ 2 ∧ ¬(x.1.im ∈ Ioo (3 / 2) 2 ∧ x.2 ∈ Ioo a b)} =
      frontier (windowSolid ∅ (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) (Icc a b)) := by
  have hW : ∀ x : ℂ × ℝ, x ∈ windowSolid ∅ (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) (Icc a b) ↔
      (x.1.re ≤ -2 ∨ 2 ≤ x.1.re) ∨ (x.1.re ∈ Icc (-3 : ℝ) 3 ∧ x.1.im ∈ Icc (3 / 2 : ℝ) 2) ∧
        x.2 ∈ Icc a b := fun x => by
    simp only [windowSolid, sides, mem_union, mem_prod, Complex.mem_reProdIm, mem_Iic, mem_Ici,
      mem_univ, and_true, mem_empty_iff_false, and_false, or_false]
  have hV : IsClosed {x : ℂ × ℝ | |x.1.re| ≤ 2 ∧ ¬(x.1.im ∈ Ioo (3 / 2) 2 ∧ x.2 ∈ Ioo a b)} :=
    (isClosed_le (f := fun x : ℂ × ℝ => |x.1.re|) (by fun_prop) continuous_const).inter
      ((isOpen_Ioo.preimage (Complex.continuous_im.comp continuous_fst)).inter
        (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
  have hI : ∀ {a b : ℝ}, a < b → ∀ {t}, t ∈ Icc a b → t ∈ closure (Ioo a b) := fun h t ht => by
    rwa [closure_Ioo h.ne]
  have hu : ∀ t : ℝ, t ∈ closure univ := fun t => subset_closure trivial
  refine frontier_eq_frontier (Subset.antisymm (closure_minimal (fun x hx => (hW x).2 ?_)
    (((isClosed_sides.prod isClosed_univ).union (isClosed_square.prod isClosed_empty)).union
      ((isClosed_Icc.reProdIm isClosed_Icc).prod isClosed_Icc))) fun x hx => ?_)
    (Subset.antisymm (closure_minimal (fun x hx => ?_) hV) fun x hx => ?_)
  · simp only [mem_compl_iff, mem_ofPred_eq, mem_Ioo] at hx
    simp only [mem_Icc]
    grind
  · by_cases h1 : x.1.re ≤ -2
    · refine mem_closure_of_prod_subset (Iio (-2)) univ univ (closure_Iio (-2 : ℝ) ▸ h1) (hu _)
        (hu _) fun y hy h => ?_
      linarith [(abs_le.1 h.1).1, show y.1.re < -2 from hy.1.1]
    by_cases h2 : 2 ≤ x.1.re
    · refine mem_closure_of_prod_subset (Ioi 2) univ univ (closure_Ioi (2 : ℝ) ▸ h2) (hu _)
        (hu _) fun y hy h => ?_
      linarith [(abs_le.1 h.1).2, show 2 < y.1.re from hy.1.1]
    · have h3 := ((hW x).1 hx).resolve_left (by tauto)
      exact mem_closure_of_prod_subset (Ioo (-2) 2) (Ioo (3 / 2) 2) (Ioo a b)
        (subset_closure ⟨not_le.1 h1, not_le.1 h2⟩) (hI (by norm_num) h3.1.2) (hI hab h3.2)
        fun y hy h => h.2 ⟨hy.1.2, hy.2⟩
  · have h1 := mt (hW x).2 hx
    simp only [mem_ofPred_eq, mem_Ioo]
    simp only [mem_Icc] at h1
    grind
  · obtain ⟨h1, h2⟩ := hx
    have h1 := hI (by norm_num) (abs_le.1 h1)
    have key : ∀ Y Z : Set ℝ, x.1.im ∈ closure Y → x.2 ∈ closure Z →
        (∀ y ∈ Y, ∀ t ∈ Z, ¬(y ∈ Icc (3 / 2 : ℝ) 2 ∧ t ∈ Icc a b)) →
          x ∈ closure (windowSolid ∅ (Icc (-3) 3 ×ℂ Icc (3 / 2) 2) (Icc a b))ᶜ := fun Y Z hY hZ h =>
      mem_closure_of_prod_subset (Ioo (-2) 2) Y Z h1 hY hZ fun y hy hy' => by
        have h3 : y.1.re ∈ Ioo (-2 : ℝ) 2 := hy.1.1
        rcases (hW y).1 hy' with (h4 | h4) | h4
        · exact h3.1.not_ge h4
        · exact h3.2.not_ge h4
        · exact h _ hy.1.2 _ hy.2 ⟨h4.1.2, h4.2⟩
    by_cases h3 : x.1.im ≤ 3 / 2
    · exact key (Iio (3 / 2)) univ (closure_Iio (3 / 2 : ℝ) ▸ h3) (hu _) fun y hy t _ h =>
        (mem_Iio.1 hy).not_ge h.1.1
    by_cases h4 : 2 ≤ x.1.im
    · exact key (Ioi 2) univ (closure_Ioi (2 : ℝ) ▸ h4) (hu _) fun y hy t _ h =>
        (mem_Ioi.1 hy).not_ge h.1.2
    by_cases h5 : x.2 ≤ a
    · exact key univ (Iio a) (hu _) (closure_Iio a ▸ h5) fun y _ t ht h =>
        (mem_Iio.1 ht).not_ge h.2.1
    · refine key univ (Ioi b) (hu _) (closure_Ioi b ▸ mem_Ici.2 (not_lt.1 fun h6 => h2 ?_))
        fun y _ t ht h => (mem_Ioi.1 ht).not_ge h.2.2
      exact ⟨⟨not_le.1 h3, not_le.1 h4⟩, not_le.1 h5, h6⟩

/-- The part of a window between the square and the line on its right. -/
def gap : Set ℂ := Ioo 1 2 ×ℂ Icc (-1) 1

/-- The plane is bent in such a way that the strip between the lines `re z = ± 2` comes to lie on
the points to the right of the line `re z = 2`, together with a block on its left. -/
theorem exists_finger : ∃ κ : ℂ → ℂ, IsOpenEmbedding κ ∧ (∀ z, -2 < (κ z).re) ∧
    (∀ z, κ z ∈ sides ∪ Icc (-1) 3 ×ℂ Icc (-1) 1 ↔ |z.re| ≤ 2) ∧
    (∀ z, κ z ∈ gap ↔ |z.re| ≤ 2 ∧ z.im ∈ Ioo (3 / 2) 2) ∧
      Icc 1 2 ×ℂ Icc (-1) 1 ⊆ range κ := by
  obtain ⟨b, hb, hm, hb2, hb₀, hb₁, hb₂⟩ : ∃ b : ℝ → ℝ, Continuous b ∧ StrictMono b ∧
      (∀ x, |b x| < 2) ∧ b 0 = 0 ∧ b 2 = 1 ∧ b (-2) = -1 := by
    have hπ := Real.pi_pos
    refine ⟨fun x => 4 / Real.pi * Real.arctan (x / 2), by fun_prop, fun x y hxy =>
      mul_lt_mul_of_pos_left (Real.arctan_strictMono (by linarith)) (by positivity), fun x => ?_,
      by simp, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hπ]
      have h1 := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan (x / 2), Real.arctan_lt_pi_div_two (x / 2)⟩
      linarith
    · dsimp only
      rw [div_self two_ne_zero, Real.arctan_one]
      field_simp
    · dsimp only
      rw [neg_div, div_self two_ne_zero, Real.arctan_neg, Real.arctan_one]
      field_simp
  set c : ℂ → ℝ := fun z => b (4 * z.im - 6) with hc
  set v : ℂ → ℝ := fun z => b z.re * max 1 (c z) with hv
  set u : ℂ → ℝ := fun z => 1 + c z - max (|v z| - 1) 0 with hu
  have hκ : Continuous fun z => (⟨u z, v z⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (f := fun z : ℂ => (u z, v z)) (by fun_prop)
  have hinj : Function.Injective fun z => (⟨u z, v z⟩ : ℂ) := fun z w h => by
    have h1 : u z = u w := congrArg Complex.re h
    have h2 : v z = v w := congrArg Complex.im h
    have h3 : c z = c w := by
      simp only [hu, h2] at h1
      linarith
    have h4 : b z.re = b w.re := by
      simp only [hv, h3] at h2
      exact mul_right_cancel₀ (lt_max_of_lt_left one_pos).ne' h2
    have h5 := hm.injective h3
    exact Complex.ext (hm.injective h4) (by linarith)
  have habs : ∀ z : ℂ, |z.re| ≤ 2 ↔ |b z.re| ≤ 1 := fun z => by
    rw [abs_le, abs_le, ← hb₂, ← hb₁, hm.le_iff_le, hm.le_iff_le]
  have hμ : ∀ z, 0 < max 1 (c z) := fun z => lt_max_of_lt_left one_pos
  have hv' : ∀ z, |v z| = |b z.re| * max 1 (c z) := fun z => by
    rw [hv, abs_mul, abs_of_pos (hμ z)]
  have h1 : ∀ z, |v z| ≤ max 1 (c z) ↔ |z.re| ≤ 2 := fun z => by
    rw [habs, hv', mul_le_iff_le_one_left (hμ z)]
  have h2 : ∀ z, |v z| < 2 * max 1 (c z) := fun z => by
    rw [hv']
    exact mul_lt_mul_of_pos_right (hb2 _) (hμ z)
  have hc2 : ∀ z, -2 < c z ∧ c z < 2 := fun z => abs_lt.1 (hb2 _)
  have him : ∀ z : ℂ, z.im ∈ Ioo (3 / 2 : ℝ) 2 ↔ c z ∈ Ioo (0 : ℝ) 1 := fun z => by
    rw [mem_Ioo, mem_Ioo, hc, ← hb₀, ← hb₁, hm.lt_iff_lt, hm.lt_iff_lt]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  refine ⟨fun z => ⟨u z, v z⟩, .of_continuous_injective_isOpenMap hκ hinj fun U hU =>
    Complex.isOpen_image_of_continuousOn_of_injOn hU hκ.continuousOn hinj.injOn, fun z => ?_,
    fun z => ?_, fun z => ?_, fun w hw => ?_⟩
  · have := h2 z
    have := hc2 z
    change -2 < u z
    simp only [hu]
    grind
  · have := h1 z
    have := h2 z
    have := hc2 z
    simp only [sides, mem_union, Complex.mem_reProdIm, mem_Iic, mem_Ici, mem_univ, and_true,
      mem_Icc, hu]
    grind
  · have := h1 z
    have := h2 z
    have := hc2 z
    rw [him]
    simp only [gap, Complex.mem_reProdIm, mem_Ioo, mem_Icc, hu]
    grind
  · have hw1 : w.re ∈ Icc (1 : ℝ) 2 := hw.1
    have hw2 : w.im ∈ Icc (-1 : ℝ) 1 := hw.2
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc (show (-2 : ℝ) ≤ 2 by norm_num) hb.continuousOn
      (show w.im ∈ Icc (b (-2)) (b 2) by rwa [hb₁, hb₂])
    obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 2 by norm_num) hb.continuousOn
      (show w.re - 1 ∈ Icc (b 0) (b 2) by
        rw [hb₀, hb₁]
        exact ⟨by linarith [hw1.1], by linarith [hw1.2]⟩)
    refine ⟨⟨x, (y + 6) / 4⟩, ?_⟩
    have h3 : c ⟨x, (y + 6) / 4⟩ = w.re - 1 := by
      rw [← hy', hc]
      dsimp only
      congr 1
      ring
    have h4 : v ⟨x, (y + 6) / 4⟩ = w.im := by
      simp only [hv, h3, hx']
      rw [max_eq_left (by linarith [hw1.2]), mul_one]
    refine Complex.ext ?_ h4
    change u _ = _
    simp only [hu, h3, h4]
    rw [max_eq_right (by linarith [abs_le.2 hw2]), sub_zero]
    ring

variable {B : Set ℂ} {S T : DiskCob3 B} {D : Set ℂ} {φ : ℂ → ℂ}

/-- A circle splits off a strand and merges with it again: the solid of this surface. -/
def handleSolid : Set (ℂ × ℝ) :=
  windowSolid (Icc (1 / 4) (3 / 4)) (Icc 0 3 ×ℂ Icc (-1) 1)
    (Icc (1 / 4) (3 / 8) ∪ Icc (5 / 8) (3 / 4))

/-- The solid is a block on the half-spaces beside the window, without a tunnel. -/
theorem mem_handleSolid {x : ℂ} {t : ℝ} : (x, t) ∈ handleSolid ↔
    (x ∈ sides ∨ x ∈ Icc (-1) 3 ×ℂ Icc (-1) 1 ∧ |t - 1 / 2| ≤ 1 / 4) ∧
      ¬(x ∈ gap ∧ t ∈ Ioo (3 / 8 : ℝ) (5 / 8)) := by
  simp only [handleSolid, windowSolid, sides, square, gap, mem_union, mem_prod,
    Complex.mem_reProdIm, mem_Icc, mem_Ioo, mem_Iic, mem_Ici, mem_univ, and_true, abs_le]
  grind

/-- A circle that splits off a strand and merges with it again leaves a handle. -/
theorem AddsDisc.split_comp_merge (h : AddsDisc S T D) (hφ : IsWindow S.curve D φ) :
    ∃ hC : IsCobordism S S (windowSurface S.curve φ handleSolid),
      h.split hφ ≫ h.merge hφ.mirror = homMk _ hC := by
  have h1 : windowSurface S.curve (φ ∘ mirror) (windowSolid (Ici (1 / 2)) (Icc (-3) 0 ×ℂ Icc (-1) 1)
      (Icc (1 / 2) (3 / 4))) = windowSurface S.curve φ (windowSolid (Ici (1 / 2))
        (Icc 0 3 ×ℂ Icc (-1) 1) (Icc (1 / 2) (3 / 4))) := by
    refine windowSurface_comp_isOpenEmbedding hφ.injective mirror.isOpenEmbedding
      (fun w t => ?_) fun w hw => (hw (mirror.surjective w)).elim
    simp only [windowSolid, sides, square, mem_union, mem_prod, Complex.mem_reProdIm, mem_Icc,
      mem_Iic, mem_Ici, mem_univ, and_true, re_mirror, im_mirror]
    grind
  have h2 : stack (windowSurface S.curve φ (windowSolid (Iic (1 / 2)) (Icc 0 3 ×ℂ Icc (-1) 1)
      (Icc (1 / 4) (1 / 2)))) (windowSurface S.curve (φ ∘ mirror) (windowSolid (Ici (1 / 2))
        (Icc (-3) 0 ×ℂ Icc (-1) 1) (Icc (1 / 2) (3 / 4)))) =
          windowSurface S.curve φ handleSolid := by
    rw [h1]
    refine stack_windowSurface hφ.injective (ε := 1 / 8) (by norm_num) (fun w t ht => ?_)
      fun w t ht => ?_
    · refine windowSolid_iff ?_ ?_ _ w <;> simp only [mem_Icc, mem_Iic, mem_union] <;> grind
    · refine windowSolid_iff ?_ ?_ _ w <;> simp only [mem_Icc, mem_Ici, mem_union] <;> grind
  have hC := (h.isCobordism_split hφ).stack (h.isCobordism_merge hφ.mirror)
  exact ⟨h2 ▸ hC, homMk_eq_homMk.2 (by rw [h2])⟩

/-- **The two sides of a strand**: a circle that splits off a strand and merges with it again is a
tube on the other side of the strand. -/
theorem AddsDisc.exists_tube_eq (h : AddsDisc S T D) (hφ : IsWindow S.curve D φ) :
    ∃ (T' : DiskCob3 B) (D' : Set ℂ) (φ' : ℂ → ℂ) (h' : AddsDisc S T' D')
      (hφ' : IsWindow S.curve D' φ'), range φ' ⊆ range φ ∧ D' ⊆ φ '' {z | 2 < z.re} ∧
        h.split hφ ≫ h.merge hφ.mirror = h'.tube hφ' := by
  have hcomp : ∀ a b a' b' : ℝ, IsCompact (Icc a b ×ℂ Icc a' b') := fun a b a' b' =>
    isCompact_Icc.reProdIm isCompact_Icc
  have hconv : ∀ a b a' b' : ℝ, Convex ℝ (Icc a b ×ℂ Icc a' b') := fun a b a' b' =>
    ((convex_Icc a b).linear_preimage Complex.reLm).inter
      ((convex_Icc a' b').linear_preimage Complex.imLm)
  have hint : ∀ {a b a' b' : ℝ} {z : ℂ}, z.re ∈ Ioo a b → z.im ∈ Ioo a' b' →
      Icc a b ×ℂ Icc a' b' ∈ 𝓝 z := fun h h' => by
    rw [← mem_interior_iff_mem_nhds, Complex.interior_reProdIm, interior_Icc, interior_Icc]
    exact ⟨h, h'⟩
  obtain ⟨k, G, hk, hG, hA⟩ := exists_homeomorph_push (hconv 2 4 (-2) 2) (hconv (-1) 3 (-1) 1)
    (hconv (-3 / 2) 4 (-2) 2) (hcomp _ _ _ _).isClosed (hcomp _ _ _ _) (hcomp _ _ _ _)
    (fun z hz => ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩)
    (fun z hz => mem_interior_iff_mem_nhds.2 (hint ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩)) (o := ⟨5 / 2, 0⟩)
    (hint (by norm_num) (by norm_num)) (hint (by norm_num) (by norm_num)) (1 / 2) (a := 1 / 8)
    (b := 1 / 4) (c := 3 / 8) (by norm_num) (by norm_num) (by norm_num)
  have hs : ∀ x t, (G (x, t)).1 ∈ sides ↔
      x ∈ sides ∨ x ∈ Icc (-1) 3 ×ℂ Icc (-1) 1 ∧ |t - 1 / 2| ≤ 1 / 4 := fun x t => by
    have h1 : ∀ z ∈ Icc (-3 / 2) 4 ×ℂ Icc (-2) 2, z ∈ sides ↔ z ∈ Icc 2 4 ×ℂ Icc (-2) 2 :=
      fun z hz => by
        simp only [sides, mem_union, Complex.mem_reProdIm, mem_Icc, mem_Iic, mem_Ici, mem_univ,
          and_true] at hz ⊢
        grind
    by_cases hx : x ∈ Icc (-3 / 2) 4 ×ℂ Icc (-2) 2
    · have h2 : (G (x, t)).1 ∈ Icc (-3 / 2) 4 ×ℂ Icc (-2) 2 := by
        by_contra h2
        rw [G.injective (hG _ fun h3 => h2 h3.1)] at h2
        exact h2 hx
      rw [h1 _ h2, h1 _ hx, hA]
    · rw [hG _ fun h3 => hx h3.1]
      refine (or_iff_left fun h2 => hx ?_).symm
      exact ⟨⟨by linarith [h2.1.1.1], by linarith [h2.1.1.2]⟩, by linarith [h2.1.2.1],
        by linarith [h2.1.2.2]⟩
  have hks : ∀ x, k x ∈ sides ↔ x ∈ sides ∪ Icc (-1) 3 ×ℂ Icc (-1) 1 := fun x => by
    have h1 := hs x (1 / 2)
    rw [hk x _ (by norm_num)] at h1
    rw [h1]
    refine or_congr_right (and_iff_left (by norm_num))
  have hV : ∀ w t, (w, t) ∈ G '' handleSolid ↔
      w ∈ sides ∧ ¬(k.symm w ∈ gap ∧ t ∈ Ioo (3 / 8 : ℝ) (5 / 8)) := fun w t => by
    obtain ⟨⟨x, u⟩, hx⟩ := G.surjective (w, t)
    have h1 : w ∈ sides ↔ x ∈ sides ∨ x ∈ Icc (-1) 3 ×ℂ Icc (-1) 1 ∧ |u - 1 / 2| ≤ 1 / 4 := by
      rw [← hs, hx]
    have h2 : k.symm w ∈ gap ∧ t ∈ Ioo (3 / 8 : ℝ) (5 / 8) ↔
        x ∈ gap ∧ u ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
      by_cases hu : |u - 1 / 2| ≤ 1 / 8
      · rw [hk x u hu, Prod.mk.injEq] at hx
        rw [← hx.1, ← hx.2, k.symm_apply_apply]
      · have h3 : ∀ {v : ℝ}, v ∈ Ioo (3 / 8 : ℝ) (5 / 8) → |v - 1 / 2| ≤ 1 / 8 := fun hv =>
          abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
        refine iff_of_false (fun h4 => hu ?_) fun h4 => hu (h3 h4.2)
        have h5 := hk (k.symm w) t (h3 h4.2)
        rw [k.apply_symm_apply, ← hx] at h5
        rw [← (Prod.mk.inj (G.injective h5)).2]
        exact h3 h4.2
    rw [h1, h2, ← hx, G.injective.mem_set_image, mem_handleSolid]
  obtain ⟨κ, hκ, hκ1, hκ2, hκ3, hκ4⟩ := exists_finger
  have hκ' : IsOpenEmbedding (k ∘ κ) := k.isOpenEmbedding.comp hκ
  have hsides : ∀ z, (k ∘ κ) z ∈ sides ↔ |z.re| ≤ 2 := fun z => (hks _).trans (hκ2 z)
  have hcurve : ∀ z, φ z ∈ S.curve ↔ z ∈ frontier sides := fun z => by
    rw [hφ.mem_iff, mem_frontier_sides]
  -- the surface is a tube, seen through the window `φ ∘ k ∘ κ`
  have h1 : windowSurface S.curve (φ ∘ k ∘ κ) (windowSolid ∅ (Icc (-3) 3 ×ℂ Icc (3 / 2) 2)
      (Icc (3 / 8) (5 / 8))) = windowSurface S.curve φ (G '' handleSolid) := by
    rw [← windowSurface_comp_isOpenEmbedding hφ.injective hκ' (W := {x : ℂ × ℝ | |x.1.re| ≤ 2 ∧
      ¬(x.1.im ∈ Ioo (3 / 2) 2 ∧ x.2 ∈ Ioo (3 / 8) (5 / 8))}) (fun w t => ?_) fun w hw t => ?_]
    · rw [windowSurface, windowSurface, frontier_strip (by norm_num)]
    · rw [hV, hsides, Function.comp_apply, k.symm_apply_apply, hκ3]
      simp only [mem_ofPred_eq]
      tauto
    · have hO : IsOpen {x : ℂ × ℝ | k.symm x.1 ∉ Icc 1 2 ×ℂ Icc (-1) 1} :=
        (hcomp 1 2 (-1) 1).isClosed.isOpen_compl.preimage (k.symm.continuous.comp continuous_fst)
      rw [hcurve, mem_frontier_congr (W := sides ×ˢ univ) hO (fun x hx => ?_) (x := (w, t))
        fun h1 => ?_, frontier_prod_univ_eq]
      · exact and_iff_left trivial
      · refine (hV x.1 x.2).trans ((and_iff_left fun h1 => hx ?_).trans (and_iff_left trivial).symm)
        exact ⟨Ioo_subset_Icc_self h1.1.1, h1.1.2⟩
      · obtain ⟨v, hv⟩ := hκ4 h1
        exact hw ⟨v, k.eq_symm_apply.1 hv⟩
  have hfr : ∀ z, (k ∘ κ) z ∈ frontier sides ↔ |z.re| = 2 := fun z => by
    have h2 := hκ'.isOpenMap.preimage_frontier_eq_frontier_preimage hκ'.continuous sides
    rw [show k ∘ κ ⁻¹' sides = Icc (-2) 2 ×ℂ univ from ext fun z =>
      (hsides z).trans (abs_le.trans (and_iff_left trivial).symm), Complex.frontier_reProdIm,
      frontier_univ, closure_univ, frontier_Icc (by norm_num)] at h2
    rw [← mem_preimage, h2, abs_eq zero_le_two]
    simp [Complex.mem_reProdIm, or_comm]
  have hφ' : IsWindow S.curve ((φ ∘ k ∘ κ) '' square) (φ ∘ k ∘ κ) :=
    ⟨hφ.isOpenEmbedding.comp hκ', (range_comp_subset_range _ _).trans hφ.range_subset, rfl,
      fun z => (hcurve _).trans (hfr z)⟩
  have hre : ∀ z, z.re ∈ Ioo (-2 : ℝ) 2 → 2 < ((k ∘ κ) z).re := fun z hz => by
    have h2 : ∀ x t, G (x, t) = (x, t) ∨
        (G (x, t)).1 ∈ Icc (-3 / 2) 4 ×ℂ Icc (-2) 2 := fun x t => by
      by_contra! h2
      exact h2.1 (G.injective (hG _ fun h3 => h2.2 h3.1))
    have h3 : -2 < ((k ∘ κ) z).re := by
      have h4 := h2 (κ z) (1 / 2)
      rw [hk _ _ (by norm_num)] at h4
      rcases h4 with h4 | h4
      · exact (hκ1 z).trans_eq (congrArg (fun x => x.1.re) h4).symm
      · exact (show (-2 : ℝ) < -3 / 2 by norm_num).trans_le h4.1.1
    have h4 := (hsides z).2 (abs_le.2 ⟨hz.1.le, hz.2.le⟩)
    have h5 := mt (hfr z).1 (abs_lt.2 hz).ne
    rw [mem_frontier_sides] at h5
    rcases h4.1 with h6 | h6
    · exact absurd h6 (not_le.2 h3)
    · exact lt_of_le_of_ne h6 fun h7 => h5 (by rw [← h7, abs_two])
  have hD' : (φ ∘ k ∘ κ) '' square ⊆ φ '' {z | 2 < z.re} := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, hre z ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, rfl⟩
  obtain ⟨T', h'⟩ : ∃ T', AddsDisc S T' ((φ ∘ k ∘ κ) '' square) := by
    obtain ⟨q, hq⟩ := exists_image_closedBall_eq_square
    obtain ⟨g, -, hg⟩ := Jordan.exists_homeomorph_image_disc_eq isOpen_univ isPreconnected_univ
      (γ := id) (γ' := (φ ∘ k ∘ κ) ∘ q) continuousOn_id (injOn_id _) (subset_univ _)
      (hφ'.isOpenEmbedding.continuous.comp q.continuous).continuousOn
      (hφ'.injective.comp q.injective).injOn (subset_univ _)
    rw [image_id, image_comp, hq] at hg
    rw [← hg]
    refine exists_addsDisc S g (hg ▸ (image_subset_range _ _).trans hφ'.range_subset) ?_
    rw [hg, disjoint_right]
    rintro _ ⟨z, hz, rfl⟩ h2
    have h3 := (hφ'.mem_iff z).1 h2
    linarith [abs_le.2 hz.1]
  refine ⟨T', _, _, h', hφ', range_comp_subset_range _ _, hD', ?_⟩
  obtain ⟨hC, e⟩ := h.split_comp_merge hφ
  obtain ⟨hC', e'⟩ := h'.exists_tube_eq_homMk hφ'
  rw [e, e', homMk_eq_homMk, h1]
  exact hφ.isotopic G ((hcomp _ _ _ _).prod isCompact_Icc)
    (fun x hx => ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩) hG _

/-- In `Cob³/l(B)` a circle that splits off a strand and merges with it again may be replaced by a
circle on the other side of the strand. -/
theorem AddsDisc.exists_map_split_comp_map_merge_eq (h : AddsDisc S T D)
    (hφ : IsWindow S.curve D φ) : ∃ (T' : DiskCob3 B) (D' : Set ℂ) (φ' : ℂ → ℂ)
      (h' : AddsDisc S T' D') (hφ' : IsWindow S.curve D' φ'), range φ' ⊆ range φ ∧
        D' ⊆ φ '' {z | 2 < z.re} ∧
        (DiskCob3l.proj B).map (h.split hφ) ≫ (DiskCob3l.proj B).map (h.merge hφ.mirror) =
          (DiskCob3l.proj B).map (h'.split hφ') ≫ (DiskCob3l.proj B).map (h'.merge hφ') := by
  obtain ⟨T', D', φ', h', hφ', hr, hD', e⟩ := h.exists_tube_eq hφ
  exact ⟨T', D', φ', h', hφ', hr, hD', by rw [← h'.map_tube, ← e, Functor.map_comp]⟩

end BarNatan.DiskCob3
