import Canon.Lemmas.Braid.BookRegions
import Canon.Lemmas.Braid.PageGroup
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Contractible

/-!
# The regions of a closed braid complement are contractible

The regions of the page of a closed braid and of space that are named in
`Canon/Lemmas/Braid/BookRegions.lean` and `Canon/Lemmas/Braid/ClosedBraidGluing.lean` are
contractible: the cut page, the strips around the rays and their halves, the collar of the page,
its far part and the two far parts of the collar, the tube around the axis and its two ends.

Most of them are convex. The others are pushed into a convex part of themselves along straight
segments: the cut page downwards, the far part of the page to the left, and the ends of the
collar and of the tube away from the origin (`Convex.contractibleSpace_of_segment_subset`).
-/

open Set Metric

namespace Braid

namespace Straighten

variable {n : ℕ}

/-- A subset `S` of a real topological vector space is contractible if a continuous map `φ`
carries it into a convex subset of `S`, and the segment from `p` to `φ p` lies in `S` for every
point `p` of `S`. -/
theorem _root_.Convex.contractibleSpace_of_segment_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {S L : Set E}
    (hL : Convex ℝ L) (hLS : L ⊆ S) (hS : S.Nonempty) {φ : E → E} (hφ : Continuous φ)
    (hφL : ∀ p ∈ S, φ p ∈ L) (hseg : ∀ p ∈ S, segment ℝ p (φ p) ⊆ S) :
    ContractibleSpace ↥S := by
  obtain ⟨p₀, hp₀⟩ := hS
  have : ContractibleSpace ↥L := hL.contractibleSpace ⟨φ p₀, hφL p₀ hp₀⟩
  let h : C(↥S, ↥L) :=
    ⟨fun p => ⟨φ p, hφL p p.2⟩, (hφ.comp continuous_subtype_val).subtype_mk _⟩
  let j : C(↥L, ↥S) := ⟨Set.inclusion hLS, continuous_inclusion hLS⟩
  have hH : (ContinuousMap.id ↥S).Homotopic (j.comp h) := by
    refine ⟨{
      toFun := fun x => ⟨(1 - (x.1 : ℝ)) • (x.2 : E) + (x.1 : ℝ) • φ x.2,
        hseg x.2 x.2.2 ⟨1 - x.1, x.1, sub_nonneg.2 x.1.2.2, x.1.2.1, by ring, rfl⟩⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous fun x : unitInterval × ↥S => (x.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        have h2 : Continuous fun x : unitInterval × ↥S => (x.2 : E) :=
          continuous_subtype_val.comp continuous_snd
        exact ((continuous_const.sub h1).smul h2).add (h1.smul (hφ.comp h2))
      map_zero_left := fun x => by
        apply Subtype.ext
        simp
      map_one_left := fun x => by
        apply Subtype.ext
        simp [j, h] }⟩
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨y, hy⟩ := ((id_nullhomotopic ↥L).comp_left h).comp_right j
  exact ⟨_, hH.trans hy⟩

/-- The preimage in the page of a contractible subset of the page is contractible. -/
theorem contractibleSpace_val_preimage_of_subset {S : Set ℂ} (hS : S ⊆ page n)
    (h : ContractibleSpace ↥S) : ContractibleSpace ↥((Subtype.val : ↥(page n) → ℂ) ⁻¹' S) :=
  (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (by rw [Subtype.range_coe]; exact hS)).contractibleSpace

/-- The cut page is contractible: pushing every point down carries it into a half-plane. -/
theorem contractibleSpace_val_preimage_pageCut (n : ℕ) :
    ContractibleSpace ↥((Subtype.val : ↥(page n) → ℂ) ⁻¹' pageCut n) := by
  refine contractibleSpace_val_preimage_of_subset (fun p hp => ⟨hp.1, fun k hk => ?_⟩) ?_
  · exact hp.2 k ⟨by simp [hk], by simp [hk]⟩
  refine Convex.contractibleSpace_of_segment_subset
    (L := {p : ℂ | p.re < n} ∩ {p : ℂ | p.im < 0})
    (φ := fun p => p - ((|p.im| + 1 : ℝ) : ℂ) * Complex.I)
    ((convex_halfSpace_re_lt _).inter (convex_halfSpace_im_lt _)) ?_ ?_ ?_ ?_ ?_
  · rintro p ⟨hp, hp'⟩
    exact ⟨hp, fun k hk => absurd hk.2 (not_le.2 hp')⟩
  · refine ⟨-1 - Complex.I, ?_, fun k hk => ?_⟩
    · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      simp
      linarith
    · have h2 := hk.2
      norm_num at h2
  · fun_prop
  · intro p hp
    refine ⟨by simpa using hp.1, ?_⟩
    have := le_abs_self p.im
    simp
    linarith
  · rintro p hp z ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨by simp [← add_mul, hab]; exact hp.1, fun k hk => ?_⟩
    have hre : p.re = k := by
      have := hk.1
      simp [← add_mul, hab] at this
      exact this
    have him : p.im < 0 := by
      by_contra hc
      exact hp.2 k ⟨hre, not_lt.1 hc⟩
    have h2 := hk.2
    simp at h2
    have h3 : 0 ≤ b * (|p.im| + 1) := mul_nonneg hb (by positivity)
    nlinarith [mul_nonneg ha (neg_nonneg.2 him.le)]

/-- The strips around the rays lie in the page. -/
theorem sheet_subset_page (k : Fin n) : sheet n k ⊆ page n := by
  rw [← pageCut_union_sheet]
  exact (subset_iUnion (fun k => sheet n k) k).trans subset_union_right

/-- The strips around the rays are contractible. -/
theorem contractibleSpace_val_preimage_sheet (k : Fin n) :
    ContractibleSpace ↥((Subtype.val : ↥(page n) → ℂ) ⁻¹' sheet n k) :=
  contractibleSpace_val_preimage_of_subset (sheet_subset_page k)
    ((convex_sheet k).contractibleSpace ⟨_, mem_sheet_of_abs_lt k (d := 0) (by norm_num)⟩)

/-- The left half of the strip around a ray is contractible. -/
theorem contractibleSpace_val_preimage_sheet_left (k : Fin n) :
    ContractibleSpace ↥((Subtype.val : ↥(page n) → ℂ) ⁻¹'
      (sheet n k ∩ {p : ℂ | p.re < (k.val : ℝ)})) :=
  contractibleSpace_val_preimage_of_subset (inter_subset_left.trans (sheet_subset_page k))
    (((convex_sheet k).inter (convex_re_lt _)).contractibleSpace
      (isPathConnected_sheet_left k).nonempty)

/-- The right half of the strip around a ray is contractible. -/
theorem contractibleSpace_val_preimage_sheet_right (k : Fin n) :
    ContractibleSpace ↥((Subtype.val : ↥(page n) → ℂ) ⁻¹'
      (sheet n k ∩ {p : ℂ | (k.val : ℝ) < p.re})) :=
  contractibleSpace_val_preimage_of_subset (inter_subset_left.trans (sheet_subset_page k))
    (((convex_sheet k).inter (convex_re_gt _)).contractibleSpace
      (isPathConnected_sheet_right k).nonempty)

/-- A subset of the page is contractible if its image in the plane is. -/
theorem contractibleSpace_of_image_val {T : Set ↥(page n)}
    (h : ContractibleSpace ↥(Subtype.val '' T : Set ℂ)) : ContractibleSpace ↥T :=
  (Topology.IsEmbedding.subtypeVal.homeomorphImage T).contractibleSpace

/-- The collar of the page is contractible. -/
theorem contractibleSpace_pageCollar (n : ℕ) : ContractibleSpace ↥(pageCollar n) := by
  refine contractibleSpace_of_image_val ?_
  rw [image_val_pageCollar]
  exact ((convex_re_gt _).inter (convex_re_lt _)).contractibleSpace
    ⟨base n, (base_mem_pageCollar n :), (base_mem_page n).1⟩

/-- The far part of the page, as a subset of the plane. -/
theorem image_val_pageFar (n : ℕ) :
    (Subtype.val '' pageFar n : Set ℂ) = {p : ℂ | p.re < n ∧ (n : ℝ) + 2 < ‖p - n‖} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2.1, hq⟩
  · rintro ⟨hp, hp'⟩
    refine ⟨⟨p, hp, fun k hk => ?_⟩, hp', rfl⟩
    have h1 : ‖p - n‖ ≤ n := by
      rw [hk, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      have h2 : (k.val : ℝ) < n := by exact_mod_cast k.2
      have h3 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
      constructor <;> linarith
    linarith

/-- The far part of the page is contractible: moving every point to the left by `n + 2` carries
it into a half-plane. -/
theorem contractibleSpace_pageFar (n : ℕ) : ContractibleSpace ↥(pageFar n) := by
  refine contractibleSpace_of_image_val ?_
  rw [image_val_pageFar]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have key : ∀ p : ℂ, p.re < -2 → (n : ℝ) + 2 < ‖p - n‖ := by
    intro p hp
    have h1 : |(p - n).re| ≤ ‖p - n‖ := Complex.abs_re_le_norm _
    have h2 : (p - n).re = p.re - n := by simp
    rw [h2, abs_of_neg (by linarith)] at h1
    linarith
  refine Convex.contractibleSpace_of_segment_subset (L := {p : ℂ | p.re < -2})
    (φ := fun p => p - ((n : ℝ) + 2 : ℝ))
    (convex_re_lt _) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hp' : p.re < -2 := hp
    exact ⟨by linarith, key p hp⟩
  · exact ⟨-3, by simp; linarith, key _ (by simp; norm_num)⟩
  · fun_prop
  · intro p hp
    have h1 : p.re < n := hp.1
    show (p - ((n : ℝ) + 2 : ℝ)).re < -2
    simp
    linarith
  · rintro p hp z ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : p.re < n := hp.1
    have h2 : (n : ℝ) + 2 < ‖p - n‖ := hp.2
    have hz : a • p + b • (p - ((n : ℝ) + 2 : ℝ)) = p - ((b * ((n : ℝ) + 2) : ℝ) : ℂ) := by
      have ha' : a = 1 - b := by linarith
      subst ha'
      simp only [Complex.real_smul]
      push_cast
      ring
    rw [hz]
    have hb' : 0 ≤ b * ((n : ℝ) + 2) := mul_nonneg hb (by linarith)
    refine ⟨by simp; linarith, h2.trans_le ?_⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    nlinarith

/-- A point of the plane whose imaginary part has absolute value more than `n + 2` lies at
distance more than `n + 2` from the point `n`. -/
theorem lt_norm_sub_of_lt_abs_im {p : ℂ} (hp : (n : ℝ) + 2 < |p.im|) :
    (n : ℝ) + 2 < ‖p - n‖ := by
  have h1 : |(p - n).im| ≤ ‖p - n‖ := Complex.abs_im_le_norm _
  have h2 : (p - n).im = p.im := by simp
  rw [h2] at h1
  linarith

/-- Moving a point of the plane vertically away from the real axis does not decrease its
distance from the point `n`. -/
theorem norm_sub_le_norm_add_mul_I_sub {p : ℂ} {c : ℝ} (hc : 0 ≤ c * p.im) :
    ‖p - n‖ ≤ ‖p + (c : ℂ) * Complex.I - n‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, sub_zero, mul_zero, mul_one, add_zero]
  nlinarith [sq_nonneg c]

/-- The two far parts of the collar of the page, as subsets of the plane: `σ = -1` for the
part with negative imaginary parts and `σ = 1` for the other one. -/
theorem contractibleSpace_collar_end (n : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ContractibleSpace ↥{p : ℂ | ((n : ℝ) - 1 / 2 < p.re ∧ p.re < n) ∧
      (n : ℝ) + 2 < ‖p - n‖ ∧ 0 < σ * p.im} := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  have habs : ∀ y : ℝ, (n : ℝ) + 2 < σ * y → (n : ℝ) + 2 < |y| := by
    intro y hy
    rcases hσ with h | h
    · rw [h, one_mul] at hy
      exact hy.trans_le (le_abs_self y)
    · rw [h] at hy
      have := neg_le_abs y
      linarith
  refine Convex.contractibleSpace_of_segment_subset
    (L := ({p : ℂ | (n : ℝ) - 1 / 2 < p.re} ∩ {p : ℂ | p.re < n}) ∩
      {p : ℂ | (n : ℝ) + 2 < σ * p.im})
    (φ := fun p => p + ((σ * ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I)
    (((convex_re_gt _).inter (convex_re_lt _)).inter ?_) ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy a b ha hb hab
    have hx' : (n : ℝ) + 2 < σ * x.im := hx
    have hy' : (n : ℝ) + 2 < σ * y.im := hy
    show (n : ℝ) + 2 < σ * (a • x + b • y).im
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    rcases eq_or_lt_of_le ha with h | h
    · subst h
      simpa using hy'
    · nlinarith
  · rintro p ⟨⟨hp1, hp2⟩, hp3⟩
    have hp3' : (n : ℝ) + 2 < σ * p.im := hp3
    exact ⟨⟨hp1, hp2⟩, lt_norm_sub_of_lt_abs_im (habs _ hp3'), by linarith⟩
  · refine ⟨(((n : ℝ) - 1 / 4 : ℝ) : ℂ) + ((σ * ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I, ?_, ?_, ?_⟩
    · constructor <;> norm_num
    · refine lt_norm_sub_of_lt_abs_im (habs _ ?_)
      simp
      nlinarith
    · simp
      nlinarith
  · fun_prop
  · rintro p ⟨⟨hp1, hp2⟩, -, hp4⟩
    refine ⟨⟨by simpa using hp1, by simpa using hp2⟩, ?_⟩
    show (n : ℝ) + 2 < σ * (p + ((σ * ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I).im
    simp
    nlinarith
  · rintro p ⟨⟨hp1, hp2⟩, hp3, hp4⟩ z ⟨a, b, ha, hb, hab, rfl⟩
    have hz : a • p + b • (p + ((σ * ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I) =
        p + ((b * (σ * ((n : ℝ) + 2)) : ℝ) : ℂ) * Complex.I := by
      have ha' : a = 1 - b := by linarith
      subst ha'
      simp only [Complex.real_smul]
      push_cast
      ring
    rw [hz]
    have hb' : 0 ≤ b * ((n : ℝ) + 2) := mul_nonneg hb (by linarith)
    refine ⟨⟨by simpa using hp1, by simpa using hp2⟩, hp3.trans_le ?_, ?_⟩
    · refine norm_sub_le_norm_add_mul_I_sub ?_
      have : b * (σ * ((n : ℝ) + 2)) * p.im = (b * ((n : ℝ) + 2)) * (σ * p.im) := by ring
      rw [this]
      exact mul_nonneg hb' hp4.le
    · simp
      nlinarith

/-- The far part of the collar of the page with negative imaginary parts is contractible. -/
theorem contractibleSpace_pageEndUpper (n : ℕ) : ContractibleSpace ↥(pageEndUpper n) := by
  refine contractibleSpace_of_image_val ?_
  have h : (Subtype.val '' pageEndUpper n : Set ℂ) = {p : ℂ | ((n : ℝ) - 1 / 2 < p.re ∧
      p.re < n) ∧ (n : ℝ) + 2 < ‖p - n‖ ∧ 0 < (-1 : ℝ) * p.im} := by
    ext p
    constructor
    · rintro ⟨q, ⟨⟨hq1, hq2⟩, hq3⟩, rfl⟩
      have hq3' : (q : ℂ).im < 0 := hq3
      exact ⟨⟨hq1, q.2.1⟩, hq2, by linarith⟩
    · rintro ⟨⟨hp1, hp2⟩, hp3, hp4⟩
      have hp : p ∈ (Subtype.val '' pageFar n : Set ℂ) := by
        rw [image_val_pageFar]
        exact ⟨hp2, hp3⟩
      obtain ⟨q, hq, rfl⟩ := hp
      refine ⟨q, ⟨⟨hp1, hq⟩, ?_⟩, rfl⟩
      show (q : ℂ).im < 0
      linarith
  rw [h]
  exact contractibleSpace_collar_end n (Or.inr rfl)

/-- The far part of the collar of the page with positive imaginary parts is contractible. -/
theorem contractibleSpace_pageEndLower (n : ℕ) : ContractibleSpace ↥(pageEndLower n) := by
  refine contractibleSpace_of_image_val ?_
  have h : (Subtype.val '' pageEndLower n : Set ℂ) = {p : ℂ | ((n : ℝ) - 1 / 2 < p.re ∧
      p.re < n) ∧ (n : ℝ) + 2 < ‖p - n‖ ∧ 0 < (1 : ℝ) * p.im} := by
    ext p
    constructor
    · rintro ⟨q, ⟨⟨hq1, hq2⟩, hq3⟩, rfl⟩
      have hq3' : 0 < (q : ℂ).im := hq3
      exact ⟨⟨hq1, q.2.1⟩, hq2, by linarith⟩
    · rintro ⟨⟨hp1, hp2⟩, hp3, hp4⟩
      have hp : p ∈ (Subtype.val '' pageFar n : Set ℂ) := by
        rw [image_val_pageFar]
        exact ⟨hp2, hp3⟩
      obtain ⟨q, hq, rfl⟩ := hp
      refine ⟨q, ⟨⟨hp1, hq⟩, ?_⟩, rfl⟩
      show 0 < (q : ℂ).im
      linarith
  rw [h]
  exact contractibleSpace_collar_end n (Or.inl rfl)

/-- The tube around the axis is contractible. -/
theorem contractibleSpace_axisTube : ContractibleSpace ↥axisTube :=
  convex_axisTube.contractibleSpace ⟨0, by simp [axisTube]⟩

/-- The two ends of the tube around the axis: `σ = 1` for the upper end and `σ = -1` for the
lower end. -/
theorem contractibleSpace_tube_end (n : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ContractibleSpace ↥(axisTube ∩ farRegion n ∩ {x | 0 < σ * x 2}) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  have habs : ∀ y : ℝ, (n : ℝ) + 2 < σ * y → (n : ℝ) + 2 < |y| := by
    intro y hy
    rcases hσ with h | h
    · rw [h, one_mul] at hy
      exact hy.trans_le (le_abs_self y)
    · rw [h] at hy
      have := neg_le_abs y
      linarith
  have hcoord : ∀ (x : EuclideanSpace ℝ (Fin 3)) (c : ℝ),
      (x + EuclideanSpace.single (2 : Fin 3) c) 0 = x 0 ∧
      (x + EuclideanSpace.single (2 : Fin 3) c) 1 = x 1 ∧
      (x + EuclideanSpace.single (2 : Fin 3) c) 2 = x 2 + c := by
    intro x c
    simp
  refine Convex.contractibleSpace_of_segment_subset
    (L := axisTube ∩ {x : EuclideanSpace ℝ (Fin 3) | (n : ℝ) + 2 < σ * x 2})
    (φ := fun x => x + EuclideanSpace.single (2 : Fin 3) (σ * ((n : ℝ) + 2)))
    (convex_axisTube.inter ?_) ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy a b ha hb hab
    have hx' : (n : ℝ) + 2 < σ * x 2 := hx
    have hy' : (n : ℝ) + 2 < σ * y 2 := hy
    show (n : ℝ) + 2 < σ * (a • x + b • y) 2
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with h | h
    · subst h
      simpa using hy'
    · nlinarith
  · rintro x ⟨hx1, hx2⟩
    have hx2' : (n : ℝ) + 2 < σ * x 2 := hx2
    refine ⟨⟨hx1, ?_⟩, ?_⟩
    · have h1 := PiLp.norm_apply_le x (2 : Fin 3)
      rw [Real.norm_eq_abs] at h1
      exact (habs _ hx2').trans_le h1
    · show 0 < σ * x 2
      linarith
  · have h0 : (EuclideanSpace.single (2 : Fin 3) (σ * ((n : ℝ) + 3)) :
        EuclideanSpace ℝ (Fin 3)) ∈ axisTube ∩ {x | (n : ℝ) + 2 < σ * x 2} := by
      refine ⟨?_, ?_⟩
      · show (EuclideanSpace.single (2 : Fin 3) (σ * ((n : ℝ) + 3)) :
          EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (EuclideanSpace.single (2 : Fin 3)
            (σ * ((n : ℝ) + 3)) : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 < 1 / 4
        simp
      · show (n : ℝ) + 2 < σ * (EuclideanSpace.single (2 : Fin 3) (σ * ((n : ℝ) + 3)) :
          EuclideanSpace ℝ (Fin 3)) 2
        simp
        nlinarith
    refine ⟨_, ⟨h0.1, ?_⟩, ?_⟩
    · have h1 := PiLp.norm_apply_le (EuclideanSpace.single (2 : Fin 3) (σ * ((n : ℝ) + 3)) :
        EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)
      rw [Real.norm_eq_abs] at h1
      exact (habs _ h0.2).trans_le h1
    · have h3 : (n : ℝ) + 2 < σ * (EuclideanSpace.single (2 : Fin 3) (σ * ((n : ℝ) + 3)) :
        EuclideanSpace ℝ (Fin 3)) 2 := h0.2
      show 0 < σ * _
      linarith
  · fun_prop
  · rintro x ⟨⟨hx1, -⟩, hx3⟩
    have hx1' : x 0 ^ 2 + x 1 ^ 2 < 1 / 4 := hx1
    have hx3' : 0 < σ * x 2 := hx3
    obtain ⟨h0, h1, h2⟩ := hcoord x (σ * ((n : ℝ) + 2))
    refine ⟨?_, ?_⟩
    · show (_ : ℝ) ^ 2 + _ ^ 2 < 1 / 4
      rw [h0, h1]
      exact hx1'
    · show (n : ℝ) + 2 < σ * _
      rw [h2]
      nlinarith
  · rintro x ⟨⟨hx1, hx2⟩, hx3⟩ z ⟨a, b, ha, hb, hab, rfl⟩
    have hx1' : x 0 ^ 2 + x 1 ^ 2 < 1 / 4 := hx1
    have hx2' : (n : ℝ) + 2 < ‖x‖ := hx2
    have hx3' : 0 < σ * x 2 := hx3
    have hz : a • x + b • (x + EuclideanSpace.single (2 : Fin 3) (σ * ((n : ℝ) + 2))) =
        x + EuclideanSpace.single (2 : Fin 3) (b * (σ * ((n : ℝ) + 2))) := by
      have ha' : a = 1 - b := by linarith
      subst ha'
      ext i
      simp
      split_ifs <;> ring
    rw [hz]
    obtain ⟨h0, h1, h2⟩ := hcoord x (b * (σ * ((n : ℝ) + 2)))
    have hb' : 0 ≤ b * ((n : ℝ) + 2) := mul_nonneg hb (by linarith)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show (_ : ℝ) ^ 2 + _ ^ 2 < 1 / 4
      rw [h0, h1]
      exact hx1'
    · show (n : ℝ) + 2 < ‖_‖
      refine hx2'.trans_le ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2]
      nlinarith [mul_nonneg hb' hx3'.le]
    · show 0 < σ * _
      rw [h2]
      nlinarith

/-- The upper end of the tube around the axis is contractible. -/
theorem contractibleSpace_upperEnd (n : ℕ) : ContractibleSpace ↥(upperEnd n) := by
  have h : upperEnd n = axisTube ∩ farRegion n ∩ {x | 0 < (1 : ℝ) * x 2} := by
    simp only [upperEnd, one_mul]
  rw [h]
  exact contractibleSpace_tube_end n (Or.inl rfl)

/-- The lower end of the tube around the axis is contractible. -/
theorem contractibleSpace_lowerEnd (n : ℕ) : ContractibleSpace ↥(lowerEnd n) := by
  have h : lowerEnd n = axisTube ∩ farRegion n ∩ {x | 0 < (-1 : ℝ) * x 2} := by
    simp only [lowerEnd, neg_mul, one_mul, Left.neg_pos_iff]
  rw [h]
  exact contractibleSpace_tube_end n (Or.inr rfl)

end Straighten

end Braid
