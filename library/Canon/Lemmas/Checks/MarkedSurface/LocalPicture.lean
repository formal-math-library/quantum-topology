/-
Every local picture without crossings in place of a crossing is one of its two resolutions.
-/
import Canon.Lemmas.Jordan.Ladder
import Canon.Lemmas.Jordan.ReturnArcs
import Canon.Lemmas.MarkedSurface.GeneralPosition.CrosscutHomeomorph
import Canon.Lemmas.MarkedSurface.ResolutionChartChange
import Canon.Lemmas.MarkedSurface.SquareStraightening

/-!
# Local pictures without crossings

Thurston (*A positive basis for surface skein algebras*, Definition 2.11) describes a resolution of
a crossing as the diagram in which a neighbourhood of the crossing is replaced by a local picture
without crossings.  `MarkedSurface.IsResolution` draws the two pictures.  Here the neighbourhood
is a closed disc that meets the diagram in the cross, and any two disjoint arcs in the disc with
the four ends of the cross are allowed.  Up to isotopies of the surface the result is the same.

## Main definitions and results

* `Checks.MarkedSurface.IsUncrossing M K p N`: a neighbourhood of the crossing `p` of `K` is
  replaced in `N` by a local picture without crossings.
* `Checks.MarkedSurface.exists_isResolution_iff`: up to isotopies of the surface these `N` are the
  resolutions of the crossing.
-/

open Set Complex MarkedSurface

namespace Checks.MarkedSurface

/-! ### The two standard pictures as pairs of arcs -/

/-- The part of a standard picture in the first quadrant: from `1` along the axis to `1 / 2`, along
the side of the square of size `1 / 2` to `i / 2`, and along the axis to `i`. -/
def firstStrand : Set ℂ :=
  {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1 ∧
    (2 * (z.re + z.im) = 1 ∨ 1 ≤ 2 * (z.re + z.im) ∧ (z.re = 0 ∨ z.im = 0))}

/-- The part in the first quadrant is an arc, a graph over the diagonal from `i` to `1`. -/
theorem isArc_firstStrand : Jordan.IsArc firstStrand 1 I := by
  let m : ℝ → ℝ := fun t => max (max (4 * t) (1 + 2 * t)) 0 / 4
  have hm : Continuous m := by fun_prop
  have hco : ∀ x y : ℝ, (|x - y| ≤ 1 ∧ m (x - y) = x) ↔ 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧
      (2 * (x + y) = 1 ∨ 1 ≤ 2 * (x + y) ∧ (x = 0 ∨ y = 0)) := fun x y => by
    rw [abs_le, div_eq_iff (by norm_num)]
    grind
  have h := Jordan.IsArc.of_Icc (X := ℂ) (a := -1) (b := 1) (by norm_num)
    (γ := fun t : ℝ => (m t : ℂ) + ((m t - t : ℝ) : ℂ) * I) (by fun_prop)
    (fun s _ t _ hst => by
      have h1 := congrArg Complex.re hst
      have h2 := congrArg Complex.im hst
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at h1 h2
      linarith)
  have himg : (fun t : ℝ => (m t : ℂ) + ((m t - t : ℝ) : ℂ) * I) '' Icc (-1) 1 = firstStrand := by
    ext z
    rw [firstStrand, mem_ofPred_eq, ← hco]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa using abs_le.2 ht
    · rintro ⟨h1, h2⟩
      exact ⟨z.re - z.im, abs_le.1 h1, Complex.ext (by simp [h2]) (by simp [h2])⟩
  have h0 : m (-1) = 0 := by norm_num [m]
  have h1 : m 1 = 1 := by norm_num [m]
  rw [himg] at h
  simpa [h0, h1] using h.symm

/-- The part of a standard picture in the quadrant `j`. -/
def strand (j : Fin 4) : Set ℂ :=
  (fun z : ℂ => I ^ (j : ℕ) * z) '' firstStrand

/-- The part in a quadrant is an arc. -/
theorem isArc_strand (j : Fin 4) :
    Jordan.IsArc (strand j) (I ^ (j : ℕ)) (I ^ ((j + 1 : Fin 4) : ℕ)) := by
  have := isArc_firstStrand.image (f := fun z => I ^ (j : ℕ) * z) (by fun_prop)
    (mul_right_injective₀ (pow_ne_zero _ I_ne_zero)).injOn
  simpa [strand, I_pow_fin_add_one] using this

/-- The points of the part in a quadrant, turned back to the first quadrant. -/
theorem mem_strand_iff {j : Fin 4} {z : ℂ} : z ∈ strand j ↔ (-I) ^ (j : ℕ) * z ∈ firstStrand := by
  have h : (-I) ^ (j : ℕ) * I ^ (j : ℕ) = 1 := by rw [← mul_pow]; simp
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [← mul_assoc, h, one_mul] using hw
  · exact fun hz => ⟨(-I) ^ (j : ℕ) * z, hz, by
      simp only [← mul_assoc, mul_comm (I ^ (j : ℕ)) ((-I) ^ (j : ℕ)), h, one_mul]⟩

/-- The part in a quadrant lies in the open square, apart from its ends. -/
theorem strand_subset (j : Fin 4) :
    strand j ⊆ {z | |z.re| + |z.im| < 1} ∪ {I ^ (j : ℕ), I ^ ((j + 1 : Fin 4) : ℕ)} := by
  rintro _ ⟨w, ⟨h1, h2, h3, h4⟩, rfl⟩
  simp only [mem_union, mem_ofPred_eq, abs_re_add_abs_im_I_pow_mul, abs_of_nonneg h1,
    abs_of_nonneg h2, mem_insert_iff, mem_singleton_iff, I_pow_fin_add_one]
  rcases h3.lt_or_eq with h | h
  · exact Or.inl h
  · right
    rcases h4 with h4 | ⟨-, h4 | h4⟩
    · linarith
    · right
      rw [show w = I from Complex.ext (by simpa using h4) (by simp; linarith)]
    · left
      rw [show w = 1 from Complex.ext (by simp; linarith) (by simpa using h4), mul_one]

/-- The parts in opposite quadrants are disjoint. -/
theorem disjoint_strand (j : Fin 4) : Disjoint (strand j) (strand (j + 2)) := by
  refine disjoint_left.2 fun z hz hz' => ?_
  rw [mem_strand_iff] at hz hz'
  have h : (-I) ^ ((j + 2 : Fin 4) : ℕ) * z = -((-I) ^ (j : ℕ) * z) := by
    fin_cases j <;> simp [pow_succ]
  rw [h] at hz'
  obtain ⟨h1, h2, -, -⟩ := hz'
  obtain ⟨h3, h4, -, h5⟩ := hz
  rw [neg_re] at h1
  rw [neg_im] at h2
  rcases h5 with h5 | ⟨h5, -⟩ <;> linarith

/-- The parts in opposite quadrants form a smoothing of the cross of half the size. -/
theorem mem_strand_union_iff (j : Fin 4) {z : ℂ} : z ∈ strand j ∪ strand (j + 2) ↔
    (2 : ℝ) • z ∈ smoothing ((-1) ^ (j : ℕ)) ∧ z ∈ diamond 1 := by
  rw [mem_union, mem_strand_iff, mem_strand_iff]
  fin_cases j <;>
    simp [pow_succ, firstStrand, smoothing, diamond, cross, abs_mul, mul_nonneg_iff,
      mul_nonpos_iff] <;>
    rcases abs_cases z.re with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    rcases abs_cases z.im with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> grind

/-! ### Arcs in the square with the corners as ends -/

/-- Arcs through the open square between opposite corners meet. -/
theorem not_disjoint_of_opposite {α β : Set ℂ} {j : Fin 4}
    (hα : Jordan.IsArc α (I ^ (j : ℕ)) (I ^ ((j + 2 : Fin 4) : ℕ)))
    (hαD : α ⊆ {z | |z.re| + |z.im| < 1} ∪ {I ^ (j : ℕ), I ^ ((j + 2 : Fin 4) : ℕ)})
    (hβ : Jordan.IsArc β (I ^ ((j + 1 : Fin 4) : ℕ)) (I ^ ((j + 3 : Fin 4) : ℕ)))
    (hβD : β ⊆ {z | |z.re| + |z.im| < 1} ∪
      {I ^ ((j + 1 : Fin 4) : ℕ), I ^ ((j + 3 : Fin 4) : ℕ)}) : ¬ Disjoint α β := by
  intro hd
  have hinj : Function.Injective fun z : ℂ => I ^ (j : ℕ) * z :=
    mul_right_injective₀ (pow_ne_zero _ I_ne_zero)
  have h2 : I ^ ((j + 2 : Fin 4) : ℕ) = I ^ (j : ℕ) * -1 := by fin_cases j <;> simp [pow_succ]
  have h3 : I ^ ((j + 3 : Fin 4) : ℕ) = I ^ (j : ℕ) * -I := by fin_cases j <;> simp [pow_succ]
  have hA := ((isArc_graph (φ := fun t => 1 - |t|) (by fun_prop) (by norm_num)
    (by norm_num)).symm.image (f := fun z => I ^ (j : ℕ) * z) (by fun_prop) hinj.injOn)
  rw [← h2, mul_one] at hA
  rw [← inside_diamondCurve] at hαD hβD
  have h := isJordanCurve_diamondCurve.right_mem_of_disjoint_crosscuts hA ?_ hα hαD hβ hβD hd ?_ ?_
  · rw [h3, hinj.mem_set_image] at h
    have := h.2
    norm_num at this
  · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    rw [mem_ofPred_eq, abs_re_add_abs_im_I_pow_mul, hz', abs_of_nonneg (sub_nonneg.2 hz)]
    ring
  · rw [I_pow_fin_add_one, hinj.mem_set_image]
    norm_num
  · rw [mem_ofPred_eq, h3, abs_re_add_abs_im_I_pow_mul]
    norm_num

variable {S : Type*} [TopologicalSpace S]

/-- Two pairs of disjoint arcs through the open square with the same ends at the corners give, in a
chart without marked points in the square, ambient isotopic sets. -/
theorem ambientIsotopic_implantPicture_of_isArc [T2Space S] {M : Set S}
    (f : OpenPartialHomeomorph S ℂ) (hD : diamond 1 ⊆ f.target)
    (hM : ∀ x ∈ f.source ∩ M, 1 < |(f x).re| + |(f x).im|) (K : Set S)
    {L L' : Fin 2 → Set ℂ} {a b : Fin 2 → ℂ} (ha : ∀ i, |(a i).re| + |(a i).im| = 1)
    (hb : ∀ i, |(b i).re| + |(b i).im| = 1) (hL : ∀ i, Jordan.IsArc (L i) (a i) (b i))
    (hLD : ∀ i, L i ⊆ {z | |z.re| + |z.im| < 1} ∪ {a i, b i}) (hd : Disjoint (L 0) (L 1))
    (hL' : ∀ i, Jordan.IsArc (L' i) (a i) (b i))
    (hLD' : ∀ i, L' i ⊆ {z | |z.re| + |z.im| < 1} ∪ {a i, b i}) (hd' : Disjoint (L' 0) (L' 1)) :
    AmbientIsotopic M (implantPicture f K (L 0 ∪ L 1)) (implantPicture f K (L' 0 ∪ L' 1)) := by
  have hdisj : ∀ {A : Fin 2 → Set ℂ}, Disjoint (A 0) (A 1) →
      ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, i ≠ j → Disjoint (A i) (A j) := by
    intro A h i _ j _ hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h | exact h.symm
  have hsub : ∀ {A : Fin 2 → Set ℂ}, (∀ i, A i ⊆ {z | |z.re| + |z.im| < 1} ∪ {a i, b i}) →
      A 0 ∪ A 1 ⊆ diamond 1 := by
    have hin : ∀ z ∈ {z : ℂ | |z.re| + |z.im| < 1}, z ∈ diamond 1 := fun z hz =>
      show |z.re| + |z.im| ≤ 1 from le_of_lt hz
    rintro A hA z (hz | hz) <;> rcases hA _ hz with h | rfl | rfl
    exacts [hin _ h, (ha 0).le, (hb 0).le, hin _ h, (ha 1).le, (hb 1).le]
  rw [← inside_diamondCurve] at hLD hLD'
  obtain ⟨H, hHc, hHinj, hHimg, hHfix, hH⟩ := Jordan.exists_homeomorph_cell_of_crosscuts
    Finset.univ isJordanCurve_diamondCurve isJordanCurve_diamondCurve continuousOn_id
    (injOn_id _) (image_id _) L L' a b (fun i _ => hL i) (fun i _ => hLD i) (fun i _ => ha i)
    (fun i _ => hb i) (hdisj hd) (fun i _ => hL' i) (fun i _ => hLD' i) (hdisj hd')
  rw [cell_diamondCurve] at hHc hHinj hHimg
  rw [inside_diamondCurve] at hLD hLD'
  obtain ⟨G, G', hG, hG', hl, hr, hsupp, h0, h1⟩ :=
    exists_isotopy_diamond hHc hHinj hHimg hHfix
  have hP := hsub hLD
  have hP' := hsub hLD'
  refine ambientIsotopic_of_chart f isCompact_square hD G G' hG hG' hl hr hsupp h0
    (fun x hx hfx => not_le_of_gt (hM x hx) hfx) ?_ ?_
  · rw [implantPicture_diff_source f K (hP'.trans hD),
      implantPicture_diff_source f K (hP.trans hD)]
  · rw [image_implantPicture_inter_source f hD K hP',
      image_implantPicture_inter_source f hD K hP, image_union]
    congr 1
    · exact ((image_congr fun z hz => hsupp 1 z hz.2).trans (image_id' _)).symm
    · rw [← hH 0 (Finset.mem_univ _), ← hH 1 (Finset.mem_univ _), ← image_union]
      exact image_congr fun z hz => (h1 z (hP hz)).symm

/-! ### The resolutions -/

/-- The set `N` is obtained from the diagram `K` by **replacing a neighbourhood of the crossing `p`
by a local picture without crossings**: a planar chart `f` at `p` carries `K` to the cross and
has no marked point over the square `|re z| + |im z| ≤ 1`, in the square `N` is the union of two
disjoint arcs that end in its four corners and are inside otherwise, and elsewhere `N` is `K`. -/
def IsUncrossing (M K : Set S) (p : S) (N : Set S) : Prop :=
  ∃ (f : OpenPartialHomeomorph S ℂ) (σ : Equiv.Perm (Fin 4)) (α β : Set ℂ), p ∈ f.source ∧
    f p = 0 ∧ diamond 1 ⊆ f.target ∧ (∀ x ∈ f.source ∩ M, 1 < |(f x).re| + |(f x).im|) ∧
    f '' (K ∩ f.source) = cross ∩ f.target ∧ Disjoint α β ∧
    Jordan.IsArc α (I ^ (σ 0 : ℕ)) (I ^ (σ 1 : ℕ)) ∧
    Jordan.IsArc β (I ^ (σ 2 : ℕ)) (I ^ (σ 3 : ℕ)) ∧
    (∀ z ∈ α ∪ β, |z.re| + |z.im| < 1 ∨ ∃ j : Fin 4, z = I ^ (j : ℕ)) ∧
    N = implantPicture f K (α ∪ β)

/-- The two standard pictures are the resolutions in the chart of twice the size. -/
theorem isResolution_implantPicture {M K : Set S} {p : S} {f : OpenPartialHomeomorph S ℂ}
    (hp : p ∈ f.source) (h0 : f p = 0) (hD : diamond 1 ⊆ f.target)
    (hM : ∀ x ∈ f.source ∩ M, 1 < |(f x).re| + |(f x).im|)
    (hK : f '' (K ∩ f.source) = cross ∩ f.target) :
    IsResolution M K p (implantPicture f K (strand 0 ∪ strand 2))
      (implantPicture f K (strand 1 ∪ strand 3)) := by
  have hs : ∀ j : Fin 4, strand j ∪ strand (j + 2) ⊆ diamond 1 := fun j z hz =>
    ((mem_strand_union_iff j).1 hz).2
  set e := f.transHomeomorph (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero) with he
  have hex : ∀ x, e x = (2 : ℝ) • f x := fun x => rfl
  have hes : e.source = f.source := rfl
  have hpic : ∀ j : Fin 4, e '' (implantPicture f K (strand j ∪ strand (j + 2)) ∩ e.source) =
      smoothing ((-1) ^ (j : ℕ)) ∩ e.target := by
    intro j
    rw [image_inter_source_eq_iff]
    intro x hx
    have hx' : x ∈ f.source := hx
    have h1 : x ∈ implantPicture f K (strand j ∪ strand (j + 2)) ↔
        f x ∈ f '' (implantPicture f K (strand j ∪ strand (j + 2)) ∩ f.source) :=
      ⟨fun h => ⟨x, ⟨h, hx'⟩, rfl⟩, fun ⟨y, hy, hyx⟩ => f.injOn hy.2 hx' hyx ▸ hy.1⟩
    rw [h1, image_implantPicture_inter_source f hD K (hs j), hK, mem_union, mem_strand_union_iff,
      hex, mem_sdiff, mem_inter_iff]
    have h2 := f.map_source hx'
    have h3 : (2 : ℝ) • f x ∈ smoothing ((-1) ^ (j : ℕ)) ↔ f x ∈ cross ∧ f x ∉ diamond 1 ∨
        (2 : ℝ) • f x ∈ smoothing ((-1) ^ (j : ℕ)) ∧ f x ∈ diamond 1 := by
      by_cases h : f x ∈ diamond 1
      · simp [h]
      · have h4 : 1 < |(f x).re| + |(f x).im| := not_le.1 h
        have h5 := abs_re_add_abs_im_smul zero_le_two (f x)
        simp only [h, not_false_eq_true, and_true, and_false, or_false, smoothing, mem_ofPred_eq,
          h5]
        rw [← smul_mem_cross_iff (two_ne_zero (α := ℝ)) (z := f x)]
        grind
    exact ⟨fun h => h3.2 (h.imp_left fun h => ⟨h.1.1, h.2⟩),
      fun h => (h3.1 h).imp_left fun h => ⟨⟨h.1, h2⟩, h.2⟩⟩
  have hdiff : ∀ j : Fin 4, implantPicture f K (strand j ∪ strand (j + 2)) \ f.source =
      K \ f.source := by
    intro j
    rw [implantPicture_diff_source f K ((hs j).trans hD), Set.sdiff_sdiff]
    congr 1
    refine union_eq_right.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact f.map_target (hD hz)
  refine ⟨e, hp, by rw [hex, h0, smul_zero], fun z hz => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).symm z ∈ f.target
    rw [Homeomorph.smulOfNeZero_symm_apply]
    refine hD ?_
    change |_| + |_| ≤ (1 : ℝ)
    have hz' : |z.re| + |z.im| ≤ 1 := hz
    rw [abs_re_add_abs_im_smul (by norm_num)]
    linarith [abs_nonneg z.re, abs_nonneg z.im]
  · rw [hex, abs_re_add_abs_im_smul zero_le_two]
    linarith [hM x hx]
  · rw [image_inter_source_eq_iff]
    intro x hx
    rw [hex, smul_mem_cross_iff two_ne_zero]
    exact (image_inter_source_eq_iff f).1 hK x hx
  · simpa using hpic 0
  · simpa using hpic 1
  · exact hdiff 0
  · exact hdiff 1

/-- Two pairs that make up the corners of a square are opposite or adjacent corners. -/
private theorem corner_cases (σ : Equiv.Perm (Fin 4)) :
    (σ 1 = σ 0 + 2 ∧ (σ 2 = σ 0 + 1 ∧ σ 3 = σ 0 + 3 ∨ σ 3 = σ 0 + 1 ∧ σ 2 = σ 0 + 3)) ∨
    ∃ s : Fin 4, (σ 0 = s ∧ σ 1 = s + 1 ∨ σ 1 = s ∧ σ 0 = s + 1) ∧
      (σ 2 = s + 2 ∧ σ 3 = s + 2 + 1 ∨ σ 3 = s + 2 ∧ σ 2 = s + 2 + 1) := by
  revert σ
  decide

variable {M K N : Set S} {p : S}

/-- **A local picture without crossings is a resolution**, up to an isotopy of the surface. -/
theorem IsUncrossing.exists_isResolution [T2Space S] (h : IsUncrossing M K p N) :
    ∃ K₁ K₂ : Set S, IsResolution M K p K₁ K₂ ∧
      (AmbientIsotopic M N K₁ ∨ AmbientIsotopic M N K₂) := by
  obtain ⟨f, σ, α, β, hp, h0, hD, hM, hK, hd, hα, hβ, hαβ, rfl⟩ := h
  refine ⟨_, _, isResolution_implantPicture hp h0 hD hM hK, ?_⟩
  -- an arc contains no corner but its ends
  have hαD : α ⊆ {z | |z.re| + |z.im| < 1} ∪ {I ^ (σ 0 : ℕ), I ^ (σ 1 : ℕ)} := by
    intro z hz
    rcases hαβ z (Or.inl hz) with h | ⟨j, rfl⟩
    · exact Or.inl h
    · obtain ⟨i, rfl⟩ := σ.surjective j
      fin_cases i
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hβ.left_mem (disjoint_left.1 hd hz)
      · exact absurd hβ.right_mem (disjoint_left.1 hd hz)
  have hβD : β ⊆ {z | |z.re| + |z.im| < 1} ∪ {I ^ (σ 2 : ℕ), I ^ (σ 3 : ℕ)} := by
    intro z hz
    rcases hαβ z (Or.inr hz) with h | ⟨j, rfl⟩
    · exact Or.inl h
    · obtain ⟨i, rfl⟩ := σ.surjective j
      fin_cases i
      · exact absurd hz (disjoint_left.1 hd hα.left_mem)
      · exact absurd hz (disjoint_left.1 hd hα.right_mem)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  rcases corner_cases σ with ⟨h1, h2⟩ | ⟨s, h1, h2⟩
  · -- opposite corners: the arcs would meet
    rw [h1] at hα hαD
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] at hβ hβD
    · exact absurd hd (not_disjoint_of_opposite hα hαD hβ hβD)
    · rw [pair_comm] at hβD
      exact absurd hd (not_disjoint_of_opposite hα hαD hβ.symm hβD)
  · -- adjacent corners
    have hc : ∀ j : Fin 4, |(I ^ (j : ℕ)).re| + |(I ^ (j : ℕ)).im| = 1 := fun j => by
      simpa using abs_re_add_abs_im_I_pow_mul (j : ℕ) 1
    have key : AmbientIsotopic M (implantPicture f K (α ∪ β))
        (implantPicture f K (strand s ∪ strand (s + 2))) := by
      refine ambientIsotopic_implantPicture_of_isArc f hD hM K (L := ![α, β])
        (L' := ![strand s, strand (s + 2)]) (a := ![I ^ (σ 0 : ℕ), I ^ (σ 2 : ℕ)])
        (b := ![I ^ (σ 1 : ℕ), I ^ (σ 3 : ℕ)]) ?_ ?_ ?_ ?_ hd ?_ ?_ (disjoint_strand s) <;>
        rw [Fin.forall_fin_two]
      · exact ⟨hc _, hc _⟩
      · exact ⟨hc _, hc _⟩
      · exact ⟨hα, hβ⟩
      · exact ⟨hαD, hβD⟩
      · refine ⟨?_, ?_⟩
        · rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> simp only [Matrix.cons_val_zero, h1, h1']
          exacts [isArc_strand s, (isArc_strand s).symm]
        · rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> simp only [Matrix.cons_val_one, h2, h2']
          exacts [isArc_strand _, (isArc_strand _).symm]
      · refine ⟨?_, ?_⟩
        · rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> simp only [Matrix.cons_val_zero, h1, h1']
          exacts [strand_subset s, pair_comm (I ^ (s : ℕ)) _ ▸ strand_subset s]
        · rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> simp only [Matrix.cons_val_one, h2, h2']
          exacts [strand_subset _, pair_comm (I ^ ((s + 2 : Fin 4) : ℕ)) _ ▸ strand_subset _]
    fin_cases s
    · exact Or.inl key
    · exact Or.inr key
    · exact Or.inl (union_comm (strand 0) (strand 2) ▸ key)
    · exact Or.inr (union_comm (strand 1) (strand 3) ▸ key)

/-- The resolutions replace a neighbourhood of the crossing by local pictures without crossings, up
to an isotopy of the surface. -/
theorem exists_isUncrossing [T2Space S] (hM : IsClosed M) {K₁ K₂ : Set S}
    (h : IsResolution M K p K₁ K₂) : (∃ N, IsUncrossing M K p N ∧ AmbientIsotopic M K₁ N) ∧
      ∃ N, IsUncrossing M K p N ∧ AmbientIsotopic M K₂ N := by
  obtain ⟨f, c, hc, hc1, hp, h0, hD, hMf, hK, rfl, rfl⟩ := h.exists_chart hM
  have hhalf : (0 : ℝ) < 2⁻¹ ∧ (2⁻¹ : ℝ) < 1 := by norm_num
  have hpic : ∀ j : Fin 4, IsUncrossing M K p (implantPicture f K (strand j ∪ strand (j + 2))) := by
    refine fun j => ⟨f, (Equiv.addLeft j), _, _, hp, h0, hD, hMf, hK, disjoint_strand j, ?_, ?_, ?_,
      rfl⟩
    · simpa using isArc_strand j
    · simpa [add_assoc] using isArc_strand (j + 2)
    · rintro z (hz | hz) <;> rcases strand_subset _ hz with h | rfl | rfl
      exacts [Or.inl h, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inl h, Or.inr ⟨_, rfl⟩,
        Or.inr ⟨_, rfl⟩]
  have hset : ∀ j : Fin 4, strand j ∪ strand (j + 2) =
      {z : ℂ | ((2⁻¹ : ℝ)⁻¹ : ℝ) • z ∈ smoothing ((-1) ^ (j : ℕ))} ∩ diamond 1 := fun j => by
    ext z
    rw [mem_strand_union_iff, inv_inv]
    rfl
  have hiso := fun s => ambientIsotopic_implantPicture f hD hMf (isArcSystem_stdArc hc hc1)
    (isArcSystem_stdArc hhalf.1 hhalf.2) s K
  refine ⟨⟨_, hpic 0, ?_⟩, _, hpic 1, ?_⟩
  · rw [hset 0]
    simpa [picture_stdArc_zero hhalf.1 hhalf.2] using hiso 0
  · rw [hset 1]
    simpa [picture_stdArc_one hhalf.1 hhalf.2] using hiso 1

/-- **The resolutions of a crossing** are, up to isotopies of the surface, the diagrams in which a
neighbourhood of the crossing is replaced by a local picture without crossings. -/
theorem exists_isResolution_iff [T2Space S] (hM : IsClosed M) :
    (∃ K₁ K₂ : Set S, IsResolution M K p K₁ K₂ ∧
      (AmbientIsotopic M N K₁ ∨ AmbientIsotopic M N K₂)) ↔
    ∃ N' : Set S, IsUncrossing M K p N' ∧ AmbientIsotopic M N N' := by
  constructor
  · rintro ⟨K₁, K₂, h, h' | h'⟩
    · obtain ⟨⟨N', hN', hK⟩, -⟩ := exists_isUncrossing hM h
      exact ⟨N', hN', exists_isotopy_trans h' hK⟩
    · obtain ⟨-, N', hN', hK⟩ := exists_isUncrossing hM h
      exact ⟨N', hN', exists_isotopy_trans h' hK⟩
  · rintro ⟨N', h, h'⟩
    obtain ⟨K₁, K₂, hK, hN⟩ := h.exists_isResolution
    exact ⟨K₁, K₂, hK, hN.imp (exists_isotopy_trans h') (exists_isotopy_trans h')⟩

end Checks.MarkedSurface
