import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ThickThin
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Topology
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Limit sets in the boundary plane

For a set of elements of a group of finite covolume with a cusp cover we take the accumulation
points in the boundary plane of the orbit of `(0, 1)`. A point of the plane that is no cusp is
reached by the labels of every sequence of points tending to it: the translates of the domain
that a small Euclidean neighbourhood of such a point meets are small. So two sets of labels that
share such a limit have neighbouring labels with the same limit.

## Main results

* `Manifold3.JSJBridge.tendsto_label`
* `Manifold3.JSJBridge.mem_limitSet_of_crossing`
* `Manifold3.JSJBridge.finite_limitSet_of_commute`
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups ComplexConjugate Pointwise

namespace Manifold3.JSJBridge

open Canon Canon.UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {ι : Type*}
  {X : Type*} [TopologicalSpace X]

/-- The base point `(0, 1)`. -/
abbrev origin : UpperHalfSpace3 := default

/-! ### Euclidean coordinates -/

/-- The horizontal coordinate and the height. -/
def coord (p : UpperHalfSpace3) : ℂ × ℝ := (p.base, p.height)

/-- A point within a hyperbolic distance of a low point is low and near it. -/
theorem norm_base_sub_le {p q : UpperHalfSpace3} {R : ℝ} (h : dist p q ≤ R) :
    ‖q.base - p.base‖ ≤ 2 * p.height * Real.cosh R ∧ q.height ≤ 2 * p.height * Real.cosh R := by
  have hp := p.height_pos
  have hR : 0 ≤ R := dist_nonneg.trans h
  have hc : Real.cosh (dist p q) ≤ Real.cosh R :=
    Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hR])
  have h1 := Real.one_le_cosh (dist p q)
  refine ⟨(pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_,
    (height_le p q).trans (by gcongr)⟩
  have h2 := sq_dist_toEuclidean_le p q
  rw [sq_dist_toEuclidean] at h2
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  have h3 : Real.cosh (dist p q) * (Real.cosh (dist p q) - 1) ≤ Real.cosh R * Real.cosh R :=
    mul_le_mul hc (by linarith) (by linarith) (by linarith)
  nlinarith [sq_nonneg (p.height - q.height),
    mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * p.height ^ 2)]

/-- Points at bounded distance from a sequence tending to the plane tend to the same limit. -/
theorem tendsto_coord_of_dist_le {α : Type*} {l : Filter α} {p q : α → UpperHalfSpace3} {z : ℂ}
    {R : ℝ} (hp : Tendsto (fun n => coord (p n)) l (𝓝 (z, 0)))
    (h : ∀ n, dist (p n) (q n) ≤ R) : Tendsto (fun n => coord (q n)) l (𝓝 (z, 0)) := by
  have hb : Tendsto (fun n => (p n).base) l (𝓝 z) := hp.fst_nhds
  have hh : Tendsto (fun n => (p n).height) l (𝓝 0) := hp.snd_nhds
  have hbound : Tendsto (fun n => 2 * (p n).height * Real.cosh R) l (𝓝 0) := by
    simpa using (hh.const_mul 2).mul_const (Real.cosh R)
  refine Tendsto.prodMk_nhds ?_ (squeeze_zero (fun n => (q n).height_pos.le)
    (fun n => (norm_base_sub_le (h n)).2) hbound)
  have hd : Tendsto (fun n => (q n).base - (p n).base) l (𝓝 0) :=
    squeeze_zero_norm (fun n => (norm_base_sub_le (h n)).1) hbound
  simpa using hd.add hb

/-- The base of an image point satisfies the equation of the Möbius transformation up to the
heights. -/
theorem base_smul_mul (A : SL(2, ℂ)) (p : UpperHalfSpace3) :
    (A • p).base * (A 1 0 * p.base + A 1 1) - (A • p).height * p.height * conj (A 1 0) =
      A 0 0 * p.base + A 0 1 := by
  have hN : (p.heightFactor A : ℂ) ≠ 0 := by exact_mod_cast (p.heightFactor_pos A).ne'
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  rw [smul_def]
  simp only [poincareExtension, Complex.ofReal_div]
  field_simp
  simp only [heightFactor, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    ← Complex.mul_conj, map_add, map_mul]
  linear_combination (conj (A 1 0) * (p.height : ℂ) ^ 2) * hdet

/-- The height of a preimage. -/
theorem height_inv_smul (M : SL(2, ℂ)) (p : UpperHalfSpace3) :
    (M⁻¹ • p).height = p.height / (Complex.normSq (M 1 0 * p.base - M 0 0) +
      Complex.normSq (M 1 0) * p.height ^ 2) := by
  rw [smul_def]
  simp only [poincareExtension, heightFactor]
  have h1 : (M⁻¹ : SL(2, ℂ)) 1 0 = -M 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have h2 : (M⁻¹ : SL(2, ℂ)) 1 1 = M 0 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rw [h1, h2, Complex.normSq_neg, ← Complex.normSq_neg (-M 1 0 * p.base + M 0 0)]
  ring_nf

/-- The denominator of the height of a preimage is positive. -/
theorem denom_inv_pos (M : SL(2, ℂ)) (p : UpperHalfSpace3) :
    0 < Complex.normSq (M 1 0 * p.base - M 0 0) + Complex.normSq (M 1 0) * p.height ^ 2 := by
  have h := (M⁻¹ • p).height_pos
  rw [height_inv_smul] at h
  exact (div_pos_iff_of_pos_left p.height_pos).1 h

/-- Heights in a horoball as an inequality. -/
theorem le_height_inv_smul_iff (M : SL(2, ℂ)) (p : UpperHalfSpace3) (h : ℝ) :
    h ≤ (M⁻¹ • p).height ↔ h * (Complex.normSq (M 1 0 * p.base - M 0 0) +
      Complex.normSq (M 1 0) * p.height ^ 2) ≤ p.height := by
  rw [height_inv_smul, le_div_iff₀ (denom_inv_pos M p)]

/-- Heights in an open horoball as an inequality. -/
theorem lt_height_inv_smul_iff (M : SL(2, ℂ)) (p : UpperHalfSpace3) (h : ℝ) :
    h < (M⁻¹ • p).height ↔ h * (Complex.normSq (M 1 0 * p.base - M 0 0) +
      Complex.normSq (M 1 0) * p.height ^ 2) < p.height := by
  rw [height_inv_smul, lt_div_iff₀ (denom_inv_pos M p)]

/-- The point at height `ε / 2` over a point near a big horoball that is very low is inside. -/
theorem lt_height_inv_smul_of_big {M : SL(2, ℂ)} {p : UpperHalfSpace3} {h ε : ℝ} {x : ℂ}
    (hh : 0 < h) (hε : 0 < ε) (hp : h ≤ (M⁻¹ • p).height)
    (hbig : h * Complex.normSq (M 1 0) * ε ≤ 1) (ht : p.height < ε / 144)
    (hx : ‖x - p.base‖ < ε / 12) :
    h < (M⁻¹ • (⟨x, ε / 2, half_pos hε⟩ : UpperHalfSpace3)).height := by
  rw [le_height_inv_smul_iff] at hp
  rw [lt_height_inv_smul_iff]
  set c := Complex.normSq (M 1 0)
  have hc : 0 ≤ c := Complex.normSq_nonneg _
  have hd : Complex.normSq (x - p.base) ≤ ε ^ 2 / 144 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg (x - p.base)]
  have hsum : Complex.normSq (M 1 0 * x - M 0 0) ≤
      2 * Complex.normSq (M 1 0 * p.base - M 0 0) + 2 * (c * Complex.normSq (x - p.base)) := by
    rw [← map_mul, show M 1 0 * x - M 0 0 =
      (M 1 0 * p.base - M 0 0) + M 1 0 * (x - p.base) by ring]
    generalize M 1 0 * p.base - M 0 0 = u
    generalize M 1 0 * (x - p.base) = v
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    nlinarith [sq_nonneg (u.re - v.re), sq_nonneg (u.im - v.im)]
  have h1 : h * (c * Complex.normSq (x - p.base)) ≤ ε / 144 := by
    calc h * (c * Complex.normSq (x - p.base)) ≤ h * (c * (ε ^ 2 / 144)) := by gcongr
      _ = (h * c * ε) * (ε / 144) := by ring
      _ ≤ 1 * (ε / 144) := by gcongr
      _ = ε / 144 := one_mul _
  have h2 : h * (c * (ε / 2) ^ 2) ≤ ε / 4 := by
    calc h * (c * (ε / 2) ^ 2) = (h * c * ε) * (ε / 4) := by ring
      _ ≤ 1 * (ε / 4) := by gcongr
      _ = ε / 4 := one_mul _
  have h3 : 0 ≤ h * (c * p.height ^ 2) := by positivity
  have h4 := mul_le_mul_of_nonneg_left hsum hh.le
  nlinarith

/-- A small horoball lies near the point at which it touches the plane. -/
theorem norm_sub_le_of_small {M : SL(2, ℂ)} {p : UpperHalfSpace3} {h ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε) (hp : h ≤ (M⁻¹ • p).height)
    (hsmall : 1 < h * Complex.normSq (M 1 0) * ε) :
    ‖p.base - M 0 0 / M 1 0‖ ≤ ε ∧ p.height ≤ ε := by
  rw [le_height_inv_smul_iff] at hp
  have hc : 0 < Complex.normSq (M 1 0) := by
    by_contra hn
    have := le_antisymm (not_lt.1 hn) (Complex.normSq_nonneg (M 1 0))
    rw [this] at hsmall
    linarith
  set c := Complex.normSq (M 1 0)
  have hc0 : M 1 0 ≠ 0 := Complex.normSq_pos.1 hc
  have he : Complex.normSq (M 1 0 * p.base - M 0 0) =
      c * Complex.normSq (p.base - M 0 0 / M 1 0) := by
    rw [← map_mul]
    congr 1
    field_simp
  have ht : p.height ≤ ε := by
    by_contra hlt
    have h1 : h * c * p.height ≤ 1 := by
      have := Complex.normSq_nonneg (M 1 0 * p.base - M 0 0)
      nlinarith [p.height_pos]
    nlinarith [mul_pos hh hc]
  refine ⟨(pow_le_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 ?_, ht⟩
  rw [Complex.sq_norm]
  rw [he] at hp
  have hN := Complex.normSq_nonneg (p.base - M 0 0 / M 1 0)
  by_contra hlt
  nlinarith [mul_pos hh hc, sq_nonneg p.height]

/-! ### A closed domain of a cusp cover -/

/-- The parallelogram of a cusp. -/
def para (C : CuspCover Γ ι) (i : ι) : Set ℂ :=
  (fun x : ℝ × ℝ => (x.1 : ℂ) * C.first i + x.2 * C.second i) '' (Icc 0 1 ×ˢ Icc 0 1)

theorem isCompact_para (C : CuspCover Γ ι) (i : ι) : IsCompact (para C i) :=
  (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

/-- The part of a cusp over its parallelogram above a height. -/
def box (C : CuspCover Γ ι) (i : ι) (h : ℝ) : Set UpperHalfSpace3 :=
  {p | ((C.frame i)⁻¹ • p).base ∈ para C i ∧ h ≤ ((C.frame i)⁻¹ • p).height}

theorem isClosed_box (C : CuspCover Γ ι) (i : ι) (h : ℝ) : IsClosed (box C i h) :=
  ((isCompact_para C i).isClosed.preimage
      (continuous_base.comp (continuous_const_smul (C.frame i)⁻¹))).inter
    (isClosed_le continuous_const (continuous_height.comp (continuous_const_smul (C.frame i)⁻¹)))

/-- A closed set meeting every orbit: the core, the base point and the boxes over the
parallelograms. -/
def domain (C : CuspCover Γ ι) : Set UpperHalfSpace3 :=
  insert origin C.core ∪ ⋃ i, box C i (C.height i)

/-- The elements that move the domain to a set meeting it. -/
def neighbours (C : CuspCover Γ ι) : Set Γ :=
  {f | ∃ p ∈ domain C, f⁻¹ • p ∈ domain C}

theorem default_mem_domain (C : CuspCover Γ ι) : origin ∈ domain C := Or.inl (mem_insert _ _)

theorem isClosed_domain [Finite ι] (C : CuspCover Γ ι) : IsClosed (domain C) :=
  ((C.isCompact_core.insert _).isClosed).union (isClosed_iUnion_of_finite fun i => isClosed_box C i _)

/-- Every orbit meets the domain. -/
theorem exists_mem_domain (C : CuspCover Γ ι) (p : UpperHalfSpace3) :
    ∃ γ : Γ, γ⁻¹ • p ∈ domain C := by
  obtain ⟨γ, hγ | ⟨i, hi⟩⟩ := C.exists_smul_mem p
  · exact ⟨γ⁻¹, by rw [inv_inv]; exact Or.inl (mem_insert_of_mem _ hγ)⟩
  obtain ⟨x, hx⟩ := C.exists_coordinates i ((C.frame i)⁻¹ • γ • p).base
  refine ⟨(C.translation i (-⌊x.1⌋) (-⌊x.2⌋) * γ)⁻¹, ?_⟩
  rw [inv_inv, mul_smul]
  refine Or.inr (mem_iUnion.2 ⟨i, ?_, ?_⟩)
  · refine ⟨(Int.fract x.1, Int.fract x.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    rw [C.inv_smul_translation_smul, translationMatrix_smul_base, hx]
    simp [← Int.self_sub_floor]
    ring
  · rw [C.height_translation_smul]
    exact hi.le

/-- A slab over a compact set is compact. -/
theorem isCompact_slab {P : Set ℂ} (hP : IsCompact P) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsCompact {p : UpperHalfSpace3 | p.base ∈ P ∧ p.height ∈ Icc a b} := by
  have : {p : UpperHalfSpace3 | p.base ∈ P ∧ p.height ∈ Icc a b} =
      (fun x : ℂ × Icc a b => (⟨x.1, x.2, ha.trans_le x.2.2.1⟩ : UpperHalfSpace3)) ''
        (P ×ˢ univ) := by
    ext p
    exact ⟨fun h => ⟨(p.base, ⟨p.height, h.2⟩), ⟨h.1, trivial⟩, rfl⟩,
      fun ⟨x, hx, hxp⟩ => hxp ▸ ⟨hx.1, x.2.2⟩⟩
  rw [this]
  exact (hP.prod isCompact_univ).image
    (continuous_mk continuous_fst (continuous_subtype_val.comp continuous_snd) _)

/-- The compact part of the domain. -/
def middle (C : CuspCover Γ ι) : Set UpperHalfSpace3 :=
  insert origin C.core ∪ ⋃ i, (fun q => C.frame i • q) ''
    {q | q.base ∈ para C i ∧ q.height ∈ Icc (C.height i) (2 * C.height i)}

theorem isCompact_middle [Finite ι] (C : CuspCover Γ ι) : IsCompact (middle C) :=
  (C.isCompact_core.insert _).union (isCompact_iUnion fun i =>
    (isCompact_slab (isCompact_para C i) (C.height_pos i) _).image (continuous_const_smul _))

theorem domain_subset (C : CuspCover Γ ι) :
    domain C ⊆ middle C ∪ ⋃ i, box C i (2 * C.height i) := by
  rintro p (hp | hp)
  · exact Or.inl (Or.inl hp)
  obtain ⟨i, hb, hh⟩ := mem_iUnion.1 hp
  rcases le_or_gt (2 * C.height i) ((C.frame i)⁻¹ • p).height with h | h
  · exact Or.inr (mem_iUnion.2 ⟨i, hb, h⟩)
  · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, _, ⟨hb, hh, h.le⟩, smul_inv_smul _ _⟩))

section Finite

variable (hΓ : IsUniformizingGroup Γ X)
include hΓ

/-- Finitely many elements move a compact set into a compact set. -/
theorem finite_smul_mem {K L : Set UpperHalfSpace3} (hK : IsCompact K) (hL : IsCompact L) :
    {γ : Γ | ∃ p ∈ K, γ • p ∈ L}.Finite := by
  have := hΓ.properlyDiscontinuous
  exact (finite_disjoint_inter_image (Γ := Γ) hK hL).subset
    fun γ ⟨p, hp, hq⟩ => ⟨γ • p, ⟨p, hp, rfl⟩, hq⟩

/-- Finitely many translates of a high box meet a compact set. -/
theorem finite_inv_smul_mem_box (C : CuspCover Γ ι) (i : ι) {K : Set UpperHalfSpace3}
    (hK : IsCompact K) :
    {γ : Γ | ∃ p ∈ K, γ⁻¹ • p ∈ box C i (2 * C.height i)}.Finite := by
  have hr : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hloc : ∀ p₀, {γ : Γ | ∃ p ∈ Metric.ball p₀ (Real.log 2),
      γ⁻¹ • p ∈ box C i (2 * C.height i)}.Finite := by
    intro p₀
    rcases Set.eq_empty_or_nonempty {γ : Γ | ∃ p ∈ Metric.ball p₀ (Real.log 2),
      γ⁻¹ • p ∈ box C i (2 * C.height i)} with he | ⟨f, hf⟩
    · rw [he]; exact finite_empty
    have high : ∀ γ : Γ, (∃ p ∈ Metric.ball p₀ (Real.log 2),
        γ⁻¹ • p ∈ box C i (2 * C.height i)) →
        C.height i < ((C.frame i)⁻¹ • γ⁻¹ • p₀).height := by
      rintro γ ⟨p, hp, -, hh⟩
      have h1 := height_le_exp_dist ((C.frame i)⁻¹ • γ⁻¹ • p₀) ((C.frame i)⁻¹ • γ⁻¹ • p)
      rw [dist_smul, show dist (γ⁻¹ • p₀) (γ⁻¹ • p) = dist p₀ p from (γ⁻¹ : Γ).1.dist_eq _ _]
        at h1
      have h2 : Real.exp (dist p₀ p) < 2 := by
        have hd : dist p₀ p < Real.log 2 := by rw [dist_comm]; exact hp
        simpa [Real.exp_log two_pos] using Real.exp_lt_exp.2 hd
      nlinarith [((C.frame i)⁻¹ • γ⁻¹ • p₀).height_pos]
    set H := ((C.frame i)⁻¹ • f⁻¹ • p₀).height
    obtain ⟨B, hB⟩ := (isCompact_para C i).isBounded.subset_closedBall 0
    have hL := (isCompact_slab (isCompact_closedBall (0 : ℂ) (B + 2 * H * Real.cosh (Real.log 2)))
      ((C.frame i)⁻¹ • f⁻¹ • p₀).height_pos H).image (continuous_const_smul (C.frame i))
    refine ((finite_smul_mem hΓ (isCompact_singleton (x := p₀)) hL).preimage
      inv_injective.injOn).subset ?_
    rintro γ ⟨p, hp, hb, hh⟩
    obtain ⟨-, m, n, hmn⟩ := C.eq_translation_mul_of_mem (high f hf) (high γ ⟨p, hp, hb, hh⟩)
    have hH : ((C.frame i)⁻¹ • γ⁻¹ • p₀).height = H := by
      rw [hmn, mul_smul, C.height_translation_smul]
    refine ⟨p₀, rfl, (C.frame i)⁻¹ • γ⁻¹ • p₀, ⟨?_, hH.ge, hH.le⟩, smul_inv_smul _ _⟩
    have hd : dist ((C.frame i)⁻¹ • γ⁻¹ • p₀) ((C.frame i)⁻¹ • γ⁻¹ • p) ≤ Real.log 2 := by
      rw [dist_smul, show dist (γ⁻¹ • p₀) (γ⁻¹ • p) = dist p₀ p from (γ⁻¹ : Γ).1.dist_eq _ _,
        dist_comm]
      exact hp.le
    obtain ⟨h3, -⟩ := norm_base_sub_le hd
    rw [hH] at h3
    have h4 := mem_closedBall_zero_iff.1 (hB hb)
    rw [mem_closedBall_zero_iff]
    have h5 := norm_sub_norm_le ((C.frame i)⁻¹ • γ⁻¹ • p₀).base ((C.frame i)⁻¹ • γ⁻¹ • p).base
    rw [norm_sub_rev] at h5
    linarith
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun p => Metric.ball p (Real.log 2))
    fun p _ => Metric.ball_mem_nhds p hr
  refine (t.finite_toSet.biUnion fun p₀ _ => hloc p₀).subset ?_
  rintro γ ⟨p, hp, hγ⟩
  obtain ⟨p₀, hp₀, hpp⟩ := mem_iUnion₂.1 (ht hp)
  exact mem_iUnion₂.2 ⟨p₀, hp₀, p, hpp, hγ⟩

/-- Finitely many translates of the domain meet a compact set. -/
theorem finite_inv_smul_mem_domain [Finite ι] (C : CuspCover Γ ι) {K : Set UpperHalfSpace3}
    (hK : IsCompact K) : {γ : Γ | ∃ p ∈ K, γ⁻¹ • p ∈ domain C}.Finite := by
  refine (((finite_smul_mem hΓ hK (isCompact_middle C)).preimage inv_injective.injOn).union
    (finite_iUnion fun i => finite_inv_smul_mem_box hΓ C i hK)).subset ?_
  rintro γ ⟨p, hp, hγ⟩
  rcases domain_subset C hγ with h | h
  · exact Or.inl ⟨p, hp, h⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact Or.inr (mem_iUnion.2 ⟨i, p, hp, hi⟩)

/-- Two high boxes have finitely many translates meeting. -/
theorem finite_box_inter_box (C : CuspCover Γ ι) (i k : ι) :
    {γ : Γ | ∃ p ∈ box C i (2 * C.height i), γ⁻¹ • p ∈ box C k (2 * C.height k)}.Finite := by
  obtain ⟨B, hB⟩ := (isCompact_para C i).isBounded.subset_closedBall 0
  have hL := (isCompact_slab (isCompact_closedBall (0 : ℂ) (B + B)) one_pos 1).image
    (continuous_const_smul (C.frame i))
  refine ((finite_smul_mem hΓ (isCompact_singleton (x := C.frame i • origin)) hL).preimage
    inv_injective.injOn).subset ?_
  rintro γ ⟨p, ⟨hb, hh⟩, hb', hh'⟩
  obtain ⟨rfl, m, n, hmn⟩ := C.eq_of_mem i k γ⁻¹ p
    (by linarith [C.height_pos i]) (by linarith [C.height_pos k])
  set u : ℂ := m * C.first i + n * C.second i
  have hb'' : ((C.frame i)⁻¹ • γ⁻¹ • p).base = ((C.frame i)⁻¹ • p).base + u := by
    change ((C.frame i)⁻¹ • (γ⁻¹ : Γ).1 p).base = _
    rw [hmn, inv_smul_frameTranslation, translationMatrix_smul_base]
  refine ⟨_, rfl, translationMatrix u • origin, ⟨?_, ?_⟩, ?_⟩
  · rw [translationMatrix_smul_base, show (default : UpperHalfSpace3).base = 0 from rfl,
      zero_add, mem_closedBall_zero_iff]
    have h1 := mem_closedBall_zero_iff.1 (hB hb)
    have h2 := mem_closedBall_zero_iff.1 (hB hb')
    rw [hb''] at h2
    have h3 := norm_sub_le (((C.frame i)⁻¹ • p).base + u) ((C.frame i)⁻¹ • p).base
    rw [add_sub_cancel_left] at h3
    linarith
  · rw [translationMatrix_smul_height]
    exact ⟨le_rfl, le_rfl⟩
  · show C.frame i • translationMatrix u • origin = (γ⁻¹ : Γ).1 (C.frame i • origin)
    rw [hmn, frameTranslation, toIsometryEquiv_apply, mul_smul, mul_smul, inv_smul_smul]

/-- The domain has finitely many neighbours. -/
theorem finite_neighbours [Finite ι] (C : CuspCover Γ ι) : (neighbours C).Finite := by
  refine ((finite_inv_smul_mem_domain hΓ C (isCompact_middle C)).union
    ((finite_iUnion fun i => (finite_inv_smul_mem_box hΓ C i (isCompact_middle C)).preimage
      inv_injective.injOn).union
    (finite_iUnion fun i => finite_iUnion fun k => finite_box_inter_box hΓ C i k))).subset ?_
  rintro γ ⟨p, hp, hγ⟩
  rcases domain_subset C hp with h | h
  · exact Or.inl ⟨p, h, hγ⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  rcases domain_subset C hγ with h' | h'
  · exact Or.inr (Or.inl (mem_iUnion.2 ⟨i, γ⁻¹ • p, h',
      by rw [inv_inv, smul_inv_smul]; exact hi⟩))
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h'
    exact Or.inr (Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, p, hi, hk⟩⟩))

/-- The union of the translates by any set of elements is closed. -/
theorem isClosed_biUnion_smul_domain [Finite ι] (C : CuspCover Γ ι) (A : Set Γ) :
    IsClosed (⋃ γ ∈ A, {p : UpperHalfSpace3 | γ⁻¹ • p ∈ domain C}) := by
  have hlf : LocallyFinite fun γ : Γ => {p : UpperHalfSpace3 | γ⁻¹ • p ∈ domain C} := fun p =>
    ⟨Metric.closedBall p 1, Metric.closedBall_mem_nhds p one_pos,
      (finite_inv_smul_mem_domain hΓ C (isCompact_closedBall p 1)).subset
        fun γ ⟨q, hq, hq'⟩ => ⟨q, hq', hq⟩⟩
  rw [biUnion_eq_iUnion]
  refine (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun γ => ?_
  have hc : Continuous fun p : UpperHalfSpace3 => (γ : Γ)⁻¹ • p :=
    ((γ : Γ)⁻¹ : Γ).1.continuous
  exact (isClosed_domain C).preimage hc

end Finite

/-! ### Cusps and shadows -/

section Shadow

variable (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)

/-- A matrix of the horoball of a cusp moved by an element. -/
def cuspMatrix (C : CuspCover Γ ι) (γ : Γ) (i : ι) : SL(2, ℂ) :=
  (hlift γ).choose * C.frame i

/-- Heights in a moved horoball. -/
theorem cuspMatrix_inv_smul (C : CuspCover Γ ι) (γ : Γ) (i : ι) (p : UpperHalfSpace3) :
    (cuspMatrix hlift C γ i)⁻¹ • p = (C.frame i)⁻¹ • γ⁻¹ • p := by
  rw [cuspMatrix, mul_inv_rev, mul_smul]
  congr 1
  rw [inv_smul_eq_iff]
  show p = toIsometryEquiv (hlift γ).choose (γ⁻¹ • p)
  rw [(hlift γ).choose_spec]
  exact (smul_inv_smul γ p).symm

/-- The points at which the moved horoballs touch the plane. -/
def cuspPoints (C : CuspCover Γ ι) : Set ℂ :=
  range fun x : Γ × ι => cuspMatrix hlift C x.1 x.2 0 0 / cuspMatrix hlift C x.1 x.2 1 0

include hlift in
theorem countable_cuspPoints [Finite ι] (hΓ : IsUniformizingGroup Γ X) (C : CuspCover Γ ι) :
    (cuspPoints hlift C).Countable := by
  have := hΓ.countable
  exact countable_range _

/-- Moved horoballs with a common point have the same heights. -/
theorem height_eq_of_common (C : CuspCover Γ ι) {γ δ : Γ} {i k : ι} {P : UpperHalfSpace3}
    (h₁ : C.height i < ((C.frame i)⁻¹ • γ⁻¹ • P).height)
    (h₂ : C.height k < ((C.frame k)⁻¹ • δ⁻¹ • P).height) :
    k = i ∧ ∀ q : UpperHalfSpace3, ((C.frame k)⁻¹ • δ⁻¹ • q).height = ((C.frame i)⁻¹ • γ⁻¹ • q).height := by
  obtain ⟨rfl, m, n, hmn⟩ := C.eq_translation_mul_of_mem h₁ h₂
  exact ⟨rfl, fun q => by rw [hmn, mul_smul, C.height_translation_smul]⟩

/-- Off the cusps the labels of points tending to the plane have orbit points with the same
limit. -/
theorem tendsto_label [Finite ι] (C : CuspCover Γ ι) {p : ℕ → UpperHalfSpace3} {γ : ℕ → Γ}
    {z : ℂ} (hp : Tendsto (fun n => coord (p n)) atTop (𝓝 (z, 0)))
    (hz : z ∉ cuspPoints hlift C) (hD : ∀ n, (γ n)⁻¹ • p n ∈ domain C) :
    Tendsto (fun n => coord (γ n • origin)) atTop (𝓝 (z, 0)) := by
  have hb : Tendsto (fun n => (p n).base) atTop (𝓝 z) := hp.fst_nhds
  have ht : Tendsto (fun n => (p n).height) atTop (𝓝 0) := hp.snd_nhds
  -- eventually the horoballs met are small
  have hsmall : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i,
      C.height i ≤ ((C.frame i)⁻¹ • (γ n)⁻¹ • p n).height →
        1 < C.height i * Complex.normSq (cuspMatrix hlift C (γ n) i 1 0) * ε := by
    intro ε hε
    by_contra hcon
    have hlate : ∀ᶠ n in atTop, (p n).height < ε / 144 ∧ ‖z - (p n).base‖ < ε / 12 :=
      (ht.eventually (Iio_mem_nhds (by positivity))).and (by
        filter_upwards [hb.eventually (Metric.ball_mem_nhds z (by positivity : 0 < ε / 12))]
          with n hn
        rw [← dist_eq_norm, dist_comm]; exact hn)
    have hfreq := (not_eventually.1 hcon).and_eventually hlate
    have hin : ∀ n i, C.height i ≤ ((C.frame i)⁻¹ • (γ n)⁻¹ • p n).height →
        C.height i * Complex.normSq (cuspMatrix hlift C (γ n) i 1 0) * ε ≤ 1 →
        (p n).height < ε / 144 → ‖z - (p n).base‖ < ε / 12 →
        C.height i < ((C.frame i)⁻¹ • (γ n)⁻¹ •
          (⟨z, ε / 2, half_pos hε⟩ : UpperHalfSpace3)).height := fun n i h1 h2 h3 h4 => by
      rw [← cuspMatrix_inv_smul hlift] at h1 ⊢
      exact lt_height_inv_smul_of_big (C.height_pos i) hε h1 h2 h3 h4
    obtain ⟨n₀, hn₀, ht₀, hz₀⟩ := hfreq.exists
    push Not at hn₀
    obtain ⟨i₀, hi₀, hbig₀⟩ := hn₀
    set M := cuspMatrix hlift C (γ n₀) i₀ with hM
    have hclosed : IsClosed {x : ℂ × ℝ | C.height i₀ * (Complex.normSq (M 1 0 * x.1 - M 0 0) +
        Complex.normSq (M 1 0) * x.2 ^ 2) ≤ x.2} := by
      refine isClosed_le ?_ continuous_snd
      have := Complex.continuous_normSq
      fun_prop
    have hmem := hclosed.mem_of_frequently_of_tendsto (hfreq.mono ?_) hp
    swap
    · rintro n ⟨hn, htn, hzn⟩
      push Not at hn
      obtain ⟨i, hi, hbig⟩ := hn
      obtain ⟨rfl, hh⟩ := height_eq_of_common C (hin n₀ i₀ hi₀ hbig₀ ht₀ hz₀)
        (hin n i hi hbig htn hzn)
      rw [hh, ← cuspMatrix_inv_smul hlift, le_height_inv_smul_iff] at hi
      exact hi
    have h0 : Complex.normSq (M 1 0 * z - M 0 0) ≤ 0 := by
      have h1 : C.height i₀ * (Complex.normSq (M 1 0 * z - M 0 0) +
        Complex.normSq (M 1 0) * (0 : ℝ) ^ 2) ≤ 0 := hmem
      nlinarith [C.height_pos i₀]
    have h1 : M 1 0 * z - M 0 0 = 0 :=
      Complex.normSq_eq_zero.1 (le_antisymm h0 (Complex.normSq_nonneg _))
    have hc : M 1 0 ≠ 0 := fun hc => by
      have hdet := M.det_coe
      rw [Matrix.det_fin_two, hc] at hdet
      rw [hc, zero_mul, zero_sub, neg_eq_zero] at h1
      simp [h1] at hdet
    refine hz ⟨(γ n₀, i₀), ?_⟩
    show M 0 0 / M 1 0 = z
    rw [div_eq_iff hc, mul_comm]
    exact (sub_eq_zero.1 h1).symm
  -- the foot of the label under the point
  have hfoot : ∀ n, ∃ y : UpperHalfSpace3,
      ((γ n)⁻¹ • y ∈ insert origin C.core ∪ ⋃ i, (fun q => C.frame i • q) ''
        {q | q.base ∈ para C i ∧ q.height ∈ Icc (C.height i) (C.height i)}) ∧
      (y = p n ∨ ∃ i, C.height i ≤ ((C.frame i)⁻¹ • (γ n)⁻¹ • p n).height ∧
        C.height i ≤ ((C.frame i)⁻¹ • (γ n)⁻¹ • y).height) := by
    intro n
    rcases hD n with h | h
    · exact ⟨p n, Or.inl h, Or.inl rfl⟩
    obtain ⟨i, hbn, hhn⟩ := mem_iUnion.1 h
    set q : UpperHalfSpace3 :=
      ⟨((C.frame i)⁻¹ • (γ n)⁻¹ • p n).base, C.height i, C.height_pos i⟩
    exact ⟨γ n • C.frame i • q, Or.inr (mem_iUnion.2 ⟨i, q, ⟨hbn, le_rfl, le_rfl⟩,
      (inv_smul_smul (γ n) _).symm⟩), Or.inr ⟨i, hhn, by
        rw [inv_smul_smul, inv_smul_smul]⟩⟩
  choose y hy hyp using hfoot
  obtain ⟨R, hR⟩ := ((C.isCompact_core.insert origin).union (isCompact_iUnion fun i =>
    (isCompact_slab (isCompact_para C i) (C.height_pos i) (C.height i)).image
      (continuous_const_smul (C.frame i)))).isBounded.subset_closedBall origin
  refine tendsto_coord_of_dist_le (p := y) (R := R) ?_ fun n => ?_
  swap
  · rw [← ((γ n)⁻¹ : Γ).1.dist_eq]
    change dist ((γ n)⁻¹ • y n) ((γ n)⁻¹ • γ n • origin) ≤ R
    rw [inv_smul_smul]
    exact hR (hy n)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hsmall (ε / 4) (by positivity), Metric.tendsto_nhds.1 hp (ε / 4) (by positivity)]
    with n hn hpn
  rcases hyp n with h | ⟨i, hi, hiy⟩
  · rw [h]; linarith
  rw [← cuspMatrix_inv_smul hlift] at hi hiy
  have hs := hn i (by rwa [← cuspMatrix_inv_smul hlift])
  obtain ⟨hb₁, hh₁⟩ := norm_sub_le_of_small (C.height_pos i) (by positivity) hi hs
  obtain ⟨hb₂, hh₂⟩ := norm_sub_le_of_small (C.height_pos i) (by positivity) hiy hs
  have h3 : dist (coord (y n)) (coord (p n)) ≤ ε / 2 := by
    refine max_le ?_ ?_
    · show dist (y n).base (p n).base ≤ ε / 2
      rw [dist_eq_norm]
      have h5 := norm_sub_le_norm_sub_add_norm_sub (y n).base
        (cuspMatrix hlift C (γ n) i 0 0 / cuspMatrix hlift C (γ n) i 1 0) (p n).base
      rw [norm_sub_rev (cuspMatrix hlift C (γ n) i 0 0 / cuspMatrix hlift C (γ n) i 1 0)] at h5
      linarith
    · show dist (y n).height (p n).height ≤ ε / 2
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(y n).height_pos, (p n).height_pos]
  linarith [dist_triangle (coord (y n)) (coord (p n)) ((z, 0) : ℂ × ℝ)]

/-! ### Limit sets -/

omit hlift in
/-- The accumulation points in the plane of the orbit points of a set of elements. -/
def limitSet (A : Set Γ) : Set ℂ :=
  {z | ((z, 0) : ℂ × ℝ) ∈ closure ((fun γ : Γ => coord (γ • origin)) '' A)}

omit hlift in
theorem isClosed_limitSet (A : Set Γ) : IsClosed (limitSet A) :=
  isClosed_closure.preimage (by fun_prop)

omit hlift in
theorem limitSet_mono {A B : Set Γ} (h : A ⊆ B) : limitSet A ⊆ limitSet B :=
  fun _ hz => closure_mono (image_mono h) hz

omit hlift in
theorem limitSet_union (A B : Set Γ) : limitSet (A ∪ B) = limitSet A ∪ limitSet B := by
  ext z
  simp only [limitSet, mem_ofPred_eq, image_union, closure_union, mem_union]

omit hlift in
theorem mem_limitSet {A : Set Γ} {z : ℂ} : z ∈ limitSet A ↔
    ∃ a : ℕ → Γ, (∀ n, a n ∈ A) ∧ Tendsto (fun n => coord (a n • origin)) atTop (𝓝 (z, 0)) := by
  constructor
  · intro h
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 h
    choose a ha hax using hx
    exact ⟨a, ha, by simpa [hax] using hlim⟩
  · rintro ⟨a, ha, h⟩
    exact mem_closure_of_tendsto h (Eventually.of_forall fun n => ⟨a n, ha n, rfl⟩)

include hlift in
/-- Every point that is no cusp is a limit of orbit points. -/
theorem limitSet_univ [Finite ι] (hΓ : IsUniformizingGroup Γ X) (C : CuspCover Γ ι) :
    limitSet (univ : Set Γ) = univ := by
  refine eq_univ_of_univ_subset ?_
  rw [← ((countable_cuspPoints hlift hΓ C).dense_compl ℝ).closure_eq]
  refine closure_minimal (fun z hz => ?_) (isClosed_limitSet _)
  let p : ℕ → UpperHalfSpace3 := fun n => ⟨z, 1 / ((n : ℝ) + 1), by positivity⟩
  choose γ hγ using fun n => exists_mem_domain C (p n)
  refine mem_limitSet.2 ⟨γ, fun _ => trivial, tendsto_label hlift C ?_ hz hγ⟩
  exact tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat

include hlift in
/-- A common limit of two complementary sets that is no cusp is a limit of any set that absorbs,
up to finitely many factors, the neighbouring pairs of the two. -/
theorem mem_limitSet_of_crossing [Finite ι] (hΓ : IsUniformizingGroup Γ X) (C : CuspCover Γ ι)
    {A B G : Set Γ} (hAB : A ∪ B = univ) {z : ℂ} (hz : z ∉ cuspPoints hlift C)
    (hA : z ∈ limitSet A) (hB : z ∈ limitSet B)
    (hcross : ∀ f : Γ, ∃ K : Set Γ, K.Finite ∧ ∀ γ ∈ A, γ * f ∈ B → ∃ k ∈ K, γ * k⁻¹ ∈ G) :
    z ∈ limitSet G := by
  obtain ⟨a, haA, ha⟩ := mem_limitSet.1 hA
  obtain ⟨b, hbB, hb⟩ := mem_limitSet.1 hB
  choose K hK hKmem using hcross
  have hseg : ∀ n, ∃ (p : UpperHalfSpace3) (γ δ : Γ), γ ∈ A ∧ δ ∈ B ∧ γ⁻¹ • p ∈ domain C ∧
      δ⁻¹ • p ∈ domain C ∧
      dist (coord p) (z, 0) ≤ max (dist (coord (a n • origin)) (z, 0)) (dist (coord (b n • origin)) (z, 0)) := by
    intro n
    set x := coord (a n • origin) with hx
    set y := coord (b n • origin) with hy
    have hpos : ∀ t : Icc (0 : ℝ) 1, 0 < (1 - (t : ℝ)) * x.2 + t * y.2 := fun t => by
      obtain ⟨t, ht0, ht1⟩ := t
      rcases ht1.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos (by simpa using h) (a n • origin).height_pos)
          (mul_nonneg ht0 (b n • origin).height_pos.le)
      · subst h
        simpa [hy, coord] using (b n • origin).height_pos
    let seg : Icc (0 : ℝ) 1 → UpperHalfSpace3 := fun t =>
      ⟨(1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1, _, hpos t⟩
    have hseg : Continuous seg := continuous_mk (by fun_prop) (by fun_prop) _
    have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    obtain ⟨p, ⟨t, rfl⟩, hpA, hpB⟩ := isPreconnected_closed_iff.1 (isPreconnected_range hseg) _ _
      (isClosed_biUnion_smul_domain hΓ C A) (isClosed_biUnion_smul_domain hΓ C B)
      (fun p _ => by
        obtain ⟨γ, hγ⟩ := exists_mem_domain C p
        rcases (hAB.symm ▸ mem_univ γ : γ ∈ A ∪ B) with h | h
        · exact Or.inl (mem_iUnion₂.2 ⟨γ, h, hγ⟩)
        · exact Or.inr (mem_iUnion₂.2 ⟨γ, h, hγ⟩))
      ⟨a n • origin, ⟨⟨0, left_mem_Icc.2 zero_le_one⟩,
        by ext1 <;> simp [seg, hx, coord]⟩, mem_iUnion₂.2 ⟨a n, haA n, by
          show (a n)⁻¹ • a n • origin ∈ domain C
          rw [inv_smul_smul]; exact default_mem_domain C⟩⟩
      ⟨b n • origin, ⟨⟨1, right_mem_Icc.2 zero_le_one⟩,
        by ext1 <;> simp [seg, hy, coord]⟩, mem_iUnion₂.2 ⟨b n, hbB n, by
          show (b n)⁻¹ • b n • origin ∈ domain C
          rw [inv_smul_smul]; exact default_mem_domain C⟩⟩
    obtain ⟨γ, hγA, hγ⟩ := mem_iUnion₂.1 hpA
    obtain ⟨δ, hδB, hδ⟩ := mem_iUnion₂.1 hpB
    refine ⟨seg t, γ, δ, hγA, hδB, hγ, hδ, ?_⟩
    have hco : coord (seg t) ∈ segment ℝ x y :=
      ⟨1 - (t : ℝ), t, by linarith [t.2.2], t.2.1, by ring, by
        refine Prod.ext ?_ ?_ <;> simp [seg, coord]⟩
    exact (convex_closedBall ((z, 0) : ℂ × ℝ) _).segment_subset
      (Metric.mem_closedBall.2 (le_max_left _ _)) (Metric.mem_closedBall.2 (le_max_right _ _)) hco
  choose p γ δ hγA hδB hγ hδ hdist using hseg
  have hp : Tendsto (fun n => coord (p n)) atTop (𝓝 (z, 0)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) hdist ?_
    simpa using (tendsto_iff_dist_tendsto_zero.1 ha).max (tendsto_iff_dist_tendsto_zero.1 hb)
  have hlab := tendsto_label hlift C hp hz hγ
  have hf : ∀ n, (γ n)⁻¹ * δ n ∈ neighbours C := fun n => ⟨(γ n)⁻¹ • p n, hγ n, by
    rw [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]; exact hδ n⟩
  choose k hk hkG using fun n => hKmem ((γ n)⁻¹ * δ n) (γ n) (hγA n)
    (by rw [mul_inv_cancel_left]; exact hδB n)
  obtain ⟨R, hR⟩ := (((finite_neighbours hΓ C).biUnion fun f _ => hK f).image
    fun k : Γ => dist origin (k⁻¹ • origin)).bddAbove
  refine mem_limitSet.2 ⟨_, hkG, tendsto_coord_of_dist_le (R := R) hlab fun n => ?_⟩
  rw [mul_smul, show dist (γ n • origin) (γ n • (k n)⁻¹ • origin) = dist origin ((k n)⁻¹ • origin) from
    (γ n).1.dist_eq _ _]
  exact hR ⟨k n, mem_iUnion₂.2 ⟨_, hf n, hk n⟩, rfl⟩

include hlift in
/-- A commutative set of elements has finitely many limits in the plane. -/
theorem finite_limitSet_of_commute {G : Set Γ}
    (hG : ∀ a ∈ G, ∀ b ∈ G, Commute a b) : (limitSet G).Finite := by
  by_cases h1 : ∀ a ∈ G, a = 1
  · refine finite_empty.subset fun z hz => ?_
    obtain ⟨a, ha, hlim⟩ := mem_limitSet.1 hz
    simp only [h1 _ (ha _), one_smul] at hlim
    have := congrArg Prod.snd (tendsto_nhds_unique tendsto_const_nhds hlim)
    simp [coord, origin, default] at this
  push Not at h1
  obtain ⟨a, haG, ha⟩ := h1
  obtain ⟨A, hA⟩ := hlift a
  have hfix : ∀ z ∈ limitSet G, A 1 0 * z ^ 2 + (A 1 1 - A 0 0) * z - A 0 1 = 0 := by
    intro z hz
    obtain ⟨b, hb, hlim⟩ := mem_limitSet.1 hz
    have hlim' : Tendsto (fun n => coord (A • b n • origin)) atTop (𝓝 (z, 0)) := by
      refine tendsto_coord_of_dist_le (R := dist origin (a • origin)) hlim fun n => le_of_eq ?_
      have h2 : A • b n • origin = b n • a • origin := by
        rw [← toIsometryEquiv_apply, hA]
        show a • b n • origin = _
        rw [smul_smul, smul_smul, (hG a haG (b n) (hb n)).eq]
      rw [h2]
      exact (b n).1.dist_eq _ _
    have hl : Tendsto (fun n => (A • b n • origin).base * (A 1 0 * (b n • origin).base + A 1 1) -
        (A • b n • origin).height * (b n • origin).height * conj (A 1 0)) atTop
        (𝓝 (z * (A 1 0 * z + A 1 1) - (0 : ℝ) * (0 : ℝ) * conj (A 1 0))) :=
      (hlim'.fst_nhds.mul ((hlim.fst_nhds.const_mul _).add_const _)).sub
        (((Complex.continuous_ofReal.tendsto _).comp hlim'.snd_nhds).mul
          ((Complex.continuous_ofReal.tendsto _).comp hlim.snd_nhds) |>.mul_const _)
    simp only [base_smul_mul] at hl
    have := tendsto_nhds_unique hl ((hlim.fst_nhds.const_mul (A 0 0)).add_const (A 0 1))
    simp only [Complex.ofReal_zero, zero_mul, sub_zero] at this
    linear_combination this
  rcases Set.eq_empty_or_nonempty (limitSet G) with he | ⟨z₀, hz₀⟩
  · rw [he]; exact finite_empty
  by_cases hdeg : A 1 0 = 0 ∧ A 1 1 = A 0 0
  · exfalso
    have h01 : A 0 1 = 0 := by
      simpa [hdeg.1, hdeg.2] using hfix z₀ hz₀
    have hsq : A 0 0 * A 0 0 = 1 := by
      have hdet := A.det_coe
      rw [Matrix.det_fin_two, hdeg.1, h01, hdeg.2] at hdet
      simpa using hdet
    refine ha (Subtype.ext (hA.symm.trans ?_))
    rcases mul_self_eq_one_iff.1 hsq with h | h
    · rw [show A = 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hdeg.1, hdeg.2, h01, h], map_one]
      rfl
    · rw [show A = -1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hdeg.1, hdeg.2, h01, h],
        toIsometryEquiv_neg, map_one]
      rfl
  refine ((finite_singleton (-z₀ - (A 1 1 - A 0 0) / A 1 0)).insert z₀).subset fun z hz => ?_
  have h := hfix z hz
  have h' := hfix z₀ hz₀
  have hprod : (z - z₀) * (A 1 0 * (z + z₀) + (A 1 1 - A 0 0)) = 0 := by
    linear_combination h - h'
  rcases mul_eq_zero.1 hprod with h2 | h2
  · exact Or.inl (sub_eq_zero.1 h2)
  · refine Or.inr (mem_singleton_iff.2 ?_)
    have hc : A 1 0 ≠ 0 := fun hc => hdeg ⟨hc, by
      rw [hc, zero_mul, zero_add] at h2; exact sub_eq_zero.1 h2⟩
    field_simp
    linear_combination h2

include hlift in
/-- Translates of a set with countably many limits have countably many limits. -/
theorem countable_limitSet_mul_left (g : Γ) {A : Set Γ} (hA : (limitSet A).Countable) :
    (limitSet ((g * ·) '' A)).Countable := by
  obtain ⟨M, hM⟩ := hlift g⁻¹
  set pole := {w : ℂ | M 1 0 * w + M 1 1 = 0}
  set μ := fun w : ℂ => (M 0 0 * w + M 0 1) / (M 1 0 * w + M 1 1)
  have hdet := M.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hpole : pole.Subsingleton := fun u hu v hv => by
    simp only [pole, mem_ofPred_eq] at hu hv
    by_cases hc : M 1 0 = 0
    · rw [hc, zero_mul, zero_add] at hu
      simp [hc, hu] at hdet
    · exact mul_left_cancel₀ hc (by linear_combination hu - hv)
  have hinj : InjOn μ (limitSet ((g * ·) '' A) \ pole) := by
    rintro u ⟨-, hu⟩ v ⟨-, hv⟩ h
    simp only [μ, div_eq_div_iff hu hv] at h
    linear_combination h - (u - v) * hdet
  have hmaps : MapsTo μ (limitSet ((g * ·) '' A) \ pole) (limitSet A) := by
    rintro w ⟨hw, hwp⟩
    obtain ⟨b, hb, hlim⟩ := mem_limitSet.1 hw
    refine mem_limitSet.2 ⟨fun n => g⁻¹ * b n, fun n => ?_, ?_⟩
    · obtain ⟨a, ha, hab⟩ := hb n
      show g⁻¹ * b n ∈ A
      rw [← hab, inv_mul_cancel_left]; exact ha
    let N : ℂ × ℝ → ℝ := fun x =>
      Complex.normSq (M 1 0 * x.1 + M 1 1) + Complex.normSq (M 1 0) * x.2 ^ 2
    let F : ℂ × ℝ → ℂ × ℝ := fun x =>
      (((M 0 0 * x.1 + M 0 1) * conj (M 1 0 * x.1 + M 1 1) +
        M 0 0 * conj (M 1 0) * (x.2 : ℂ) ^ 2) / (N x : ℂ), x.2 / N x)
    have hwp' : M 1 0 * w + M 1 1 ≠ 0 := hwp
    have hN : N (w, 0) ≠ 0 := by
      simpa [N] using hwp'
    have hNc : Continuous N := by
      have := Complex.continuous_normSq
      fun_prop
    have hF : ContinuousAt F (w, 0) := by
      refine (ContinuousAt.div ?_ ?_ (by exact_mod_cast hN)).prodMk
        (continuous_snd.continuousAt.div hNc.continuousAt hN)
      · have := Complex.continuous_conj
        fun_prop
      · exact (Complex.continuous_ofReal.comp hNc).continuousAt
    have hF0 : F (w, 0) = (μ w, 0) := by
      refine Prod.ext ?_ (zero_div _)
      simp only [F, N, μ, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero, ← Complex.mul_conj]
      exact mul_div_mul_right _ _ ((map_ne_zero _).2 hwp')
    have hcomp : ∀ n, coord ((g⁻¹ * b n) • origin) = F (coord (b n • origin)) := fun n => by
      rw [mul_smul, show g⁻¹ • b n • origin = M • b n • origin by
        rw [← toIsometryEquiv_apply, hM]; rfl]
      rfl
    simp only [hcomp]
    exact hF0 ▸ hF.tendsto.comp hlim
  exact ((hmaps.countable_of_injOn hinj hA).union hpole.countable).mono
    (by intro w hw; by_cases hp : w ∈ pole; exacts [Or.inr hp, Or.inl ⟨hw, hp⟩])

omit hlift in
/-- Complementary closed limit sets with countable intersection: one is countable. -/
theorem countable_or_countable {A B : Set Γ} (hu : limitSet A ∪ limitSet B = univ)
    (hint : (limitSet A ∩ limitSet B).Countable) :
    (limitSet A).Countable ∨ (limitSet B).Countable := by
  have hU := (hint.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) : IsConnected _).isPreconnected
  by_cases hA : ((limitSet A ∩ limitSet B)ᶜ ∩ limitSet A).Nonempty
  · refine Or.inr (hint.mono fun z hz => by_contra fun hn => ?_)
    obtain ⟨x, hx, hx'⟩ := isPreconnected_closed_iff.1 hU _ _ (isClosed_limitSet A)
      (isClosed_limitSet B) (fun x _ => hu.symm ▸ mem_univ x) hA ⟨z, hn, hz⟩
    exact hx hx'
  · exact Or.inl (hint.mono fun z hz => by_contra fun hn => hA ⟨z, hn, hz⟩)

end Shadow

end Manifold3.JSJBridge

end
