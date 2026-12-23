import Canon.AlgebraicGeometry.AbelianVariety.ComplexTorus
import Canon.Algebra.Module.ZLattice.Geometry
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.SetTheory.Cardinal.Finite

universe u

open CategoryTheory ComplexTorus Complex

namespace ComplexTorus.Sanity

/-- The Gaussian lattice `ℤ + ℤi ⊂ ℂ`. -/
def gaussianLattice : Submodule ℤ ℂ := Submodule.span ℤ {1, I}

/-- The lattice `ℤ + 2iℤ ⊂ ℂ`. -/
def rectLattice : Submodule ℤ ℂ := Submodule.span ℤ {1, ((2 : ℝ) : ℂ) * I}

theorem mem_gaussianLattice_iff (z : ℂ) :
    z ∈ gaussianLattice ↔ (∃ a : ℤ, z.re = a) ∧ ∃ b : ℤ, z.im = b := by
  rw [gaussianLattice, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, by simp [zsmul_eq_mul]⟩, ⟨b, by simp [zsmul_eq_mul]⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨a, b, Complex.ext (by simp [zsmul_eq_mul, ha]) (by simp [zsmul_eq_mul, hb])⟩

theorem one_mem_gaussianLattice : (1 : ℂ) ∈ gaussianLattice := Submodule.subset_span (by simp)

theorem I_mem_gaussianLattice : I ∈ gaussianLattice := Submodule.subset_span (by simp)

/-- Test ingredient: `ℤ + ℤi` is a full lattice in `ℂ` (basis `1, i`). -/
theorem gaussianLattice_isFull : gaussianLattice.IsFullRealLattice := by
  have hr : Set.range ![(1 : ℂ), I] = {1, I} := Matrix.range_cons_cons_empty _ _ _
  refine ⟨⟨2, ![1, I], ?_, by rw [hr]; rfl⟩, ?_⟩
  · rw [← Complex.coe_basisOneI]; exact Complex.basisOneI.linearIndependent
  · rw [gaussianLattice, Submodule.span_span_of_tower, ← hr, ← Complex.coe_basisOneI,
      Complex.basisOneI.span_eq]

theorem rectLattice_isFull : rectLattice.IsFullRealLattice := by
  have hr : Set.range ![(1 : ℂ), ((2 : ℝ) : ℂ) * I] = {1, ((2 : ℝ) : ℂ) * I} :=
    Matrix.range_cons_cons_empty _ _ _
  have hr' : Set.range ![(1 : ℂ), I] = {1, I} := Matrix.range_cons_cons_empty _ _ _
  refine ⟨⟨2, ![1, ((2 : ℝ) : ℂ) * I], ?_, by rw [hr]; rfl⟩, ?_⟩
  · refine LinearIndependent.pair_iff.mpr fun s t h => ?_
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact ⟨h1, h2⟩
  · rw [rectLattice, Submodule.span_span_of_tower, eq_top_iff, ← Complex.basisOneI.span_eq,
      Complex.coe_basisOneI, hr', Submodule.span_le]
    rintro z (rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · have h : (1 / 2 : ℝ) • (((2 : ℝ) : ℂ) * I) = I := by norm_num [Complex.ext_iff]
      have hm := Submodule.smul_mem (Submodule.span ℝ {(1 : ℂ), ((2 : ℝ) : ℂ) * I}) (1 / 2 : ℝ)
        (Submodule.subset_span (by simp) : ((2 : ℝ) : ℂ) * I ∈ _)
      rw [h] at hm
      exact hm

/-- The Gaussian torus `ℂ/(ℤ + ℤi)`, an elliptic curve. -/
noncomputable abbrev gaussianTorus : ComplexTorus.{0} where
  V := ℂ
  L := gaussianLattice
  isFull := gaussianLattice_isFull

/-- The torus `ℂ/(ℤ + 2iℤ)`. -/
noncomputable abbrev rectTorus : ComplexTorus.{0} where
  V := ℂ
  L := rectLattice
  isFull := rectLattice_isFull

/-- The zero torus `0/0`. -/
noncomputable abbrev zeroTorus : ComplexTorus.{0} where
  V := Fin 0 → ℂ
  L := ⊥
  isFull := ⟨⟨0, Fin.elim0, linearIndependent_empty_type, by simp⟩, Subsingleton.elim _ _⟩

theorem zeroTorus_eq_zero (x : zeroTorus) : x = 0 := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h : v = 0 := Subsingleton.elim (α := Fin 0 → ℂ) v 0
  rw [h, QuotientAddGroup.mk_zero]

/-- The zero morphism `X ⟶ Y`, induced by `α = 0`. -/
def zeroHom (X Y : ComplexTorus.{0}) : X ⟶ Y :=
  ComplexTorus.Hom.mk (fun _ => 0) ⟨0, fun _ _ => Y.L.zero_mem, fun _ => by simp⟩

/-- Multiplication by `2` on the Gaussian torus, induced by `α = 2`. -/
noncomputable def twoHom : gaussianTorus ⟶ gaussianTorus :=
  ComplexTorus.Hom.mk (fun x => x + x) ⟨(2 : ℂ) • LinearMap.id,
    fun v hv => by simpa [two_smul] using add_mem hv hv, fun v => by simp [two_smul]⟩

/-- The conjugate-linear functional `v ↦ c · v̄` on `ℂ`. -/
def conjMul (c : ℂ) : ℂ →L⋆[ℂ] ℂ where
  toFun v := c * starRingEnd ℂ v
  map_add' _ _ := by simp [mul_add]
  map_smul' a v := by simp only [smul_eq_mul, map_mul]; ring
  cont := continuous_const.mul Complex.continuous_conj

theorem conjMul_apply (c v : ℂ) : conjMul c v = c * starRingEnd ℂ v := rfl

theorem mem_dualLattice_iff (X : ComplexTorus.{u}) (f : X.V →L⋆[ℂ] ℂ) :
    f ∈ X.dualLattice ↔ ∀ v ∈ X.L, ∃ n : ℤ, (f v).im = n := Iff.rfl

theorem infinite_gaussianTorus : Infinite gaussianTorus := by
  have hinj : Function.Injective
      (fun t : Set.Ico (0 : ℝ) 1 => (QuotientAddGroup.mk ((t : ℝ) : ℂ) : gaussianTorus)) := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    have h' : (QuotientAddGroup.mk (s : ℂ) : gaussianTorus) = QuotientAddGroup.mk (t : ℂ) := h
    rw [QuotientAddGroup.eq] at h'
    obtain ⟨⟨c, hc⟩, -⟩ := (mem_gaussianLattice_iff _).1 h'
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hc
    have h1 : ((-1 : ℤ) : ℝ) < c := by push_cast; rw [← hc]; linarith [hs.1, hs.2, ht.1, ht.2]
    have h2 : (c : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; rw [← hc]; linarith [hs.1, hs.2, ht.1, ht.2]
    have h0 : c = 0 := by have := Int.cast_lt.mp h1; have := Int.cast_lt.mp h2; omega
    subst h0
    apply Subtype.ext
    simp only [Int.cast_zero] at hc
    show s = t
    linarith
  have : Infinite (Set.Ico (0 : ℝ) 1) := (Set.Ico_infinite (by norm_num : (0 : ℝ) < 1)).to_subtype
  exact Infinite.of_injective _ hinj

/-- Test (Milne, ANT, Nonexample 4.13): `ℤ + ℤ√2 ⊂ ℝ` is not a lattice. -/
theorem not_isRealLattice_sqrt_two : ¬ (Submodule.span ℤ {(1 : ℝ), √2}).IsRealLattice := by
  rintro ⟨r, e, he, hL⟩
  have hr : r ≤ 1 := by simpa using he.fintype_card_le_finrank
  have h1 : (1 : ℝ) ∈ Submodule.span ℤ (Set.range e) := by
    rw [hL]; exact Submodule.subset_span (by simp)
  have h2 : √2 ∈ Submodule.span ℤ (Set.range e) := by
    rw [hL]; exact Submodule.subset_span (by simp)
  rcases Nat.lt_or_ge r 1 with h | h
  · obtain rfl : r = 0 := by omega
    simp [Set.range_eq_empty] at h1
  · obtain rfl : r = 1 := by omega
    rw [Set.range_unique, Submodule.mem_span_singleton] at h1 h2
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    rw [zsmul_eq_mul] at ha hb
    have ha0 : (a : ℝ) ≠ 0 := by rintro h0; rw [h0, zero_mul] at ha; exact zero_ne_one ha
    exact irrational_sqrt_two ⟨b / a, by
      push_cast; rw [div_eq_iff ha0]; linear_combination (-(b : ℝ)) * ha + (a : ℝ) * hb⟩

/-- Non-instance: `ℤ ⊂ ℂ` is a lattice but not a full one (so `ℂ/ℤ ≅ ℂ^×` is no torus). -/
theorem span_one_isRealLattice_not_full :
    (Submodule.span ℤ {(1 : ℂ)}).IsRealLattice ∧
      ¬ (Submodule.span ℤ {(1 : ℂ)}).IsFullRealLattice := by
  refine ⟨⟨1, ![1], linearIndependent_unique_iff.mpr (by simp), by
    rw [Matrix.range_cons_empty]⟩, ?_⟩
  rintro ⟨-, h⟩
  rw [Submodule.span_span_of_tower] at h
  have hI : I ∈ Submodule.span ℝ {(1 : ℂ)} := by rw [h]; exact Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hI
  simpa using congrArg Complex.im ha

/-- Agreement with `nt-def-full-lattice`: in any real vector space, a full lattice in the sense of
Milne (a lattice spanning `V`) is the `ℤ`-span of an `ℝ`-basis of `V`, and conversely. -/
theorem isFullRealLattice_iff_isFullLattice {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : Submodule ℤ V) : L.IsFullRealLattice ↔ L.IsFullLattice ℝ := by
  constructor
  · rintro ⟨⟨r, e, he, hL⟩, hspan⟩
    rw [← hL, Submodule.span_span_of_tower] at hspan
    exact ⟨r, Module.Basis.mk he hspan.ge, by rw [Module.Basis.coe_mk, hL]⟩
  · rintro ⟨n, b, hb⟩
    exact ⟨⟨n, b, b.linearIndependent, hb⟩, by rw [← hb, Submodule.span_span_of_tower, b.span_eq]⟩

/-- Degenerate case (`r = 0`): the zero subgroup of any real vector space is a lattice. -/
theorem bot_isRealLattice {V : Type*} [AddCommGroup V] [Module ℝ V] :
    (⊥ : Submodule ℤ V).IsRealLattice :=
  ⟨0, Fin.elim0, linearIndependent_empty_type, by
    rw [Set.range_eq_empty, Submodule.span_empty]⟩

/-- Consequence (`X ≅ (S¹)^{2n}` as a real manifold): every complex torus is compact. -/
theorem compactSpace (X : ComplexTorus.{u}) : CompactSpace X := by
  obtain ⟨⟨r, e, he, hL⟩, hspan⟩ := X.isFull
  rw [← hL, Submodule.span_span_of_tower] at hspan
  let b := Module.Basis.mk he hspan.ge
  have hb : Submodule.span ℤ (Set.range b) = X.L := by rw [Module.Basis.coe_mk, hL]
  refine ⟨?_⟩
  have hK : IsCompact (closure (ZSpan.fundamentalDomain b)) :=
    (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
  convert hK.image (QuotientAddGroup.continuous_mk (N := X.L.toAddSubgroup))
  refine (Set.eq_univ_of_forall fun x => ?_).symm
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨ZSpan.fract b v, subset_closure (ZSpan.fract_mem_fundamentalDomain b v), ?_⟩
  rw [QuotientAddGroup.eq, Submodule.mem_toAddSubgroup, ZSpan.fract_apply, neg_sub,
    sub_add_cancel, ← hb]
  exact (ZSpan.floor b v).2

/-- Consequence: a torus of positive dimension is infinite; `ℂ/(ℤ + ℤi)` is. -/
theorem gaussianTorus_infinite : Infinite gaussianTorus := infinite_gaussianTorus

/-- The Gaussian torus is polarizable: `E(u, v) = Im(u v̄)` is a Riemann form. -/
theorem gaussianTorus_isPolarizable : gaussianTorus.IsPolarizable := by
  let E : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v => u.im * v.re - u.re * v.im)
    (by intros; simp only [Complex.add_re, Complex.add_im]; ring)
    (by intros; simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring)
    (by intros; simp only [Complex.add_re, Complex.add_im]; ring)
    (by intros; simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring)
  have hE : ∀ u v : ℂ, E u v = u.im * v.re - u.re * v.im := fun _ _ => rfl
  have e1 : ∀ v : ℂ, E v v = 0 := fun v => by rw [hE]; ring
  have e2 : ∀ u ∈ gaussianLattice, ∀ v ∈ gaussianLattice, ∃ n : ℤ, E u v = n := by
    intro u hu v hv
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (mem_gaussianLattice_iff u).1 hu
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := (mem_gaussianLattice_iff v).1 hv
    exact ⟨b * c - a * d, by rw [hE, ha, hb, hc, hd]; push_cast; ring⟩
  have e3 : ∀ u v : ℂ, E (I * u) (I * v) = E u v := fun u v => by
    rw [hE, hE]; simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  have e4 : ∀ u : ℂ, u ≠ 0 → 0 < E (I * u) u := fun u hu => by
    have h := Complex.normSq_pos.mpr hu
    rw [Complex.normSq_apply] at h
    rw [hE]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    nlinarith [h]
  exact ⟨E, e1, e2, e3, e4⟩

/-- Degenerate case: the zero torus is polarizable (`E = 0`; positivity is vacuous). -/
theorem zeroTorus_isPolarizable : zeroTorus.IsPolarizable :=
  ⟨0, fun _ => rfl, fun _ _ _ _ => ⟨0, by rw [LinearMap.zero_apply, LinearMap.zero_apply,
    Int.cast_zero]⟩, fun _ _ => rfl, fun u hu => absurd (Subsingleton.elim u 0) hu⟩

/-- Non-instance: complex conjugation on `ℂ/(ℤ + ℤi)` is additive and preserves the lattice, but
it is not a morphism: morphisms are induced by `ℂ`-linear maps. -/
theorem conj_not_hom : ¬ ∃ f : gaussianTorus ⟶ gaussianTorus, ∀ v : ℂ,
    Hom.toFun f (QuotientAddGroup.mk v) = QuotientAddGroup.mk (starRingEnd ℂ v) := by
  rintro ⟨f, hf⟩
  obtain ⟨α, -, hα⟩ := Hom.exists_linear f
  let β : ℂ →ₗ[ℂ] ℂ := α
  have key : ∀ v : ℂ, starRingEnd ℂ v - v * β 1 ∈ gaussianLattice := by
    intro v
    have h := (hf v).symm.trans (hα v)
    rw [QuotientAddGroup.eq] at h
    have hβ : β v = v * β 1 := by simpa using map_smul β v 1
    have h' : -(starRingEnd ℂ v) + β v ∈ gaussianLattice := h
    rw [hβ] at h'
    have h'' := neg_mem h'
    convert h'' using 1
    ring
  obtain ⟨⟨p, hp⟩, -⟩ := (mem_gaussianLattice_iff _).1 (key ((1 / 4 : ℝ) : ℂ))
  obtain ⟨-, ⟨q, hq⟩⟩ := (mem_gaussianLattice_iff _).1 (key (((1 / 4 : ℝ) : ℂ) * I))
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im] at hp hq
  have h : ((2 * (p - q) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have h' := Int.cast_injective h
  omega

/-- The periods `(1, 0), (0, 1), (i, i√2), (0, i)` of `skewTorus`. -/
noncomputable def skewPeriods : Fin 4 → ℂ × ℂ :=
  ![(1, 0), (0, 1), (I, ((√2 : ℝ) : ℂ) * I), (0, I)]

theorem skewLattice_isFull : (Submodule.span ℤ (Set.range skewPeriods)).IsFullRealLattice := by
  refine ⟨⟨4, skewPeriods, ?_, rfl⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 := congrArg (fun x : ℂ × ℂ => x.1.re) hg
    have h2 := congrArg (fun x : ℂ × ℂ => x.1.im) hg
    have h3 := congrArg (fun x : ℂ × ℂ => x.2.re) hg
    have h4 := congrArg (fun x : ℂ × ℂ => x.2.im) hg
    simp [Fin.sum_univ_four, skewPeriods] at h1 h2 h3 h4
    have h5 : g 3 = 0 := by rw [h2, zero_mul, zero_add] at h4; exact h4
    intro i
    fin_cases i <;> assumption
  · rw [Submodule.span_span_of_tower, eq_top_iff]
    rintro ⟨z, w⟩ -
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![z.re, w.re, z.im, w.im - √2 * z.im], ?_⟩
    simp only [Fin.sum_univ_four, skewPeriods]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
    ring

/-- A two-dimensional complex torus `ℂ²/L`, `L` spanned by `(1, 0), (0, 1), (i, i√2), (0, i)`.
It contains the elliptic curve `0 × ℂ/(ℤ + ℤi)` but is not polarizable. -/
noncomputable abbrev skewTorus : ComplexTorus.{0} where
  V := ℂ × ℂ
  L := Submodule.span ℤ (Set.range skewPeriods)
  isFull := skewLattice_isFull

/-- Non-instance: the two-dimensional torus `ℂ²/L`, `L = ℤ(1, 0) + ℤ(0, 1) + ℤ(i, i√2) + ℤ(0, i)`,
is not polarizable. For a Riemann form `E`, `δ = E((0, 1), (0, i))` and `γ = E((1, 0), (0, i))`
are integers with `δ < 0`, and `E((0, 1), (i, i√2)) = γ + √2 δ` is an integer, so `√2 ∈ ℚ`. -/
theorem skewTorus_not_isPolarizable :
    Module.finrank ℂ skewTorus.V = 2 ∧ ¬ skewTorus.IsPolarizable := by
  refine ⟨by simp, ?_⟩
  rintro ⟨E, halt, hint, hJ, hpos⟩
  have hanti : ∀ x y, E x y = -E y x := fun x y => by
    have h := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
    linarith
  have hmem : ∀ i, skewPeriods i ∈ skewTorus.L := fun i => Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨δ, hδ⟩ := hint _ (hmem 1) _ (hmem 3)
  obtain ⟨γ, hγ⟩ := hint _ (hmem 0) _ (hmem 3)
  obtain ⟨n, hn⟩ := hint _ (hmem 1) _ (hmem 2)
  have h3 : I • skewPeriods 1 = skewPeriods 3 := by simp [skewPeriods]
  have hp := hpos (skewPeriods 1) (by simp [skewPeriods])
  rw [h3, hanti, hδ] at hp
  have h2 : skewPeriods 2 = I • skewPeriods 0 + (((√2 : ℝ) : ℂ)) • skewPeriods 3 := by
    simp [skewPeriods]
  have h4 : E (skewPeriods 1) (I • skewPeriods 0) = γ := by
    rw [← hJ (skewPeriods 1) (I • skewPeriods 0), h3, smul_smul, I_mul_I, neg_one_smul,
      map_neg, hanti, neg_neg, hγ]
  rw [h2, map_add, Complex.coe_smul, LinearMap.map_smul, h4, hδ, smul_eq_mul] at hn
  have hδ0 : (δ : ℝ) ≠ 0 := by linarith
  exact irrational_sqrt_two ⟨(n - γ) / δ, by push_cast; field_simp; linarith⟩

/-- Non-instance: `0 → ℂ/(ℤ + ℤi)` has finite kernel but is not surjective, so no isogeny. -/
theorem zeroHom_to_gaussian_not_isogeny : ¬ IsIsogeny (zeroHom zeroTorus gaussianTorus) := by
  rintro ⟨hs, -⟩
  obtain ⟨x, hx⟩ := hs (QuotientAddGroup.mk ((1 / 2 : ℝ) : ℂ))
  have h : (QuotientAddGroup.mk ((1 / 2 : ℝ) : ℂ) : gaussianTorus) = 0 := hx.symm
  rw [QuotientAddGroup.eq_zero_iff] at h
  obtain ⟨⟨c, hc⟩, -⟩ := (mem_gaussianLattice_iff _).1 h
  rw [Complex.ofReal_re] at hc
  have h2 : ((2 * c : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; rw [← hc]; norm_num
  have := Int.cast_injective h2
  omega

/-- Non-instance: `ℂ/(ℤ + ℤi) → 0` is surjective with infinite kernel, so no isogeny. -/
theorem zeroHom_from_gaussian_not_isogeny : ¬ IsIsogeny (zeroHom gaussianTorus zeroTorus) := by
  rintro ⟨-, hfin⟩
  have h : {x : gaussianTorus | Hom.toFun (zeroHom gaussianTorus zeroTorus) x = 0} = Set.univ :=
    Set.eq_univ_of_forall fun _ => rfl
  rw [h] at hfin
  have := infinite_gaussianTorus
  exact Set.infinite_univ hfin

/-- The 2-torsion point `(a + bi)/2` of the Gaussian torus, `a, b ∈ {0, 1}`. -/
noncomputable def halfPt (ab : Fin 2 × Fin 2) : {x : gaussianTorus // Hom.toFun twoHom x = 0} :=
  ⟨QuotientAddGroup.mk ((((ab.1 : ℕ) : ℝ) / 2 : ℝ) + ((((ab.2 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * I), by
    show _ + _ = (0 : gaussianTorus)
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
    refine (mem_gaussianLattice_iff _).2 ⟨⟨(ab.1 : ℕ), ?_⟩, ⟨(ab.2 : ℕ), ?_⟩⟩
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      push_cast; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      push_cast; ring⟩

theorem halfPt_bijective : Function.Bijective halfPt := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h' := congrArg Subtype.val h
    simp only [halfPt] at h'
    rw [QuotientAddGroup.eq] at h'
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := (mem_gaussianLattice_iff _).1 h'
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hc hd
    have hc' : (((a' : ℕ) : ℤ) - (a : ℕ) : ℤ) = 2 * c := by
      have : (((a' : ℕ) : ℝ) - (a : ℕ)) = 2 * c := by linarith
      exact_mod_cast this
    have hd' : (((b' : ℕ) : ℤ) - (b : ℕ) : ℤ) = 2 * d := by
      have : (((b' : ℕ) : ℝ) - (b : ℕ)) = 2 * d := by linarith
      exact_mod_cast this
    have := a.isLt; have := a'.isLt; have := b.isLt; have := b'.isLt
    simp only [Prod.mk.injEq]
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨x, hx⟩
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hx' : (QuotientAddGroup.mk (v + v) : gaussianTorus) = 0 := hx
    rw [QuotientAddGroup.eq_zero_iff] at hx'
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := (mem_gaussianLattice_iff _).1 hx'
    simp only [Complex.add_re, Complex.add_im] at hp hq
    refine ⟨(⟨(p % 2).toNat, by omega⟩, ⟨(q % 2).toNat, by omega⟩), Subtype.ext ?_⟩
    simp only [halfPt]
    rw [QuotientAddGroup.eq]
    have hp2 : (((p % 2).toNat : ℕ) : ℝ) = ((p % 2 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg p two_ne_zero)
    have hq2 : (((q % 2).toNat : ℕ) : ℝ) = ((q % 2 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg q two_ne_zero)
    have ep : ((p % 2 : ℤ) : ℝ) + 2 * ((p / 2 : ℤ) : ℝ) = p := by
      have e : p % 2 + 2 * (p / 2) = p := by omega
      exact_mod_cast e
    have eq : ((q % 2 : ℤ) : ℝ) + 2 * ((q / 2 : ℤ) : ℝ) = q := by
      have e : q % 2 + 2 * (q / 2) = q := by omega
      exact_mod_cast e
    refine (mem_gaussianLattice_iff _).2 ⟨⟨p / 2, ?_⟩, ⟨q / 2, ?_⟩⟩
    · simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linarith [hp2, ep]
    · simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linarith [hq2, eq]

/-- Multiplication by `2` on `ℂ/(ℤ + ℤi)` is an isogeny of degree `2^{2g} = 4`. -/
theorem twoHom_isIsogeny_degree : IsIsogeny twoHom ∧ degree twoHom = 4 := by
  have hcard : degree twoHom = 4 := by
    rw [degree, ← Nat.card_eq_of_bijective _ halfPt_bijective]
    simp
  refine ⟨⟨fun x => ?_, ?_⟩, hcard⟩
  · obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨QuotientAddGroup.mk (((1 / 2 : ℝ) : ℂ) * v), ?_⟩
    show QuotientAddGroup.mk _ + QuotientAddGroup.mk _ = (QuotientAddGroup.mk v : gaussianTorus)
    rw [← QuotientAddGroup.mk_add]
    congr 1
    push_cast; ring
  · have hc : Nat.card {x : gaussianTorus // Hom.toFun twoHom x = 0} = 4 := hcard
    have : Finite {x : gaussianTorus // Hom.toFun twoHom x = 0} :=
      Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
    exact Set.finite_coe_iff.mp this

/-- The identity is an isogeny of degree `1`. -/
theorem id_isIsogeny_degree : IsIsogeny (𝟙 gaussianTorus) ∧ degree (𝟙 gaussianTorus) = 1 := by
  have hsub : ∀ a b : {x : gaussianTorus // Hom.toFun (𝟙 gaussianTorus) x = 0}, a = b :=
    fun a b => Subtype.ext (a.2.trans b.2.symm)
  refine ⟨⟨fun x => ⟨x, rfl⟩, ?_⟩, ?_⟩
  · have : Subsingleton {x : gaussianTorus // Hom.toFun (𝟙 gaussianTorus) x = 0} := ⟨hsub⟩
    exact Set.finite_coe_iff.mp
      (Finite.of_subsingleton : Finite {x : gaussianTorus // Hom.toFun (𝟙 gaussianTorus) x = 0})
  · rw [degree, Nat.card_eq_one_iff_unique]
    exact ⟨⟨hsub⟩, ⟨⟨0, rfl⟩⟩⟩

/-- Non-instance: a torus of dimension `1` is not isogenous to the zero torus. -/
theorem gaussian_not_isogenous_zero : ¬ Isogenous gaussianTorus zeroTorus := by
  rintro ⟨f, -, hfin⟩
  have h : {x : gaussianTorus | Hom.toFun f x = 0} = Set.univ :=
    Set.eq_univ_of_forall fun x => zeroTorus_eq_zero _
  rw [h] at hfin
  have := infinite_gaussianTorus
  exact Set.infinite_univ hfin

/-- `ℂ/(ℤ + ℤi)` is isogenous to itself through multiplication by `2`. -/
theorem gaussian_isogenous_self : Isogenous gaussianTorus gaussianTorus :=
  ⟨twoHom, twoHom_isIsogeny_degree.1⟩

/-- Test (`(ℂ/ℤ[i])^∨ ≅ ℂ/ℤ[i]`): the functional `v ↦ c v̄` lies in `L^∨` iff `c ∈ ℤ[i]`, so
`c ↦ (v ↦ c v̄)` carries `ℤ[i]` onto `L^∨`. -/
theorem conjMul_mem_dualLattice_iff (c : ℂ) :
    conjMul c ∈ gaussianTorus.dualLattice ↔ c ∈ gaussianLattice := by
  rw [mem_dualLattice_iff]
  constructor
  · intro h
    obtain ⟨n1, h1⟩ := h (1 : ℂ) one_mem_gaussianLattice
    obtain ⟨n2, h2⟩ := h I I_mem_gaussianLattice
    have h1' : (c * starRingEnd ℂ 1).im = n1 := h1
    have h2' : (c * starRingEnd ℂ I).im = n2 := h2
    simp only [map_one, mul_one] at h1'
    simp only [Complex.conj_I, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im] at h2'
    exact (mem_gaussianLattice_iff c).2 ⟨⟨-n2, by push_cast; linarith⟩, ⟨n1, h1'⟩⟩
  · intro hc v hv
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (mem_gaussianLattice_iff c).1 hc
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := (mem_gaussianLattice_iff v).1 hv
    refine ⟨b * p - a * q, ?_⟩
    show (c * starRingEnd ℂ v).im = _
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    rw [ha, hb, hp, hq]; push_cast; ring

/-- The dual lattice uses `Im`: for `L = ℤ + 2iℤ`, `v ↦ v̄/2` lies in `L^∨` (its real part on
`1 ∈ L` is `1/2`). -/
theorem conjMul_half_mem_rect : conjMul ((1 / 2 : ℝ) : ℂ) ∈ rectTorus.dualLattice := by
  rw [mem_dualLattice_iff]
  intro v hv
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (show v ∈ rectLattice from hv)
  refine ⟨-b, ?_⟩
  show (((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ v).im = _
  rw [← hab]
  simp only [zsmul_eq_mul, map_add, map_mul, map_intCast, map_one,
    Complex.conj_ofReal, Complex.conj_I, Complex.add_im, Complex.add_re, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  push_cast; ring

/-- The morphism of complex tori induced by a `ℂ`-linear `α` with `α(L) ⊆ L'`. -/
def homOfLinear {X Y : ComplexTorus.{0}} (α : X.V →ₗ[ℂ] Y.V) (h : ∀ v ∈ X.L, α v ∈ Y.L) :
    X ⟶ Y :=
  ComplexTorus.Hom.mk (QuotientAddGroup.map X.L.toAddSubgroup Y.L.toAddSubgroup α.toAddMonoidHom
    fun v hv => h v hv) ⟨α, h, fun _ => rfl⟩

/-- Evaluation at `1`, a `ℂ`-linear map `V^∨ → ℂ` for `V = ℂ`. -/
noncomputable def evalOne : (ℂ →L⋆[ℂ] ℂ) →ₗ[ℂ] ℂ where
  toFun f := f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `c ↦ (v ↦ c v̄)`, a `ℂ`-linear map `ℂ → V^∨` for `V = ℂ`. -/
noncomputable def conjMulLinear : ℂ →ₗ[ℂ] (ℂ →L⋆[ℂ] ℂ) where
  toFun := conjMul
  map_add' a b := ContinuousLinearMap.ext fun v => by
    simp only [conjMul_apply, add_apply]; ring
  map_smul' a b := ContinuousLinearMap.ext fun v => by
    simp only [conjMul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem conjMul_eval (f : ℂ →L⋆[ℂ] ℂ) : conjMul (f 1) = f :=
  ContinuousLinearMap.ext fun v => by
    conv_rhs => rw [← mul_one v, ← smul_eq_mul, map_smulₛₗ, smul_eq_mul]
    rw [conjMul_apply, mul_comm]

/-- Test (`(ℂ/ℤ[i])^∨ ≅ ℂ/ℤ[i]`): the dual of the Gaussian torus is isomorphic to it, through
`f ↦ f(1)` with inverse `c ↦ (v ↦ c v̄)`. -/
theorem dual_gaussianTorus_iso : Nonempty (gaussianTorus.dual ≅ gaussianTorus) := by
  have hev : ∀ f ∈ gaussianTorus.dual.L, evalOne f ∈ gaussianTorus.L := fun f hf => by
    rw [← conjMul_mem_dualLattice_iff]
    change conjMul (f 1) ∈ gaussianTorus.dualLattice
    rw [conjMul_eval]
    exact hf
  have hcm : ∀ c ∈ gaussianTorus.L, conjMulLinear c ∈ gaussianTorus.dual.L := fun c hc =>
    (conjMul_mem_dualLattice_iff c).2 hc
  refine ⟨⟨homOfLinear evalOne hev, homOfLinear conjMulLinear hcm, ?_, ?_⟩⟩ <;>
    refine Hom.ext (funext fun x => ?_)
  · induction x using QuotientAddGroup.induction_on with | H f => ?_
    exact congrArg QuotientAddGroup.mk (conjMul_eval f)
  · induction x using QuotientAddGroup.induction_on with | H c => ?_
    exact congrArg QuotientAddGroup.mk (show c * starRingEnd ℂ 1 = c by rw [map_one, mul_one])

/-- Degenerate case: the dual of the zero torus is the one-point torus. -/
theorem dual_zeroTorus_eq_zero (y : zeroTorus.dual) : y = 0 := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective y
  have h : f = 0 := ContinuousLinearMap.ext fun v => by
    rw [Subsingleton.elim v 0, map_zero, zero_apply]
  rw [h, QuotientAddGroup.mk_zero]

/-- An elliptic curve (here `ℂ/(ℤ + ℤi)`) is simple. -/
theorem gaussianTorus_isSimple : gaussianTorus.IsSimple :=
  ⟨gaussianTorus_isPolarizable, inferInstanceAs (Nontrivial ℂ),
    fun W _ _ => Ideal.eq_bot_or_top (K := ℂ) W⟩

/-- Degenerate case: the zero torus is not simple. -/
theorem zeroTorus_not_isSimple : ¬ zeroTorus.IsSimple :=
  fun h => not_nontrivial (Fin 0 → ℂ) h.2.1

/-- The periods `(1, 0), (i, 0), (0, 1), (0, i)` of `gaussianSq`. -/
noncomputable def gaussianSqPeriods : Fin 4 → ℂ × ℂ := ![(1, 0), (I, 0), (0, 1), (0, I)]

theorem gaussianSqLattice_isFull : (gaussianLattice.prod gaussianLattice).IsFullRealLattice := by
  have hL :
      Submodule.span ℤ (Set.range gaussianSqPeriods) = gaussianLattice.prod gaussianLattice := by
    ext ⟨z, w⟩
    rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_prod, mem_gaussianLattice_iff,
      mem_gaussianLattice_iff]
    simp only [Fin.sum_univ_four, gaussianSqPeriods]
    constructor
    · rintro ⟨c, hc⟩
      simp only [Prod.ext_iff, Complex.ext_iff] at hc
      simp at hc
      exact ⟨⟨⟨c 0, hc.1.1.symm⟩, ⟨c 1, hc.1.2.symm⟩⟩, ⟨⟨c 2, hc.2.1.symm⟩, ⟨c 3, hc.2.2.symm⟩⟩⟩
    · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ⟨⟨c, hc⟩, ⟨d, hd⟩⟩⟩
      refine ⟨![a, b, c, d], ?_⟩
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [ha, hb, hc, hd]
  refine ⟨⟨4, gaussianSqPeriods, ?_, hL⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 := congrArg (fun x : ℂ × ℂ => x.1.re) hg
    have h2 := congrArg (fun x : ℂ × ℂ => x.1.im) hg
    have h3 := congrArg (fun x : ℂ × ℂ => x.2.re) hg
    have h4 := congrArg (fun x : ℂ × ℂ => x.2.im) hg
    simp [Fin.sum_univ_four, gaussianSqPeriods] at h1 h2 h3 h4
    intro i
    fin_cases i <;> assumption
  · rw [← hL, Submodule.span_span_of_tower, eq_top_iff]
    rintro ⟨z, w⟩ -
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![z.re, z.im, w.re, w.im], ?_⟩
    simp only [Fin.sum_univ_four, gaussianSqPeriods]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp

/-- The product torus `ℂ²/ℤ[i]²`, the square of the Gaussian torus. -/
noncomputable abbrev gaussianSq : ComplexTorus.{0} where
  V := ℂ × ℂ
  L := gaussianLattice.prod gaussianLattice
  isFull := gaussianSqLattice_isFull

/-- Non-instance: `ℂ²/ℤ[i]²` is polarizable but not simple. `W = ℂ × 0` meets `ℤ[i]²` in the full
lattice `ℤ[i] × 0`, and the subtorus `W/(ℤ[i] × 0) ≅ ℂ/ℤ[i]` is polarizable (the Gaussian Riemann
form on the first coordinate), with `0 ≠ W ≠ ℂ²`. -/
theorem gaussianSq_not_isSimple : ¬ gaussianSq.IsSimple := by
  rintro ⟨-, -, h⟩
  let W : Submodule ℂ (ℂ × ℂ) := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)
  have hW1 : ((1 : ℂ), (0 : ℂ)) ∈ W := by simp [W]
  have hWI : (I, (0 : ℂ)) ∈ W := by simp [W]
  have hW : (gaussianSq.L.comap W.subtype.toAddMonoidHom.toIntLinearMap).IsFullRealLattice := by
    let e : Fin 2 → W := ![⟨(1, 0), hW1⟩, ⟨(I, 0), hWI⟩]
    have hspan : Submodule.span ℤ (Set.range e) =
        gaussianSq.L.comap W.subtype.toAddMonoidHom.toIntLinearMap := by
      ext ⟨⟨z, w⟩, hzw⟩
      have hw : w = 0 := hzw
      subst hw
      rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair, Submodule.mem_comap]
      show _ ↔ (z, (0 : ℂ)) ∈ gaussianLattice.prod gaussianLattice
      rw [Submodule.mem_prod, gaussianLattice, Submodule.mem_span_pair]
      constructor
      · rintro ⟨a, b, hab⟩
        refine ⟨⟨a, b, ?_⟩, zero_mem _⟩
        have := congrArg (fun x : W => (x : ℂ × ℂ).1) hab
        simpa using this
      · rintro ⟨⟨a, b, hab⟩, -⟩
        refine ⟨a, b, Subtype.ext (Prod.ext ?_ ?_)⟩
        · simpa using hab
        · simp
    refine ⟨⟨2, e, ?_, hspan⟩, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have h1 := congrArg (fun x : W => (x : ℂ × ℂ).1.re) hg
      have h2 := congrArg (fun x : W => (x : ℂ × ℂ).1.im) hg
      simp [e] at h1 h2
      intro i
      fin_cases i <;> assumption
    · rw [← hspan, Submodule.span_span_of_tower, eq_top_iff]
      rintro ⟨⟨z, w⟩, hzw⟩ -
      have hw : w = 0 := hzw
      subst hw
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![z.re, z.im], Subtype.ext (Prod.ext (Complex.ext ?_ ?_) ?_)⟩ <;> simp [e]
  have hpol : (gaussianSq.subtorus W hW).IsPolarizable := by
    obtain ⟨E, e1, e2, e3, e4⟩ := gaussianTorus_isPolarizable
    refine ⟨LinearMap.mk₂ ℝ (fun u v : W => E (u : ℂ × ℂ).1 (v : ℂ × ℂ).1) ?_ ?_ ?_ ?_,
      fun v => e1 _, fun u hu v hv => e2 _ hu.1 _ hv.1, fun u v => e3 _ _, fun u hu => ?_⟩
    · intro u u' v
      exact LinearMap.congr_fun (map_add E _ _) _
    · intro r u v
      exact LinearMap.congr_fun (E.map_smul r _) _
    · intro u v v'
      exact map_add (E _) _ _
    · intro r u v
      exact (E _).map_smul r _
    · refine e4 _ fun h0 => hu (Subtype.ext (Prod.ext h0 ?_))
      exact u.2
  rcases h W hW hpol with hbot | htop
  · rw [hbot, Submodule.mem_bot] at hW1
    simp at hW1
  · have h01 : ((0 : ℂ), (1 : ℂ)) ∈ W := htop ▸ Submodule.mem_top
    simp [W] at h01

/-- Lift independence: `e_m(v + L, f + L^∨) = m² Im f(v) mod m` for any lifts `v`, `f` of
`m`-torsion points. -/
theorem weilPairing_eq {X : ComplexTorus.{u}} {m : ℕ} (v : X.V) (f : X.V →L⋆[ℂ] ℂ)
    (hx : m • (QuotientAddGroup.mk v : X) = 0) (hy : m • (QuotientAddGroup.mk f : X.Dual) = 0)
    (n : ℤ) (h3 : (m : ℝ) ^ 2 * (f v).im = n) :
    X.weilPairing m ⟨_, hx⟩ ⟨_, hy⟩ = n := by
  have hmv : m • v ∈ X.L := (QuotientAddGroup.eq_zero_iff _).1
    ((QuotientAddGroup.mk_nsmul _ _ _).trans hx)
  have hmf : m • f ∈ X.dualLattice := (QuotientAddGroup.eq_zero_iff (N := X.dual.L.toAddSubgroup)
    (m • f)).1 ((QuotientAddGroup.mk_nsmul _ _ _).trans hy)
  have h1 : ∀ g ∈ X.dualLattice, ∃ k : ℤ, (m : ℝ) ^ 2 * (g v).im = m * k := by
    intro g hg
    obtain ⟨k, hk⟩ := hg (m • v) hmv
    rw [map_nsmul, nsmul_eq_mul, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
      add_zero] at hk
    exact ⟨k, by rw [← hk]; ring⟩
  have h2 : ∀ l ∈ X.L, ∃ k : ℤ, (m : ℝ) ^ 2 * (f l).im = m * k := by
    intro l hl
    obtain ⟨k, hk⟩ := hmf l hl
    simp only [smul_apply, nsmul_eq_mul, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero] at hk
    exact ⟨k, by rw [← hk]; ring⟩
  obtain ⟨l, hl, ev⟩ : ∃ l ∈ X.L, (QuotientAddGroup.mk v : X).out = v + l :=
    ⟨-v + (QuotientAddGroup.mk v : X).out, (QuotientAddGroup.eq.mp
      (QuotientAddGroup.out_eq' (QuotientAddGroup.mk v : X)).symm :
        -v + (QuotientAddGroup.mk v : X).out ∈ X.L.toAddSubgroup),
      by abel⟩
  obtain ⟨g, hg, ef⟩ : ∃ g ∈ X.dualLattice, (QuotientAddGroup.mk f : X.Dual).out = f + g :=
    ⟨-f + (QuotientAddGroup.mk f : X.Dual).out, (QuotientAddGroup.eq.mp
      (QuotientAddGroup.out_eq' (QuotientAddGroup.mk f : X.Dual)).symm :
        -f + (QuotientAddGroup.mk f : X.Dual).out ∈ X.dual.L.toAddSubgroup),
      by abel⟩
  obtain ⟨k1, hk1⟩ := h1 g hg
  obtain ⟨k2, hk2⟩ := h2 l hl
  obtain ⟨c, hc⟩ := (mem_dualLattice_iff X g).1 hg l hl
  have key : (m : ℝ) ^ 2 *
      (((QuotientAddGroup.mk f : X.Dual).out : X.V →L⋆[ℂ] ℂ)
        ((QuotientAddGroup.mk v : X).out)).im =
      ((n + m * (k1 + k2 + m * c) : ℤ) : ℝ) := by
    rw [ev, ef]
    simp only [add_apply, map_add, Complex.add_im]
    push_cast
    rw [← hc]
    linear_combination h3 + hk1 + hk2
  simp only [ComplexTorus.weilPairing]
  rw [key, round_intCast]
  push_cast
  simp

/-- Degenerate case: the Weil pairing of the zero `m`-torsion point with any `y` is `0`. -/
theorem weilPairing_zero_left (X : ComplexTorus.{u}) (m : ℕ) (y : {y : X.Dual // m • y = 0}) :
    X.weilPairing m ⟨0, nsmul_zero m⟩ y = 0 := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hx : m • (QuotientAddGroup.mk (0 : X.V) : X) = 0 := by
    rw [QuotientAddGroup.mk_zero, nsmul_zero]
  have h := weilPairing_eq (X := X) 0 f hx hy 0 (by rw [map_zero, Complex.zero_im, mul_zero,
    Int.cast_zero])
  rw [Int.cast_zero] at h
  exact h

theorem half_torsion : (2 : ℕ) • (QuotientAddGroup.mk ((1 / 2 : ℝ) : ℂ) : gaussianTorus) = 0 := by
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, two_nsmul]
  show ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) ∈ gaussianLattice
  exact (mem_gaussianLattice_iff _).2 ⟨⟨1, by norm_num⟩, ⟨0, by simp⟩⟩

theorem conjMul_torsion (c : ℂ) (hc : 2 * c ∈ gaussianLattice) :
    (2 : ℕ) • (QuotientAddGroup.mk (conjMul c) : gaussianTorus.Dual) = 0 := by
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, two_nsmul]
  have h : conjMul c + conjMul c = conjMul (2 * c) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [add_apply, conjMul_apply]; ring
  show conjMul c + conjMul c ∈ gaussianTorus.dualLattice
  rw [h]
  exact (conjMul_mem_dualLattice_iff _).2 hc

/-- Test (`m = 2`): the independent 2-torsion points `1/2` and `i/2` (the latter through
`X^∨ ≅ X`, `c ↦ (v ↦ c v̄)`) pair to the generator `1` of `ℤ/2`. -/
theorem weilPairing_half_halfI :
    gaussianTorus.weilPairing 2 ⟨_, half_torsion⟩
      ⟨_, conjMul_torsion (((1 / 2 : ℝ) : ℂ) * I) (by
        rw [show (2 : ℂ) * (((1 / 2 : ℝ) : ℂ) * I) = I by push_cast; ring]
        exact I_mem_gaussianLattice)⟩ = 1 := by
  rw [weilPairing_eq _ _ _ _ 1 ?_, Int.cast_one]
  show ((2 : ℕ) : ℝ) ^ 2 * ((((1 / 2 : ℝ) : ℂ) * I) * starRingEnd ℂ ((1 / 2 : ℝ) : ℂ)).im = _
  simp only [Complex.conj_ofReal, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  push_cast; ring

/-- Test (`m = 2`, alternating): the 2-torsion point `1/2` pairs trivially with itself. -/
theorem weilPairing_half_half :
    gaussianTorus.weilPairing 2 ⟨_, half_torsion⟩
      ⟨_, conjMul_torsion ((1 / 2 : ℝ) : ℂ) (by
        rw [show (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; ring]
        exact one_mem_gaussianLattice)⟩ = 0 := by
  rw [weilPairing_eq _ _ _ _ 0 ?_, Int.cast_zero]
  show ((2 : ℕ) : ℝ) ^ 2 * (((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ ((1 / 2 : ℝ) : ℂ)).im = _
  simp only [Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  push_cast; ring

/-- Multiplication by `2` on `ℂ/(ℤ + ℤi)` as a term of `ComplexTorus.Hom` itself: a non-zero
morphism (an isogeny of degree `4`, `twoHom_isIsogeny_degree`) between genuine tori. -/
noncomputable def twoHomModel : ComplexTorus.Hom gaussianTorus gaussianTorus := twoHom

end ComplexTorus.Sanity
