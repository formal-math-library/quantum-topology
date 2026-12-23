import Canon.Algebra.Module.ZLattice.Geometry
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Canon.Aliases.SpaceA

open MeasureTheory

namespace Set.IsCentrallySymmetric

/-- A closed ball about the origin of a normed group is symmetric in the origin.
Catalogue: nt-def-centrally-symmetric-set. -/
theorem closedBall_zero {E : Type*} [SeminormedAddCommGroup E] (r : ℝ) :
    (Metric.closedBall (0 : E) r).IsCentrallySymmetric := by
  intro x hx
  simpa using hx

/-- The interval `[0, 1]` is not symmetric in the origin.
Catalogue: nt-def-centrally-symmetric-set. -/
theorem not_Icc_zero_one : ¬ (Set.Icc (0 : ℝ) 1).IsCentrallySymmetric := by
  intro h
  have := (h 1 ⟨zero_le_one, le_rfl⟩).1
  norm_num at this

/-- A set is symmetric in the origin iff it equals its own negative.
Catalogue: nt-def-centrally-symmetric-set. -/
theorem iff_neg_eq {E : Type*} [InvolutiveNeg E] (s : Set E) :
    s.IsCentrallySymmetric ↔ -s = s := by
  constructor
  · intro h
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · simpa using h (-x) hx
    · simpa [Set.mem_neg] using h x hx
  · intro h x hx
    rw [← h] at hx
    simpa [Set.mem_neg] using hx

end Set.IsCentrallySymmetric

namespace ZLattice

section Torus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- For a Haar measure `μ`, the torus `V/Λ` has total mass the covolume of `Λ`, i.e. `μ(D)`.
Catalogue: nt-con-torus-associated-to-a-lattice. -/
theorem torusMeasure_univ (μ : Measure E) [μ.IsAddHaarMeasure] :
    torusMeasure L μ Set.univ = ENNReal.ofReal (covolume L μ) := by
  rw [torusMeasure, Measure.map_apply measurable_quotient_mk'' MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ,
    covolume_eq_measure_fundamentalDomain L μ
      (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) μ),
    measureReal_def, ENNReal.ofReal_toReal]
  exact ((ZSpan.fundamentalDomain_isBounded _).measure_lt_top).ne

/-- The standard torus `ℝⁿ/ℤⁿ` has volume `1`.
Catalogue: nt-con-torus-associated-to-a-lattice. -/
theorem torusMeasure_univ_std (ι : Type*) [Fintype ι] :
    torusMeasure (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) volume Set.univ = 1 := by
  rw [torusMeasure_univ, covolume_eq_measure_fundamentalDomain _ volume
      (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ ι) volume),
    ZSpan.fundamentalDomain_pi_basisFun, measureReal_def, Real.volume_pi_Ico]
  simp

end Torus

end ZLattice

namespace Submodule.IsZStructure

/-- The integers `ℤ ⊂ ℂ` form a `ℤ`-structure on the one-dimensional `ℂ`-vector space `ℂ`.
Catalogue: nt-def-integral-structure-z-structure-on-a-vector-space. -/
theorem int_complex : IsZStructure ℂ (LinearMap.range (Algebra.linearMap ℤ ℂ)) := by
  refine ⟨{1}, (linearIndepOn_singleton_iff ℤ).2 one_ne_zero,
    (linearIndepOn_singleton_iff ℂ).2 one_ne_zero, ?_, ?_⟩
  · exact (Submodule.span_singleton_eq_top_iff ℂ (1 : ℂ)).2 fun v ↦ ⟨v, mul_one v⟩
  · ext z
    simp only [Submodule.mem_span_singleton, LinearMap.mem_range, Algebra.linearMap_apply,
      zsmul_eq_mul, mul_one, eq_intCast]

/-- On the zero vector space the zero subgroup is a `ℤ`-structure (empty basis).
Catalogue: nt-def-integral-structure-z-structure-on-a-vector-space. -/
theorem bot_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℂ V] [Subsingleton V] :
    IsZStructure ℂ (⊥ : Submodule ℤ V) :=
  ⟨∅, linearIndepOn_empty _ _, linearIndepOn_empty _ _, Subsingleton.elim _ _,
    Submodule.span_empty⟩

/-- The zero subgroup of `ℂ` (free of rank `0 ≠ dim ℂ`) is not a `ℤ`-structure on `ℂ`.
Catalogue: nt-def-integral-structure-z-structure-on-a-vector-space. -/
theorem not_bot_complex : ¬ IsZStructure ℂ (⊥ : Submodule ℤ ℂ) := by
  rintro ⟨s, -, -, hK, hZ⟩
  have hs : s ⊆ {0} := fun x hx ↦ by
    have : x ∈ Submodule.span ℤ s := Submodule.subset_span hx
    rw [hZ, Submodule.mem_bot] at this
    exact this
  have h1 : (1 : ℂ) ∈ Submodule.span ℂ s := hK ▸ Submodule.mem_top
  have := Submodule.span_mono (R := ℂ) hs h1
  rw [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at this
  exact one_ne_zero this

/-- Over a field of positive characteristic only the zero space carries a `ℤ`-structure: the
`ℤ`-span of a nonempty `K`-basis is torsion, hence not free (e.g. `⊤` in `ZMod 2` is not one).
Catalogue: nt-def-integral-structure-z-structure-on-a-vector-space. -/
theorem subsingleton_of_charP {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : ℕ)
    [CharP K p] [NeZero p] {V₀ : Submodule ℤ V} (h : IsZStructure K V₀) : Subsingleton V := by
  obtain ⟨s, hZ, -, hK, -⟩ := h
  have hs : s = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ NeZero.ne p ?_
    have hpx : ((p : ℤ)) • x = (0 : ℤ) • x := by
      rw [← Int.cast_smul_eq_zsmul K, Int.cast_natCast, CharP.cast_eq_zero K p, zero_smul,
        zero_smul]
    exact_mod_cast hZ.smul_left_injective ⟨x, hx⟩ hpx
  refine subsingleton_of_forall_eq 0 fun v ↦ ?_
  have hv : v ∈ Submodule.span K s := hK ▸ Submodule.mem_top
  rwa [hs, Submodule.span_empty, Submodule.mem_bot] at hv

end Submodule.IsZStructure

namespace Submodule

/-- In characteristic `0` a full lattice is a `ℤ`-structure on a finite-dimensional space: the
`ℤ`-span of a finite `F`-basis is free on it, and a finite `ℤ`-independent `F`-basis can be
indexed by `Fin n`.
Catalogue: nt-def-full-lattice. -/
theorem isFullLattice_iff_finiteDimensional_and_isZStructure {F V : Type*} [Field F]
    [CharZero F] [AddCommGroup V] [Module F V] (M : Submodule ℤ V) :
    M.IsFullLattice F ↔ FiniteDimensional F V ∧ IsZStructure F M := by
  constructor
  · rintro ⟨n, b, rfl⟩
    refine ⟨b.finiteDimensional_of_finite, Set.range b, ?_, ?_, b.span_eq, rfl⟩
    · exact (linearIndepOn_id_range_iff b.injective).2
        (b.linearIndependent.restrict_scalars' ℤ)
    · exact (linearIndepOn_id_range_iff b.injective).2 b.linearIndependent
  · rintro ⟨hfin, s, -, hF, hspan, rfl⟩
    have : Finite s := hF.finite
    have : Fintype s := Fintype.ofFinite s
    let b := (Module.Basis.mk hF.linearIndependent (by simp [hspan])).reindex
      (Fintype.equivFin s)
    refine ⟨Fintype.card s, b, ?_⟩
    rw [Module.Basis.range_reindex, Module.Basis.coe_mk]
    simp

end Submodule

namespace Submodule.IsFullLattice

/-- `ℤⁿ` is a full lattice in `ℝⁿ`.
Catalogue: nt-def-full-lattice. -/
theorem span_basisFun (n : ℕ) :
    (span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))).IsFullLattice ℝ :=
  ⟨n, Pi.basisFun ℝ (Fin n), rfl⟩

/-- `ℤ = ℤ e₁` is not a full lattice in `ℝ²` (its rank is `1 < 2`).
Catalogue: nt-def-full-lattice. -/
theorem not_span_single :
    ¬ (span ℤ {Pi.single 0 1} : Submodule ℤ (Fin 2 → ℝ)).IsFullLattice ℝ := by
  rintro ⟨n, b, hb⟩
  have h : span ℝ ({Pi.single 0 1} : Set (Fin 2 → ℝ)) = ⊤ := by
    rw [← span_span_of_tower ℤ ℝ, ← hb, span_span_of_tower, b.span_eq]
  have h2 := finrank_span_le_card (R := ℝ) ({Pi.single 0 1} : Set (Fin 2 → ℝ))
  rw [h, finrank_top, Module.finrank_fin_fun] at h2
  simp at h2

/-- A full lattice in `ℂⁿ` (generated by an `ℝ`-basis) has rank `2n` over `ℤ`.
Catalogue: nt-def-full-lattice. -/
theorem finrank_eq_of_complex (n : ℕ) (M : Submodule ℤ (Fin n → ℂ)) (hM : M.IsFullLattice ℝ) :
    Module.finrank ℤ M = 2 * n := by
  obtain ⟨m, b, rfl⟩ := hM
  rw [finrank_span_eq_card (b.linearIndependent.restrict_scalars (R := ℤ)
    fun c d h => by simpa using h)]
  have h := Module.finrank_eq_card_basis b
  rw [Module.finrank_pi_fintype] at h
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  rw [Fintype.card_fin]
  omega

end Submodule.IsFullLattice

namespace ZLattice

/-- The standard lattice `ℤⁿ ⊂ ℝⁿ`, a full lattice.
See more: Stein, Modular Forms: A Computational Approach, §A.3.6, unnumbered.
Catalogue: nt-con-moduli-space-of-lattices. -/
noncomputable def stdLattice (n : ℕ) : FullLattice n :=
  ⟨Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis), inferInstance,
    ZSpan.span_top _⟩

/-- The moduli space of lattices in `ℝⁿ` is nonempty: it contains the class of `ℤⁿ`.
Catalogue: nt-con-moduli-space-of-lattices. -/
theorem moduliSpace_nonempty (n : ℕ) : Nonempty (ModuliSpace n) :=
  ⟨Quotient.mk _ (stdLattice n)⟩

/-- In dimension `0` there is exactly one lattice up to similarity.
Catalogue: nt-con-moduli-space-of-lattices. -/
theorem moduliSpace_zero_subsingleton : Subsingleton (ModuliSpace 0) := by
  refine ⟨fun a b ↦ Quotient.inductionOn₂ a b fun L L' ↦ Quotient.sound ?_⟩
  have hL : L.1 = L'.1 := by
    ext x
    rw [Subsingleton.elim x 0]
    simp only [zero_mem]
  exact ⟨1, one_pos, LinearIsometryEquiv.refl ℝ _, LinearMap.det_id, by simp [hL]⟩

/-- The lattice `cL`, for a full lattice `L` in `ℝⁿ` and a real `c ≠ 0`, written as the
preimage of `L` under `x ↦ c⁻¹ • x`.
See more: Stein, Modular Forms: A Computational Approach, §A.3.6, unnumbered.
Catalogue: nt-con-moduli-space-of-lattices. -/
noncomputable def FullLattice.smul {n : ℕ} (L : FullLattice n) (c : ℝ) (hc : c ≠ 0) :
    FullLattice n :=
  ⟨ZLattice.comap ℝ L.1 (c⁻¹ • LinearMap.id),
    haveI := L.2.1
    ZLattice.comap_discreteTopology ℝ L.1 (continuous_const_smul c⁻¹)
      (smul_right_injective _ (inv_ne_zero hc)),
    ZLattice.comap_span_top ℝ L.1 L.2.2 fun x _ ↦ ⟨c • x, by
      simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_smul, inv_mul_cancel₀ hc,
        one_smul]⟩⟩

/-- Every full lattice `L` in `ℝⁿ` is similar to `cL` for `c > 0`; for `n ≥ 1` and `c ≠ 1`
these are different lattices, so similarity is not equality.
Catalogue: nt-con-moduli-space-of-lattices. -/
theorem similar_smul {n : ℕ} (L : FullLattice n) {c : ℝ} (hc : 0 < c) :
    Similar L (L.smul c hc.ne') := by
  refine ⟨c, hc, LinearIsometryEquiv.refl ℝ _, LinearMap.det_id, ?_⟩
  change _ = (fun x ↦ c⁻¹ • x) ⁻¹' (L.1 : Set (EuclideanSpace ℝ (Fin n)))
  rw [Set.preimage_smul₀ (inv_ne_zero hc.ne'), inv_inv, ← Set.image_smul]
  rfl

/-- The lattice `ℤ × 2ℤ ⊂ ℝ²`: the `ℤ`-span of the basis `(e₀, 2e₁)`.
See more: Stein, Modular Forms: A Computational Approach, §A.3.6, unnumbered.
Catalogue: nt-con-moduli-space-of-lattices. -/
noncomputable def intTwoIntLattice : FullLattice 2 :=
  ⟨Submodule.span ℤ (Set.range ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.isUnitSMul
      (w := ![1, 2]) fun i ↦ by fin_cases i <;> norm_num)), inferInstance, ZSpan.span_top _⟩

/-- A vector of `ℤ² ⊂ ℝ²` has integer coordinates.
Catalogue: nt-con-moduli-space-of-lattices. -/
lemma mem_stdLattice {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (stdLattice 2).1) (i : Fin 2) :
    ∃ k : ℤ, x i = k := by
  obtain ⟨k, hk⟩ := ((Module.Basis.mem_span_iff_repr_mem ℤ _ x).1 hx) i
  exact ⟨k, by simpa using hk.symm⟩

/-- A vector of `ℤ × 2ℤ ⊂ ℝ²` has an integer first and an even second coordinate.
Catalogue: nt-con-moduli-space-of-lattices. -/
lemma mem_intTwoIntLattice {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ intTwoIntLattice.1) :
    (∃ k : ℤ, x 0 = k) ∧ ∃ k : ℤ, x 1 = 2 * k := by
  have h := (Module.Basis.mem_span_iff_repr_mem ℤ _ x).1 hx
  obtain ⟨k₀, h₀⟩ := h 0
  obtain ⟨k₁, h₁⟩ := h 1
  simp only [Module.Basis.repr_isUnitSMul, Units.smul_def, Units.val_inv_eq_inv_val,
    IsUnit.unit_spec, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr, algebraMap_int_eq,
    eq_intCast, Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, one_mul,
    smul_eq_mul] at h₀ h₁
  refine ⟨⟨k₀, h₀.symm⟩, k₁, ?_⟩
  rw [h₁]
  ring

/-- The lattices `ℤ²` and `ℤ × 2ℤ` in `ℝ²` are not similar, so similarity is not the total
relation: similarity scales all lengths by the same factor, and `ℤ²` has two orthogonal
shortest vectors while `ℤ × 2ℤ` does not.
Catalogue: nt-con-moduli-space-of-lattices. -/
theorem not_similar_std_intTwoInt : ¬ Similar (stdLattice 2) intTwoIntLattice := by
  rintro ⟨c, hc, g, -, h⟩
  have hnorm (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hone {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x ≠ 0) (k₀ k₁ : ℤ) (h₀ : x 0 = k₀)
      (h₁ : x 1 = k₁) : 1 ≤ ‖x‖ := by
    have hk : k₀ ≠ 0 ∨ k₁ ≠ 0 := by
      by_contra! hk
      refine hx0 (PiLp.ext fun i ↦ ?_)
      fin_cases i <;> simp [h₀, h₁, hk.1, hk.2]
    have hsq : (1 : ℝ) ≤ (k₀ : ℝ) ^ 2 + (k₁ : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ k₀ ^ 2 + k₁ ^ 2 := by
        rcases hk with hk | hk
        · nlinarith [sq_pos_of_ne_zero hk, sq_nonneg k₁]
        · nlinarith [sq_pos_of_ne_zero hk, sq_nonneg k₀]
      exact_mod_cast this
    rw [← h₀, ← h₁, ← hnorm] at hsq
    nlinarith [norm_nonneg x]
  have hstd {x} (hx : x ∈ (stdLattice 2).1) (hx0 : x ≠ 0) : 1 ≤ ‖x‖ := by
    obtain ⟨k₀, h₀⟩ := mem_stdLattice hx 0
    obtain ⟨k₁, h₁⟩ := mem_stdLattice hx 1
    exact hone hx0 k₀ k₁ h₀ h₁
  have htwo {x} (hx : x ∈ intTwoIntLattice.1) (hx0 : x ≠ 0) : 1 ≤ ‖x‖ := by
    obtain ⟨⟨k₀, h₀⟩, k₁, h₁⟩ := mem_intTwoIntLattice hx
    exact hone hx0 k₀ (2 * k₁) h₀ (by push_cast; exact h₁)
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hn₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hn₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₀ : e₀ ∈ (stdLattice 2).1 := Submodule.subset_span ⟨0, by simp [e₀]⟩
  have he₁ : e₁ ∈ (stdLattice 2).1 := Submodule.subset_span ⟨1, by simp [e₁]⟩
  have he₀' : e₀ ∈ intTwoIntLattice.1 :=
    Submodule.subset_span ⟨0, by simp [e₀, Module.Basis.isUnitSMul_apply]⟩
  have himg {x} (hx : x ∈ (stdLattice 2).1) : c • g x ∈ intTwoIntLattice.1 := by
    rw [← SetLike.mem_coe, ← h]
    exact ⟨x, hx, rfl⟩
  have hnsmul (x : EuclideanSpace ℝ (Fin 2)) : ‖c • g x‖ = c * ‖x‖ := by
    rw [norm_smul, g.norm_map, Real.norm_of_nonneg hc.le]
  have hc1 : c = 1 := by
    apply le_antisymm
    · rw [← SetLike.mem_coe, ← h] at he₀'
      obtain ⟨v, hv, hve⟩ := he₀'
      change c • g v = e₀ at hve
      have hv0 : v ≠ 0 := by
        rintro rfl
        rw [map_zero, smul_zero] at hve
        simp [← hve] at hn₀
      have := hnsmul v
      rw [hve, hn₀] at this
      nlinarith [hstd hv hv0]
    · have h0 : c • g e₀ ≠ 0 := by
        intro h0
        have := hnsmul e₀
        rw [h0, norm_zero, hn₀] at this
        linarith
      have := htwo (himg he₀) h0
      rwa [hnsmul, hn₀, mul_one] at this
  subst hc1
  have hshort {y} (hy : y ∈ intTwoIntLattice.1) (hy1 : ‖y‖ = 1) : y 1 = 0 ∧ y 0 ^ 2 = 1 := by
    obtain ⟨-, k, hk⟩ := mem_intTwoIntLattice hy
    have hsum := hnorm y
    rw [hy1, hk] at hsum
    have hk0 : k = 0 := by
      have : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [sq_nonneg (y 0)]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [hk0, Int.cast_zero, mul_zero] at hk hsum
    exact ⟨hk, by linarith⟩
  have hy₀ := hshort (by simpa using himg he₀) (by rw [g.norm_map, hn₀])
  have hy₁ := hshort (by simpa using himg he₁) (by rw [g.norm_map, hn₁])
  have hinner : inner ℝ (g e₀) (g e₁) = 0 := by
    rw [g.inner_map_map]
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  rw [PiLp.inner_apply, Fin.sum_univ_two, hy₀.1, hy₁.1] at hinner
  simp only [RCLike.inner_apply, conj_trivial, mul_zero, add_zero] at hinner
  nlinarith [hy₀.2, hy₁.2]

end ZLattice

namespace AliasAgreement.SpaceA
universe u
open Set CategoryTheory Topology
open scoped ContDiff Manifold

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: nt-def-convex-set. -/
theorem convex_iff_segment {E : Type*} [AddCommGroup E] [Module ℝ E] (T : Set E) :
    Convex ℝ T ↔
      ∀ x ∈ T, ∀ y ∈ T, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ T := by
  first
  | exact Aliases.SpaceA.convex_iff_segment
      (T := T)
  | exact Aliases.SpaceA.convex_iff_segment
      (T := T) ..
  | (apply Aliases.SpaceA.convex_iff_segment <;> assumption)

end AliasAgreement.SpaceA
