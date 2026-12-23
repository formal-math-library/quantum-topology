import Canon.AlgebraicGeometry.FarguesFontaine.Basic.Widening.ExampleFrobeniusAtInfinity
import Canon.AlgebraicGeometry.FarguesFontaine.Construction.PseudouniformizerIndependence
import Canon.AlgebraicGeometry.FarguesFontaine.Construction.Sanity
import Canon.AlgebraicGeometry.FarguesFontaine.PuncturedDisc
import Canon.Models.TiltPerfCurve

/-!
# Tests for the punctured open unit disc over an affinoid perfectoid space

* A point of `Spa R⁺⟦t⟧` lies in the punctured disc exactly when `tϖ` is invertible at it; the
  disc is homeomorphic, with the same valuations, to the space `FarguesFontaine.SpaLocus` of
  continuous valuations of `R⁺⟦t⟧`, bounded by `1`, at which `tϖ` is invertible.
* At every point of `Spa R⁺⟦t⟧` the absolute values of `t` and `ϖ` are less than `1`, so the
  points of the disc have `0 < |t| < 1`; the disc is empty when `ϖ` is `0` or a unit of `R⁺`.
* The disc does not depend on `ϖ` up to mutual divisibility of powers.
* Over the ring of integers `O_C` of a complete nonarchimedean field `C` (a perfectoid field of
  characteristic `p`, for the page), every `c` with `0 < |c| < 1` gives the point `f ↦ |f(c)|` of
  the disc, and the centre `t = 0` is a point of `Spa O_C⟦t⟧` outside the disc.
* Over `ℤ₂` with `ϖ = 2` the disc is the punctured open unit disc `{0 < |t| < 1}` over `ℚ₂`
  inside `Spa ℤ₂⟦t⟧`: it has the points `t ↦ c` for `c ∈ ℚ₂` with `0 < |c| < 1`, and it is neither
  empty nor the whole of `Spa ℤ₂⟦t⟧`, as it misses the centre, at which `ϖ` is invertible; the
  disc with `ϖ = 0` misses a point at which `t` is invertible.
* The disc in mixed characteristic consists of the points with `0 < |π| < 1` and `0 < |[ϖ]| < 1`,
  and it does not depend on `ϖ` up to mutual divisibility of powers.
* The disc in mixed characteristic is the space `Y_S` over `E` inside `Spa W_{O_E}(R⁺)`: it has
  the point of the untilt `C` for `R⁺ = O_C♭` and `E = ℚ_p`, it is empty for `ϖ = 0`, and over
  `𝔽₂[X]` with `ϖ = X` it misses a point at which `[X]` is invertible and `π` vanishes.
-/

namespace FarguesFontaine

open TopologicalSpace ConstructionSanity

universe u

section General

variable {A : Type u} [CommRing A]

/-- A valuation that is continuous for the `I`-adic topology is less than `1` on `I`: the
elements of `I` are topologically nilpotent. -/
theorem not_vle_one_of_mem_of_isContinuous (I : Ideal A) (v : ValuativeRel A)
    (hv : @ValuativeRel.IsContinuous _ _ I.adicTopology v) {a : A} (ha : a ∈ I) :
    ¬ v.vle 1 a := by
  intro h
  let _ := I.adicTopology
  obtain ⟨n, -, hn⟩ := I.hasBasis_nhds_zero_adic.mem_iff.1
    ((hv 1).mem_nhds (show (0 : A) ∈ {a | ¬ v.vle 1 a} from v.not_vle_one_zero))
  have hpow : ∀ k : ℕ, v.vle 1 (a ^ k) := by
    intro k
    induction k with
    | zero => exact (pow_zero a).symm ▸ (v.vle_total 1 1).elim id id
    | succ k ih =>
      have h1 := v.mul_vle_mul_left ih a
      rw [one_mul, ← pow_succ] at h1
      exact v.vle_trans h h1
  exact hn (Ideal.pow_mem_pow ha n) (hpow n)

/-- The open subset of `Spa(A, A⁺)` on which `f` is invertible is the set `Spa.rationalOpen` of
the points `x` with `|g(x)| ≤ |f(x)| ≠ 0` for all `g` in the empty family. -/
theorem coe_nonzeroLocus_eq_rationalOpen [TopologicalSpace A] (P : HuberPair A) (f : A) :
    (Spa.nonzeroLocus P f : Set (Spa P)) = Spa.rationalOpen P ∅ f :=
  Set.ext fun _ => ⟨fun h => ⟨fun t ht => absurd ht (Finset.notMem_empty t), h⟩, fun h => h.2⟩

/-- The Huber pair `(A, A)` of an `I`-adic ring is the pair `huberPairAdic` through which the
loci `FarguesFontaine.SpaLocus` are compared with open subsets of `Spa`. -/
theorem ofAdic_eq_huberPairAdic (I : Ideal A) (hI : I.FG) :
    HuberPair.ofAdic I hI = @huberPairAdic A _ I.adicTopology I rfl hI :=
  rfl

end General

section EqualCharacteristic

variable {O : Type u} [CommRing O]

/-- A point of `Spa R⁺⟦t⟧` lies in the punctured open unit disc exactly when the product `tϖ` is
invertible at it. -/
theorem mem_openPuncturedDisc_iff {ϖ : O}
    (x : @Spa (PowerSeries O) _
      (Ideal.span {PowerSeries.X, PowerSeries.C ϖ} : Ideal (PowerSeries O)).adicTopology
      (HuberPair.ofAdic _ (Submodule.fg_span (Set.toFinite _)))) :
    x ∈ openPuncturedDisc ϖ ↔ ¬ x.1.vle (PowerSeries.X * PowerSeries.C ϖ) 0 :=
  ⟨fun h => not_vle_zero_mul x.1 h.1 h.2, fun h => not_vle_zero_of_mul x.1 h⟩

/-- The punctured open unit disc, an open subspace of `Spa R⁺⟦t⟧`, is homeomorphic to the space
`SpaLocus` of the valuations of `R⁺⟦t⟧` that are continuous for the
`(t, ϖ)`-adic topology, bounded by `1` and nonzero at `tϖ`, by a map that keeps the valuation. -/
theorem exists_homeomorph_puncturedDisc (ϖ : O) :
    ∃ e : SpaLocus (Ideal.span {PowerSeries.X, PowerSeries.C ϖ}) (PowerSeries.X * PowerSeries.C ϖ) ≃ₜ openPuncturedDisc ϖ, ∀ x, (e x).1.1 = x.1 :=
  ⟨(puncturedDiscHomeomorphSpa O ϖ).trans (Homeomorph.setCongr (Set.ext fun x =>
    (mem_openPuncturedDisc_iff x).symm)), fun _ => rfl⟩

/-- Without a pseudo-uniformizer, for `ϖ = 0`, the punctured open unit disc is empty. -/
theorem openPuncturedDisc_zero : openPuncturedDisc (0 : O) = ⊥ :=
  le_bot_iff.1 fun x hx => hx.2
    ((congrArg (x.1.vle · 0) (map_zero PowerSeries.C)).mpr (vle_zero_zero x.1))

/-- The punctured open unit disc does not depend on the pseudo-uniformizer: if `ϖ` divides a
power of `ϖ'` and `ϖ'` divides a power of `ϖ`, the discs of `ϖ` and `ϖ'` are homeomorphic by a
map that keeps the valuation of `R⁺⟦t⟧`. -/
theorem exists_homeomorph_openPuncturedDisc_of_dvd {ϖ ϖ' : O} {n m : ℕ} (h : ϖ ∣ ϖ' ^ n)
    (h' : ϖ' ∣ ϖ ^ m) :
    ∃ e : openPuncturedDisc ϖ ≃ₜ openPuncturedDisc ϖ', ∀ x, (e x).1.1 = x.1.1 := by
  obtain ⟨e, he⟩ := exists_homeomorph_puncturedDisc ϖ
  obtain ⟨e', he'⟩ := exists_homeomorph_puncturedDisc ϖ'
  refine ⟨(e.symm.trans (powerSeriesHomeomorphOfDvd O h h')).trans e', fun x => ?_⟩
  have h1 : (e.symm x).1 = x.1.1 := by
    rw [← he (e.symm x), Homeomorph.apply_symm_apply]
  exact ((he' _).trans (powerSeriesHomeomorphOfDvd_val O h h' _)).trans h1

/-- At every point of `Spa R⁺⟦t⟧` the coordinate `t` and the pseudo-uniformizer `ϖ` have absolute
value less than `1`: the disc is an open unit disc. -/
theorem not_vle_one_X_and_not_vle_one_C {ϖ : O}
    (x : @Spa (PowerSeries O) _
      (Ideal.span {PowerSeries.X, PowerSeries.C ϖ} : Ideal (PowerSeries O)).adicTopology
      (HuberPair.ofAdic _ (Submodule.fg_span (Set.toFinite _)))) :
    ¬ x.1.vle 1 PowerSeries.X ∧ ¬ x.1.vle 1 (PowerSeries.C ϖ) :=
  ⟨not_vle_one_of_mem_of_isContinuous _ x.1 x.2.1 (Ideal.subset_span (Set.mem_insert _ _)),
    not_vle_one_of_mem_of_isContinuous _ x.1 x.2.1
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩

/-- The points of the punctured open unit disc are the points of `Spa R⁺⟦t⟧` at which the
coordinate `t` and the pseudo-uniformizer `ϖ` satisfy `0 < |t| < 1` and `0 < |ϖ| < 1`. -/
theorem mem_openPuncturedDisc_iff_lt {ϖ : O}
    (x : @Spa (PowerSeries O) _
      (Ideal.span {PowerSeries.X, PowerSeries.C ϖ} : Ideal (PowerSeries O)).adicTopology
      (HuberPair.ofAdic _ (Submodule.fg_span (Set.toFinite _)))) :
    x ∈ openPuncturedDisc ϖ ↔
      (¬ x.1.vle PowerSeries.X 0 ∧ ¬ x.1.vle 1 PowerSeries.X) ∧
        ¬ x.1.vle (PowerSeries.C ϖ) 0 ∧ ¬ x.1.vle 1 (PowerSeries.C ϖ) :=
  ⟨fun h => ⟨⟨h.1, (not_vle_one_X_and_not_vle_one_C x).1⟩, h.2,
    (not_vle_one_X_and_not_vle_one_C x).2⟩, fun h => ⟨h.1.1, h.2.1⟩⟩

/-- If `ϖ` is a unit of `R⁺` the punctured open unit disc is empty: a pseudo-uniformizer is not
a unit of `R⁺`. -/
theorem openPuncturedDisc_eq_bot_of_isUnit {ϖ : O} (h : IsUnit ϖ) : openPuncturedDisc ϖ = ⊥ := by
  refine le_bot_iff.1 fun x _ => (not_vle_one_X_and_not_vle_one_C x).2 ?_
  obtain ⟨u, rfl⟩ := h
  have h1 := x.1.mul_vle_mul_left (x.2.2 (PowerSeries.C (↑u⁻¹ : O)) (Subring.mem_top _))
    (PowerSeries.C (u : O))
  rwa [one_mul, ← map_mul, Units.inv_mul, map_one] at h1

end EqualCharacteristic

section Points

variable {C : Type u} [NormedField C] [IsUltrametricDist C] [CompleteSpace C]

/-- Over the ring of integers `O_C` of a complete nonarchimedean field `C` with a
pseudo-uniformizer `ϖ`, every `c ∈ C` with `0 < |c| < 1` gives a point of the punctured open unit
disc: the valuation `f ↦ |f(c)|` of `O_C⟦t⟧`. -/
theorem exists_mem_openPuncturedDisc_vle_iff (c : C) (h0 : 0 < ‖c‖) (hc : ‖c‖ < 1)
    (ϖ : (NormedField.valuation (K := C)).valuationSubring) (hϖ0 : 0 < ‖(ϖ : C)‖)
    (hϖ : ‖(ϖ : C)‖ < 1) :
    ∃ x ∈ openPuncturedDisc ϖ, ∀ f g, x.1.vle f g ↔ ‖evalAt c hc f‖ ≤ ‖evalAt c hc g‖ :=
  ⟨⟨(puncturedDiscEvalPoint c h0 hc ϖ hϖ0 hϖ).1, (puncturedDiscEvalPoint c h0 hc ϖ hϖ0 hϖ).2.1,
      fun a _ => (puncturedDiscEvalPoint c h0 hc ϖ hϖ0 hϖ).2.2.1 a⟩,
    (mem_openPuncturedDisc_iff _).2 (puncturedDiscEvalPoint c h0 hc ϖ hϖ0 hϖ).2.2.2,
    fun f g => by
      change ‖evalAt c hc f‖₊ ≤ ‖evalAt c hc g‖₊ ↔ _
      rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]⟩

/-- The centre `t = 0` of the disc over `O_C`, the valuation `f ↦ |f(0)|` of `O_C⟦t⟧`, is a point
of `Spa O_C⟦t⟧` that does not lie in the punctured open unit disc. -/
theorem exists_notMem_openPuncturedDisc_vle_iff
    (ϖ : (NormedField.valuation (K := C)).valuationSubring) (hϖ : ‖(ϖ : C)‖ < 1) :
    ∃ x : @Spa (PowerSeries (NormedField.valuation (K := C)).valuationSubring) _
        (Ideal.span {PowerSeries.X, PowerSeries.C ϖ}).adicTopology
        (HuberPair.ofAdic _ (Submodule.fg_span (Set.toFinite _))),
      x ∉ openPuncturedDisc ϖ ∧ ∀ f g, x.1.vle f g ↔
        ‖evalAt (0 : C) (norm_zero.trans_lt one_pos) f‖ ≤
          ‖evalAt (0 : C) (norm_zero.trans_lt one_pos) g‖ := by
  have h : ‖(0 : C)‖ < 1 := norm_zero.trans_lt one_pos
  refine ⟨⟨(ValuativeRel.ofValuation (NormedField.valuation (K := C))).comap (evalAt 0 h),
    isContinuous_comap_of_le _ (norm_evalAt_le_one 0 h) _ _ (max_lt h hϖ)
      (norm_evalAt_of_mem_span 0 h ϖ hϖ), fun a _ => ?_⟩, fun hx => hx.1 ?_, fun f g => ?_⟩
  · change ‖evalAt 0 h a‖₊ ≤ ‖evalAt 0 h 1‖₊
    rw [map_one, nnnorm_one, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    exact norm_evalAt_le_one 0 h a
  · change ‖evalAt 0 h PowerSeries.X‖₊ ≤ ‖evalAt 0 h 0‖₊
    rw [evalAt_X, map_zero]
  · change ‖evalAt 0 h f‖₊ ≤ ‖evalAt 0 h g‖₊ ↔ _
    rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]

/-- There is a nonempty punctured open unit disc: over the integers of any complete
nonarchimedean field with a pseudo-uniformizer `ϖ`, it has the point `t ↦ ϖ`. -/
theorem exists_mem_openPuncturedDisc
    (ϖ : (NormedField.valuation (K := C)).valuationSubring) (hϖ0 : 0 < ‖(ϖ : C)‖)
    (hϖ : ‖(ϖ : C)‖ < 1) : ∃ x, x ∈ openPuncturedDisc ϖ :=
  (exists_mem_openPuncturedDisc_vle_iff (ϖ : C) hϖ0 hϖ ϖ hϖ0 hϖ).imp fun _ h => h.1

end Points

section Padic

/-- The element `2` of `ℚ₂` has absolute value less than `1`. -/
theorem norm_two_padic_lt_one : ‖(2 : ℚ_[2])‖ < 1 := by
  have h : ‖((2 : ℕ) : ℚ_[2])‖ = ((2 : ℕ) : ℝ)⁻¹ := Padic.norm_p
  rw [Nat.cast_ofNat] at h
  rw [h]
  norm_num

/-- The element `2` of `ℚ₂` lies in the ring of integers of `ℚ₂`. -/
theorem two_mem_valuationSubring_padic :
    (2 : ℚ_[2]) ∈ (NormedField.valuation (K := ℚ_[2])).valuationSubring := by
  change NormedField.valuation (2 : ℚ_[2]) ≤ 1
  rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
  exact norm_two_padic_lt_one.le

/-- The punctured open unit disc over `ℚ₂`, the disc inside `Spa ℤ₂⟦t⟧` for `ϖ = 2`: every
`c ∈ ℚ₂` with `0 < |c| < 1` gives the point `f ↦ |f(c)|` of the disc. -/
theorem exists_mem_openPuncturedDisc_padic_vle_iff (c : ℚ_[2]) (h0 : 0 < ‖c‖) (hc : ‖c‖ < 1) :
    ∃ x ∈ openPuncturedDisc (⟨2, two_mem_valuationSubring_padic⟩ :
        (NormedField.valuation (K := ℚ_[2])).valuationSubring),
      ∀ f g, x.1.vle f g ↔ ‖evalAt c hc f‖ ≤ ‖evalAt c hc g‖ :=
  exists_mem_openPuncturedDisc_vle_iff c h0 hc _ (norm_pos_iff.2 two_ne_zero)
    norm_two_padic_lt_one

/-- Some punctured open unit disc is not empty: the disc over the integers of `ℚ₂` with
`ϖ = 2` has the point `t ↦ 2`. -/
theorem exists_openPuncturedDisc_ne_bot :
    ∃ (O : Type) (_ : CommRing O) (ϖ : O), openPuncturedDisc ϖ ≠ ⊥ := by
  obtain ⟨x, hx⟩ := exists_mem_openPuncturedDisc (C := ℚ_[2]) ⟨2, two_mem_valuationSubring_padic⟩
    (norm_pos_iff.2 two_ne_zero) norm_two_padic_lt_one
  exact ⟨(NormedField.valuation (K := ℚ_[2])).valuationSubring, inferInstance,
    ⟨2, two_mem_valuationSubring_padic⟩, fun h => (Opens.ne_bot_iff_nonempty _).2 ⟨x, hx⟩ h⟩

/-- Some punctured open unit disc is not the whole adic spectrum: over the integers of `ℚ₂`
with `ϖ = 2` the centre `t = 0` of the disc is missing. -/
theorem exists_openPuncturedDisc_ne_top :
    ∃ (O : Type) (_ : CommRing O) (ϖ : O), openPuncturedDisc ϖ ≠ ⊤ := by
  obtain ⟨x, hx, -⟩ := exists_notMem_openPuncturedDisc_vle_iff (C := ℚ_[2])
    ⟨2, two_mem_valuationSubring_padic⟩ norm_two_padic_lt_one
  exact ⟨(NormedField.valuation (K := ℚ_[2])).valuationSubring, inferInstance,
    ⟨2, two_mem_valuationSubring_padic⟩, fun h => hx (h.symm ▸ (trivial : x ∈ (⊤ : Opens _)))⟩

/-- The centre of a disc is not in the punctured disc although `ϖ` is invertible at it: over the
integers of `ℚ₂` with `ϖ = 2`, the point `t = 0` of `Spa ℤ₂⟦t⟧`. -/
theorem exists_notMem_openPuncturedDisc_not_vle_C :
    ∃ (O : Type) (_ : CommRing O) (ϖ : O)
      (x : @Spa (PowerSeries O) _
        (Ideal.span {PowerSeries.X, PowerSeries.C ϖ} : Ideal (PowerSeries O)).adicTopology
        (HuberPair.ofAdic _ (Submodule.fg_span (Set.toFinite _)))),
      x ∉ openPuncturedDisc ϖ ∧ ¬ x.1.vle (PowerSeries.C ϖ) 0 := by
  obtain ⟨x, hx, hv⟩ := exists_notMem_openPuncturedDisc_vle_iff (C := ℚ_[2])
    ⟨2, two_mem_valuationSubring_padic⟩ norm_two_padic_lt_one
  refine ⟨(NormedField.valuation (K := ℚ_[2])).valuationSubring, inferInstance,
    ⟨2, two_mem_valuationSubring_padic⟩, x, hx, fun h => ?_⟩
  have h2 := (hv _ _).1 h
  rw [evalAt_C, map_zero, norm_zero] at h2
  exact (norm_pos_iff.2 (two_ne_zero : (2 : ℚ_[2]) ≠ 0)).not_ge h2

/-- A point at which `t` is invertible but `ϖ` vanishes is not in the punctured disc: over the
integers of `ℚ₂` with `ϖ = 0`, the point `t ↦ 2` of `Spa ℤ₂⟦t⟧`. -/
theorem exists_notMem_openPuncturedDisc_not_vle_X :
    ∃ (O : Type) (_ : CommRing O) (ϖ : O)
      (x : @Spa (PowerSeries O) _
        (Ideal.span {PowerSeries.X, PowerSeries.C ϖ} : Ideal (PowerSeries O)).adicTopology
        (HuberPair.ofAdic _ (Submodule.fg_span (Set.toFinite _)))),
      x ∉ openPuncturedDisc ϖ ∧ ¬ x.1.vle PowerSeries.X 0 := by
  have h0 : ‖((0 : (NormedField.valuation (K := ℚ_[2])).valuationSubring) : ℚ_[2])‖ < 1 := by
    rw [ZeroMemClass.coe_zero, norm_zero]; exact one_pos
  have hc := norm_two_padic_lt_one
  refine ⟨(NormedField.valuation (K := ℚ_[2])).valuationSubring, inferInstance, 0,
    ⟨(ValuativeRel.ofValuation (NormedField.valuation (K := ℚ_[2]))).comap (evalAt 2 hc),
      isContinuous_comap_of_le _ (norm_evalAt_le_one 2 hc) _ _ (max_lt hc h0)
        (norm_evalAt_of_mem_span 2 hc 0 h0), fun a _ => ?_⟩, fun hx => hx.2 ?_, fun h => ?_⟩
  · change ‖evalAt 2 hc a‖₊ ≤ ‖evalAt 2 hc 1‖₊
    rw [map_one, nnnorm_one, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    exact norm_evalAt_le_one 2 hc a
  · change ‖evalAt 2 hc (PowerSeries.C 0)‖₊ ≤ ‖evalAt 2 hc 0‖₊
    rw [map_zero, map_zero]
  · have h2 : ‖evalAt 2 hc PowerSeries.X‖₊ ≤ ‖evalAt 2 hc 0‖₊ := h
    rw [evalAt_X, map_zero, nnnorm_zero, nonpos_iff_eq_zero, nnnorm_eq_zero] at h2
    exact two_ne_zero h2

end Padic

section MixedCharacteristic

open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime] (k₀ : Type) [Field k₀] (O : Type) [CommRing O]
  [Algebra (WittVector p k₀) O] (π : O) {R : Type} [CommRing R] [Algebra k₀ R]

attribute [local instance] WittVector.algebraOfAlgebra

/-- The equal-characteristic member of the two discs is the punctured open unit disc. -/
theorem puncturedDiscs_fst (ϖ : R) :
    (puncturedDiscs p k₀ O π ϖ).1 = openPuncturedDisc ϖ :=
  rfl

/-- The disc in mixed characteristic is the space `Y_S` over `E`: a point of
`Spa W_{O_E}(R⁺)` lies in it exactly when its valuation is a point of `Y_S` over `E`. -/
theorem mem_puncturedDiscs_snd_iff (ϖ : R)
    (x : @Spa (WittVector.RamifiedWittVector p k₀ O π R) _
      (wittIdeal p k₀ O π ϖ).adicTopology
      (HuberPair.ofAdic _ (Submodule.fg_span (Set.toFinite _)))) :
    x ∈ (puncturedDiscs p k₀ O π ϖ).2 ↔ ∃ y : YOverE p k₀ O π R ϖ, y.1 = x.1 := by
  constructor
  · intro h
    exact ⟨⟨x.1, x.2.1, fun a => x.2.2 a (Subring.mem_top a),
      not_vle_zero_mul x.1 h.1 h.2⟩, rfl⟩
  · rintro ⟨y, hy⟩
    have h := not_vle_zero_of_mul y.1 y.2.2.2
    rw [hy] at h
    exact ⟨h.1, h.2⟩

/-- At every point of `Spa W_{O_E}(R⁺)` the uniformizer `π` and the Teichmüller representative
`[ϖ]` have absolute value less than `1`: both are topologically nilpotent. -/
theorem not_vle_one_uniformizerImage_and_not_vle_one_teichmuller (ϖ : R)
    (x : @Spa (WittVector.RamifiedWittVector p k₀ O π R) _
      (wittIdeal p k₀ O π ϖ).adicTopology
      (HuberPair.ofAdic _ (Submodule.fg_span (Set.toFinite _)))) :
    ¬ x.1.vle 1 (uniformizerImage p k₀ O π) ∧
      ¬ x.1.vle 1 (WittVector.RamifiedWittVector.teichmuller p k₀ O π R ϖ) :=
  ⟨not_vle_one_of_mem_of_isContinuous _ x.1 x.2.1 (Ideal.subset_span (Set.mem_insert _ _)),
    not_vle_one_of_mem_of_isContinuous _ x.1 x.2.1
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩

/-- The points of the disc in mixed characteristic are the points of `Spa W_{O_E}(R⁺)` at which
the uniformizer and the Teichmüller representative satisfy `0 < |π| < 1` and `0 < |[ϖ]| < 1`. -/
theorem mem_puncturedDiscs_snd_iff_lt (ϖ : R)
    (x : @Spa (WittVector.RamifiedWittVector p k₀ O π R) _
      (wittIdeal p k₀ O π ϖ).adicTopology
      (HuberPair.ofAdic _ (Submodule.fg_span (Set.toFinite _)))) :
    x ∈ (puncturedDiscs p k₀ O π ϖ).2 ↔
      (¬ x.1.vle (uniformizerImage p k₀ O π) 0 ∧ ¬ x.1.vle 1 (uniformizerImage p k₀ O π)) ∧
        ¬ x.1.vle (WittVector.RamifiedWittVector.teichmuller p k₀ O π R ϖ) 0 ∧
          ¬ x.1.vle 1 (WittVector.RamifiedWittVector.teichmuller p k₀ O π R ϖ) :=
  ⟨fun h => ⟨⟨h.1, (not_vle_one_uniformizerImage_and_not_vle_one_teichmuller p k₀ O π ϖ x).1⟩,
    h.2, (not_vle_one_uniformizerImage_and_not_vle_one_teichmuller p k₀ O π ϖ x).2⟩,
    fun h => ⟨h.1.1, h.2.1⟩⟩

/-- The disc in mixed characteristic, an open subspace of `Spa W_{O_E}(R⁺)`, is homeomorphic to
`Y_S` over `E` by a map that keeps the valuation. -/
theorem exists_homeomorph_yOverE (ϖ : R) :
    ∃ e : YOverE p k₀ O π R ϖ ≃ₜ (puncturedDiscs p k₀ O π ϖ).2, ∀ y, (e y).1.1 = y.1 :=
  ⟨(yOverEHomeomorphSpa p k₀ O π R ϖ).trans (Homeomorph.setCongr (Set.ext fun x =>
    ⟨fun h => not_vle_zero_of_mul x.1 h, fun h => not_vle_zero_mul x.1 h.1 h.2⟩)),
    fun _ => rfl⟩

/-- The disc in mixed characteristic does not depend on the pseudo-uniformizer: if `ϖ` divides a
power of `ϖ'` and `ϖ'` divides a power of `ϖ`, the discs of `ϖ` and `ϖ'` are homeomorphic by a
map that keeps the valuation of `W_{O_E}(R⁺)`. -/
theorem exists_homeomorph_puncturedDiscs_snd_of_dvd [Fintype k₀] {ϖ ϖ' : R} {n m : ℕ}
    (h : ϖ ∣ ϖ' ^ n) (h' : ϖ' ∣ ϖ ^ m) :
    ∃ e : (puncturedDiscs p k₀ O π ϖ).2 ≃ₜ (puncturedDiscs p k₀ O π ϖ').2,
      ∀ x, (e x).1.1 = x.1.1 := by
  obtain ⟨e, he⟩ := exists_homeomorph_yOverE p k₀ O π ϖ
  obtain ⟨e', he'⟩ := exists_homeomorph_yOverE p k₀ O π ϖ'
  refine ⟨(e.symm.trans (YOverE.homeomorphOfDvd p k₀ O π R h h')).trans e', fun x => ?_⟩
  have h1 : (e.symm x).1 = x.1.1 := by
    rw [← he (e.symm x), Homeomorph.apply_symm_apply]
  exact ((he' _).trans (YOverE.homeomorphOfDvd_val p k₀ O π R h h' _)).trans h1

/-- For `ϖ = 0` the disc in mixed characteristic is empty. -/
theorem puncturedDiscs_snd_zero : (puncturedDiscs p k₀ O π (0 : R)).2 = ⊥ :=
  le_bot_iff.1 fun x hx => by
    obtain ⟨y, -⟩ := (mem_puncturedDiscs_snd_iff p k₀ O π 0 x).1 hx
    exact (isEmpty_yOverE_zero p k₀ O π R).false y

attribute [local instance] preTiltZModAlgebra

/-- The disc in mixed characteristic over `E = ℚ_p` and `R⁺ = O_C♭` is not empty: the untilt `C`
gives a point of it. -/
theorem exists_mem_puncturedDiscs_snd (C : Type) [NormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [CharZero C]
    [Fact ¬IsUnit (p : (NormedField.valuation (K := C)).valuationSubring)]
    [IsAdicComplete (Ideal.span {(p : (NormedField.valuation (K := C)).valuationSubring)})
      (NormedField.valuation (K := C)).valuationSubring]
    (ϖ : PreTilt (NormedField.valuation (K := C)).valuationSubring p)
    (h0 : 0 < ‖((PreTilt.untilt ϖ : (NormedField.valuation (K := C)).valuationSubring) : C)‖)
    (h1 : ‖((PreTilt.untilt ϖ : (NormedField.valuation (K := C)).valuationSubring) : C)‖ < 1) :
    ∃ x, x ∈ (puncturedDiscs p (ZMod p) (WittVector p (ZMod p))
      (p : WittVector p (ZMod p)) ϖ).2 :=
  ⟨⟨(yOverEInfinity p C ϖ h0 h1).1, (yOverEInfinity p C ϖ h0 h1).2.1,
      fun a _ => (yOverEInfinity p C ϖ h0 h1).2.2.1 a⟩,
    (mem_puncturedDiscs_snd_iff _ _ _ _ ϖ _).2 ⟨yOverEInfinity p C ϖ h0 h1, rfl⟩⟩

/-- For `C = ℂ_p`, `R⁺ = O_C♭` and `ϖ = p♭` the disc in mixed characteristic over `E = ℚ_p` has
a point. -/
theorem exists_mem_puncturedDiscs_snd_padicComplex :
    ∃ x, x ∈ (puncturedDiscs p (ZMod p) (WittVector p (ZMod p))
      (p : WittVector p (ZMod p)) (FrobeniusAtInfinity.pFlat p)).2 :=
  exists_mem_puncturedDiscs_snd p ℂ_[p] (FrobeniusAtInfinity.pFlat p)
    (by rw [FrobeniusAtInfinity.norm_untilt_pFlat]; exact FrobeniusAtInfinity.norm_p_pos p)
    (by rw [FrobeniusAtInfinity.norm_untilt_pFlat]; exact FrobeniusAtInfinity.norm_p_lt_one p)

/-- A point at which the Teichmüller representative of `ϖ` is invertible but `π` vanishes is not
in the disc in mixed characteristic: over `𝔽₂[X]` with `ϖ = X` and `E = ℚ₂` there is one. -/
theorem exists_notMem_puncturedDiscs_snd :
    ∃ x, x ∉ (puncturedDiscs 2 (ZMod 2) (WittVector 2 (ZMod 2)) 2
        (Polynomial.X : Polynomial (ZMod 2))).2 ∧
      ¬ x.1.vle (WittVector.RamifiedWittVector.teichmuller 2 (ZMod 2) (WittVector 2 (ZMod 2)) 2
        (Polynomial (ZMod 2)) Polynomial.X) 0 := by
  let y := Canon.Models.TiltPerfCurve.toY (k₀ := ZMod 2) Canon.Models.TiltPerfCurve.constPoint
  exact ⟨⟨y.1, y.2.1, fun a _ => y.2.2.1 a⟩,
    fun h => h.1 ((Canon.Models.TiltPerfCurve.toY_uniformizer_vle_zero_iff _).2
      Canon.Models.TiltPerfCurve.constPoint_vle_X_zero), y.2.2.2⟩

end MixedCharacteristic

end FarguesFontaine
