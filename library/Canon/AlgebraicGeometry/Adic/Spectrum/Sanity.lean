import Canon.AlgebraicGeometry.Adic.Spectrum
import Canon.Lemmas.HuberRing.DualNumberField
import Canon.Lemmas.HuberRing.NonarchimedeanField
import Canon.Lemmas.HuberRing.RationalBasis
import Canon.Lemmas.HuberRing.RationalLocalizationTopology
import Canon.Lemmas.Padic.AwayLift
import Canon.Lemmas.Padic.RationalTwoAdic
import Canon.RingTheory.Perfectoid.Field
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Valuation.LocalSubring

open Filter Topology

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A]

section Field

/-- Agreement with Mathlib: a complete nontrivially normed field with an ultrametric norm is a
nonarchimedean field. -/
theorem isNonarchimedeanField_of_normed (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] : IsNonarchimedeanField K := by
  have hv : ∀ a : K, NormedField.toAbsoluteValue K a = ‖a‖ := fun _ => rfl
  refine ⟨⟨NormedField.toAbsoluteValue K, IsUltrametricDist.isNonarchimedean_norm, ?_,
    fun x => ?_, fun u hu => ?_⟩⟩
  · obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    exact ⟨x, ne_of_apply_ne norm (by rw [norm_zero]; exact (zero_lt_one.trans hx).ne'),
      by rw [hv]; exact hx.ne'⟩
  · convert Metric.nhds_basis_ball (x := x) using 1
    ext ε y
    simp only [hv, Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
  · exact cauchySeq_tendsto_of_complete
      (Metric.cauchySeq_iff.2 fun ε hε => by simpa only [ge_iff_le, dist_eq_norm, hv] using hu ε hε)

/-- Test (easiest instance): `ℚ_p` with the `p`-adic absolute value is a nonarchimedean field. -/
theorem isNonarchimedeanField_padic (p : ℕ) [Fact p.Prime] : IsNonarchimedeanField ℚ_[p] :=
  isNonarchimedeanField_of_normed ℚ_[p]

/-- A finite extension `L` of a complete nontrivially normed ultrametric field `K` (e.g. a
finite extension of `ℚ_p`), with the topology of its spectral norm, the unique extension of the
norm of `K`, is a nonarchimedean field. -/
theorem isNonarchimedeanField_spectralNorm (K : Type u) [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (L : Type u) [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    @IsNonarchimedeanField L _ (spectralNorm.uniformSpace K L).toTopologicalSpace := by
  let _ := spectralNorm.nontriviallyNormedField K L
  have : IsUltrametricDist L := ⟨fun x y z => by
    change spectralNorm K L (x - z) ≤
      max (spectralNorm K L (x - y)) (spectralNorm K L (y - z))
    rw [← sub_add_sub_cancel x y z]
    exact isNonarchimedean_spectralNorm _ _⟩
  have : CompleteSpace L := spectralNorm.completeSpace K L
  exact isNonarchimedeanField_of_normed L

/-- A finite extension of `ℚ_p`, with its `p`-adic (spectral) absolute
value, is a nonarchimedean field. -/
example (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra ℚ_[p] L]
    [FiniteDimensional ℚ_[p] L] :
    @IsNonarchimedeanField L _ (spectralNorm.uniformSpace ℚ_[p] L).toTopologicalSpace :=
  isNonarchimedeanField_spectralNorm ℚ_[p] L

/-- Non-instance: a field with the discrete topology is not a nonarchimedean field (the absolute
value is nontrivial, so small nonzero powers accumulate at `0`). -/
theorem not_isNonarchimedeanField_of_discreteTopology (K : Type u) [Field K] [TopologicalSpace K]
    [DiscreteTopology K] : ¬ IsNonarchimedeanField K := by
  rintro ⟨v, hv⟩
  obtain ⟨x, hx0, hx1⟩ := hv.isNontrivial
  obtain ⟨y, hy0, hy1⟩ : ∃ y : K, y ≠ 0 ∧ v y < 1 := by
    rcases lt_or_gt_of_ne hx1 with h | h
    · exact ⟨x, hx0, h⟩
    · exact ⟨x⁻¹, inv_ne_zero hx0, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩
  obtain ⟨ε, hε, hsub⟩ := (hv.hasBasis_nhds 0).mem_iff.1
    ((isOpen_discrete _).mem_nhds (Set.mem_singleton (0 : K)))
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg y) hy1).eventually
    (gt_mem_nhds hε)).exists
  have : y ^ n ∈ ({0} : Set K) :=
    hsub (by simpa only [sub_zero, Set.mem_ofPred_eq, map_pow] using hn)
  exact pow_ne_zero n hy0 this

/-- The Huber pair `(K, R)` of a discrete field `K` and a valuation subring `R`. -/
def discreteHuberPair {K : Type u} [Field K] [TopologicalSpace K] [DiscreteTopology K]
    (R : ValuationSubring K) : HuberPair K where
  isHuberRing := ⟨⟨⊤, isOpen_discrete _, ⊥, Submodule.fg_bot, isAdic_iff.2
    ⟨fun _ => isOpen_discrete _, fun s hs => ⟨1, by
      simpa only [pow_one, Submodule.bot_coe, Set.singleton_subset_iff] using
        mem_of_mem_nhds hs⟩⟩⟩⟩
  plus := R.toSubring
  isRingOfIntegralElements := ⟨isOpen_discrete _,
    (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := R) K).mp inferInstance,
    fun _ _ U hU => ⟨{0}, (isOpen_discrete _).mem_nhds (Set.mem_singleton 0), by
      rintro v rfl s -; simpa only [zero_mul] using mem_of_mem_nhds hU⟩⟩

/-- Degenerate case: a discrete field with any valuation subring is an affinoid field. -/
theorem isAffinoidField_discrete {K : Type u} [Field K] [TopologicalSpace K] [DiscreteTopology K]
    (R : ValuationSubring K) : (discreteHuberPair R).IsAffinoidField :=
  ⟨Or.inr ‹_›, ⟨R, rfl⟩, fun U hU => ⟨{0}, (isOpen_discrete _).mem_nhds (Set.mem_singleton 0), by
    rintro v rfl s -; simpa only [zero_mul] using mem_of_mem_nhds hU⟩⟩

/-- `(K, 𝒪_K)` is an affinoid field for `K` a nonarchimedean field with absolute value
`|·|` and `𝒪_K = {|x| ≤ 1}`. -/
theorem isAffinoidField_of_plus_eq {K : Type u} [Field K] [TopologicalSpace K]
    {v : AbsoluteValue K ℝ} (hv : v.DefinesNonarchimedeanField) (P : HuberPair K)
    (hP : (P.plus : Set K) = {x | v x ≤ 1}) : P.IsAffinoidField := by
  let R : ValuationSubring K :=
    { carrier := {x | v x ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at *
        exact mul_le_one₀ ha (v.nonneg b) hb
      one_mem' := by simp only [Set.mem_ofPred_eq, AbsoluteValue.map_one, Std.le_refl]
      add_mem' := fun {a b} ha hb => (hv.isNonarchimedean a b).trans (max_le ha hb)
      zero_mem' := by simp only [Set.mem_ofPred_eq, AbsoluteValue.map_zero, zero_le_one]
      neg_mem' := fun {a} ha => by simpa only [Set.mem_ofPred_eq, map_neg_eq_map] using ha
      mem_or_inv_mem' := fun a => by
        rcases le_total (v a) 1 with h | h
        · exact Or.inl h
        · rcases eq_or_ne a 0 with rfl | ha
          · exact Or.inl (by simp only [Set.mem_ofPred_eq, AbsoluteValue.map_zero, zero_le_one])
          · exact Or.inr (by
              show v a⁻¹ ≤ 1
              rw [map_inv₀]; exact inv_le_one_of_one_le₀ h) }
  refine ⟨Or.inl ⟨v, hv⟩, ⟨R, SetLike.coe_injective (by rw [hP]; rfl)⟩, fun U hU => ?_⟩
  obtain ⟨ε, hε, hsub⟩ := (hv.hasBasis_nhds 0).mem_iff.1 hU
  refine ⟨_, (hv.hasBasis_nhds 0).mem_of_mem hε, fun a ha s hs => hsub ?_⟩
  have hs' : v s ≤ 1 := by rw [hP] at hs; exact hs
  simp only [sub_zero, Set.mem_ofPred_eq, map_mul] at ha ⊢
  exact (mul_le_of_le_one_right (v.nonneg a) hs').trans_lt ha

end Field

section SpaNotation

/-- Every point of `Spa A = Spa(A, A°)` is a point of `Spa(A, A⁺)` for every Huber pair: the
bound `|a| ≤ 1` holds on `A⁺ ⊆ A°`. -/
theorem SpaPowerBounded.mem_spa (P : HuberPair A) (x : SpaPowerBounded A) :
    x.1.IsContinuous ∧ ∀ a ∈ P.plus, x.1.vle a 1 :=
  ⟨x.2.1, fun a ha => x.2.2 a (P.isRingOfIntegralElements.2.2 ha)⟩

/-- Agreement: if `A⁺ = A°`, the points of `Spa A` are those of `Spa(A, A⁺)`. -/
theorem SpaPowerBounded.nonempty_equiv_spa (P : HuberPair A)
    (h : (P.plus : Set A) = powerBounded A) : Nonempty (SpaPowerBounded A ≃ Spa P) :=
  ⟨Equiv.subtypeEquivRight fun v => by simp only [← SetLike.mem_coe, h]⟩

/-- Agreement: if `A⁺ = A°`, then `Spa A ≃ₜ Spa(A, A⁺)` by a map that is the identity on valuation
classes; so the topology on `Spa A` is that of `Spa(A, A°)`. -/
theorem SpaPowerBounded.exists_homeomorph_spa (P : HuberPair A)
    (hP : (P.plus : Set A) = powerBounded A) :
    ∃ e : SpaPowerBounded A ≃ₜ Spa P, ∀ x, (e x).1 = x.1 := by
  have hmem : ∀ a, a ∈ powerBounded A ↔ a ∈ P.plus := fun a => by
    rw [← hP]; exact SetLike.mem_coe
  let e : SpaPowerBounded A ≃ Spa P :=
    Equiv.subtypeEquivRight fun v =>
      and_congr_right' (forall_congr' fun a => imp_congr_left (hmem a))
  refine ⟨{ toEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }, fun _ => rfl⟩
  · unfold instTopologicalSpaceSpa instTopologicalSpaceSpaPowerBounded
    rw [continuous_generateFrom_iff]
    rintro _ ⟨p, rfl⟩
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, rfl⟩
  · unfold instTopologicalSpaceSpa instTopologicalSpaceSpaPowerBounded
    rw [continuous_generateFrom_iff]
    rintro _ ⟨p, rfl⟩
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, rfl⟩

end SpaNotation

namespace Spa

variable {P : HuberPair A}

/-- Every point of the adic spectrum of a Tate ring is analytic (a pseudo-uniformizer has nonzero
value but its powers tend to `0`). -/
theorem isAnalytic_of_isTateRing [IsTateRing A] (x : Spa P) : x.IsAnalytic := by
  obtain ⟨ϖ, hu, hnil⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  intro hopen
  obtain ⟨n, hn⟩ := (show ∀ᶠ n in atTop, ϖ ^ n ∈ (x.supp : Set A) from
    hnil (hopen.mem_nhds x.supp.zero_mem)).exists
  exact ((hu.pow n).map (@ValuativeRel.valuation A _ x.1)).ne_zero hn

/-- Degenerate case: every point of the adic spectrum of a discrete ring is non-analytic. -/
theorem not_isAnalytic_of_discreteTopology [DiscreteTopology A] (x : Spa P) : ¬ x.IsAnalytic :=
  fun h => h (isOpen_discrete _)

/-- The completion of a field for the trivial valuation is discrete. -/
theorem discreteTopology_completion_one {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] [DecidablePred fun x : F => x = 0] :
    DiscreteTopology (1 : Valuation F Γ₀).Completion := by
  have : DiscreteTopology (WithVal (1 : Valuation F Γ₀)) :=
    Valuation.discreteTopology_of_forall_map_eq_one (WithVal.valuation _) fun x hx => by
      rw [WithVal.valuation_apply_eq_ofVal]
      exact Valuation.one_apply_of_ne_zero (by simpa only [ne_eq, WithVal.ofVal_eq_zero] using hx)
  rw [discreteTopology_iff_isOpen_singleton_zero, isOpen_singleton_iff_nhds_eq_pure]
  refine le_antisymm (le_pure_iff.2 ?_) (pure_le_nhds _)
  have h := UniformSpace.Completion.isDenseInducing_coe.closure_image_mem_nhds
    ((isOpen_discrete _).mem_nhds (Set.mem_singleton (0 : WithVal (1 : Valuation F Γ₀))))
  rw [Set.image_singleton, closure_singleton, UniformSpace.Completion.coe_zero] at h
  exact h

/-- At a non-analytic point, `K(x)` is discrete. -/
theorem discreteTopology_completedResidueField (x : Spa P) (hx : ¬ x.IsAnalytic) :
    DiscreteTopology x.completedResidueField := by
  classical
  unfold completedResidueField
  rw [if_neg hx]
  exact discreteTopology_completion_one

/-- The image of `A⁺` in `K(x)` lies in `K(x)⁺`. -/
theorem toCompletedResidueField_mem_plus (x : Spa P) {a : A} (ha : a ∈ P.plus) :
    x.toCompletedResidueField a ∈ x.completedResidueFieldPlus := by
  let _ : ValuativeRel A := x.1
  have key : x.residueValuation (algebraMap (A ⧸ x.supp) (FractionRing (A ⧸ x.supp))
      (Ideal.Quotient.mk x.supp a)) = ValuativeRel.valuation A a :=
    Valuation.extendToLocalization_apply_map_apply _ _ _ _
  refine Subring.le_topologicalClosure _ (Subring.mem_map.2 ⟨algebraMap (A ⧸ x.supp)
    (FractionRing (A ⧸ x.supp)) (Ideal.Quotient.mk x.supp a), ?_, rfl⟩)
  rw [Valuation.mem_integer_iff, key, ← map_one (ValuativeRel.valuation A)]
  exact (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation A) a 1).1 (x.2.2 a ha)

/-- In the completion of a field `F` for a valuation `w`, the closure of the image of a subring `S`
that is closed for `w` meets the image of `F` only in the image of `S`. -/
private theorem coe_mem_topologicalClosure_map_iff {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation F Γ₀) (S : Subring F)
    (hS : IsClosed (WithVal.equiv w ⁻¹' S)) (f : F) :
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv w).symm.toRingHom f ∈
      (S.map (UniformSpace.Completion.coeRingHom.comp
        (WithVal.equiv w).symm.toRingHom)).topologicalClosure ↔ f ∈ S := by
  have himage : ((S.map (UniformSpace.Completion.coeRingHom.comp
      (WithVal.equiv w).symm.toRingHom) : Subring w.Completion) : Set w.Completion) =
      ((↑) : WithVal w → w.Completion) '' (WithVal.equiv w ⁻¹' S) := by
    rw [Subring.coe_map]
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨(WithVal.equiv w).symm s, ?_, rfl⟩
      change WithVal.equiv w ((WithVal.equiv w).symm s) ∈ S
      rwa [RingEquiv.apply_symm_apply]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨WithVal.equiv w t, ht, ?_⟩
      change UniformSpace.Completion.coe' ((WithVal.equiv w).symm (WithVal.equiv w t)) = _
      rw [RingEquiv.symm_apply_apply]
  change _ ∈ closure (_ : Set w.Completion) ↔ _
  rw [himage]
  have h := congrArg (fun s => (WithVal.equiv w).symm f ∈ s)
    ((UniformSpace.Completion.isUniformInducing_coe (WithVal w)).isInducing
      |>.closure_eq_preimage_closure_image (WithVal.equiv w ⁻¹' S))
  simp only [Set.mem_preimage, hS.closure_eq, RingEquiv.apply_symm_apply, eq_iff_iff] at h
  exact h.symm

/-- The valuation ring `{|·| ≤ 1}` of a valuation `v` on `F` is closed for `v` itself and for any
`w` trivial on `F^×` (helper for the upper bound on `K(x)⁺`). -/
private theorem isClosed_preimage_integer {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] (v w : Valuation F Γ₀)
    (h : w = v ∨ ∀ y : F, y ≠ 0 → w y = 1) :
    IsClosed (WithVal.equiv w ⁻¹' (v.integer : Set F)) := by
  rcases h with rfl | h
  · exact Valued.isClosed_integer (WithVal w)
  · have : DiscreteTopology (WithVal w) :=
      Valuation.discreteTopology_of_forall_map_eq_one (WithVal.valuation _) fun y hy => by
        rw [WithVal.valuation_apply_eq_ofVal]
        exact h _ (by simpa only [ne_eq, WithVal.ofVal_eq_zero] using hy)
    exact isClosed_discrete _

/-- `K(x)⁺` is bounded above on the image of `A`: `a ∈ A` lands in `K(x)⁺` iff `|a(x)| ≤ 1`.
Fails for `K(x)⁺ = K(x)`. At an analytic point `{|·|_x ≤ 1}` is clopen in `Frac(A / ker |·|_x)` and
the completion map is inducing; at a non-analytic point the topology is discrete. -/
theorem toCompletedResidueField_mem_plus_iff (x : Spa P) (a : A) :
    x.toCompletedResidueField a ∈ x.completedResidueFieldPlus ↔ x.1.vle a 1 := by
  classical
  let _ : ValuativeRel A := x.1
  have key : x.residueValuation (algebraMap (A ⧸ x.supp) (FractionRing (A ⧸ x.supp))
      (Ideal.Quotient.mk x.supp a)) = ValuativeRel.valuation A a :=
    Valuation.extendToLocalization_apply_map_apply _ _ _ _
  refine (coe_mem_topologicalClosure_map_iff _ _
    (isClosed_preimage_integer _ _ ?_) _).trans ?_
  · split_ifs
    · exact Or.inl rfl
    · exact Or.inr fun y hy => Valuation.one_apply_of_ne_zero hy
  · rw [Valuation.mem_integer_iff, RingHom.comp_apply, key, ← map_one (ValuativeRel.valuation A)]
    exact (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation A) a 1).symm

/-- At an analytic point some element of an ideal of definition, hence some topologically
nilpotent element, is not in the kernel of `|·|_x` (otherwise the kernel is open). -/
private theorem exists_isTopologicallyNilpotent_not_mem_supp (x : Spa P) (hx : x.IsAnalytic) :
    ∃ a : A, IsTopologicallyNilpotent a ∧ a ∉ x.supp := by
  have := P.isHuberRing
  obtain ⟨A₀, hA₀, I, -, hI⟩ := IsHuberRing.exists_isRingOfDefinition (A := A)
  by_contra! h
  refine hx (x.supp.toAddSubgroup.isOpen_of_mem_nhds (g := 0) ?_)
  refine Filter.mem_of_superset ((hA₀.isOpenMap_subtype_val _
    ((isAdic_iff.1 hI).1 1)).mem_nhds ⟨0, by simp only [pow_one, SetLike.mem_coe, zero_mem], rfl⟩)
    ?_
  rintro _ ⟨i, hi, rfl⟩
  rw [pow_one] at hi
  have hnil : Tendsto (fun n => i ^ n) atTop (𝓝 (0 : A₀)) := by
    rw [tendsto_def]
    intro s hs
    obtain ⟨n, hn⟩ := (isAdic_iff.1 hI).2 s hs
    exact Filter.mem_atTop_sets.2 ⟨n, fun m hm => hn (Ideal.pow_le_pow_right hm
      (Ideal.pow_mem_pow hi m))⟩
  refine h _ ?_
  have := (continuous_subtype_val.tendsto (0 : A₀)).comp hnil
  simp only [Function.comp_def, SubmonoidClass.coe_pow, ZeroMemClass.coe_zero] at this
  exact this

/-- At an analytic point `K(x)` is not discrete: for `a` topologically nilpotent with
`|a(x)| ≠ 0`, the images of `aⁿ` in `K(x)` are nonzero and tend to `0`. This separates the
completion for `|·|_x` from the completion for the trivial valuation, which is discrete. -/
theorem not_discreteTopology_completedResidueField (x : Spa P) (hx : x.IsAnalytic) :
    ¬ DiscreteTopology x.completedResidueField := by
  classical
  have := P.isHuberRing
  let _ : ValuativeRel A := x.1
  obtain ⟨a, ha, hna⟩ := exists_isTopologicallyNilpotent_not_mem_supp x hx
  have hsmall : ∀ g : ValuativeRel.ValueGroupWithZero A, g ≠ 0 →
      ∃ n, ValuativeRel.valuation A (a ^ n) < g := by
    intro g hg
    induction g using ValuativeRel.ValueGroupWithZero.ind with
    | mk y t =>
    rw [ValuativeRel.ValueGroupWithZero.mk_eq_div] at hg ⊢
    have hy : ValuativeRel.valuation A y ≠ 0 := fun h => hg (by rw [h, zero_div])
    have hopen :
        IsOpen {z : A | ValuativeRel.valuation A (z * t) < ValuativeRel.valuation A y} := by
      have h1 := x.2.1 y
      have h2 : {z : A | ¬ x.1.vle y z} =
          {z | ValuativeRel.valuation A z < ValuativeRel.valuation A y} := by
        ext z
        exact (Valuation.Compatible.vle_iff_le (v := ValuativeRel.valuation A) y z).not.trans
          not_le
      rw [h2] at h1
      exact h1.preimage (continuous_mul_const (t : A))
    have h0 :
        (0 : A) ∈ {z : A | ValuativeRel.valuation A (z * t) < ValuativeRel.valuation A y} := by
      simp only [Set.mem_ofPred_eq, zero_mul, map_zero]
      exact zero_lt_iff.2 hy
    obtain ⟨n, hn⟩ := (ha.eventually (hopen.mem_nhds h0)).exists
    refine ⟨n, ?_⟩
    rw [map_mul] at hn
    exact (lt_div_iff₀ (zero_lt_iff.2 (ValuativeRel.valuation_posSubmonoid_ne_zero t))).2 hn
  unfold completedResidueField
  rw [if_pos hx]
  intro hd
  set v := x.residueValuation
  let b : FractionRing (A ⧸ x.supp) :=
    algebraMap (A ⧸ x.supp) (FractionRing (A ⧸ x.supp)) (Ideal.Quotient.mk x.supp a)
  have hvb : v b = ValuativeRel.valuation A a :=
    Valuation.extendToLocalization_apply_map_apply _ _ _ _
  have hopen : IsOpen ({0} : Set (WithVal v)) := by
    have h := (isOpen_discrete ({0} : Set v.Completion)).preimage
      (UniformSpace.Completion.continuous_coe (WithVal v))
    convert h using 1
    ext w
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · rintro rfl; exact UniformSpace.Completion.coe_zero
    · intro hw
      exact (UniformSpace.Completion.coeRingHom (α := WithVal v)).injective
        (hw.trans (map_zero _).symm)
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 (hopen.mem_nhds rfl)
  have hγ0 :
      (MonoidWithZeroHom.ValueGroup₀.embedding γ.1 : ValuativeRel.ValueGroupWithZero A) ≠ 0 := by
    simp only [ne_eq, map_eq_zero, Units.ne_zero, not_false_eq_true]
  obtain ⟨n, hn⟩ := hsmall _ hγ0
  have hmem : (WithVal.equiv v).symm (b ^ n) ∈ ({0} : Set (WithVal v)) := by
    apply hγ
    simp only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
    change v (b ^ n) < _
    rwa [map_pow, hvb, ← map_pow]
  have hb0 : b ≠ 0 := fun h => hna ((Valuation.mem_supp_iff _ _).2 (by rw [← hvb, h, map_zero]))
  exact pow_ne_zero n hb0 ((WithVal.equiv v).symm.injective
    ((Set.mem_singleton_iff.1 hmem).trans (map_zero _).symm))

/-- At a non-analytic point `K(x)` is `Frac(A / ker |·|_x)`. -/
private theorem nonempty_ringEquiv_of_not_isAnalytic (x : Spa P) (hx : ¬ x.IsAnalytic) :
    Nonempty (x.completedResidueField ≃+* FractionRing (A ⧸ x.supp)) := by
  classical
  unfold completedResidueField
  rw [if_neg hx]
  let _ : ValuativeRel A := x.1
  have hd := discreteTopology_completion_one (F := FractionRing (A ⧸ x.supp))
    (Γ₀ := ValuativeRel.ValueGroupWithZero A)
  refine ⟨(RingEquiv.ofBijective (UniformSpace.Completion.coeRingHom
    (α := WithVal (1 : Valuation (FractionRing (A ⧸ x.supp)) (ValuativeRel.ValueGroupWithZero A))))
    ⟨RingHom.injective _, ?_⟩).symm.trans (WithVal.equiv _)⟩
  exact Set.range_eq_univ.1 (dense_discrete.1 UniformSpace.Completion.denseRange_coe)

end Spa

section PowerSeriesZp

open PowerSeries

variable (p : ℕ) [Fact p.Prime]

/-- `(p, T)` is the kernel of `ℤ_p⟦T⟧ → ℤ_p → 𝔽_p`. -/
private theorem ker_toZMod_comp_constantCoeff :
    RingHom.ker (PadicInt.toZMod.comp (constantCoeff (R := ℤ_[p]))) =
      Ideal.span {C (p : ℤ_[p]), X} := by
  refine le_antisymm (fun f hf => ?_) (Ideal.span_le.2 ?_)
  · rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, PadicInt.ker_toZMod,
      PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hf
    obtain ⟨u, hu⟩ := hf
    rw [eq_X_mul_shift_add_const f, hu, map_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by
        simp only [map_natCast, Set.mem_insert_iff, Set.mem_singleton_iff, or_true])))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by
        simp only [map_natCast, Set.mem_insert_iff, Set.mem_singleton_iff, true_or])))
  · rintro _ (rfl | rfl)
    · simp only [map_natCast, SetLike.mem_coe, RingHom.mem_ker, CharP.cast_eq_zero]
    · simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
        constantCoeff_X, map_zero]

/-- `(p, T)` is a maximal ideal of `ℤ_p⟦T⟧`. -/
private theorem isMaximal_span_C_p_X : (Ideal.span {C (p : ℤ_[p]), X}).IsMaximal := by
  rw [← ker_toZMod_comp_constantCoeff]
  exact RingHom.ker_isMaximal_of_surjective _ (ZMod.ringHom_surjective _)

/-- For any Huber pair on `ℤ_p⟦T⟧` with the `(p, T)`-adic topology, the only
non-analytic point of `Spa(ℤ_p⟦T⟧, A⁺)` is the point `x_{𝔽_p}` whose kernel is `(p, T)` (an open
prime ideal contains a power of `(p, T)`, hence `(p, T)`, which is maximal). -/
theorem Spa.not_isAnalytic_iff_supp_eq_span_C_p_X [TopologicalSpace (PowerSeries ℤ_[p])]
    (hI : IsAdic (Ideal.span {C (p : ℤ_[p]), X})) (P : HuberPair (PowerSeries ℤ_[p]))
    (x : Spa P) : ¬ x.IsAnalytic ↔ x.supp = Ideal.span {C (p : ℤ_[p]), X} := by
  have := P.isHuberRing
  rw [Spa.IsAnalytic, not_not]
  refine ⟨fun ho => ?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := (isAdic_iff.1 hI).2 _ (ho.mem_nhds x.supp.zero_mem)
    exact ((isMaximal_span_C_p_X p).eq_of_le Ideal.IsPrime.ne_top'
      (Ideal.IsPrime.le_of_pow_le fun y hy => hn hy)).symm
  · rw [h]
    simpa only [pow_one] using (isAdic_iff.1 hI).1 1

/-- `K(x_{𝔽_p}) = 𝔽_p` with the discrete topology, for the point `x_{𝔽_p}` of
`Spa(ℤ_p⟦T⟧, A⁺)` (any Huber pair, `(p, T)`-adic topology) whose kernel is `(p, T)`. -/
theorem Spa.nonempty_ringEquiv_zmod_completedResidueField [TopologicalSpace (PowerSeries ℤ_[p])]
    (hI : IsAdic (Ideal.span {C (p : ℤ_[p]), X})) (P : HuberPair (PowerSeries ℤ_[p]))
    (x : Spa P) (hx : x.supp = Ideal.span {C (p : ℤ_[p]), X}) :
    Nonempty (x.completedResidueField ≃+* ZMod p) ∧ DiscreteTopology x.completedResidueField := by
  have hna := (Spa.not_isAnalytic_iff_supp_eq_span_C_p_X p hI P x).2 hx
  refine ⟨?_, x.discreteTopology_completedResidueField hna⟩
  obtain ⟨e⟩ := Spa.nonempty_ringEquiv_of_not_isAnalytic x hna
  have : x.supp.IsMaximal := hx ▸ isMaximal_span_C_p_X p
  let _ : Field (PowerSeries ℤ_[p] ⧸ x.supp) := Ideal.Quotient.field x.supp
  let φ : PowerSeries ℤ_[p] →+* ZMod p := PadicInt.toZMod.comp constantCoeff
  exact ⟨e.trans <| (IsLocalization.atUnits (PowerSeries ℤ_[p] ⧸ x.supp)
    (nonZeroDivisors _) (S := FractionRing _)
      fun y hy => isUnit_iff_ne_zero.2 (nonZeroDivisors.ne_zero hy)).symm.toRingEquiv.trans <|
    (Ideal.quotEquivOfEq (hx.trans (ker_toZMod_comp_constantCoeff p).symm)).trans <|
      RingHom.quotientKerEquivOfSurjective (f := φ) (ZMod.ringHom_surjective φ)⟩

end PowerSeriesZp

section Adic

/-- The identity of a Huber ring is adic. -/
theorem RingHom.isAdic_id [IsHuberRing A] : (RingHom.id A).IsAdic := by
  obtain ⟨A₀, hA₀, I, hfg, hI⟩ := IsHuberRing.exists_isRingOfDefinition (A := A)
  refine ⟨continuous_id, A₀, A₀, fun _ h => h, I, hA₀, hfg, hI, hA₀, ?_⟩
  have : (RingHom.id A).restrict A₀ A₀ (fun _ h => h) = RingHom.id A₀ := by ext; rfl
  rw [this, Ideal.map_id]
  exact hI

/-- Non-instance: an adic map out of a discrete Huber ring has discrete target (the ideal of
definition of a discrete ring is nilpotent, so its image is). -/
theorem RingHom.IsAdic.discreteTopology {B : Type*} [CommRing B] [TopologicalSpace B]
    [IsHuberRing B] [DiscreteTopology A] {f : A →+* B} (hf : f.IsAdic) : DiscreteTopology B := by
  obtain ⟨-, A₀, B₀, h, I, -, -, hI, hB₀, hJ⟩ := hf
  obtain ⟨n, hn⟩ := (isAdic_iff.1 hI).2 {0} ((isOpen_discrete _).mem_nhds (Set.mem_singleton 0))
  have hIn : I ^ n = ⊥ := eq_bot_iff.2 fun y hy => (Ideal.mem_bot).2 (hn hy)
  have hopen := (isAdic_iff.1 hJ).1 n
  rw [← Ideal.map_pow, hIn, Ideal.map_bot, Submodule.bot_coe] at hopen
  rw [discreteTopology_iff_isOpen_singleton_zero]
  simpa only [SetLike.coe_sort_coe, Set.image_singleton, ZeroMemClass.coe_zero] using
    hB₀.isOpenMap_subtype_val _ hopen

end Adic

section RationalLocalization

/-- A Huber ring is nonarchimedean: every neighbourhood of `0` contains an open subgroup. -/
theorem exists_openAddSubgroup_subset_of_isHuberRing [IsHuberRing A] {U : Set A}
    (hU : U ∈ 𝓝 (0 : A)) : ∃ G : AddSubgroup A, IsOpen (G : Set A) ∧ (G : Set A) ⊆ U := by
  obtain ⟨A₀, hA₀, I, -, hI⟩ := IsHuberRing.exists_isRingOfDefinition (A := A)
  obtain ⟨n, hn⟩ := (isAdic_iff.1 hI).2 (Subtype.val ⁻¹' U)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (by rwa [ZeroMemClass.coe_zero]))
  refine ⟨(I ^ n).toAddSubgroup.map A₀.subtype.toAddMonoidHom, ?_, ?_⟩
  · exact hA₀.isOpenMap_subtype_val _ ((isAdic_iff.1 hI).1 n)
  · rintro _ ⟨y, hy, rfl⟩
    exact hn hy

/-- `A → A(T/s)` is continuous. -/
theorem continuous_algebraMap_rationalLocalizationTopology (T : Finset A) (s : A) :
    @Continuous _ _ _ (Spa.rationalLocalizationTopology T s).toTopologicalSpace
      (algebraMap A (Localization.Away s)) := by
  have hle : RingTopology.coinduced (algebraMap A (Localization.Away s)) ≤
      Spa.rationalLocalizationTopology T s :=
    le_sInf fun τ hτ => sInf_le (continuous_iff_coinduced_le.1 hτ.2.1)
  exact continuous_le_rng hle (RingTopology.coinduced_continuous _)

/-- Huber's description of `A(T/s)`: for an open ideal `TA` and a ring of definition `A₀` with
finitely generated ideal of definition `I`, the subgroups `Iⁿ · A₀[T/s]` form a basis of
neighbourhoods of `0`. -/
theorem Spa.hasBasis_rationalLocalizationTopology_span [IsTopologicalRing A] (T : Finset A)
    (s : A) (hT : IsOpen (Ideal.span (T : Set A) : Set A)) (A₀ : Subring A)
    (hA₀ : IsOpen (A₀ : Set A)) (I : Ideal A₀) (hI : I.FG) (hIa : IsAdic I) :
    (@nhds (Localization.Away s) (Spa.rationalLocalizationTopology T s).toTopologicalSpace
      0).HasBasis (fun _ : ℕ => True) fun n =>
      (AddSubgroup.closure {z : Localization.Away s | ∃ i ∈ I ^ n, ∃ r ∈ Subring.closure
        (algebraMap A (Localization.Away s) '' (A₀ : Set A) ∪
          (fun t => IsLocalization.mk' (Localization.Away s) t
            (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)) '' (T : Set A)),
        z = algebraMap A (Localization.Away s) (i : A) * r} : Set (Localization.Away s)) :=
  Spa.rationalLocalizationTopology_hasBasis T s hT A₀ hA₀ I hI hIa

/-- Every subset of a discrete ring is bounded (helper for the discrete case). -/
private theorem isBounded_of_discrete {B : Type*} [CommRing B] [TopologicalSpace B]
    [DiscreteTopology B] (S : Set B) : TopologicalRing.IsBounded S := by
  intro U hU
  refine ⟨{0}, (isOpen_discrete _).mem_nhds rfl, ?_⟩
  intro v hv s _
  rw [Set.mem_singleton_iff.1 hv, zero_mul]
  exact mem_of_mem_nhds hU

/-- The zero ideal of a discrete ring is an ideal of definition (helper for the discrete case). -/
private theorem isAdic_bot_of_discrete {R : Type*} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] : IsAdic (⊥ : Ideal R) :=
  isAdic_iff.2 ⟨fun _ => isOpen_discrete _, fun s hs => ⟨1, by
    simpa only [pow_one, Submodule.bot_coe, Set.singleton_subset_iff] using mem_of_mem_nhds hs⟩⟩

/-- A discrete ring is a Huber ring (helper for the discrete case). -/
private theorem isHuberRing_of_discrete (B : Type*) [CommRing B] [TopologicalSpace B]
    [DiscreteTopology B] : IsHuberRing B :=
  ⟨⟨⊤, isOpen_discrete _, ⊥, Submodule.fg_bot, isAdic_bot_of_discrete⟩⟩

/-- Degenerate case: over a discrete ring every rational localisation `A(T/s)` is discrete. -/
theorem Spa.rationalLocalizationTopology_discrete [DiscreteTopology A] (T : Finset A) (s : A) :
    (Spa.rationalLocalizationTopology T s).toTopologicalSpace = ⊥ := by
  let τd : RingTopology (Localization.Away s) :=
    { toTopologicalSpace := ⊥
      toIsTopologicalRing := by
        let : TopologicalSpace (Localization.Away s) := ⊥
        have : DiscreteTopology (Localization.Away s) := ⟨rfl⟩
        infer_instance }
  refine le_antisymm ?_ bot_le
  show Spa.rationalLocalizationTopology T s ≤ τd
  unfold Spa.rationalLocalizationTopology
  apply sInf_le
  let : TopologicalSpace (Localization.Away s) := ⊥
  have : DiscreteTopology (Localization.Away s) := ⟨rfl⟩
  refine ⟨fun U hU => ⟨⊥, isOpen_discrete _, ?_⟩, continuous_of_discreteTopology,
    fun t _ => isBounded_of_discrete _⟩
  intro y hy
  simp only [SetLike.mem_coe] at hy
  rw [(AddSubgroup.mem_bot).1 hy]
  exact mem_of_mem_nhds hU

end RationalLocalization

section Henselian

/-- In a topologically henselian Tate ring some pseudo-uniformizer `ϖ` in a ring of definition
`A₀` lies in the Jacobson radical of `A₀`: `1 + ϖa` is a unit for every `a ∈ A₀`. -/
theorem IsTopologicallyHenselian.exists_isUnit_one_add [IsTopologicallyHenselian A] :
    ∃ (A₀ : Subring A) (ϖ : A₀), A₀.IsRingOfDefinition ∧ IsPseudoUniformizer (ϖ : A) ∧
      ∀ a : A₀, IsUnit (ϖ * a + 1) := by
  obtain ⟨A₀, ϖ, hA₀, hϖ, hH⟩ := IsTopologicallyHenselian.exists_henselianRing (A := A)
  exact ⟨A₀, ϖ, hA₀, hϖ, Ideal.mem_jacobson_bot.1 (hH.jac (Ideal.mem_span_singleton_self ϖ))⟩

/-- A Tate ring with a ring of definition `A₀` that is `ϖ`-adically complete for a
pseudo-uniformizer `ϖ ∈ A₀` is topologically henselian. -/
theorem isTopologicallyHenselian_of_isAdicComplete [IsTateRing A] (A₀ : Subring A)
    (hA₀ : A₀.IsRingOfDefinition) (ϖ : A₀) (hϖ : IsPseudoUniformizer (ϖ : A))
    [IsAdicComplete (Ideal.span {ϖ}) A₀] : IsTopologicallyHenselian A :=
  { exists_henselianRing := ⟨A₀, ϖ, hA₀, hϖ, inferInstance⟩ }

end Henselian

section Models

/-- The `p`-adic absolute value `|x|_p = ‖x‖` on `ℚ_p`. -/
noncomputable abbrev padicAbsoluteValue (p : ℕ) [Fact p.Prime] : AbsoluteValue ℚ_[p] ℝ :=
  NormedField.toAbsoluteValue ℚ_[p]

/-- `|3|₃ = 1/3`. -/
theorem padicAbsoluteValue_three_three : padicAbsoluteValue 3 3 = 3⁻¹ := by
  change ‖(3 : ℚ_[3])‖ = 3⁻¹
  rw [show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]
  norm_num

/-- `ℚ₃` with its `3`-adic absolute value `|·|₃ = ‖·‖` defines a nonarchimedean field (`p = 3`).
Every clause does work: `isNonarchimedean` (`|x + y|₃ ≤ max |x|₃ |y|₃`, not the real absolute
value), `isNontrivial` (`|3|₃ = 1/3 ≠ 1`, so the topology is not discrete), `hasBasis_nhds` (the
topology of `ℚ₃` is the `3`-adic metric topology) and `exists_tendsto` (`ℚ₃` is complete, unlike
`ℚ` with `|·|₃`).
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Remark 6.1.4, p. 42
(pdf p. 52). -/
theorem definesNonarchimedean_Q3 : (padicAbsoluteValue 3).DefinesNonarchimedeanField := by
  have hv : ∀ a : ℚ_[3], padicAbsoluteValue 3 a = ‖a‖ := fun _ => rfl
  refine ⟨IsUltrametricDist.isNonarchimedean_norm, ⟨3, three_ne_zero, ?_⟩, fun x => ?_,
    fun u hu => ?_⟩
  · rw [padicAbsoluteValue_three_three]; norm_num
  · convert Metric.nhds_basis_ball (x := x) using 1
    ext ε y
    simp only [hv, Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
  · exact cauchySeq_tendsto_of_complete
      (Metric.cauchySeq_iff.2 fun ε hε => by simpa only [ge_iff_le, dist_eq_norm, hv] using hu ε hε)

/-- Scholze–Weinstein, Remark 6.1.4 (pdf p. 52), at the model `(ℚ₃, |·|₃)`. For `p = 3`: no
`ϖ ∈ ℤ₃` with `ϖⁿ → 0` has `ϖ³ ∣ 3` in `ℤ₃`, so the condition `ϖᵖ ∣ p` of Definition 6.1.1
fails and `ℚ₃` is not perfectoid. -/
theorem padicAbsoluteValue_three_not_exists_pow_dvd :
    ¬ ∃ ϖ c : ℚ_[3], padicAbsoluteValue 3 ϖ ≤ 1 ∧ IsTopologicallyNilpotent ϖ ∧
      padicAbsoluteValue 3 c ≤ 1 ∧ (3 : ℚ_[3]) = ϖ ^ 3 * c := by
  rintro ⟨ϖ, c, -, hϖ, hc, h3⟩
  have hc' : ‖c‖ ≤ 1 := hc
  have hlt : ‖ϖ‖ < 1 := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 hϖ
  have hle : ‖ϖ‖ ≤ 3⁻¹ := by
    have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one ϖ (-1)).2 (by simpa using hlt)
    simpa using this
  have key : padicAbsoluteValue 3 3 = ‖ϖ‖ ^ 3 * ‖c‖ := by
    change ‖(3 : ℚ_[3])‖ = _
    rw [h3, norm_mul, norm_pow]
  rw [padicAbsoluteValue_three_three] at key
  have : ‖ϖ‖ ^ 3 * ‖c‖ ≤ 3⁻¹ ^ 3 * 1 :=
    mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hle 3) hc' (norm_nonneg _) (by positivity)
  rw [← key] at this
  norm_num at this

/-- Scholze–Weinstein, Proposition 6.1.9 (pdf p. 53), at `(ℚ₃, |·|₃)`. The proposition gives
conditions on the absolute value for a nonarchimedean field to be perfectoid. At `ℚ₃`
condition 2 holds (`|3|₃ < 1`) and condition 1 fails: no value of `|·|₃` lies strictly
between `1` and `3` (compare Remark 6.1.4, by which `ℚ_p` is not perfectoid). -/
theorem padicAbsoluteValue_three_lt_one_and_discretelyValued :
    padicAbsoluteValue 3 3 < 1 ∧ ∀ x : ℚ_[3], ¬ (1 < padicAbsoluteValue 3 x ∧
      padicAbsoluteValue 3 x < 3) := by
  refine ⟨by rw [padicAbsoluteValue_three_three]; norm_num, fun x ⟨h1, h3⟩ => ?_⟩
  have h3' : ‖x‖ < ((3 : ℕ) : ℝ) ^ ((0 : ℤ) + 1) := by
    norm_num; exact h3
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one x 0).2 h3'
  rw [zpow_zero] at this
  exact absurd this (not_le.2 h1)

open Classical in
/-- Separation: the nearest degenerate model, the trivial absolute value on the same topological
field `ℚ₃` (`|x| = 1` for `x ≠ 0`, nonarchimedean), does not define a nonarchimedean field: it
fails `isNontrivial`. -/
theorem not_definesNonarchimedean_trivial_Q3 :
    ¬ (AbsoluteValue.trivial : AbsoluteValue ℚ_[3] ℝ).DefinesNonarchimedeanField := by
  intro h
  obtain ⟨x, hx0, hx1⟩ := h.isNontrivial
  exact hx1 (AbsoluteValue.trivial_apply hx0)

/-- `ℚ₃` (`p = 3`) is a nonarchimedean field. The clause `exists_definesNonarchimedeanField`
does work through the `3`-adic absolute value of `definesNonarchimedean_Q3`: its topology is
the `3`-adic one, not the discrete one.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Remark 6.1.4, p. 42
(pdf p. 52). -/
theorem isNonarchimedeanField_Q3 : IsNonarchimedeanField ℚ_[3] :=
  ⟨⟨padicAbsoluteValue 3, definesNonarchimedean_Q3⟩⟩

/-- A power-bounded element of `ℚ_p` has `|c|_p ≤ 1` (helper: `ℚ_p° = ℤ_p`). -/
theorem padic_norm_le_one_of_isPowerBounded {p : ℕ} [Fact p.Prime] {c : ℚ_[p]}
    (hc : IsPowerBounded c) : ‖c‖ ≤ 1 := by
  by_contra! h
  obtain ⟨V, hV, hVU⟩ := hc _ (Metric.ball_mem_nhds (0 : ℚ_[p]) one_pos)
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
  have hv : (p : ℚ_[p]) ^ m ∈ V :=
    hεV (by rw [Metric.mem_ball, dist_zero_right, norm_pow]; exact hm)
  have hpm : 0 < ‖(p : ℚ_[p])‖ ^ m :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) m
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((‖(p : ℚ_[p])‖ ^ m)⁻¹) h
  have := hVU _ hv _ ⟨n, rfl⟩
  simp only [Metric.mem_ball, dist_zero_right, norm_mul, norm_pow] at this
  have h2 := mul_lt_mul_of_pos_left hn hpm
  rw [mul_inv_cancel₀ hpm.ne'] at h2
  linarith

/-- Scholze–Weinstein, Remark 6.1.4 (pdf p. 52), at the topological field `ℚ₃`, in the terms of
Definition 6.1.1. The remark explains why `ℚ_p` is not perfectoid: there is no
pseudo-uniformizer whose `p`-th power divides `p`. Here: no pseudo-uniformizer `ϖ` of `ℚ₃` has
`ϖ³ ∣ 3` in `ℚ₃°`. -/
theorem Q3_not_exists_pseudoUniformizer_pow_dvd :
    ¬ ∃ ϖ c : ℚ_[3], IsPseudoUniformizer ϖ ∧ IsPowerBounded ϖ ∧ IsPowerBounded c ∧
      (3 : ℚ_[3]) = ϖ ^ 3 * c :=
  fun ⟨ϖ, c, hϖ, hϖb, hc, h3⟩ => padicAbsoluteValue_three_not_exists_pow_dvd
    ⟨ϖ, c, padic_norm_le_one_of_isPowerBounded hϖb, hϖ.2, padic_norm_le_one_of_isPowerBounded hc,
      h3⟩

/-- Separation: the nearest degenerate model, the same field `ℚ₃` with the topology of the trivial
absolute value (the discrete topology), is not a nonarchimedean field. -/
theorem not_isNonarchimedeanField_Q3_discrete : ¬ @IsNonarchimedeanField ℚ_[3] _ ⊥ :=
  @not_isNonarchimedeanField_of_discreteTopology ℚ_[3] _ ⊥ (@DiscreteTopology.mk ℚ_[3] ⊥ rfl)

/-- `ℤ_p = {|x|_p ≤ 1}` as a valuation subring of `ℚ_p`. -/
noncomputable def padicValuationSubring (p : ℕ) [Fact p.Prime] : ValuationSubring ℚ_[p] :=
  { PadicInt.subring p with
    mem_or_inv_mem' := fun a => by
      rcases le_total ‖a‖ 1 with h | h
      · exact Or.inl h
      · exact Or.inr (show ‖a⁻¹‖ ≤ 1 by rw [norm_inv]; exact inv_le_one_of_one_le₀ h) }

/-- `p ∈ ℤ_p`. -/
noncomputable def padicUniformizer (p : ℕ) [Fact p.Prime] : PadicInt.subring p :=
  ⟨p, by rw [PadicInt.mem_subring_iff]; exact Padic.norm_p_lt_one.le⟩

/-- `x ∈ (p)ⁿ ⊆ ℤ_p` iff `|x|_p ≤ |p|_pⁿ`. -/
theorem padic_mem_span_pow_iff (p : ℕ) [Fact p.Prime] (x : PadicInt.subring p) (n : ℕ) :
    x ∈ Ideal.span {padicUniformizer p} ^ n ↔ ‖(x : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  constructor
  · rintro ⟨c, rfl⟩
    have hc : ‖(c : ℚ_[p])‖ ≤ 1 := c.2
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) hc
  · intro hx
    have h2 : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ hp0
    refine ⟨⟨(x : ℚ_[p]) / (p : ℚ_[p]) ^ n, ?_⟩, Subtype.ext ?_⟩
    · rw [PadicInt.mem_subring_iff, norm_div, norm_pow,
        div_le_one (pow_pos (norm_pos_iff.2 hp0) n)]
      exact hx
    · simp only [Subring.coe_mul, SubmonoidClass.coe_pow]
      rw [show ((padicUniformizer p : PadicInt.subring p) : ℚ_[p]) = p from rfl,
        mul_div_cancel₀ _ h2]

/-- `ℤ_p` carries the `p`-adic topology. -/
theorem padic_isAdic_span (p : ℕ) [Fact p.Prime] : IsAdic (Ideal.span {padicUniformizer p}) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · have : ((Ideal.span {padicUniformizer p} ^ n : Ideal (PadicInt.subring p)) :
        Set (PadicInt.subring p)) =
        Subtype.val ⁻¹' Metric.closedBall (0 : ℚ_[p]) (‖(p : ℚ_[p])‖ ^ n) := by
      ext x
      simp only [SetLike.mem_coe, padic_mem_span_pow_iff, Set.mem_preimage, Metric.mem_closedBall,
        dist_zero_right]
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _ (pow_ne_zero n (norm_ne_zero_iff.2 hp0))).preimage
      continuous_subtype_val
  · rw [nhds_subtype, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
    refine ⟨n, fun x hx => hts (hεt ?_)⟩
    rw [SetLike.mem_coe, padic_mem_span_pow_iff] at hx
    simpa only [Metric.mem_ball, ZeroMemClass.coe_zero, dist_zero_right] using hx.trans_lt hn

/-- `ℤ_p ⊆ ℚ_p` is a ring of definition, with ideal of definition `pℤ_p`. -/
theorem padic_isRingOfDefinition (p : ℕ) [Fact p.Prime] :
    (PadicInt.subring p).IsRingOfDefinition := by
  refine ⟨?_, Ideal.span {padicUniformizer p}, Submodule.fg_span_singleton _,
    padic_isAdic_span p⟩
  have : (PadicInt.subring p : Set ℚ_[p]) = Metric.closedBall 0 1 := by
    ext x
    simp only [SetLike.mem_coe, PadicInt.mem_subring_iff, Metric.mem_closedBall, dist_zero_right]
  rw [this]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

/-- The Huber pair `(ℚ_p, ℤ_p)`. -/
noncomputable def padicHuberPair (p : ℕ) [Fact p.Prime] : HuberPair ℚ_[p] where
  isHuberRing := { exists_isRingOfDefinition := ⟨_, padic_isRingOfDefinition p⟩ }
  plus := (padicValuationSubring p).toSubring
  isRingOfIntegralElements := by
    refine ⟨(padic_isRingOfDefinition p).1,
      (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := padicValuationSubring p) ℚ_[p]).mp
        inferInstance, fun x hx U hU => ?_⟩
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds _ hε, ?_⟩
    rintro v hv _ ⟨n, rfl⟩
    have hx' : ‖x‖ ≤ 1 := hx
    apply hεU
    simp only [Metric.mem_ball, dist_zero_right, norm_mul, norm_pow] at hv ⊢
    exact (mul_le_of_le_one_right (norm_nonneg v) (pow_le_one₀ (norm_nonneg x) hx')).trans_lt hv

/-- The affinoid field `(ℚ₃, ℤ₃)`: the pair `(k(x), k(x)⁺)` of the point `x` of `Spa(ℚ₃, ℤ₃)`
built in `spa_Q3Z3_exists_point` below (Proposition 4.2.5 matches `x` with
`(ℚ₃, ℤ₃) → (ℚ₃, ℤ₃)`). Every clause does work: `isNonarchimedeanField_or_discreteTopology`
holds by its left branch (`ℚ₃` is nonarchimedean and not discrete), `exists_valuationSubring` by
`ℤ₃`, a proper valuation subring (`1/3 ∉ ℤ₃`), and `isBounded` by `ℤ₃ = {|x|₃ ≤ 1}`.
See more: Scholze, *Perfectoid spaces*, p. 14, after Definition 2.26; Scholze–Weinstein,
*Berkeley lectures*, p. 30 (pdf p. 40). Both discuss the affinoid field attached to a point. -/
theorem isAffinoidField_Q3Z3 : (padicHuberPair 3).IsAffinoidField :=
  isAffinoidField_of_plus_eq definesNonarchimedean_Q3 _ rfl

/-- The valuative relation `|a|_p ≤ |b|_p` on `ℚ_p`. -/
noncomputable abbrev padicValuativeRel (p : ℕ) [Fact p.Prime] : ValuativeRel ℚ_[p] where
  vle a b := ‖a‖ ≤ ‖b‖
  vle_total a b := le_total _ _
  vle_trans h₁ h₂ := h₁.trans h₂
  vle_add hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  mul_vle_mul_left h z := by
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg z)
  vle_mul_cancel h0 h := by
    simp only [norm_mul] at h
    exact le_of_mul_le_mul_right h (lt_of_not_ge (by simpa using h0))
  not_vle_one_zero := by simp
  vle_mul_comm := fun {x y} => by simp only [mul_comm x y, le_refl]

/-- Scholze–Weinstein, Proposition 4.2.5 (pdf p. 40), at the affinoid field `(ℚ₃, ℤ₃)`. The
proposition matches points of an adic spectrum with maps to affinoid fields. The identity
`(ℚ₃, ℤ₃) → (ℚ₃, ℤ₃)` gives a point `x` of `Spa(ℚ₃, ℤ₃)`: `|a(x)| ≤ |b(x)|` iff `|a|₃ ≤ |b|₃`,
`{|a(x)| ≤ 1} = ℤ₃`, and `x` is analytic (`ℚ₃` is Tate with pseudo-uniformizer `3`). -/
theorem spa_Q3Z3_exists_point :
    ∃ x : Spa (padicHuberPair 3), (∀ a b : ℚ_[3], x.1.vle a b ↔ ‖a‖ ≤ ‖b‖) ∧
      (∀ a, x.1.vle a 1 ↔ a ∈ (padicHuberPair 3).plus) ∧ x.IsAnalytic := by
  have hcont : (padicValuativeRel 3).IsContinuous := fun b => by
    have : {a : ℚ_[3] | ¬ (padicValuativeRel 3).vle b a} = Metric.ball 0 ‖b‖ := by
      ext a
      change ¬ ‖b‖ ≤ ‖a‖ ↔ dist a 0 < ‖b‖
      rw [dist_zero_right, not_le]
    rw [this]
    exact Metric.isOpen_ball
  let x : Spa (padicHuberPair 3) := ⟨padicValuativeRel 3, hcont, fun a ha => by
    change ‖a‖ ≤ ‖(1 : ℚ_[3])‖
    rw [norm_one]
    exact ha⟩
  let _ : IsTateRing ℚ_[3] :=
    { toIsHuberRing := (padicHuberPair 3).isHuberRing
      exists_isPseudoUniformizer := ⟨3, isUnit_iff_ne_zero.2 three_ne_zero,
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
          rw [← show padicAbsoluteValue 3 3 = ‖(3 : ℚ_[3])‖ from rfl,
            padicAbsoluteValue_three_three]
          norm_num)⟩ }
  refine ⟨x, fun a b => Iff.rfl, fun a => ?_, Spa.isAnalytic_of_isTateRing x⟩
  change ‖a‖ ≤ ‖(1 : ℚ_[3])‖ ↔ ‖a‖ ≤ 1
  rw [norm_one]

/-- The Huber pair `(ℚ, ℤ)`, `ℚ` discrete and `ℤ` the integral closure of `ℤ` in `ℚ` (helper
term for the separation clause below). -/
def ratIntDiscreteHuberPair : @HuberPair ℚ _ ⊥ :=
  letI : TopologicalSpace ℚ := ⊥
  haveI : DiscreteTopology ℚ := ⟨rfl⟩
  { isHuberRing := isHuberRing_of_discrete ℚ
    plus := (integralClosure ℤ ℚ).toSubring
    isRingOfIntegralElements :=
      ⟨isOpen_discrete _, inferInstance, fun _ _ => isBounded_of_discrete _⟩ }

/-- Separation: the nearest degenerate model, the discrete field `ℚ` with `K⁺ = ℤ` (a Huber pair:
`ℤ` is open, bounded and integrally closed in `ℚ`), is not an affinoid field: `ℤ` is not a
valuation subring of `ℚ` (neither `2/3` nor `3/2` lies in `ℤ`). -/
theorem not_isAffinoidField_ratIntDiscrete :
    ¬ @HuberPair.IsAffinoidField ℚ _ ⊥ ratIntDiscreteHuberPair := by
  rintro ⟨-, ⟨R, hR⟩, -⟩
  have hmem : ∀ x ∈ R, ∃ n : ℤ, (n : ℚ) = x := fun x hx => by
    have h : x ∈ (integralClosure ℤ ℚ).toSubring := by
      change x ∈ @HuberPair.plus ℚ _ ⊥ ratIntDiscreteHuberPair
      rw [← hR]
      exact hx
    rw [Subalgebra.mem_toSubring, IsIntegrallyClosed.integralClosure_eq_bot (R := ℤ) (K := ℚ),
      Algebra.mem_bot] at h
    obtain ⟨n, rfl⟩ := h
    exact ⟨n, by simp⟩
  rcases R.mem_or_inv_mem (2 / 3) with h | h
  · obtain ⟨n, hn⟩ := hmem _ h
    have h1 : ((3 * n : ℤ) : ℚ) = 2 := by push_cast; rw [hn]; norm_num
    have h2 : 3 * n = 2 := by exact_mod_cast h1
    omega
  · obtain ⟨n, hn⟩ := hmem _ h
    have h1 : ((2 * n : ℤ) : ℚ) = 3 := by push_cast; rw [hn]; norm_num
    have h2 : 2 * n = 3 := by exact_mod_cast h1
    omega

end Models

section NotPerfectoid

/-- Scholze–Weinstein, *Berkeley lectures*, Proposition 6.1.9, p. 43 (pdf p. 53), at
`(ℚ₃, |·|₃)` (see `definesNonarchimedean_Q3`), with `AbsoluteValue.DefinesPerfectoidField`.
The proposition gives conditions on the absolute value for the field to be perfectoid.
Condition 1 fails at `|·|₃`: no value lies strictly between `1` and `3`. So `|·|₃` does not
make `ℚ₃` perfectoid; on pdf p. 52, Remark 6.1.4 rules this out for every `ℚ_p`. -/
theorem not_definesPerfectoidField_Q3 : ¬ (padicAbsoluteValue 3).DefinesPerfectoidField 3 :=
  fun h => by
    obtain ⟨x, hx⟩ := h.exists_between_one 3 (by norm_num)
    exact padicAbsoluteValue_three_lt_one_and_discretelyValued.2 x hx

/-- Any absolute value `v` defining the topology of `ℚ₃` has `v y < 1 ↔ |y|₃ < 1`: both say
`yⁿ → 0`. -/
theorem lt_one_iff_norm_lt_one_Q3 {v : AbsoluteValue ℚ_[3] ℝ}
    (hv : v.DefinesNonarchimedeanField) (y : ℚ_[3]) : v y < 1 ↔ ‖y‖ < 1 := by
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, (hv.hasBasis_nhds 0).tendsto_right_iff]
  simp only [sub_zero, Set.mem_ofPred_eq, map_pow]
  constructor
  · intro h ε hε
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg y) h).eventually (gt_mem_nhds hε)
  · intro h
    by_contra! h1
    obtain ⟨n, hn⟩ := (h 1 one_pos).exists
    exact absurd hn (not_lt.2 (one_le_pow₀ h1))

/-- Scholze–Weinstein, *Berkeley lectures*, Remark 6.1.4, p. 42 (pdf p. 52), at `ℚ₃`
(see `isNonarchimedeanField_Q3`), with `IsPerfectoidField`. The remark states that `ℚ_p` is not
perfectoid. This is condition 1 of Proposition 6.1.9 (pdf p. 53) failing. It fails for every
absolute value `v` inducing the topology of `ℚ₃`, not only for `|·|₃`. Such a `v` has
`v y < 1 ↔ |y|₃ < 1`. If `1 < v x < v(3)⁻¹`, then `|x|₃ > 1`, so `|x|₃ ≥ 3` and `|3x|₃ ≥ 1`. But
also `v(3x) < 1`, a contradiction. -/
theorem not_isPerfectoidField_Q3 : ¬ IsPerfectoidField ℚ_[3] 3 := by
  rintro ⟨-, v, hv⟩
  have hiff := lt_one_iff_norm_lt_one_Q3 hv.definesNonarchimedeanField
  have h3 : 0 < v 3 := v.pos three_ne_zero
  obtain ⟨x, hx1, hx2⟩ := hv.exists_between_one (v 3)⁻¹ (one_lt_inv₀ h3 |>.2 (by
    simpa using hv.lt_one))
  have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx1; linarith
  have hnx : 1 < ‖x‖ := by
    have : v x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx1
    rw [hiff, norm_inv] at this
    exact (inv_lt_one₀ (norm_pos_iff.2 hx0)).1 this
  have h3x : 3 ≤ ‖x‖ := by
    by_contra! h
    exact padicAbsoluteValue_three_lt_one_and_discretelyValued.2 x ⟨hnx, h⟩
  have : ¬ v (3 * x) < 1 := by
    rw [hiff, norm_mul]
    have := padicAbsoluteValue_three_three
    change ‖(3 : ℚ_[3])‖ = 3⁻¹ at this
    rw [this]; linarith
  apply this
  rw [map_mul]
  calc v 3 * v x < v 3 * (v 3)⁻¹ := mul_lt_mul_of_pos_left hx2 h3
    _ = 1 := mul_inv_cancel₀ h3.ne'

end NotPerfectoid

section HenselianModel

/-- The closed unit ball `K° = {‖x‖ ≤ 1}` of an ultrametric normed field, a subring (helper
term). -/
def unitBallSubring (K : Type*) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg b) hb
  one_mem' := by simp only [Set.mem_ofPred_eq, norm_one, le_refl]
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp only [Set.mem_ofPred_eq, norm_zero, zero_le_one]
  neg_mem' {a} ha := by simpa only [Set.mem_ofPred_eq, norm_neg] using ha

/-- In `K°`, `x ∈ (ϖ)ⁿ` iff `‖x‖ ≤ ‖ϖ‖ⁿ`. -/
theorem unitBall_mem_span_pow_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ϖ : unitBallSubring K} (hϖ : (ϖ : K) ≠ 0) (x : unitBallSubring K) (n : ℕ) :
    x ∈ Ideal.span {ϖ} ^ n ↔ ‖(x : K)‖ ≤ ‖(ϖ : K)‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) c.2
  · intro hx
    have h2 : (ϖ : K) ^ n ≠ 0 := pow_ne_zero _ hϖ
    refine ⟨⟨(x : K) / (ϖ : K) ^ n, ?_⟩, Subtype.ext ?_⟩
    · change ‖(x : K) / (ϖ : K) ^ n‖ ≤ 1
      rw [norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.2 hϖ) n)]
      exact hx
    · simp only [Subring.coe_mul, SubmonoidClass.coe_pow]
      rw [mul_div_cancel₀ _ h2]

/-- In `K°`, `x ∈ (ϖ)` iff `‖x‖ ≤ ‖ϖ‖`. -/
theorem unitBall_mem_span_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ϖ : unitBallSubring K} (hϖ : (ϖ : K) ≠ 0) (x : unitBallSubring K) :
    x ∈ Ideal.span {ϖ} ↔ ‖(x : K)‖ ≤ ‖(ϖ : K)‖ := by
  simpa only [pow_one] using unitBall_mem_span_pow_iff hϖ x 1

/-- `K° ⊆ K` is a ring of definition with ideal of definition `(ϖ)`, for `0 < ‖ϖ‖ < 1`. -/
theorem unitBall_isRingOfDefinition {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ϖ : unitBallSubring K} (hϖ : (ϖ : K) ≠ 0) (hϖ1 : ‖(ϖ : K)‖ < 1) :
    (unitBallSubring K).IsRingOfDefinition := by
  have hball : (unitBallSubring K : Set K) = Metric.closedBall 0 1 := by
    ext x
    change ‖x‖ ≤ 1 ↔ _
    rw [Metric.mem_closedBall, dist_zero_right]
  refine ⟨hball ▸ IsUltrametricDist.isOpen_closedBall _ one_ne_zero,
    Ideal.span {ϖ}, Submodule.fg_span_singleton _, isAdic_iff.2 ⟨fun n => ?_, fun s hs => ?_⟩⟩
  · have : ((Ideal.span {ϖ} ^ n : Ideal (unitBallSubring K)) : Set (unitBallSubring K)) =
        Subtype.val ⁻¹' Metric.closedBall (0 : K) (‖(ϖ : K)‖ ^ n) := by
      ext x
      simp only [SetLike.mem_coe, unitBall_mem_span_pow_iff hϖ, Set.mem_preimage,
        Metric.mem_closedBall, dist_zero_right]
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _
      (pow_ne_zero n (norm_ne_zero_iff.2 hϖ))).preimage continuous_subtype_val
  · rw [nhds_subtype, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hϖ1
    refine ⟨n, fun x hx => hts (hεt ?_)⟩
    rw [SetLike.mem_coe, unitBall_mem_span_pow_iff hϖ] at hx
    simpa only [Metric.mem_ball, ZeroMemClass.coe_zero, dist_zero_right] using hx.trans_lt hn

/-- An element of `K°` of norm `1` is a unit of `K°`. -/
theorem unitBall_isUnit_of_norm_eq_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    (z : unitBallSubring K) (hz : ‖(z : K)‖ = 1) : IsUnit z := by
  have hz0 : (z : K) ≠ 0 := by rintro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
  refine IsUnit.of_mul_eq_one ⟨(z : K)⁻¹, ?_⟩ (Subtype.ext ?_)
  · change ‖(z : K)⁻¹‖ ≤ 1
    rw [norm_inv, hz, inv_one]
  · exact mul_inv_cancel₀ hz0

/-- `‖1 + y‖ = 1` if `‖y‖ < 1`, in an ultrametric normed field. -/
theorem norm_one_add_eq_one_of_lt {K : Type*} [NormedField K] [IsUltrametricDist K] {y : K}
    (hy : ‖y‖ < 1) : ‖1 + y‖ = 1 := by
  refine le_antisymm ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le norm_one.le hy.le)) ?_
  have h := IsUltrametricDist.norm_add_le_max (1 + y) (-y)
  rw [add_neg_cancel_right, norm_one, norm_neg] at h
  rcases le_max_iff.1 h with h | h
  · exact h
  · exact absurd h (not_le.2 hy)

open Polynomial in
/-- Over an algebraically closed normed field, a monic `f` with `‖f(a₀)‖ < 1` has a root `r`
with `‖a₀ - r‖ < 1` (helper; induction on the degree, splitting off one root at a time). -/
theorem exists_isRoot_norm_sub_lt_one {K : Type*} [NormedField K] [IsAlgClosed K] (a₀ : K) :
    ∀ (n : ℕ) (f : K[X]), f.Monic → f.natDegree = n → ‖f.eval a₀‖ < 1 →
      ∃ r, f.IsRoot r ∧ ‖a₀ - r‖ < 1 := by
  intro n
  induction n with
  | zero =>
    intro f hf hn h
    rw [eq_one_of_monic_natDegree_zero hf hn, eval_one, norm_one] at h
    exact absurd h (lt_irrefl 1)
  | succ n ih =>
    intro f hf hn h
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f (by
      rw [degree_eq_natDegree hf.ne_zero, hn]; exact_mod_cast Nat.succ_ne_zero n)
    by_cases hlt : ‖a₀ - r‖ < 1
    · exact ⟨r, hr, hlt⟩
    set g := f /ₘ (X - C r)
    have hfg : (X - C r) * g = f := mul_divByMonic_eq_iff_isRoot.2 hr
    have hg : g.Monic := (monic_X_sub_C r).of_mul_monic_left (hfg.symm ▸ hf)
    have hgn : g.natDegree = n := by
      rw [natDegree_divByMonic f (monic_X_sub_C r), hn, natDegree_X_sub_C]; rfl
    have hge : ‖g.eval a₀‖ < 1 := by
      have : ‖f.eval a₀‖ = ‖a₀ - r‖ * ‖g.eval a₀‖ := by
        rw [← hfg, eval_mul, norm_mul, eval_sub, eval_X, eval_C]
      rw [this] at h
      exact lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) (not_lt.1 hlt)) h
    obtain ⟨s, hs, hss⟩ := ih g hg hgn hge
    refine ⟨s, ?_, hss⟩
    rw [IsRoot, ← hfg, eval_mul, hs.eq_zero, mul_zero]

open Polynomial in
/-- `K°` is henselian along `(ϖ)` for `K` algebraically closed and ultrametric, `0 < ‖ϖ‖ < 1`. A
root `r` of `f` with `‖a₀ - r‖ < 1` exists. Write `f = (X - r) g`. Then `f'(a₀) = g(a₀) + (a₀ - r)
g'(a₀)` is a unit mod `ϖ`, so `‖g(a₀)‖ = 1`, so `‖r - a₀‖ = ‖f(a₀)‖ ≤ ‖ϖ‖`. -/
theorem unitBall_henselianRing {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    {ϖ : unitBallSubring K} (hϖ : (ϖ : K) ≠ 0) (hϖ1 : ‖(ϖ : K)‖ < 1) :
    HenselianRing (unitBallSubring K) (Ideal.span {ϖ}) := by
  refine ⟨fun x hx => Ideal.mem_jacobson_bot.2 fun y => ?_, fun f hf a₀ hfa hd => ?_⟩
  · refine unitBall_isUnit_of_norm_eq_one _ ?_
    have hxy : ‖(x : K) * y‖ < 1 := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) y.2)
        (((unitBall_mem_span_iff hϖ x).1 hx).trans_lt hϖ1)
    simpa only [Subring.coe_add, Subring.coe_mul, Subring.coe_one, add_comm] using
      norm_one_add_eq_one_of_lt hxy
  · let φ := (unitBallSubring K).subtype
    have hφ : ∀ (p : (unitBallSubring K)[X]) (a : unitBallSubring K),
        ((p.eval a : unitBallSubring K) : K) = (p.map φ).eval (a : K) := fun p a => by
      rw [eval_map]
      exact (eval₂_hom φ a).symm
    have hfa' : ‖((f.eval a₀ : unitBallSubring K) : K)‖ ≤ ‖(ϖ : K)‖ :=
      (unitBall_mem_span_iff hϖ _).1 hfa
    obtain ⟨r, hr, hr1⟩ := exists_isRoot_norm_sub_lt_one (a₀ : K) _ (f.map φ) (hf.map φ) rfl
      (by rw [← hφ]; exact hfa'.trans_lt hϖ1)
    have hrK : ‖r‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (a₀ : K) (r - a₀)
      rw [add_sub_cancel, norm_sub_rev] at this
      exact this.trans (max_le a₀.2 hr1.le)
    let r' : unitBallSubring K := ⟨r, hrK⟩
    have hroot : f.IsRoot r' := by
      apply Subtype.ext
      rw [hφ]
      exact hr
    set g := f /ₘ (X - C r')
    have hfg : (X - C r') * g = f := mul_divByMonic_eq_iff_isRoot.2 hroot
    obtain ⟨c, hc⟩ := hd.exists_right_inv
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hc
    have hc' := (unitBall_mem_span_iff hϖ _).1 hc
    set d := f.derivative.eval a₀
    have hdb : ‖(d : K) * b‖ = 1 := by
      have := norm_one_add_eq_one_of_lt (hc'.trans_lt hϖ1)
      rwa [AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_one, add_sub_cancel] at this
    have hd1 : 1 ≤ ‖(d : K)‖ := by
      rw [← hdb, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) b.2
    have hder : d = g.eval a₀ + (a₀ - r') * g.derivative.eval a₀ := by
      simp only [d, ← hfg, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
        one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C]
    have hg1 : 1 ≤ ‖((g.eval a₀ : unitBallSubring K) : K)‖ := by
      by_contra! hlt
      have hd' : ‖(d : K)‖ < 1 := by
        rw [hder, Subring.coe_add, Subring.coe_mul, AddSubgroupClass.coe_sub]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt ?_)
        rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (g.derivative.eval a₀).2)
          hr1
      exact absurd hd1 (not_le.2 hd')
    refine ⟨r', hroot, (unitBall_mem_span_iff hϖ _).2 ?_⟩
    have hfe : ‖((f.eval a₀ : unitBallSubring K) : K)‖ =
        ‖(a₀ : K) - r‖ * ‖((g.eval a₀ : unitBallSubring K) : K)‖ := by
      rw [← hfg, eval_mul, eval_sub, eval_X, eval_C, Subring.coe_mul, AddSubgroupClass.coe_sub,
        norm_mul]
    change ‖r - (a₀ : K)‖ ≤ _
    rw [norm_sub_rev]
    refine le_trans ?_ hfa'
    rw [hfe]
    exact le_mul_of_one_le_right (norm_nonneg _) hg1

/-- An algebraically closed ultrametric normed field with an element `0 < ‖ϖ‖ < 1` is a
topologically henselian Tate ring: ring of definition `K°`, pseudo-uniformizer `ϖ`. -/
theorem isTopologicallyHenselian_of_isAlgClosed {K : Type*} [NormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] (ϖ : unitBallSubring K) (hϖ : (ϖ : K) ≠ 0) (hϖ1 : ‖(ϖ : K)‖ < 1) :
    IsTopologicallyHenselian K :=
  have hpu : IsPseudoUniformizer (ϖ : K) :=
    ⟨isUnit_iff_ne_zero.2 hϖ, tendsto_pow_atTop_nhds_zero_of_norm_lt_one hϖ1⟩
  { exists_isRingOfDefinition := ⟨_, unitBall_isRingOfDefinition hϖ hϖ1⟩
    exists_isPseudoUniformizer := ⟨_, hpu⟩
    exists_henselianRing := ⟨unitBallSubring K, ϖ, unitBall_isRingOfDefinition hϖ hϖ1, hpu,
      unitBall_henselianRing hϖ hϖ1⟩ }

/-- `‖2‖ = 1/2` in `ℚ̄₂`. -/
theorem padicAlgCl_norm_two : ‖(2 : PadicAlgCl 2)‖ = 2⁻¹ := by
  rw [← map_ofNat (algebraMap ℚ_[2] (PadicAlgCl 2)) 2, PadicAlgCl.norm_extends,
    show ((2 : ℚ_[2])) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]
  norm_num

/-- `2 ∈ ℚ̄₂°`. -/
noncomputable def padicAlgClTwo : unitBallSubring (PadicAlgCl 2) :=
  ⟨2, show ‖(2 : PadicAlgCl 2)‖ ≤ 1 by rw [padicAlgCl_norm_two]; norm_num⟩

/-- The algebraic closure `ℚ̄₂` of `ℚ₂` (Mathlib's `PadicAlgCl 2`, with the spectral norm
extending `|·|₂`) is a topologically henselian Tate ring. Its ring of definition is
`ℚ̄₂° = {‖x‖ ≤ 1}`, its pseudo-uniformizer is `ϖ = 2`, and `ℚ̄₂°` is henselian along `2ℚ̄₂°`.
The clauses that carry the content:
* `IsTateRing`: `ℚ̄₂°` is open and `2`-adically topologised, and `2` is a topologically
  nilpotent unit (`‖2‖ = 1/2`).
* `exists_henselianRing`: a monic `f` over `ℚ̄₂°` with a simple root `a₀` mod `2` has a root
  in `a₀ + 2ℚ̄₂°`.
`ℚ̄₂` is the direct limit of the finite extensions of `ℚ₂`. Each of those is a complete Tate ring.
So `ℚ̄₂` is the `lim Aᵢ` of the source's corollary, and its completion `A∞` is `ℂ₂`
(Mathlib's `PadicComplex 2`). Henselianity is proved here from `ℚ̄₂` being algebraically closed,
not from completeness. That `ℚ̄₂` is not complete is not proved here.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, p. 54 (pdf p. 64), where the
ring of definition `A₀` is henselian along `ϖA₀`, and the corollary on direct limits of
complete Tate rings. -/
theorem isTopologicallyHenselian_padicAlgCl : IsTopologicallyHenselian (PadicAlgCl 2) :=
  isTopologicallyHenselian_of_isAlgClosed padicAlgClTwo
    (show (2 : PadicAlgCl 2) ≠ 0 from two_ne_zero)
    (show ‖(2 : PadicAlgCl 2)‖ < 1 by rw [padicAlgCl_norm_two]; norm_num)

open Polynomial in
/-- Scholze–Weinstein, Theorem 7.4.8, p. 54 (pdf p. 64), at `A = ℚ̄₂`, `Â = ℂ₂`, on the objects
`B = A[X]/(f)`. The theorem gives full faithfulness of base change from finite étale
`A`-algebras to finite étale `Â`-algebras. For `f` separable, `B` is finite étale, and
`Hom_A(B, A)` is the set of roots of `f` in `A`. Full faithfulness on
`Hom_A(B, A) → Hom_Â(B̂, Â)` says the roots of `f` in `ℂ₂` are exactly the images of its roots
in `ℚ̄₂`, with multiplicity. That is what is stated here, for every `f`. -/
theorem padicAlgCl_roots_map_padicComplex (f : (PadicAlgCl 2)[X]) :
    (f.map (algebraMap (PadicAlgCl 2) ℂ_[2])).roots =
      f.roots.map (algebraMap (PadicAlgCl 2) ℂ_[2]) :=
  (roots_map_of_injective_of_card_eq_natDegree (algebraMap (PadicAlgCl 2) ℂ_[2]).injective
    IsAlgClosed.card_roots_eq_natDegree).symm

/-- The `2`-adic topology on `ℚ`, induced by `ℚ → ℚ₂`. -/
noncomputable abbrev ratTwoAdicTopology : TopologicalSpace ℚ :=
  TopologicalSpace.induced (fun q : ℚ => (q : ℚ_[2])) inferInstance

open Polynomial in
/-- Separation: the nearest degenerate model is `ℚ` with the `2`-adic topology. It is dense in
`ℚ̄₂`, and its ring of definition `ℤ_(2)` is not henselian. It is not topologically henselian:
for EVERY open subring `A₀` and unit `ϖ ∈ A₀`, the henselian clause fails. Some `c = 2ᴺ/ϖ` lies
in `A₀`, because `A₀` contains a `2`-adic ball around `0`. Then `f = X² + X + ϖc` has
`f(0) ∈ (ϖ)` and `f'(0) = 1`. But `f` has no rational root, since `x² + x + 2ᴺ > 0` on `ℚ`. -/
theorem not_isTopologicallyHenselian_ratTwoAdic :
    ¬ @IsTopologicallyHenselian ℚ _ ratTwoAdicTopology := by
  intro h
  obtain ⟨A₀, ϖ, ⟨hopen, -⟩, ⟨hu, -⟩, hH⟩ :=
    @IsTopologicallyHenselian.exists_henselianRing ℚ _ ratTwoAdicTopology h
  obtain ⟨U, hU, hUA⟩ := isOpen_induced_iff.1 hopen
  have h0 : (0 : ℚ_[2]) ∈ U := by
    have : (0 : ℚ) ∈ (fun q : ℚ => (q : ℚ_[2])) ⁻¹' U := by rw [hUA]; exact A₀.zero_mem
    simpa only [Set.mem_preimage, Rat.cast_zero] using this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0
  have hϖ0 : (ϖ : ℚ) ≠ 0 := hu.ne_zero
  have hϖn : 0 < ‖((ϖ : ℚ) : ℚ_[2])‖ := norm_pos_iff.2 (by exact_mod_cast hϖ0)
  have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
    rw [show ((2 : ℚ_[2])) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]
    norm_num
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos hε hϖn) (by norm_num : (2⁻¹ : ℝ) < 1)
  have hc : (2 ^ N / ϖ : ℚ) ∈ A₀ := by
    rw [← SetLike.mem_coe, ← hUA]
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    push_cast
    rw [norm_div, norm_pow, h2, div_lt_iff₀ hϖn]
    exact hN
  let c : A₀ := ⟨_, hc⟩
  have hϖc : (ϖ : ℚ) * (c : ℚ) = 2 ^ N := by
    change (ϖ : ℚ) * (2 ^ N / ϖ) = 2 ^ N
    field_simp
  let f : A₀[X] := X ^ 2 + X + C (ϖ * c)
  have hf : f.Monic := by unfold f; monicity!
  obtain ⟨a, ha, -⟩ := hH.is_henselian f hf 0
    (by
      have : f.eval 0 = ϖ * c := by simp [f]
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ϖ))
    (by simp [f])
  have hq : (a : ℚ) ^ 2 + a + 2 ^ N = 0 := by
    have := congrArg Subtype.val ha.eq_zero
    simp only [f, eval_add, eval_pow, eval_X, eval_C] at this
    push_cast at this
    rw [hϖc] at this
    simpa using this
  have h1 : (1 : ℚ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  nlinarith [sq_nonneg (2 * (a : ℚ) + 1)]

end HenselianModel

section NotNonarchimedean

/-- Non-example: the field `ℝ` with its usual topology is not a nonarchimedean field. An
ultrametric absolute value is at most `1` on the natural numbers, while one that gives the
topology of `ℝ` is small on `1 / (n + 1)` for large `n`. -/
theorem not_isNonarchimedeanField_real : ¬ IsNonarchimedeanField ℝ := by
  rintro ⟨v, hv⟩
  have hmem : {y : ℝ | v (y - 0) < 1} ∈ 𝓝 (0 : ℝ) := (hv.hasBasis_nhds 0).mem_of_mem one_pos
  obtain ⟨n, hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually hmem).exists
  have hle : v ((n + 1 : ℕ) : ℝ) ≤ 1 := hv.isNonarchimedean.apply_natCast_le_one
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hmul : v (1 / ((n : ℝ) + 1)) * v ((n + 1 : ℕ) : ℝ) = 1 := by
    rw [← map_mul, Nat.cast_add, Nat.cast_one, one_div, inv_mul_cancel₀ hne, map_one]
  have hlt : v (1 / ((n : ℝ) + 1)) < 1 := by simpa using hn
  nlinarith [v.nonneg (1 / ((n : ℝ) + 1)), v.nonneg ((n + 1 : ℕ) : ℝ)]

/-- Non-example: the rational numbers with the topology of the `2`-adic absolute value are not
a nonarchimedean field, as they are not complete. -/
theorem not_isNonarchimedeanField_padicRat :
    ¬ IsNonarchimedeanField (WithAbs (Rat.AbsoluteValue.padic 2)) := by
  rintro ⟨v, hv⟩
  refine RationalTwoAdic.not_completeSpace (Metric.complete_of_cauchySeq_tendsto fun u hu =>
    hv.exists_tendsto u fun ε hε => ?_)
  have hmem : {y : WithAbs (Rat.AbsoluteValue.padic 2) | v (y - 0) < ε} ∈
      𝓝 (0 : WithAbs (Rat.AbsoluteValue.padic 2)) := (hv.hasBasis_nhds 0).mem_of_mem hε
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu δ hδ
  refine ⟨N, fun m hm n hn => ?_⟩
  have h := hsub (show u m - u n ∈ Metric.ball 0 δ by
    rw [mem_ball_zero_iff, ← dist_eq_norm]
    exact hN m hm n hn)
  simpa using h

end NotNonarchimedean

section RationalLocalization

/-- The whole space as a rational subset. If `s` is a unit of a Huber ring `A`, with inverse
`u`, and every `t / s = t * u` with `t ∈ T` is power-bounded in `A`, then `A(T/s)` is `A` as a
topological ring: the ring isomorphism `A → A[1/s]` is a homeomorphism. -/
theorem Spa.isHomeomorph_algebraMap_rationalLocalizationTopology [IsHuberRing A] (T : Finset A)
    {s u : A} (hu : s * u = 1) (hT : ∀ t ∈ T, IsPowerBounded (t * u)) :
    @IsHomeomorph A (Localization.Away s) _
      (Spa.rationalLocalizationTopology T s).toTopologicalSpace
      (algebraMap A (Localization.Away s)) := by
  rw [Spa.rationalLocalizationTopology_eq_unitRingTopology
    (fun W hW => exists_openAddSubgroup_subset_of_isHuberRing hW) T hu hT]
  exact Localization.Away.isHomeomorph_algebraMap_unitRingTopology _

/-- An empty rational subset. Over a normed field `K`, if `s ≠ 0` and some `t ∈ T` has
`‖s‖ < ‖t‖`, no point of the adic spectrum satisfies `|t| ≤ |s| ≠ 0`, and `K(T/s)` carries the
indiscrete topology: `t / s` cannot be power-bounded for any other ring topology that makes
`K → K[1/s]` continuous. -/
theorem Spa.rationalLocalizationTopology_eq_top_of_norm_lt {K : Type u} [NormedField K]
    (T : Finset K) {s t : K} (hs : s ≠ 0) (ht : t ∈ T) (hst : ‖s‖ < ‖t‖) :
    Spa.rationalLocalizationTopology T s = ⊤ := by
  have ht0 : t ≠ 0 := fun h => by
    rw [h, norm_zero] at hst
    exact absurd hst (not_lt.2 (norm_nonneg s))
  refine Spa.rationalLocalizationTopology_eq_top_of_mul_eq_one T (mul_inv_cancel₀ hs) ht
    (y := s * t⁻¹) (by field_simp) (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_)
  rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one (norm_pos_iff.2 ht0)]
  exact hst

/-- Over a nonarchimedean field `K` and for `s ≠ 0`, the ring `K(T/s)` is indiscrete exactly when
some `t ∈ T` has `‖s‖ < ‖t‖`, that is, when the rational subset `{|t| ≤ |s| ≠ 0 for t ∈ T}` of
the one-point space `Spa K` is empty; otherwise `K(T/s)` is `K`. -/
theorem Spa.rationalLocalizationTopology_eq_top_iff {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (T : Finset K) {s : K} (hs : s ≠ 0) :
    Spa.rationalLocalizationTopology T s = ⊤ ↔ ∃ t ∈ T, ‖s‖ < ‖t‖ := by
  refine ⟨fun h => ?_, fun ⟨t, ht, hst⟩ =>
    Spa.rationalLocalizationTopology_eq_top_of_norm_lt T hs ht hst⟩
  by_contra hT
  push Not at hT
  have := NonarchimedeanField.isHuberRing (K := K)
  have hhom := Spa.isHomeomorph_algebraMap_rationalLocalizationTopology T (mul_inv_cancel₀ hs)
    (fun t ht => NonarchimedeanField.mem_powerBounded_iff.2 (by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_one (norm_pos_iff.2 hs)]
      exact hT t ht))
  exact RingTopology.ne_top_of_isOpen (Spa.rationalLocalizationTopology T s)
    (@IsHomeomorph.isOpenMap _ _ _ (_) _ hhom _ (Metric.isOpen_ball (x := (0 : K)) (ε := 1)))
    (Set.mem_image_of_mem _ (Metric.mem_ball_self one_pos))
    (b := algebraMap K (Localization.Away s) 1) (by
      rintro ⟨x, hx, hx1⟩
      rw [(@IsHomeomorph.bijective _ _ _ (_) _ hhom).1 hx1, Metric.mem_ball, dist_zero_right,
        norm_one] at hx
      exact lt_irrefl _ hx) h

/-- The model `ℚ₃(3/1) = ℚ₃`: since `|3|₃ ≤ 1`, the rational subset `{|3| ≤ |1| ≠ 0}` is all of
`Spa ℚ₃`, and the map from `ℚ₃` to its rational localisation is a homeomorphism. -/
theorem isHomeomorph_algebraMap_rationalLocalization_Q3 :
    @IsHomeomorph ℚ_[3] (Localization.Away (1 : ℚ_[3])) _
      (Spa.rationalLocalizationTopology ({3} : Finset ℚ_[3]) 1).toTopologicalSpace
      (algebraMap ℚ_[3] (Localization.Away (1 : ℚ_[3]))) := by
  have := NonarchimedeanField.isHuberRing (K := ℚ_[3])
  refine Spa.isHomeomorph_algebraMap_rationalLocalizationTopology _ (mul_one 1) fun t ht => ?_
  rw [Finset.mem_singleton.1 ht, mul_one]
  refine NonarchimedeanField.mem_powerBounded_iff.2 ?_
  have h3 : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by
    rw [show ((3 : ℚ_[3])) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]
    norm_num
  rw [h3]
  norm_num

open Classical in
/-- The model `ℚ₃(T/3)` with `T = {1, 3}`: since `|1|₃ > |3|₃`, the rational subset
`{|1| ≤ |3| ≠ 0}` of `Spa ℚ₃` is empty, and the rational localisation is indiscrete, although
the fraction `3 / 3` is power-bounded. -/
theorem rationalLocalizationTopology_Q3_eq_top :
    Spa.rationalLocalizationTopology ({1, 3} : Finset ℚ_[3]) 3 = ⊤ := by
  refine Spa.rationalLocalizationTopology_eq_top_of_norm_lt _ (by norm_num)
    (t := 1) (by simp) ?_
  have h3 : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by
    rw [show ((3 : ℚ_[3])) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]
    norm_num
  rw [h3, norm_one]
  norm_num

end RationalLocalization

section RationalLocalizationUniversal

/-- In `A(T/s)` every neighbourhood of `0` contains an open additive subgroup: the rational
localisation is a nonarchimedean ring. -/
theorem Spa.exists_addSubgroup_subset_rationalLocalizationTopology (T : Finset A) (s : A)
    {U : Set (Localization.Away s)}
    (hU : U ∈ @nhds _ (Spa.rationalLocalizationTopology T s).toTopologicalSpace 0) :
    ∃ G : AddSubgroup (Localization.Away s),
      @IsOpen _ (Spa.rationalLocalizationTopology T s).toTopologicalSpace (G : Set _) ∧
        (G : Set _) ⊆ U :=
  RingTopology.exists_addSubgroup_subset_sInf (fun _ hτ => hτ.1) hU

/-- In `A(T/s)` every fraction `t / s` with `t ∈ T` is power-bounded. -/
theorem Spa.isPowerBounded_mk'_rationalLocalizationTopology (T : Finset A) (s : A) {t : A}
    (ht : t ∈ T) :
    @IsPowerBounded _ _ (Spa.rationalLocalizationTopology T s).toTopologicalSpace
      (IsLocalization.mk' (Localization.Away s) t
        (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)) :=
  RingTopology.isBounded_sInf fun _ hτ => hτ.2.2 t ht

/-- The universal property of `A(T/s)`. Let `B` be a topological ring in which every
neighbourhood of `0` contains an open additive subgroup, and `ψ : A[1/s] → B` a ring homomorphism
whose restriction to `A` is continuous and which sends every fraction `t / s` with `t ∈ T` to a
power-bounded element. Then `ψ` is continuous on `A(T/s)`. -/
theorem Spa.continuous_of_rationalLocalizationTopology {B : Type*} [CommRing B]
    [TopologicalSpace B] [IsTopologicalRing B]
    (hB : ∀ U ∈ 𝓝 (0 : B), ∃ G : AddSubgroup B, IsOpen (G : Set B) ∧ (G : Set B) ⊆ U)
    (T : Finset A) (s : A) (ψ : Localization.Away s →+* B)
    (hψ : Continuous fun a : A => ψ (algebraMap A (Localization.Away s) a))
    (hT : ∀ t ∈ T, IsPowerBounded (ψ (IsLocalization.mk' (Localization.Away s) t
      (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)))) :
    @Continuous _ _ (Spa.rationalLocalizationTopology T s).toTopologicalSpace _ ψ := by
  have hle : Spa.rationalLocalizationTopology T s ≤ RingTopology.induced ψ :=
    sInf_le ⟨fun U hU => RingTopology.exists_addSubgroup_subset_induced ψ hB hU,
      continuous_induced_rng.2 hψ, fun t ht => RingTopology.isPowerBounded_induced ψ (hT t ht)⟩
  exact continuous_le_dom hle (RingTopology.continuous_induced ψ)

/-- An empty rational subset. If `s` is topologically nilpotent in `A` and `1 ∈ T`, no continuous
valuation satisfies `|1| ≤ |s| ≠ 0`, and `A(T/s)` carries the indiscrete topology. -/
theorem Spa.rationalLocalizationTopology_eq_top_of_isTopologicallyNilpotent
    [IsTopologicalRing A] (T : Finset A) {s : A} (hs : IsTopologicallyNilpotent s)
    (h1 : (1 : A) ∈ T) : Spa.rationalLocalizationTopology T s = ⊤ :=
  sInf_eq_top.2 fun τ hτ =>
    Localization.Away.eq_top_of_isPowerBounded_mk'_one hs τ hτ.2.1 (hτ.2.2 1 h1)

end RationalLocalizationUniversal

section PadicIntModel

variable (p : ℕ) [Fact p.Prime]

/-- The model `ℤ_p(p/p) = ℚ_p`: the rational subset `{|p| ≤ |p| ≠ 0}` of `Spa ℤ_p` is its
generic fibre, and the ring isomorphism `ℤ_p[1/p] → ℚ_p` is a homeomorphism from the rational
localisation to `ℚ_p` with its `p`-adic topology. Here `s = p` is not a unit of `ℤ_p`. -/
theorem isHomeomorph_awayLift_rationalLocalization_padicInt :
    @IsHomeomorph (Localization.Away (p : ℤ_[p])) ℚ_[p]
      (Spa.rationalLocalizationTopology ({(p : ℤ_[p])} : Finset ℤ_[p]) p).toTopologicalSpace _
      (PadicInt.awayLift p) := by
  have hcomp : (fun a : ℤ_[p] => PadicInt.awayLift p
      (algebraMap ℤ_[p] (Localization.Away (p : ℤ_[p])) a)) = ((↑) : ℤ_[p] → ℚ_[p]) :=
    funext (PadicInt.awayLift_algebraMap p)
  have hbij := PadicInt.bijective_awayLift p
  have h : Spa.rationalLocalizationTopology ({(p : ℤ_[p])} : Finset ℤ_[p]) p =
      RingTopology.induced (PadicInt.awayLift p) := by
    refine le_antisymm (sInf_le ⟨fun U hU => ?_, ?_, fun t ht => ?_⟩) (le_sInf fun τ hτ => ?_)
    · refine RingTopology.exists_addSubgroup_subset_induced _ (fun W hW => ?_) hU
      obtain ⟨V, hV⟩ := NonarchimedeanAddGroup.is_nonarchimedean W hW
      exact ⟨V.toAddSubgroup, V.isOpen, hV⟩
    · refine continuous_induced_rng.2 ?_
      change Continuous fun a : ℤ_[p] => PadicInt.awayLift p
        (algebraMap ℤ_[p] (Localization.Away (p : ℤ_[p])) a)
      rw [hcomp]
      exact continuous_subtype_val
    · rw [Finset.mem_singleton.1 ht, IsLocalization.mk'_self]
      intro U hU
      refine ⟨U, hU, ?_⟩
      rintro v hv _ ⟨n, rfl⟩
      simpa only [one_pow, mul_one] using hv
    · refine Localization.Away.le_of_isOpenMap (fun U hU => ?_) hτ.2.1
      have himg : algebraMap ℤ_[p] (Localization.Away (p : ℤ_[p])) '' U =
          PadicInt.awayLift p ⁻¹' (((↑) : ℤ_[p] → ℚ_[p]) '' U) := by
        ext y
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a, ha, (PadicInt.awayLift_algebraMap p a).symm⟩
        · rintro ⟨a, ha, hay⟩
          exact ⟨a, ha, hbij.1 ((PadicInt.awayLift_algebraMap p a).trans hay)⟩
      rw [himg]
      exact isOpen_induced (PadicInt.isOpenEmbedding_coe.isOpenMap U hU)
  rw [h]
  exact RingTopology.isHomeomorph_induced _ hbij

/-- The model `ℤ_p(1/p)`: the rational subset `{|1| ≤ |p| ≠ 0}` of `Spa ℤ_p` is empty, and
the rational localisation is indiscrete. -/
theorem rationalLocalizationTopology_padicInt_eq_top :
    Spa.rationalLocalizationTopology ({1} : Finset ℤ_[p]) (p : ℤ_[p]) = ⊤ := by
  refine Spa.rationalLocalizationTopology_eq_top_of_isTopologicallyNilpotent _ ?_
    (Finset.mem_singleton_self 1)
  refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
  rw [PadicInt.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

end PadicIntModel
