import Canon.Algebra.Module.GradedModule.FilteredVectorSpace
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Rat.Encodable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown

noncomputable section

open DirectSum Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace FilteredVectorSpaceSanity

/-- The one-step decreasing filtration `V ⊇ 0 ⊇ 0 ⊇ ⋯`. -/
def oneStep : DecreasingFiltration K V where
  toFun i := if i = 0 then ⊤ else ⊥
  zero_eq_top := if_pos rfl
  antitone i j h := by
    by_cases hj : j = 0
    · subst hj; obtain rfl : i = 0 := Nat.le_zero.1 h; exact le_rfl
    · simp [hj]

/-- The constant decreasing filtration `V ⊇ V ⊇ V ⊇ ⋯`. -/
def constTop : DecreasingFiltration K V := ⟨fun _ => ⊤, rfl, fun _ _ _ => le_rfl⟩

/-- The constant increasing filtration `V ⊆ V ⊆ V ⊆ ⋯`. -/
def incConstTop : IncreasingFiltration K V := ⟨fun _ => ⊤, fun _ _ _ => le_rfl⟩

/-- The degree filtration of `K[X]`, `Fₖ = {p | deg p ≤ k}`. -/
def degreeFiltration (K : Type*) [Field K] : IncreasingFiltration K (Polynomial K) :=
  ⟨fun k => Polynomial.degreeLT K (k + 1), fun _ _ h => Polynomial.degreeLT_mono (by omega)⟩

/-- The increasing filtrations are the monotone maps of Mathlib from `ℕ` to the subspaces, and the
decreasing ones the antitone maps that start at the whole space. -/
theorem exists_filtration_equiv_orderHom :
    (∃ e : IncreasingFiltration K V ≃ (ℕ →o Submodule K V), ∀ F i, e F i = F i) ∧
    ∃ e : DecreasingFiltration K V ≃ {f : ℕ →o (Submodule K V)ᵒᵈ // f 0 = OrderDual.toDual ⊤},
      ∀ F i, OrderDual.ofDual ((e F).1 i) = F i :=
  ⟨⟨⟨fun F => ⟨F, F.monotone⟩, fun f => ⟨f, f.monotone⟩, fun _ => rfl, fun _ => rfl⟩,
      fun _ _ => rfl⟩,
    ⟨fun F => ⟨⟨F, F.antitone⟩, F.zero_eq_top⟩, fun f => ⟨f.1, f.2, f.1.monotone⟩,
      fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

/-- On a nonzero space the zero sequence is not a decreasing filtration (`A₀ = A` is required). -/
theorem not_decreasingFiltration_bot [Nontrivial V] :
    ¬ ∃ F : DecreasingFiltration K V, ∀ i, F i = ⊥ := by
  rintro ⟨F, h⟩
  exact bot_ne_top ((h 0).symm.trans F.zero_eq_top)

/-- The increasing filtrations are the monotone maps from the natural numbers to the subspaces. -/
theorem increasingFiltration_bijective_orderHom :
    Function.Bijective fun F : IncreasingFiltration K V => (⟨F, F.monotone⟩ : ℕ →o Submodule K V) :=
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ h => by simpa using h, fun f => ⟨⟨f, f.monotone⟩, rfl⟩⟩

/-- The decreasing filtrations are the monotone maps from the natural numbers to the subspaces in
the opposite order that begin with the whole space. -/
theorem decreasingFiltration_bijective_orderHom :
    Function.Bijective fun F : DecreasingFiltration K V =>
      (⟨⟨fun i => OrderDual.toDual (F i), fun _ _ h => F.antitone h⟩, F.zero_eq_top⟩ :
        {f : ℕ →o (Submodule K V)ᵒᵈ // OrderDual.ofDual (f 0) = ⊤}) :=
  ⟨fun ⟨f, _, _⟩ ⟨g, _, _⟩ h => by
    obtain rfl : f = g := congrArg (fun f i => OrderDual.ofDual (f.1 i)) h
    rfl,
    fun f => ⟨⟨fun i => OrderDual.ofDual (f.1 i), f.2, fun _ _ h => f.1.monotone h⟩, rfl⟩⟩

/-- The one-step filtration of a finite-dimensional `V` has Poincaré series `dim V`. -/
theorem oneStep_poincareSeries [FiniteDimensional K V] :
    (oneStep : DecreasingFiltration K V).poincareSeries = PowerSeries.C (finrank K V : ℤ) := by
  ext k
  rw [DecreasingFiltration.poincareSeries, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  have hsum : finrank K ((oneStep : DecreasingFiltration K V).gr k) +
      finrank K (((oneStep : DecreasingFiltration K V) (k + 1)).comap
        ((oneStep : DecreasingFiltration K V) k).subtype) =
      finrank K ((oneStep : DecreasingFiltration K V) k) :=
    Submodule.finrank_quotient_add_finrank _
  have h1 : ((oneStep : DecreasingFiltration K V) (k + 1)) = ⊥ :=
    (if_neg (Nat.succ_ne_zero k) : (if k + 1 = 0 then (⊤ : Submodule K V) else ⊥) = ⊥)
  have hc : finrank K (((oneStep : DecreasingFiltration K V) (k + 1)).comap
      ((oneStep : DecreasingFiltration K V) k).subtype) = 0 := by
    rw [h1, Submodule.comap_bot, Submodule.ker_subtype, finrank_bot]
  split_ifs with hk
  · subst hk
    have h0 : finrank K ((oneStep : DecreasingFiltration K V) 0) = finrank K V :=
      (congrArg (fun p : Submodule K V => finrank K p) oneStep.zero_eq_top).trans (finrank_top K V)
    omega
  · have h0 : finrank K ((oneStep : DecreasingFiltration K V) k) = 0 :=
      (congrArg (fun p : Submodule K V => finrank K p)
        (if_neg hk : (if k = 0 then (⊤ : Submodule K V) else ⊥) = ⊥)).trans (finrank_bot K V)
    omega

/-- The bottom factor of an increasing filtration is `A₀` itself (`A₋₁ = 0`). -/
theorem IncreasingFiltration.finrank_gr_zero (F : IncreasingFiltration K V) :
    finrank K (F.gr 0) = finrank K (F 0) :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [IncreasingFiltration.below, Submodule.comap_bot, Submodule.ker_subtype])).finrank_eq

/-- Every factor of the degree filtration of `K[X]` is one-dimensional. -/
theorem degreeFiltration_finrank_gr (k : ℕ) : finrank K ((degreeFiltration K).gr k) = 1 := by
  have : Module.Finite K ((degreeFiltration K) k) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv K (k + 1)).symm
  have hsum : finrank K ((degreeFiltration K).gr k) +
      finrank K (((degreeFiltration K).below k).comap ((degreeFiltration K) k).subtype) =
      finrank K ((degreeFiltration K) k) :=
    Submodule.finrank_quotient_add_finrank _
  have hk : finrank K ((degreeFiltration K) k) = k + 1 :=
    (Polynomial.degreeLTEquiv K (k + 1)).finrank_eq.trans (Module.finrank_fin_fun K)
  have hb : finrank K (((degreeFiltration K).below k).comap
      ((degreeFiltration K) k).subtype) = k := by
    cases k with
    | zero =>
      rw [IncreasingFiltration.below, Submodule.comap_bot, Submodule.ker_subtype, finrank_bot]
    | succ n =>
      exact (Submodule.comapSubtypeEquivOfLe
        ((degreeFiltration K).monotone n.le_succ)).finrank_eq.trans
        ((Polynomial.degreeLTEquiv K (n + 1)).finrank_eq.trans (Module.finrank_fin_fun K))
  omega

/-- The Poincaré series of `K[X]` (degree filtration) is `1 / (1 - t)`. -/
theorem degreeFiltration_poincareSeries :
    (degreeFiltration K).poincareSeries = PowerSeries.mk 1 ∧
      (degreeFiltration K).poincareSeries * (1 - PowerSeries.X) = 1 := by
  have h : (degreeFiltration K).poincareSeries = PowerSeries.mk 1 := by
    ext k
    simp [IncreasingFiltration.poincareSeries, degreeFiltration_finrank_gr]
  exact ⟨h, h ▸ PowerSeries.mk_one_mul_one_sub_eq_one ℤ⟩

/-- The associated graded of the constant filtration `V ⊇ V ⊇ ⋯` is zero. -/
theorem constTop_assocGraded_subsingleton :
    Subsingleton (VectorSpaceFiltration.decreasing (constTop : DecreasingFiltration K V)).AssocGraded := by
  have : ∀ i, Subsingleton ((constTop : DecreasingFiltration K V).gr i) := fun _ =>
    Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_self _)
  exact ⟨fun x y => DirectSum.ext fun i => Subsingleton.elim _ _⟩

/-- The associated graded of the constant increasing filtration of a nonzero space is nonzero. -/
theorem incConstTop_assocGraded_nontrivial [Nontrivial V] :
    Nontrivial (VectorSpaceFiltration.increasing (incConstTop : IncreasingFiltration K V)).AssocGraded := by
  have : Nontrivial ((incConstTop : IncreasingFiltration K V).gr 0) := by
    rw [Submodule.Quotient.nontrivial_iff, IncreasingFiltration.below, Submodule.comap_bot,
      Submodule.ker_subtype]
    have : Nontrivial ((incConstTop : IncreasingFiltration K V) 0) :=
      (Submodule.topEquiv : (⊤ : Submodule K V) ≃ₗ[K] V).toEquiv.nontrivial
    exact bot_ne_top
  obtain ⟨x, hx⟩ := exists_ne (0 : (incConstTop : IncreasingFiltration K V).gr 0)
  exact ⟨⟨DirectSum.of _ 0 x, 0, fun h => hx (by simpa using congrArg (fun f => f 0) h)⟩⟩

/-- Every decreasing and every increasing filtration, of finite type or not, is a filtration of
the vector space, with the same factors. -/
theorem exists_vectorSpaceFiltration_gr :
    (∀ F : DecreasingFiltration K V, ∃ W : VectorSpaceFiltration K V,
      ∀ i, Nonempty (W.gr i ≃ₗ[K] F.gr i)) ∧
      ∀ F : IncreasingFiltration K V, ∃ W : VectorSpaceFiltration K V,
        ∀ i, Nonempty (W.gr i ≃ₗ[K] F.gr i) :=
  ⟨fun F => ⟨.decreasing F, fun _ => ⟨LinearEquiv.refl K _⟩⟩,
    fun F => ⟨.increasing F, fun _ => ⟨LinearEquiv.refl K _⟩⟩⟩

/-- The canonical increasing filtration starts at the degree-zero part. -/
theorem canonicalIncreasingFiltration_zero (𝒜 : ℕ → Submodule K V) :
    canonicalIncreasingFiltration 𝒜 0 = 𝒜 0 :=
  le_antisymm (iSup₂_le fun i hi => by rw [Nat.le_zero.1 hi]) (le_iSup₂_of_le 0 le_rfl le_rfl)

/-- The first step of the canonical decreasing filtration contains `A₁` and meets `A₀` in zero. -/
theorem canonicalDecreasingFiltration_one (𝒜 : ℕ → Submodule K V) [Decomposition 𝒜] :
    𝒜 1 ≤ canonicalDecreasingFiltration 𝒜 1 ∧ Disjoint (𝒜 0) (canonicalDecreasingFiltration 𝒜 1) :=
  ⟨le_iSup₂_of_le 1 le_rfl le_rfl,
    ((Decomposition.isInternal 𝒜).submodule_iSupIndep 0).mono_right
      (iSup₂_mono' fun i hi => ⟨i, by omega, le_rfl⟩)⟩

section Completion

variable (σ : Type*) (K)

attribute [local instance] MvPolynomial.decomposition

/-- The family `(fₙ)` of homogeneous polynomials read as a power series. -/
def toMvPowerSeries :
    GradedCompletion (MvPolynomial.homogeneousSubmodule σ K) →ₗ[K] MvPowerSeries σ K where
  toFun f d := MvPolynomial.coeff d (f d.degree : MvPolynomial σ K)
  map_add' f g := funext fun d =>
    MvPolynomial.coeff_add d (f d.degree : MvPolynomial σ K) (g d.degree)
  map_smul' c f := funext fun d => MvPolynomial.coeff_smul d c (f d.degree : MvPolynomial σ K)

/-- The graded completion of `K[x₁, …, xₙ]` is `K⟦x₁, …, xₙ⟧`, the identification
restricting to the inclusion of polynomials into power series. -/
theorem toMvPowerSeries_bijective [Fintype σ] :
    Function.Bijective (toMvPowerSeries K σ) ∧
      ∀ p : MvPolynomial σ K, toMvPowerSeries K σ (GradedCompletion.of _ p) = p := by
  classical
  refine ⟨⟨fun f g h => funext fun n => Subtype.ext (MvPolynomial.ext _ _ fun d => ?_),
    fun φ => ?_⟩, fun p => funext fun d => ?_⟩
  · by_cases hd : d.degree = n
    · subst hd; exact congrFun h d
    · rw [MvPolynomial.IsHomogeneous.coeff_eq_zero (f n).2 hd,
        MvPolynomial.IsHomogeneous.coeff_eq_zero (g n).2 hd]
  · refine ⟨fun n => ⟨MvPolynomial.homogeneousComponent n
      (MvPowerSeries.trunc' K (Finsupp.equivFunOnFinite.symm fun _ => n) φ),
      MvPolynomial.homogeneousComponent_mem _ _⟩, funext fun d => ?_⟩
    have hle : d ≤ Finsupp.equivFunOnFinite.symm fun _ => d.degree := fun i => by
      simpa using Finsupp.le_degree i d
    show MvPolynomial.coeff d (MvPolynomial.homogeneousComponent d.degree
      (MvPowerSeries.trunc' K (Finsupp.equivFunOnFinite.symm fun _ => d.degree) φ)) = φ d
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPowerSeries.coeff_trunc',
      if_pos hle]
    exact MvPowerSeries.coeff_apply φ d
  · show MvPolynomial.coeff d
        ((decompose (MvPolynomial.homogeneousSubmodule σ K) p) d.degree : MvPolynomial σ K) =
      MvPowerSeries.coeff d (p : MvPowerSeries σ K)
    rw [MvPolynomial.coeff_coe, ← Decomposition.decompose'_eq,
      MvPolynomial.decomposition.decompose'_apply, MvPolynomial.coeff_homogeneousComponent,
      if_pos rfl]

/-- The inclusion of a graded space into its graded completion is injective. -/
theorem GradedCompletion.of_injective (𝒜 : ℕ → Submodule K V) [Decomposition 𝒜] :
    Function.Injective (GradedCompletion.of 𝒜) := fun _ _ h =>
  (decomposeLinearEquiv 𝒜).injective (DirectSum.ext fun i => congrFun h i)

/-- The polynomial ring in one variable, graded by degree, embeds in its graded completion. -/
theorem polynomialRat_completion_of_injective :
    Function.Injective
      (GradedCompletion.of (MvPolynomial.homogeneousSubmodule Unit ℚ)) :=
  GradedCompletion.of_injective ℚ _

end Completion

/-- For `V ⊇ 0 ⊇ ⋯`, `W₀` (functionals vanishing on `A₁ = 0`) is the whole dual. -/
theorem oneStep_restrictedDualPiece_zero :
    (oneStep : DecreasingFiltration K V).restrictedDualPiece 0 = ⊤ := by
  rw [DecreasingFiltration.restrictedDualPiece]
  exact (congrArg Submodule.dualAnnihilator (if_neg one_ne_zero)).trans
    Submodule.dualAnnihilator_bot

/-- For the constant filtration `V ⊇ V ⊇ ⋯` the restricted dual is zero. -/
theorem constTop_restrictedDual : (constTop : DecreasingFiltration K V).restrictedDual = ⊥ := by
  simp [DecreasingFiltration.restrictedDual, DecreasingFiltration.restrictedDualPiece, constTop]

/-- The `k`-th piece `tᵏ K[t] = {p | coeff p i = 0 for all i < k}` of the canonical
decreasing filtration of `K[t]`. -/
def xAdicPiece (K : Type*) [Field K] (k : ℕ) : Submodule K (Polynomial K) :=
  ⨅ (i : ℕ) (_ : i < k), LinearMap.ker (Polynomial.lcoeff K i)

theorem mem_xAdicPiece {k : ℕ} {p : Polynomial K} :
    p ∈ xAdicPiece K k ↔ ∀ i < k, p.coeff i = 0 := by
  simp only [xAdicPiece, Submodule.mem_iInf, LinearMap.mem_ker, Polynomial.lcoeff_apply]

/-- The pieces are the source's `⊕_{i ≥ k} K tⁱ`, i.e. the ideal `tᵏ K[t]`, as `K`-subspaces. -/
theorem xAdicPiece_eq_span (k : ℕ) :
    xAdicPiece K k = (Ideal.span {(Polynomial.X : Polynomial K) ^ k}).restrictScalars K := by
  ext p
  rw [mem_xAdicPiece, Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
    Polynomial.X_pow_dvd_iff]

/-- Model: the decreasing filtration `K[t] = A₀ ⊇ t K[t] ⊇ t² K[t] ⊇ ⋯` of the algebra of
polynomials in `t`, where `t` has degree `1`. Its `k`-th term is the direct sum of the homogeneous
parts `Aᵢ` with `i ≥ k`, as for any graded algebra (CDM §A.2.3, p. 476);
its factors are the lines `K tᵏ` (`xAdicFiltration_grEquiv`) and its
Poincaré series is `1/(1 − t)` (`xAdicFiltration_poincareSeries`). -/
def xAdicFiltration (K : Type*) [Field K] : DecreasingFiltration K (Polynomial K) where
  toFun := xAdicPiece K
  zero_eq_top :=
    eq_top_iff.2 fun _ _ => mem_xAdicPiece.2 fun i hi => absurd hi (Nat.not_lt_zero i)
  antitone _ _ h := fun _ hp => mem_xAdicPiece.2 fun i hi => mem_xAdicPiece.1 hp i (hi.trans_le h)

/-- The canonical decreasing filtration of `ℚ[t]`, with concrete parameters. This is the source's
own example of a filtered space of finite type, CDM §A.2.3, p. 477, Example (Poincaré series
`1/(1 − t)`). -/
def xAdicFiltrationRat : DecreasingFiltration ℚ (Polynomial ℚ) := xAdicFiltration ℚ

/-- The degree filtration `Fₖ = {p | deg p ≤ k}` of `ℚ[t]`, with concrete parameters: the
source's own example, CDM §A.2.3, p. 477, Example (Poincaré series `1/(1 − t)`,
`degreeFiltration_poincareSeries`). -/
def degreeFiltrationRat : IncreasingFiltration ℚ (Polynomial ℚ) := degreeFiltration ℚ

/-- The next piece `Aₖ₊₁`, pulled back to `Aₖ`, is the kernel of the `k`-th coefficient on `Aₖ`. -/
theorem xAdicFiltration_comap_succ (k : ℕ) :
    ((xAdicFiltration K) (k + 1)).comap ((xAdicFiltration K) k).subtype =
      LinearMap.ker ((Polynomial.lcoeff K k).comp ((xAdicFiltration K) k).subtype) := by
  ext ⟨p, hp⟩
  rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
    Polynomial.lcoeff_apply]
  show p ∈ xAdicPiece K (k + 1) ↔ p.coeff k = 0
  rw [mem_xAdicPiece]
  refine ⟨fun h => h k k.lt_succ_self, fun h i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · exact mem_xAdicPiece.1 hp i hi
  · exact h

/-- The `k`-th coefficient is onto on `Aₖ`: `c tᵏ ∈ Aₖ` has `k`-th coefficient `c`. -/
theorem xAdicFiltration_lcoeff_surjective (k : ℕ) :
    Function.Surjective ((Polynomial.lcoeff K k).comp ((xAdicFiltration K) k).subtype) := by
  intro c
  refine ⟨⟨Polynomial.C c * Polynomial.X ^ k, (mem_xAdicPiece (k := k)).2 fun i hi => ?_⟩, ?_⟩
  · rw [Polynomial.coeff_C_mul_X_pow, if_neg hi.ne]
  · show (Polynomial.C c * Polynomial.X ^ k).coeff k = c
    rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]

/-- Each factor `grᵏ K[t] = tᵏ K[t] / tᵏ⁺¹ K[t]` of the canonical decreasing filtration is the
line `K tᵏ`. -/
def xAdicFiltration_grEquiv (k : ℕ) : (xAdicFiltration K).gr k ≃ₗ[K] K :=
  (Submodule.quotEquivOfEq _ _ (xAdicFiltration_comap_succ k)).trans
    (LinearMap.quotKerEquivOfSurjective _ (xAdicFiltration_lcoeff_surjective k))

/-- Every factor of the canonical decreasing filtration of `K[t]` is one-dimensional; in
particular the filtration is of finite type. -/
theorem xAdicFiltration_finrank_gr (k : ℕ) : finrank K ((xAdicFiltration K).gr k) = 1 :=
  (xAdicFiltration_grEquiv k).finrank_eq.trans (Module.finrank_self K)

/-- Test (CDM §A.2.3, p. 477, Example): the Poincaré series of `K[t]` with its canonical
decreasing filtration is `1 + t + t² + ⋯ = 1/(1 − t)`. -/
theorem xAdicFiltration_poincareSeries :
    (xAdicFiltration K).poincareSeries = PowerSeries.mk 1 ∧
      (xAdicFiltration K).poincareSeries * (1 - PowerSeries.X) = 1 := by
  have h : (xAdicFiltration K).poincareSeries = PowerSeries.mk 1 := by
    ext k
    simp [DecreasingFiltration.poincareSeries, xAdicFiltration_finrank_gr]
  exact ⟨h, h ▸ PowerSeries.mk_one_mul_one_sub_eq_one ℤ⟩

end FilteredVectorSpaceSanity

namespace FilteredVectorSpaceSanity

/-- The associated graded of the constant increasing filtration `ℚ ⊆ ℚ ⊆ ⋯` is nonzero: its bottom
factor `gr₀ A = A₀ / A₋₁ = ℚ / 0` survives. Catches an associated graded omitting `gr₀ A`.
Catalogue: qt-con-associated-graded-vector-space. -/
theorem incConstRat_assocGraded_nontrivial :
    Nontrivial (VectorSpaceFiltration.AssocGraded (.increasing
      (⟨fun _ => ⊤, fun _ _ _ => le_rfl⟩ : IncreasingFiltration ℚ ℚ))) :=
  incConstTop_assocGraded_nontrivial

/-- For `ℚ ⊇ ℚ ⊇ 0 ⊇ 0 ⊇ ⋯` the restricted dual is all of `ℚ*`: every functional vanishes on
`A₂ = 0`, so lies in `W₁`, although `W₀` (functionals vanishing on `A₁ = ℚ`) is zero. Catches a
restricted dual taken as the intersection of the `Wₖ` instead of their union.
Catalogue: qt-con-restricted-dual-graded-filtered-dual-of-a-filtered-vector-sp. -/
theorem twoStepRat_restrictedDual :
    DecreasingFiltration.restrictedDual (⟨fun i => if i ≤ 1 then ⊤ else ⊥, if_pos (Nat.zero_le 1),
      antitone_nat_of_succ_le fun n => by rcases n with _ | n <;> simp⟩ :
        DecreasingFiltration ℚ ℚ) = ⊤ :=
  eq_top_iff.2 (le_iSup_of_le 1 (by simp [DecreasingFiltration.restrictedDualPiece]))

/-- For `ℚ ⊇ 0 ⊇ 0 ⊇ ⋯` the factor `gr⁰ A = A₀ / A₁ = ℚ / 0` is nonzero. Catches factors shifted
by one index. Catalogue: qt-def-decreasing-filtration-of-a-vector-space. -/
theorem oneStepRat_gr_zero_nontrivial :
    Nontrivial (DecreasingFiltration.gr (⟨fun i => if i = 0 then ⊤ else ⊥, if_pos rfl,
      antitone_nat_of_succ_le fun _ => by simp⟩ : DecreasingFiltration ℚ ℚ) 0) := by
  rw [Submodule.Quotient.nontrivial_iff]
  intro h
  have h1 := (Submodule.eq_top_iff'.1 h) ⟨1, by simp⟩
  simp at h1

/-- For any grading of `ℚ`, a homogeneous element `x` of degree `i` has `i`-th coordinate `x` in
the graded completion. Catches an inclusion `A → Â` twisting the components, e.g. by `(-1)ⁱ`.
Catalogue: qt-def-graded-completion-of-a-graded-vector-space. -/
theorem gradedCompletion_of_homogeneous_rat (𝒜 : ℕ → Submodule ℚ ℚ)
    [DirectSum.Decomposition 𝒜] (i : ℕ) (x : 𝒜 i) :
    DirectSum.GradedCompletion.of 𝒜 (x : ℚ) i = x := by
  simp only [GradedCompletion.of, LinearMap.coe_comp, Function.comp_apply, LinearMap.pi_apply,
    LinearEquiv.coe_coe, decomposeLinearEquiv_apply, decompose_coe]
  exact component.lof_self (M := fun j => 𝒜 j) ℚ i x

/-- For `ℚ` graded in degree `0`, the `0`-th step `⊕_{i ≤ 0} Aᵢ` of the canonical increasing
filtration is `A₀ = ℚ`. Catches a strict bound `i < k`. Catalogue: qt-def-graded-vector-space. -/
theorem canonicalIncreasingFiltration_degreeZero_rat :
    DirectSum.canonicalIncreasingFiltration
      (fun i => if i = 0 then ⊤ else ⊥ : ℕ → Submodule ℚ ℚ) 0 = ⊤ :=
  (canonicalIncreasingFiltration_zero _).trans (if_pos rfl)

/-- For the constant filtration `ℚ ⊆ ℚ ⊆ ⋯` the bottom factor `gr₀ A = A₀ / A₋₁ = ℚ / 0` is
nonzero. Catches the convention `A₋₁ = A₀` in place of `A₋₁ = 0`.
Catalogue: qt-def-increasing-filtration-of-a-vector-space. -/
theorem incConstRat_gr_zero_nontrivial :
    Nontrivial (IncreasingFiltration.gr
      (⟨fun _ => ⊤, fun _ _ _ => le_rfl⟩ : IncreasingFiltration ℚ ℚ) 0) := by
  rw [Submodule.Quotient.nontrivial_iff, IncreasingFiltration.below, Submodule.comap_bot,
    Submodule.ker_subtype]
  intro h
  have h1 := (Submodule.eq_top_iff'.1 h) ⟨1, by simp⟩
  simp at h1

/-- The constant decreasing filtration `ℚ ⊇ ℚ ⊇ ⋯` has zero factors, so its Poincaré series has
constant coefficient `0` (whereas `dim A₀ = 1`). Catches a series recording `dim Aₖ` instead of
`dim grᵏ A`. Catalogue: qt-not-poincar-series. -/
theorem constTopRat_poincareSeries_coeff_zero :
    PowerSeries.coeff 0 (DecreasingFiltration.poincareSeries
      (⟨fun _ => ⊤, rfl, fun _ _ _ => le_rfl⟩ : DecreasingFiltration ℚ ℚ)) = 0 := by
  have : Subsingleton (DecreasingFiltration.gr
      (⟨fun _ => ⊤, rfl, fun _ _ _ => le_rfl⟩ : DecreasingFiltration ℚ ℚ) 0) :=
    Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_self _)
  rw [DecreasingFiltration.poincareSeries, PowerSeries.coeff_mk,
    Module.finrank_zero_of_subsingleton, Nat.cast_zero]

end FilteredVectorSpaceSanity

namespace FilteredVectorSpaceSanity

/-- No decreasing filtration of the line `ℚ` has all its pieces zero, because `A₀ = A`. -/
theorem not_decreasingFiltration_bot_rat :
    ¬ ∃ F : DecreasingFiltration ℚ ℚ, ∀ i, F i = ⊥ :=
  not_decreasingFiltration_bot

/-- In a decreasing filtration of the line `ℚ` a piece below a zero piece is zero. -/
theorem decreasingFiltration_rat_bot_succ :
    ∀ (F : DecreasingFiltration ℚ ℚ) (i : ℕ), F i = ⊥ → F (i + 1) = ⊥ :=
  fun F i h => le_bot_iff.1 (h ▸ F.antitone i.le_succ)

/-- A decreasing filtration need not descend strictly: the line `ℚ` has the decreasing
filtration `ℚ ⊇ 0 ⊇ 0 ⊇ ⋯`, all of whose pieces after the first are zero. -/
theorem exists_decreasingFiltration_rat_succ_eq_bot :
    ∃ F : DecreasingFiltration ℚ ℚ, ∀ i, F (i + 1) = ⊥ :=
  ⟨oneStep, fun i => if_neg (t := (⊤ : Submodule ℚ ℚ)) i.succ_ne_zero⟩

/-- The dimension of a finite-dimensional space with a decreasing filtration is the sum of the
dimensions of the first `n` factors `Aᵢ / Aᵢ₊₁` and of the piece `Aₙ`. -/
theorem DecreasingFiltration.finrank_eq_sum_gr_add [FiniteDimensional K V]
    (F : DecreasingFiltration K V) (n : ℕ) :
    finrank K V = ∑ i ∈ Finset.range n, finrank K (F.gr i) + finrank K (F n) := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, zero_add, F.zero_eq_top, finrank_top]
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    have h1 := Submodule.finrank_quotient_add_finrank ((F (n + 1)).comap (F n).subtype)
    have h2 : finrank K ((F (n + 1)).comap (F n).subtype) = finrank K (F (n + 1)) :=
      (Submodule.comapSubtypeEquivOfLe (F.antitone n.le_succ)).finrank_eq
    rw [← h1, h2]

/-- On the line `ℚ` the dimensions of the first `n` factors and of the `n`-th piece of a
decreasing filtration add up to `1`. -/
theorem decreasingFiltration_rat_sum_finrank_gr :
    ∀ (F : DecreasingFiltration ℚ ℚ) (n : ℕ),
      ∑ i ∈ Finset.range n, finrank ℚ (F.gr i) + finrank ℚ (F n) = 1 :=
  fun F n => (DecreasingFiltration.finrank_eq_sum_gr_add F n).symm.trans (finrank_self ℚ)

/-- The subspaces `Wₖ` of functionals vanishing on `Aₖ₊₁` form an increasing filtration of the
restricted dual of a space with a decreasing filtration. -/
def restrictedDualFiltration (F : DecreasingFiltration K V) :
    IncreasingFiltration K F.restrictedDual where
  toFun k := (F.restrictedDualPiece k).comap F.restrictedDual.subtype
  monotone _ _ h :=
    Submodule.comap_mono (Submodule.dualAnnihilator_anti (F.antitone (Nat.add_le_add_right h 1)))

/-- The family `(ℚ, 0, 0, …)` is not an increasing filtration of `ℚ`: the chain must ascend. -/
theorem not_increasingFiltration_top_bot_rat :
    ¬ ∃ F : IncreasingFiltration ℚ ℚ, F 0 = ⊤ ∧ F 1 = ⊥ := by
  rintro ⟨F, h0, h1⟩
  have h := F.monotone zero_le_one
  rw [h0, h1] at h
  exact top_ne_bot (le_bot_iff.1 h)

/-- An increasing filtration is of finite type exactly when every piece `Aᵢ` is
finite-dimensional. -/
theorem IncreasingFiltration.isFiniteType_iff (F : IncreasingFiltration K V) :
    F.IsFiniteType ↔ ∀ i, Module.Finite K (F i) := by
  constructor
  · intro h i
    induction i with
    | zero =>
      have := h 0
      have hb : (F.below 0).comap (F 0).subtype = ⊥ := by
        rw [IncreasingFiltration.below, Submodule.comap_bot, Submodule.ker_subtype]
      exact Module.Finite.equiv (Submodule.quotEquivOfEqBot _ hb)
    | succ n ih =>
      have h1 := h (n + 1)
      have h2 : Module.Finite K ((F.below (n + 1)).comap (F (n + 1)).subtype) :=
        Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe (F.monotone n.le_succ)).symm
      exact Module.Finite.of_submodule_quotient ((F.below (n + 1)).comap (F (n + 1)).subtype)
  · intro h i
    have := h i
    exact Module.Finite.quotient K _

/-- The degree filtration of `K[t]` is of finite type, although `K[t]` has infinite dimension. -/
theorem degreeFiltration_isFiniteType : (degreeFiltration K).IsFiniteType :=
  (IncreasingFiltration.isFiniteType_iff _).2 fun k =>
    Module.Finite.equiv (Polynomial.degreeLTEquiv K (k + 1)).symm

/-- The degree filtration `Fₖ = {p | deg p ≤ k}` of `ℚ[t]` is of finite type. -/
theorem degreeFiltrationRat_isFiniteType :
    IncreasingFiltration.IsFiniteType (⟨fun k => Polynomial.degreeLT ℚ (k + 1),
      fun _ _ h => Polynomial.degreeLT_mono (by omega)⟩ :
        IncreasingFiltration ℚ (Polynomial ℚ)) :=
  degreeFiltration_isFiniteType

/-- The constant filtration `ℚ[t] ⊆ ℚ[t] ⊆ ⋯` is not of finite type: its bottom factor
`gr₀ = A₀ / A₋₁` is all of `ℚ[t]`. -/
theorem incConstTop_polynomial_not_isFiniteType :
    ¬ IncreasingFiltration.IsFiniteType
      (⟨fun _ => ⊤, fun _ _ _ => le_rfl⟩ : IncreasingFiltration ℚ (Polynomial ℚ)) := by
  intro h
  have h0 := ((IncreasingFiltration.isFiniteType_iff _).1 h) 0
  exact Polynomial.not_finite (R := ℚ)
    (Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℚ (Polynomial ℚ)) ≃ₗ[ℚ] _))

/-- The piece below `Fₖ` (`Fₖ₋₁`, and `0` for `k = 0`), pulled back to `Fₖ`, is the kernel of the
`k`-th coefficient on `Fₖ`. -/
theorem degreeFiltration_comap_below (k : ℕ) :
    ((degreeFiltration K).below k).comap ((degreeFiltration K) k).subtype =
      LinearMap.ker ((Polynomial.lcoeff K k).comp ((degreeFiltration K) k).subtype) := by
  ext ⟨p, hp⟩
  rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
    Polynomial.lcoeff_apply]
  have hp' : ∀ m, k + 1 ≤ m → p.coeff m = 0 := by
    have h : p ∈ Polynomial.degreeLT K (k + 1) := hp
    rw [Polynomial.mem_degreeLT] at h
    exact fun m hm => Polynomial.coeff_eq_zero_of_degree_lt
      (h.trans_le (by exact_mod_cast hm))
  cases k with
  | zero =>
    show p ∈ (⊥ : Submodule K (Polynomial K)) ↔ p.coeff 0 = 0
    rw [Submodule.mem_bot]
    refine ⟨fun h => by rw [h, Polynomial.coeff_zero], fun h => Polynomial.ext fun m => ?_⟩
    rcases m with _ | m
    · rw [h, Polynomial.coeff_zero]
    · rw [hp' (m + 1) (by omega), Polynomial.coeff_zero]
  | succ n =>
    show p ∈ Polynomial.degreeLT K (n + 1) ↔ p.coeff (n + 1) = 0
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    refine ⟨fun h => h (n + 1) le_rfl, fun h m hm => ?_⟩
    rcases hm.eq_or_lt with rfl | hm
    · exact h
    · exact hp' m hm

/-- The `k`-th coefficient is onto on `Fₖ`: `c tᵏ` has degree at most `k`. -/
theorem degreeFiltration_lcoeff_surjective (k : ℕ) :
    Function.Surjective ((Polynomial.lcoeff K k).comp ((degreeFiltration K) k).subtype) := by
  intro c
  refine ⟨⟨Polynomial.C c * Polynomial.X ^ k, Polynomial.mem_degreeLT.2
    ((Polynomial.degree_C_mul_X_pow_le k c).trans_lt (by exact_mod_cast Nat.lt_succ_self k))⟩, ?_⟩
  show (Polynomial.C c * Polynomial.X ^ k).coeff k = c
  rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]

/-- Each factor `grₖ K[t] = Fₖ / Fₖ₋₁` of the degree filtration is the line `K tᵏ`, through the
coefficient of `tᵏ`. -/
def degreeFiltration_grEquiv (k : ℕ) : (degreeFiltration K).gr k ≃ₗ[K] K :=
  (Submodule.quotEquivOfEq _ _ (degreeFiltration_comap_below k)).trans
    (LinearMap.quotKerEquivOfSurjective _ (degreeFiltration_lcoeff_surjective k))

/-- The associated graded of `K[t]` for its degree filtration is `K[t]` again: the direct sum of
the lines `K tᵏ`, one in each degree `k`. -/
def degreeFiltration_assocGradedEquiv : (VectorSpaceFiltration.increasing (degreeFiltration K)).AssocGraded ≃ₗ[K] Polynomial K :=
  ((DFinsupp.mapRange.linearEquiv fun k => degreeFiltration_grEquiv (K := K) k).trans
    (finsuppLEquivDirectSum K K ℕ).symm).trans (Polynomial.basisMonomials K).repr.symm

/-- Value: under `gr K[t] ≃ K[t]` the class in `grₖ` of a polynomial `p` of degree at most `k`
goes to its term of degree `k`. -/
theorem degreeFiltration_assocGradedEquiv_of (k : ℕ) (p : (degreeFiltration K) k) :
    degreeFiltration_assocGradedEquiv
        (DirectSum.of (fun i => (degreeFiltration K).gr i) k (Submodule.Quotient.mk p)) =
      Polynomial.monomial k ((p : Polynomial K).coeff k) := by
  have h1 : degreeFiltration_grEquiv k (Submodule.Quotient.mk p) = (p : Polynomial K).coeff k := by
    rw [degreeFiltration_grEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
    rfl
  have h2 : (DFinsupp.mapRange.linearEquiv fun k => degreeFiltration_grEquiv (K := K) k)
      (DirectSum.of (fun i => (degreeFiltration K).gr i) k (Submodule.Quotient.mk p)) =
      DirectSum.lof K ℕ (fun _ => K) k ((p : Polynomial K).coeff k) := by
    rw [← h1]
    exact DFinsupp.mapRange_single (hf := fun i => map_zero (degreeFiltration_grEquiv (K := K) i))
  rw [degreeFiltration_assocGradedEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, h2,
    finsuppLEquivDirectSum_symm_lof, Module.Basis.repr_symm_single, Polynomial.coe_basisMonomials,
    Polynomial.smul_monomial, smul_eq_mul, mul_one]

/-- On a finite-dimensional space every decreasing filtration is of finite type. -/
theorem DecreasingFiltration.isFiniteType_of_finite [FiniteDimensional K V]
    (F : DecreasingFiltration K V) : F.IsFiniteType :=
  fun _ => Module.Finite.quotient K _

/-- The canonical decreasing filtration `tᵏ K[t]` of `K[t]` is of finite type: its factors are
lines. -/
theorem xAdicFiltration_isFiniteType : (xAdicFiltration K).IsFiniteType :=
  fun k => Module.Finite.equiv (xAdicFiltration_grEquiv k).symm

/-- The infinite-dimensional space `ℚ[t]` carries a decreasing filtration of finite type. -/
theorem exists_decreasingFiltration_polynomial_isFiniteType :
    ∃ F : DecreasingFiltration ℚ (Polynomial ℚ), F.IsFiniteType :=
  ⟨xAdicFiltration ℚ, xAdicFiltration_isFiniteType⟩

/-- The one-step filtration `ℚ[t] ⊇ 0 ⊇ 0 ⊇ ⋯` is not of finite type: `gr⁰ = ℚ[t] / 0`. -/
theorem oneStep_polynomial_not_isFiniteType :
    ¬ DecreasingFiltration.IsFiniteType (⟨fun i => if i = 0 then ⊤ else ⊥, if_pos rfl,
      antitone_nat_of_succ_le fun _ => by simp⟩ : DecreasingFiltration ℚ (Polynomial ℚ)) := by
  intro h
  have h0 := h 0
  have hb : (((⟨fun i => if i = 0 then ⊤ else ⊥, if_pos rfl,
      antitone_nat_of_succ_le fun _ => by simp⟩ : DecreasingFiltration ℚ (Polynomial ℚ)) (0 + 1)).comap
      ((⟨fun i => if i = 0 then ⊤ else ⊥, if_pos rfl,
      antitone_nat_of_succ_le fun _ => by simp⟩ : DecreasingFiltration ℚ (Polynomial ℚ)) 0).subtype) = ⊥ := by
    show Submodule.comap _ (if 0 + 1 = 0 then ⊤ else ⊥) = ⊥
    rw [if_neg (Nat.succ_ne_zero 0), Submodule.comap_bot, Submodule.ker_subtype]
  have h1 : Module.Finite ℚ ((⟨fun i => if i = 0 then ⊤ else ⊥, if_pos rfl,
      antitone_nat_of_succ_le fun _ => by simp⟩ : DecreasingFiltration ℚ (Polynomial ℚ)) 0) :=
    Module.Finite.equiv (Submodule.quotEquivOfEqBot _ hb)
  have h2 : Module.Finite ℚ (⊤ : Submodule ℚ (Polynomial ℚ)) := h1
  exact Polynomial.not_finite (R := ℚ)
    (Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℚ (Polynomial ℚ)) ≃ₗ[ℚ] _))

/-- The associated graded of `ℚ ⊇ 0 ⊇ 0 ⊇ ⋯` is nonzero: its degree-`0` component
`gr⁰ = ℚ / 0` survives. -/
theorem oneStepRat_assocGraded_nontrivial :
    Nontrivial (VectorSpaceFiltration.AssocGraded (.decreasing (⟨fun i => if i = 0 then ⊤ else ⊥, if_pos rfl,
      antitone_nat_of_succ_le fun _ => by simp⟩ : DecreasingFiltration ℚ ℚ))) := by
  have := oneStepRat_gr_zero_nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : DecreasingFiltration.gr (⟨fun i => if i = 0 then ⊤ else ⊥,
    if_pos rfl, antitone_nat_of_succ_le fun _ => by simp⟩ : DecreasingFiltration ℚ ℚ) 0)
  exact ⟨⟨DirectSum.of _ 0 x, 0, fun h => hx (by simpa using congrArg (fun f => f 0) h)⟩⟩

/-- The associated graded of `K[t]` for its canonical decreasing filtration is `K[t]` again:
one line `K tᵏ` in each degree `k`. -/
def xAdicFiltration_assocGradedEquiv : (VectorSpaceFiltration.decreasing (xAdicFiltration K)).AssocGraded ≃ₗ[K] Polynomial K :=
  ((DFinsupp.mapRange.linearEquiv fun k => xAdicFiltration_grEquiv (K := K) k).trans
    (finsuppLEquivDirectSum K K ℕ).symm).trans (Polynomial.basisMonomials K).repr.symm

/-- The associated graded of `ℚ[t]` for its degree filtration is countable: it is the direct sum
of its factors, not their product. -/
theorem degreeFiltrationRat_assocGraded_countable :
    Countable (VectorSpaceFiltration.increasing
      (⟨fun k => Polynomial.degreeLT ℚ (k + 1), fun _ _ h => Polynomial.degreeLT_mono (by omega)⟩ :
        IncreasingFiltration ℚ (Polynomial ℚ))).AssocGraded := by
  have : Countable (Polynomial ℚ) := by
    refine Cardinal.mk_le_aleph0_iff.1 ?_
    exact Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  exact (degreeFiltration_assocGradedEquiv (K := ℚ)).toEquiv.injective.countable

section Homogeneous

variable (σ : Type*) (K)

attribute [local instance] MvPolynomial.decomposition

/-- For `K[x₁, …, xₙ]` graded by total degree, the `k`-th step `⊕_{i ≤ k} Aᵢ` of the canonical
increasing filtration is the space of polynomials of total degree at most `k`. -/
theorem canonicalIncreasingFiltration_homogeneous (k : ℕ) :
    canonicalIncreasingFiltration (MvPolynomial.homogeneousSubmodule σ K) k =
      MvPolynomial.restrictTotalDegree σ K k := by
  refine le_antisymm (iSup₂_le fun i hi p hp => ?_) fun p hp => ?_
  · rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.IsHomogeneous.totalDegree_le hp).trans hi
  · rw [MvPolynomial.mem_restrictTotalDegree] at hp
    rw [← MvPolynomial.sum_homogeneousComponent p]
    refine Submodule.sum_mem _ fun i hi => ?_
    exact (le_iSup₂_of_le (f := fun i (_ : i ≤ k) => MvPolynomial.homogeneousSubmodule σ K i) i
      ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hp) le_rfl)
      (MvPolynomial.homogeneousComponent_mem i p)

/-- For `K[x₁, …, xₙ]` graded by total degree, the `k`-th step `⊕_{i ≥ k} Aᵢ` of the canonical
decreasing filtration consists of the polynomials without monomials of degree below `k`. -/
theorem mem_canonicalDecreasingFiltration_homogeneous {k : ℕ} {p : MvPolynomial σ K} :
    p ∈ canonicalDecreasingFiltration (MvPolynomial.homogeneousSubmodule σ K) k ↔
      ∀ d : σ →₀ ℕ, d.degree < k → p.coeff d = 0 := by
  constructor
  · intro hp d hd
    have hle : canonicalDecreasingFiltration (MvPolynomial.homogeneousSubmodule σ K) k ≤
        LinearMap.ker (MvPolynomial.lcoeff K d) :=
      iSup₂_le fun i hi q hq => by
        rw [LinearMap.mem_ker, MvPolynomial.lcoeff_apply]
        exact MvPolynomial.IsHomogeneous.coeff_eq_zero hq (by omega)
    simpa using hle hp
  · intro h
    rw [← MvPolynomial.sum_homogeneousComponent p]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : k ≤ i
    · exact (le_iSup₂_of_le (f := fun i (_ : k ≤ i) => MvPolynomial.homogeneousSubmodule σ K i) i
        hi le_rfl) (MvPolynomial.homogeneousComponent_mem i p)
    · have h0 : MvPolynomial.homogeneousComponent i p = 0 := by
        ext d
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
        split_ifs with hd
        · exact h d (by omega)
        · rfl
      rw [h0]
      exact Submodule.zero_mem _

end Homogeneous

attribute [local instance] MvPolynomial.decomposition in
/-- In `ℚ[x]` graded by degree the constant `1` does not lie in the first step `⊕_{i ≥ 1} Aᵢ`
of the canonical decreasing filtration. -/
theorem one_not_mem_canonicalDecreasingFiltration_one :
    (1 : MvPolynomial Unit ℚ) ∉
      canonicalDecreasingFiltration (MvPolynomial.homogeneousSubmodule Unit ℚ) 1 := by
  intro h
  have := (mem_canonicalDecreasingFiltration_homogeneous ℚ Unit).1 h 0 (by simp)
  simp at this

attribute [local instance] MvPolynomial.decomposition in
/-- In the graded completion of `ℚ[x]` the polynomial `x` has degree-`1` coordinate `x`. -/
theorem gradedCompletion_of_X_one :
    ((GradedCompletion.of (MvPolynomial.homogeneousSubmodule Unit ℚ)
      (MvPolynomial.X () : MvPolynomial Unit ℚ) 1 :
        MvPolynomial.homogeneousSubmodule Unit ℚ 1) : MvPolynomial Unit ℚ) = MvPolynomial.X () := by
  show ((decompose (MvPolynomial.homogeneousSubmodule Unit ℚ) (MvPolynomial.X ()) 1 :
    MvPolynomial.homogeneousSubmodule Unit ℚ 1) : MvPolynomial Unit ℚ) = MvPolynomial.X ()
  exact DirectSum.decompose_of_mem_same _ (MvPolynomial.isHomogeneous_X ℚ ())

end FilteredVectorSpaceSanity

end

attribute [local simp] DirectSum.canonicalIncreasingFiltration
attribute [local simp] DecreasingFiltration.poincareSeries
