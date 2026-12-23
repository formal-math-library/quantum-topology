/-
Generic behaviour of modules with small conic support.
-/
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Data.Finsupp.Interval
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Polynomial.Basic

/-!
# A module with small characteristic variety is generically a connection

Let `R` be a Noetherian domain of finite dimension and let `I` be a homogeneous ideal of `R[ξ]`
whose quotient has dimension at most `dim R`.  Then some `f ≠ 0` in `R` has every `f ξ_i` in the
radical of `I`: outside the zero set of `f` the conic set `V(I)` lies in the zero section.
Consequently a finitely generated `R[ξ]`-module killed by `I` becomes, after inverting an element
of `R`, finitely generated over `R`, and a module filtered with such an associated graded module
becomes free of finite rank: this is the integrable connection on a dense open set underlying a
holonomic module.

## Main results

* `MvPolynomial.exists_C_mul_X_mem_radical`
* `MvPolynomial.exists_pow_smul_mem_finite`
* `Submodule.exists_finite_free_localizedModule_of_filtration`
-/

noncomputable section

namespace MvPolynomial

variable {R : Type*} [CommRing R] {σ : Type*}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A homogeneous prime of `R[ξ]` meeting `R` only in zero and omitting a variable has a
quotient of dimension above that of `R`. -/
theorem ringKrullDim_add_one_le_quotient {q : Ideal (MvPolynomial σ R)} [q.IsPrime]
    (hq : q.IsHomogeneous (homogeneousSubmodule σ R)) (hR : ∀ r, C r ∈ q → r = 0) {i : σ}
    (hi : X i ∉ q) : ringKrullDim R + 1 ≤ ringKrullDim (MvPolynomial σ R ⧸ q) := by
  have hker : ∀ p ∈ q, constantCoeff p = 0 := fun p hp => by
    refine hR _ ?_
    simpa [homogeneousComponent_zero, constantCoeff_eq] using
      homogeneousComponent_mem_of_mem hq hp 0
  let f : MvPolynomial σ R ⧸ q →+* R := Ideal.Quotient.lift q constantCoeff hker
  have hmk : Ideal.Quotient.mk q (X i) ∈ nonZeroDivisors (MvPolynomial σ R ⧸ q) :=
    mem_nonZeroDivisors_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.1 hi)
  have hle : ∀ a ∈ Ideal.span {Ideal.Quotient.mk q (X i)}, f a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [f]
  refine le_trans ?_ (ringKrullDim_quotient_succ_le_of_nonZeroDivisor hmk)
  exact add_le_add (ringKrullDim_le_of_surjective (Ideal.Quotient.lift _ f hle)
    fun r => ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk q (C r)), by
      rw [Ideal.Quotient.lift_mk]
      simp [f]⟩) le_rfl

variable [IsDomain R]

/-- A homogeneous ideal with quotient no bigger than `R` has, over a dense open set of `R`, its
zeros in the zero section. -/
theorem exists_C_mul_X_mem_radical {I : Ideal (MvPolynomial σ R)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ R))
    (hdim : ringKrullDim (MvPolynomial σ R ⧸ I) ≤ ringKrullDim R) (hfin : ringKrullDim R ≠ ⊤)
    (i : σ) : ∃ f : R, f ≠ 0 ∧ C f * X i ∈ I.radical := by
  by_contra! hcon
  let P : Submonoid (MvPolynomial σ R) :=
    (nonZeroDivisors R).map (C : R →+* MvPolynomial σ R) ⊔ Submonoid.powers (X i)
  have hdisj : Disjoint (I.radical : Set (MvPolynomial σ R)) P := by
    refine Set.disjoint_left.2 fun p hp hP => ?_
    obtain ⟨a, ⟨r, hr, rfl⟩, b, ⟨m, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hP
    refine hcon r (nonZeroDivisors.ne_zero hr) ((Ideal.radical_idem I).le ⟨m + 1, ?_⟩)
    have h : (C r * X i : MvPolynomial σ R) ^ (m + 1) = C r ^ m * X i * (C r * X i ^ m) := by
      ring
    rw [h]
    exact Ideal.mul_mem_left _ _ hp
  obtain ⟨p, hp, hIp, hpP⟩ := Ideal.exists_le_prime_disjoint I.radical P hdisj
  have hq := hp.homogeneousCore (𝒜 := homogeneousSubmodule σ R)
  have hqp := p.toIdeal_homogeneousCore_le (homogeneousSubmodule σ R)
  have hIq : I ≤ (p.homogeneousCore (homogeneousSubmodule σ R)).toIdeal :=
    hI.toIdeal_homogeneousCore_eq_self.symm.trans_le
      (Ideal.homogeneousCore_mono _ (Ideal.le_radical.trans hIp))
  have h := ringKrullDim_add_one_le_quotient (i := i)
    (p.homogeneousCore (homogeneousSubmodule σ R)).isHomogeneous
    (fun r hr => of_not_not fun h0 => Set.disjoint_left.1 hpP (hqp hr)
      (Submonoid.mem_sup_left ⟨r, mem_nonZeroDivisors_of_ne_zero h0, rfl⟩))
    (fun hX => Set.disjoint_left.1 hpP (hqp hX)
      (Submonoid.mem_sup_right (Submonoid.mem_powers _)))
  have h' := h.trans ((ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIq)
    (Ideal.Quotient.factor_surjective hIq)).trans hdim)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim R = d := by
    match hR : ringKrullDim R with
    | ⊥ =>
      exact absurd (hR ▸ ringKrullDim_nonneg_of_nontrivial (R := R)) (WithBot.bot_lt_coe _).not_ge
    | ⊤ => exact absurd hR hfin
    | (d : ℕ) => exact ⟨d, rfl⟩
  rw [hd] at h'
  have h'' : d + 1 ≤ d := by exact_mod_cast h'
  omega

/-- The variables of a finitely generated module killed by such an ideal act nilpotently after
inverting one element, so it is finitely generated over `R` there. -/
theorem exists_pow_smul_mem_finite [Finite σ] {N : Type*} [AddCommGroup N] [Module R N]
    [Module (MvPolynomial σ R) N] [IsScalarTower R (MvPolynomial σ R) N]
    [Module.Finite (MvPolynomial σ R) N] {I : Ideal (MvPolynomial σ R)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ R))
    (hann : ∀ p ∈ I, ∀ m : N, p • m = 0)
    (hdim : ringKrullDim (MvPolynomial σ R ⧸ I) ≤ ringKrullDim R) (hfin : ringKrullDim R ≠ ⊤) :
    ∃ f : R, f ≠ 0 ∧ ∃ N₀ : Submodule R N, N₀.FG ∧ ∀ m : N, f • m ∈ N₀ := by
  classical
  cases nonempty_fintype σ
  choose g hg0 hg using exists_C_mul_X_mem_radical hI hdim hfin
  choose e he using fun i => (hg i)
  have hf0 : ∀ i, g i ^ e i ≠ 0 := fun i => pow_ne_zero _ (hg0 i)
  let f := ∏ i, g i ^ e i
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := MvPolynomial σ R) (M := N)
  let B : Finset (σ →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm e)
  refine ⟨f, Finset.prod_ne_zero_iff.2 fun i _ => hf0 i, Submodule.span R
    (Set.image2 (fun a m => monomial a (1 : R) • m) (B : Set (σ →₀ ℕ)) (t : Set N)), ?_, fun m => ?_⟩
  · exact Submodule.fg_span (Set.Finite.image2 _ B.finite_toSet t.finite_toSet)
  have hm : m ∈ Submodule.span (MvPolynomial σ R) (t : Set N) := ht.symm ▸ Submodule.mem_top
  set N₀ := Submodule.span R (Set.image2 (fun a m => monomial a (1 : R) • m) (B : Set (σ →₀ ℕ)) (t : Set N)) with hN₀
  have hmon : ∀ (a : σ →₀ ℕ), ∀ m ∈ (t : Set N), f • monomial a (1 : R) • m ∈ N₀ := by
    intro a m hm
    by_cases ha : a ∈ B
    · exact N₀.smul_mem f (Submodule.subset_span ⟨a, ha, m, hm, rfl⟩)
    obtain ⟨i, hi⟩ : ∃ i, e i ≤ a i := by
      by_contra! hcon
      exact ha (Finset.mem_Iic.2 fun i => (hcon i).le)
    have h : C f * monomial a (1 : R) ∈ I := by
      have hdvd : (C (g i) * X i) ^ e i ∣ C f * monomial a (1 : R) := by
        rw [mul_pow, ← map_pow]
        refine mul_dvd_mul (map_dvd C (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) ?_
        rw [X_pow_eq_monomial]
        refine monomial_dvd_monomial.2 ⟨Or.inr (Finsupp.single_le_iff.2 hi), dvd_rfl⟩
      obtain ⟨c, hc⟩ := hdvd
      rw [hc]
      exact I.mul_mem_right c (he i)
    rw [← algebraMap_smul (MvPolynomial σ R) f, smul_smul, algebraMap_eq, hann _ h m]
    exact zero_mem _
  induction hm using Submodule.span_induction with
  | mem x hx => simpa [monomial_zero'] using hmon 0 x hx
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul p x hx' hx =>
    have key : ∀ x ∈ Submodule.span (MvPolynomial σ R) (t : Set N),
        ∀ q : MvPolynomial σ R, f • q • x ∈ N₀ := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        intro q
        induction q using MvPolynomial.induction_on' with
        | monomial a c =>
          have hc : monomial a c = c • monomial a (1 : R) := by simp [smul_monomial]
          rw [hc, smul_assoc, smul_comm f c]
          exact N₀.smul_mem c (hmon a x hx)
        | add p q hp hq => rw [add_smul, smul_add]; exact add_mem hp hq
      | zero => intro q; simp
      | add x y _ _ hx hy => intro q; rw [smul_add, smul_add]; exact add_mem (hx q) (hy q)
      | smul r x _ hx => intro q; rw [smul_smul]; exact hx (q * r)
    exact key x hx' p

end MvPolynomial

namespace Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- A module that is finitely generated up to multiples of one element is free of finite rank
after inverting an element. -/
theorem exists_finite_free_localizedModule {f : R} (hf : f ≠ 0) {M₀ : Submodule R M}
    (hM₀ : M₀.FG) (h : ∀ m : M, ∃ e : ℕ, f ^ e • m ∈ M₀) :
    ∃ g : R, g ≠ 0 ∧ f ∣ g ∧
      Module.Finite (Localization.Away g) (LocalizedModule.Away g M) ∧
      Module.Free (Localization.Away g) (LocalizedModule.Away g M) := by
  have : Module.Finite R M₀ := Module.Finite.iff_fg.2 hM₀
  have : Module.FinitePresentation R M₀ := Module.finitePresentation_of_finite R M₀
  let _ : Module (FractionRing R) (LocalizedModule (nonZeroDivisors R) M₀) :=
    inferInstanceAs (Module (Localization (nonZeroDivisors R)) _)
  have : IsScalarTower R (FractionRing R) (LocalizedModule (nonZeroDivisors R) M₀) :=
    inferInstanceAs (IsScalarTower R (Localization (nonZeroDivisors R)) _)
  have : Module.Free (FractionRing R) (LocalizedModule (nonZeroDivisors R) M₀) :=
    inferInstance
  obtain ⟨r, hr, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    (M := M₀) (nonZeroDivisors R) (LocalizedModule.mkLinearMap (nonZeroDivisors R) M₀)
    (FractionRing R)
  refine ⟨f * r, mul_ne_zero hf (nonZeroDivisors.ne_zero hr), dvd_mul_right f r, ?_⟩
  let S := Submonoid.powers (f * r)
  let φ : LocalizedModule S M₀ →ₗ[Localization S] LocalizedModule S M :=
    LocalizedModule.map S M₀.subtype
  have hinj : Function.Injective φ :=
    LocalizedModule.map_injective S M₀.subtype M₀.injective_subtype
  have hsurj : Function.Surjective φ := fun x => by
    induction x using LocalizedModule.induction_on with
    | _ m s =>
      obtain ⟨e, he⟩ := h m
      refine ⟨LocalizedModule.mk ⟨(r ^ e) • f ^ e • m, M₀.smul_mem _ he⟩
        (⟨(f * r) ^ e, e, rfl⟩ * s), ?_⟩
      rw [LocalizedModule.map_mk]
      refine LocalizedModule.mk_eq.2 ⟨1, ?_⟩
      simp only [Submodule.coe_subtype, one_smul, Submonoid.smul_def, Submonoid.coe_mul, smul_smul]
      congr 1
      ring
  have hfin : Module.Finite (Localization S) (LocalizedModule S M) :=
    Module.Finite.of_surjective φ hsurj
  have hfree' : Module.Free (Localization S) (LocalizedModule S M₀) := by
    let A := Localization (Submonoid.powers r)
    have hu : IsUnit (algebraMap R (Localization S) r) :=
      isUnit_of_mul_isUnit_right (x := algebraMap R (Localization S) f) <| by
        rw [← map_mul]
        exact IsLocalization.map_units _ (⟨f * r, 1, pow_one _⟩ : S)
    let : Algebra A (Localization S) := (IsLocalization.Away.lift r hu).toAlgebra
    have : IsScalarTower R A (Localization S) := IsScalarTower.of_algebraMap_eq' <| by
      rw [RingHom.algebraMap_toAlgebra, IsLocalization.Away.lift_comp]
    have hA : Module.Free A (TensorProduct R A M₀) := Module.Free.of_equiv
      (IsLocalizedModule.isBaseChange (Submonoid.powers r) A
        (LocalizedModule.mkLinearMap (Submonoid.powers r) M₀)).equiv.symm
    exact Module.Free.of_equiv
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A (Localization S) (Localization S) M₀
        ≪≫ₗ (IsLocalizedModule.isBaseChange S (Localization S)
          (LocalizedModule.mkLinearMap S M₀)).equiv)
  exact ⟨hfin, Module.Free.of_equiv (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩)⟩

/-- A module with an exhaustive filtration by finitely generated submodules whose high steps are
killed modulo the previous one by one element is free of finite rank after inverting an element. -/
theorem exists_finite_free_localizedModule_of_filtration {F : ℕ → Submodule R M}
    (hmono : Monotone F) (hfg : ∀ p, (F p).FG) (hex : ∀ m, ∃ p, m ∈ F p) {f : R} (hf : f ≠ 0)
    (p₀ : ℕ) (h : ∀ p, p₀ ≤ p → ∀ m ∈ F (p + 1), f • m ∈ F p) :
    ∃ g : R, g ≠ 0 ∧ f ∣ g ∧
      Module.Finite (Localization.Away g) (LocalizedModule.Away g M) ∧
      Module.Free (Localization.Away g) (LocalizedModule.Away g M) := by
  refine exists_finite_free_localizedModule hf (hfg p₀) fun m => ?_
  obtain ⟨p, hp⟩ := hex m
  have key : ∀ j, ∀ m ∈ F (p₀ + j), f ^ j • m ∈ F p₀ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro m hm
      rw [pow_succ, mul_smul]
      exact ih _ (h _ (Nat.le_add_right _ _) m hm)
  exact ⟨p, key p m (hmono (Nat.le_add_left _ _) hp)⟩

end Submodule
