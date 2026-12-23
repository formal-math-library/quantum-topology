import Canon.AlgebraicGeometry.HilbertScheme.Points
import Canon.AlgebraicGeometry.Toric.Basic.Sanity
import Canon.NT.Witnesses.AlgebraicGeometry.Toric.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

universe u v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace MvPolynomial

variable {σ k : Type*} [Field k]

/-- `(𝔸^σ)^{[0]}` is the single point `⊤` (the empty subscheme).
Catalogue: rt-con-hilbert-scheme-points. -/
theorem hilbertSchemePoints_zero : hilbertSchemePoints σ k 0 = {⊤} := by
  ext I
  simp only [hilbertSchemePoints, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_zero]
  rw [rank_zero_iff, Ideal.Quotient.subsingleton_iff]

/-- The ideal `m_x = ker(ev_x)` of a `k`-point is a point of `(𝔸^σ)^{[1]}`.
Catalogue: rt-con-hilbert-scheme-points. -/
theorem ker_aeval_mem_hilbertSchemePoints_one {σ k : Type u} [Field k] (x : σ → k) :
    RingHom.ker (aeval x : MvPolynomial σ k →ₐ[k] k) ∈ hilbertSchemePoints σ k 1 := by
  have hs : Function.Surjective (aeval x : MvPolynomial σ k →ₐ[k] k) :=
    fun c => ⟨C c, by simp⟩
  show Module.rank k _ = _
  rw [(Ideal.quotientKerAlgEquivOfSurjective hs).toLinearEquiv.rank_eq, Module.rank_self,
    Nat.cast_one]

/-- `(𝔸^σ)^{[1]}` is the set of maximal ideals `m_x = ker(ev_x)` of the `k`-points
`x ∈ k^σ`, over any field `k`.
Catalogue: rt-con-hilbert-scheme-points. -/
theorem hilbertSchemePoints_one :
    hilbertSchemePoints σ k 1 =
      Set.range (fun x : σ → k => RingHom.ker (aeval x : MvPolynomial σ k →ₐ[k] k)) := by
  ext I
  constructor
  · intro hI
    change Module.rank k (MvPolynomial σ k ⧸ I) = ((1 : ℕ) : Cardinal) at hI
    rw [Nat.cast_one] at hI
    have hnt : Nontrivial (MvPolynomial σ k ⧸ I) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      rw [rank_subsingleton'] at hI
      exact zero_ne_one hI
    have htop := Subalgebra.bot_eq_top_of_rank_eq_one hI
    have hx : ∀ i, ∃ c : k, algebraMap k _ c = Ideal.Quotient.mk I (X i) := fun i => by
      have : Ideal.Quotient.mk I (X i) ∈ (⊥ : Subalgebra k (MvPolynomial σ k ⧸ I)) :=
        htop ▸ Algebra.mem_top
      exact Algebra.mem_bot.mp this
    choose x hx using hx
    refine ⟨x, ?_⟩
    have hcomp : (Ideal.Quotient.mkₐ k I) =
        (Algebra.ofId k (MvPolynomial σ k ⧸ I)).comp (aeval x) := by
      ext i
      simp [hx i]
    ext p
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    have := congrArg (fun f => f p) hcomp
    simp only [Ideal.Quotient.mkₐ_eq_mk, AlgHom.comp_apply, Algebra.ofId_apply] at this
    change Ideal.Quotient.mk I p = _ at this
    rw [this]
    exact ⟨fun h => by rw [h, map_zero], fun h =>
      (FaithfulSMul.algebraMap_injective k _) (by rw [h, map_zero])⟩
  · rintro ⟨x, rfl⟩
    change Module.rank k (_ ⧸ _) = ((1 : ℕ) : Cardinal)
    have hs : Function.Surjective (aeval x : MvPolynomial σ k →ₐ[k] k) :=
      fun c => ⟨C c, by simp⟩
    have := (Ideal.quotientKerAlgEquivOfSurjective hs).toLinearEquiv.lift_rank_eq
    rw [Module.rank_self, Cardinal.lift_one, Cardinal.lift_eq_one] at this
    rw [this, Nat.cast_one]

variable [IsAlgClosed k]

/-- The Hilbert–Chow multiplicity vanishes off the support: if some `f ∈ I` has `f(x) ≠ 0`,
then `x` does not occur in `Z(I)`.
Catalogue: rt-con-hilbert-chow-morphism. -/
theorem hilbertChowMultiplicity_eq_zero_of_mem {I : Ideal (MvPolynomial σ k)} {x : σ → k}
    {f : MvPolynomial σ k} (hf : f ∈ I) (hx : eval x f ≠ 0) :
    hilbertChowMultiplicity I x = 0 := by
  have : (RingHom.ker (eval x : MvPolynomial σ k →+* k)).IsPrime := RingHom.ker_isPrime _
  have h0 : (0 : MvPolynomial σ k ⧸ I) ∈ Algebra.algebraMapSubmonoid (MvPolynomial σ k ⧸ I)
      (@Ideal.primeCompl _ _ (RingHom.ker (eval x)) (RingHom.ker_isPrime _)) := by
    refine ⟨f, Ideal.mem_primeCompl_iff.mpr fun h => hx (RingHom.mem_ker.mp h), ?_⟩
    rw [Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have := IsLocalization.uniqueOfZeroMem (S := Localization (Algebra.algebraMapSubmonoid
    (MvPolynomial σ k ⧸ I)
      (@Ideal.primeCompl _ _ (RingHom.ker (eval x)) (RingHom.ker_isPrime _)))) h0
  exact Module.finrank_zero_of_subsingleton

/-- The Hilbert–Chow cycle of the empty subscheme (`n = 0`) is the empty cycle.
Catalogue: rt-con-hilbert-chow-morphism. -/
theorem hilbertChowCycle_top : hilbertChowCycle (⊤ : Ideal (MvPolynomial σ k)) = 0 := by
  have h : ∀ x, hilbertChowMultiplicity (⊤ : Ideal (MvPolynomial σ k)) x = 0 := fun x =>
    hilbertChowMultiplicity_eq_zero_of_mem (f := 1) Submodule.mem_top (by simp)
  simp [hilbertChowCycle, h]

/-- The reduced point `m_x = ker(ev_x)` has Hilbert–Chow multiplicity `0` at every `y ≠ x`.
Catalogue: rt-con-hilbert-chow-morphism. -/
theorem hilbertChowMultiplicity_ker_eval_of_ne {x y : σ → k} (hxy : x ≠ y) :
    hilbertChowMultiplicity (RingHom.ker (eval x)) y = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  refine hilbertChowMultiplicity_eq_zero_of_mem (f := X i - C (x i)) ?_ ?_
  · simp [RingHom.mem_ker]
  · simpa [sub_eq_zero] using fun h => hi h.symm

/-- The reduced point `m_x = ker(ev_x)` has Hilbert–Chow multiplicity `1` at `x`.
Catalogue: rt-con-hilbert-chow-morphism. -/
theorem hilbertChowMultiplicity_ker_eval_self (x : σ → k) :
    hilbertChowMultiplicity (RingHom.ker (eval x)) x = 1 := by
  have : (RingHom.ker (eval x : MvPolynomial σ k →+* k)).IsPrime := RingHom.ker_isPrime _
  unfold hilbertChowMultiplicity
  set Q := MvPolynomial σ k ⧸ RingHom.ker (eval x)
  set M := Algebra.algebraMapSubmonoid Q
    (@Ideal.primeCompl _ _ (RingHom.ker (eval x)) (RingHom.ker_isPrime _))
  have hM : M ≤ IsUnit.submonoid Q := by
    rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_primeCompl_iff, RingHom.mem_ker] at hp
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ (C (eval x p)⁻¹), ?_⟩
    rw [Ideal.Quotient.algebraMap_eq, ← map_mul, ← map_one (Ideal.Quotient.mk _),
      Ideal.Quotient.eq, RingHom.mem_ker]
    simp [hp]
  have e := (IsLocalization.atUnits Q M (S := Localization M) hM).restrictScalars k
  rw [← e.toLinearEquiv.finrank_eq]
  have hs : Function.Surjective (aeval x : MvPolynomial σ k →ₐ[k] k) :=
    fun c => ⟨C c, by simp⟩
  have h1 := (Ideal.quotientKerAlgEquivOfSurjective hs).toLinearEquiv.finrank_eq
  have hker : RingHom.ker (aeval x : MvPolynomial σ k →ₐ[k] k) = RingHom.ker (eval x) := by
    ext f
    simp [RingHom.mem_ker]
  rw [Module.finrank_self] at h1
  exact (Ideal.quotientEquivAlgOfEq k hker).toLinearEquiv.finrank_eq.symm.trans h1

/-- The Hilbert–Chow cycle of the reduced point `m_x = ker(ev_x)` is the point `x` itself:
`Z(m_x) = {x}`.
Catalogue: rt-con-hilbert-chow-morphism. -/
theorem hilbertChowCycle_ker_eval (x : σ → k) :
    hilbertChowCycle (RingHom.ker (eval x)) = {x} := by
  unfold hilbertChowCycle
  rw [finsum_eq_single _ x (fun y hy => by
      rw [hilbertChowMultiplicity_ker_eval_of_ne (Ne.symm hy), zero_smul]),
    hilbertChowMultiplicity_ker_eval_self, one_smul]

end MvPolynomial

namespace Nat.Partition

variable {S : Type*}

/-- For `ν = (2)`, a cycle `a + b` of two distinct points is not in the image of `ν̂` (the
closure of the stratum `S_(2)` is the diagonal).
Catalogue: rt-con-normalization-closure-partition-stratum-intersection-complex. -/
theorem stratumNormalization_indiscrete_two_ne {a b : S} (hab : a ≠ b)
    (D : (indiscrete 2).SymProd S) :
    ((indiscrete 2).stratumNormalization S D : Multiset S) ≠ {a, b} := by
  classical
  intro h
  have key : ∀ m ∈ (indiscrete 2).parts, m = 2 := by
    rw [indiscrete_parts two_ne_zero]
    simp
  have hmem : ∀ i : (indiscrete 2).parts.toFinset, (i : ℕ) = 2 := fun i =>
    key _ (Multiset.mem_toFinset.mp i.2)
  have h2 : 2 • ∑ i : (indiscrete 2).parts.toFinset, (D i : Multiset S) = {a, b} := by
    rw [← h, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (congrArg (fun m : ℕ => m • (D i : Multiset S)) (hmem i)).symm
  have hc := congrArg (Multiset.count a) h2
  rw [Multiset.count_nsmul] at hc
  simp [hab] at hc

/-- The closure of every stratum contains the small diagonal: `n · p` is in the image of
`ν̂`.
Catalogue: rt-con-normalization-closure-partition-stratum-intersection-complex. -/
theorem exists_stratumNormalization_eq_replicate {n : ℕ} (ν : n.Partition) (p : S) :
    ∃ D : ν.SymProd S, (ν.stratumNormalization S D : Multiset S) = Multiset.replicate n p := by
  refine ⟨fun i => Sym.replicate _ p,
    Multiset.eq_replicate.mpr ⟨Sym.card_coe, fun b hb => ?_⟩⟩
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hb
  exact Multiset.eq_of_mem_replicate (Multiset.mem_of_mem_nsmul hi)

end Nat.Partition

namespace MvPowerSeries

open Matrix

variable {k : Type*} [Field k]

/-- The trivial group fixes every power series: `k[[x]]^{1} = k[[x]]`.
Catalogue: rt-def-variety-finite-quotient-singularities. -/
theorem linearInvariants_bot (d : ℕ) :
    linearInvariants k (⊥ : Subgroup (GL (Fin d) k)) = ⊤ := by
  refine eq_top_iff.mpr fun f _ => ?_
  simp only [linearInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer, AlgHom.id_apply,
    Subgroup.mem_bot, forall_eq]
  have ha : (fun i : Fin d => ∑ j, ((1 : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) i j •
      (X j : MvPowerSeries (Fin d) k)) = X := by
    funext i
    simp [Matrix.one_apply]
  rw [linearSubst, coe_substAlgHom, ha, subst_self]
  rfl

/-- A smooth formal germ `k[[x_1, …, x_d]]` is a finite quotient singularity (`G = 1`).
Catalogue: rt-def-variety-finite-quotient-singularities. -/
theorem isFiniteQuotientSingularity_mvPowerSeries (d : ℕ) :
    IsFiniteQuotientSingularity k (MvPowerSeries (Fin d) k) :=
  ⟨d, ⊥, inferInstance, ⟨(Subalgebra.topEquiv.symm.trans
    (Subalgebra.equivOfEq _ _ (linearInvariants_bot d).symm))⟩⟩

/-- The `A₁` germ `k[[x, y]]^{±1}` is a finite quotient singularity.
Catalogue: rt-def-variety-finite-quotient-singularities. -/
theorem isFiniteQuotientSingularity_linearInvariants_zpowers_neg_one :
    IsFiniteQuotientSingularity k
      (linearInvariants k (Subgroup.zpowers (-1 : GL (Fin 2) k))) :=
  ⟨2, _,
    (finite_zpowers.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, neg_one_sq⟩)).to_subtype,
    ⟨AlgEquiv.refl⟩⟩

/-- The non-reduced point `k[ε]/(ε²)` is not a finite quotient singularity.
Catalogue: rt-def-variety-finite-quotient-singularities. -/
theorem not_isFiniteQuotientSingularity_dualNumber :
    ¬ IsFiniteQuotientSingularity k (DualNumber k) := by
  rintro ⟨d, G, -, ⟨e⟩⟩
  have h := congrArg (fun y => ((e y : linearInvariants k G) : MvPowerSeries (Fin d) k))
    (DualNumber.eps_mul_eps (R := k))
  simp only [map_mul, map_zero, MulMemClass.coe_mul, ZeroMemClass.coe_zero, mul_self_eq_zero,
    ZeroMemClass.coe_eq_zero, EmbeddingLike.map_eq_zero_iff] at h
  have h' := congrArg TrivSqZeroExt.snd h
  simp at h'

/-- A complete local `k`-algebra whose structure map `k → R` is bijective is a (smooth,
`d = 0`) finite quotient singularity after completion: `R̂ = R ≅ k = k[[]]`.
Catalogue: rt-def-variety-finite-quotient-singularities. -/
theorem isFiniteQuotientSingularity_adicCompletion_of_bijective {R : Type*} [CommRing R]
    [IsLocalRing R] [Algebra k R] (h : Function.Bijective (algebraMap k R)) :
    IsFiniteQuotientSingularity k (AdicCompletion (IsLocalRing.maximalIdeal R) R) := by
  let e₀ : k ≃ₐ[k] R := AlgEquiv.ofBijective (Algebra.ofId k R) h
  have hm : IsLocalRing.maximalIdeal R = ⊥ := by
    refine eq_bot_iff.mpr fun y hy => ?_
    obtain ⟨c, rfl⟩ := e₀.surjective y
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd ((isUnit_iff_ne_zero.mpr hc).map e₀) hy
  have : IsAdicComplete (IsLocalRing.maximalIdeal R) R := hm ▸ inferInstance
  have e₁ : AdicCompletion (IsLocalRing.maximalIdeal R) R ≃ₐ[k] R :=
    ((AdicCompletion.ofAlgEquiv (IsLocalRing.maximalIdeal R)).restrictScalars k).symm
  refine ⟨0, ⊥, inferInstance, ⟨e₁.trans (e₀.symm.trans ?_)⟩⟩
  exact (MvPowerSeries.isEmptyEquiv (Fin 0) k).symm.trans
    (Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq _ _ (linearInvariants_bot 0).symm))

end MvPowerSeries

namespace AlgebraicGeometry

/-- An empty scheme over `Spec k` has finite quotient singularities.
Catalogue: rt-def-variety-finite-quotient-singularities. -/
theorem hasFiniteQuotientSingularities_of_isEmpty (k : Type u) [Field k] [IsAlgClosed k]
    (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom] [IsEmpty X.left] :
    HasFiniteQuotientSingularities k X :=
  fun x => isEmptyElim x

/-- The structure map `k → 𝒪_{Spec k, x}` of the point `Spec k` over itself is bijective.
Catalogue: rt-def-variety-finite-quotient-singularities. -/
theorem stalkAlgebraMap_spec_bijective (k : Type u) [Field k] (x : Spec (CommRingCat.of k)) :
    Function.Bijective (stalkAlgebraMap (Over.mk (𝟙 (Spec (CommRingCat.of k)))) x) := by
  refine ⟨RingHom.injective _, fun t => ?_⟩
  obtain ⟨U, hx, s, rfl⟩ := (Spec (CommRingCat.of k)).presheaf.exists_germ_eq t
  have hU : U = ⊤ := eq_top_iff.mpr fun y _ => by
    rwa [Subsingleton.elim y x]
  subst hU
  refine ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom s, ?_⟩
  simp [stalkAlgebraMap]

/-- The point `Spec k` over itself (`k` algebraically closed) has finite quotient
singularities: its complete local ring is `k = k[[]]`.
Catalogue: rt-def-variety-finite-quotient-singularities. -/
theorem hasFiniteQuotientSingularities_spec (k : Type u) [Field k] [IsAlgClosed k] :
    haveI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 _))
    HasFiniteQuotientSingularities k (Over.mk (𝟙 (Spec (CommRingCat.of k)))) := fun x _ => by
  letI := (stalkAlgebraMap (Over.mk (𝟙 (Spec (CommRingCat.of k)))) x).toAlgebra
  exact MvPowerSeries.isFiniteQuotientSingularity_adicCompletion_of_bijective
    (stalkAlgebraMap_spec_bijective k x)

namespace HilbertSchemePointsSanity

/-- An ideal with `I ^ 2 = ⊥` is adically complete. -/
theorem isAdicComplete_of_sq_eq_bot {R : Type*} [CommRing R] {I : Ideal R} (h : I ^ 2 = ⊥) :
    IsAdicComplete I R := by
  have hn : ∀ n, 2 ≤ n → I ^ n = ⊥ := fun n hn => by
    rw [← Nat.add_sub_cancel' hn, pow_add, h, Ideal.bot_mul]
  refine
    { toIsHausdorff := ⟨fun x hx => ?_⟩
      toIsPrecomplete := ⟨fun f hf => ⟨f 2, fun n => ?_⟩⟩ }
  · simpa [hn 2 le_rfl, SModEq.bot] using hx 2
  · rcases le_total n 2 with h' | h'
    · exact hf h'
    · have := hf h'
      rw [hn 2 le_rfl, Submodule.bot_smul, SModEq.bot] at this
      rw [this]

/-- `k[ε] = k ⊕ kε` is finite over `k`. -/
instance moduleFinite_dualNumber (k : Type u) [Field k] : Module.Finite k (DualNumber k) :=
  inferInstanceAs (Module.Finite k (k × k))

/-- `Spec k[ε] → Spec k` is locally of finite type. -/
instance locallyOfFiniteType_dualNumber (k : Type u) [Field k] :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

end HilbertSchemePointsSanity

open HilbertSchemePointsSanity in
/-- The non-reduced point `Spec k[ε]/(ε²)` over `Spec k` (`k` algebraically closed) does not have
finite quotient singularities: at its closed point `Ô = k[ε]`, which is not `k[[x]]^G`.
Catalogue: rt-def-variety-finite-quotient-singularities. -/
theorem not_hasFiniteQuotientSingularities_dualNumber (k : Type u) [Field k] [IsAlgClosed k] :
    haveI : LocallyOfFiniteType
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))).hom :=
      inferInstanceAs (LocallyOfFiniteType (Spec.map _))
    ¬ HasFiniteQuotientSingularities k
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))) := by
  intro h
  set X := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))
  let x : X.left := IsLocalRing.closedPoint (DualNumber k)
  have hx := h x (IsLocalRing.isClosed_singleton_closedPoint (DualNumber k))
  let := (stalkAlgebraMap X x).toAlgebra
  let ψ : DualNumber k →+* X.left.presheaf.stalk x :=
    (X.left.presheaf.germ ⊤ x trivial).hom.comp (Scheme.ΓSpecIso (.of (DualNumber k))).inv.hom
  have hψ : ψ.comp (algebraMap k (DualNumber k)) = stalkAlgebraMap X x := by
    have := congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k (DualNumber k))))
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at this
    simp only [ψ, stalkAlgebraMap, RingHom.comp_assoc, this]
    rfl
  have hbij : Function.Bijective ψ := by
    let := ψ.toAlgebra
    have : IsLocalization.AtPrime (X.left.presheaf.stalk x) x.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk (DualNumber k) x
    have hM : x.asIdeal.primeCompl ≤ IsUnit.submonoid (DualNumber k) := fun y hy =>
      (IsLocalRing.notMem_maximalIdeal.mp hy : IsUnit y)
    exact (IsLocalization.atUnits (DualNumber k) _ (S := X.left.presheaf.stalk x) hM).bijective
  let e₀ : DualNumber k ≃ₐ[k] X.left.presheaf.stalk x :=
    AlgEquiv.ofBijective { ψ with commutes' := fun c => congrArg (fun f => f c) hψ } hbij
  have hsq : IsLocalRing.maximalIdeal (X.left.presheaf.stalk x) ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    obtain ⟨a, rfl⟩ := e₀.surjective a
    obtain ⟨b, rfl⟩ := e₀.surjective b
    have ha' : a.fst = 0 := by
      by_contra h0
      exact ha ((TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h0)).map e₀)
    have hb' : b.fst = 0 := by
      by_contra h0
      exact hb ((TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h0)).map e₀)
    have hab : a * b = 0 := by
      ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ha', hb']
    rw [Ideal.mem_bot, ← map_mul, hab, map_zero]
  have := isAdicComplete_of_sq_eq_bot hsq
  have e₁ : AdicCompletion (IsLocalRing.maximalIdeal (X.left.presheaf.stalk x))
      (X.left.presheaf.stalk x) ≃ₐ[k] X.left.presheaf.stalk x :=
    ((AdicCompletion.ofAlgEquiv (IsLocalRing.maximalIdeal _)).restrictScalars k).symm
  obtain ⟨d, G, hG, ⟨e⟩⟩ := hx
  exact MvPowerSeries.not_isFiniteQuotientSingularity_dualNumber
    ⟨d, G, hG, ⟨e₀.trans (e₁.symm.trans e)⟩⟩

/-- The identity of a scheme is birational.
Catalogue: rt-def-toric-resolution. -/
theorem Scheme.Hom.isBirational_id (X : Scheme.{u}) : Scheme.Hom.IsBirational (𝟙 X) :=
  ⟨⊤, dense_univ, dense_univ, inferInstance⟩

/-- A map from the empty scheme to a nonempty scheme is not birational.
Catalogue: rt-def-toric-resolution. -/
theorem Scheme.Hom.not_isBirational_of_isEmpty {X Y : Scheme.{u}} [IsEmpty X] [Nonempty Y]
    (f : X ⟶ Y) : ¬ f.IsBirational := by
  rintro ⟨V, hV, -, _⟩
  obtain ⟨y, hy⟩ := hV.nonempty
  exact isEmptyElim ((f ⁻¹ᵁ V).ι (inv (f ∣_ V) ⟨y, hy⟩))

/-- A birational morphism is dominant: its image contains the dense open `V` over which
it is an isomorphism.
Catalogue: rt-def-toric-resolution. -/
theorem Scheme.Hom.IsBirational.dense_range {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : f.IsBirational) : Dense (Set.range f) := by
  obtain ⟨V, hV, -, _⟩ := hf
  refine hV.mono fun y hy => ?_
  obtain ⟨z, rfl⟩ : y ∈ Set.range V.ι := by rwa [Scheme.Opens.range_ι]
  refine ⟨(f ⁻¹ᵁ V).ι (inv (f ∣_ V) z), ?_⟩
  rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply,
    ← Scheme.Hom.comp_apply (inv (f ∣_ V)), IsIso.inv_hom_id]
  rfl

variable {k : Type u} [Field k] [IsAlgClosed k] {N : Type u} [AddCommGroup N]
  [Module.Free ℤ N] [Module.Finite ℤ N]

/-- The identity of a toric variety with finite quotient singularities is a toric resolution.
Catalogue: rt-def-toric-resolution. -/
theorem isToricResolution_id (X : ToricVariety k N)
    (hX : haveI := X.locallyOfFiniteType; HasFiniteQuotientSingularities k X.X) :
    IsToricResolution k X X (𝟙 X.X) := by
  letI := X.action
  exact ⟨inferInstance, Scheme.Hom.isBirational_id X.X.left, inferInstanceAs (IsProper (𝟙 _)), hX⟩

/-- A toric resolution is dominant: its image is dense in the target toric variety.
Catalogue: rt-def-toric-resolution. -/
theorem IsToricResolution.dense_range {X' X : ToricVariety k N} {f : X'.X ⟶ X.X}
    (h : IsToricResolution k X' X f) : Dense (Set.range f.left) :=
  h.2.1.dense_range

/-- The source's notion: between complete toric varieties (the source's are projective) a toric
resolution is an equivariant birational map from a variety with finite quotient singularities.
Catalogue: rt-def-toric-resolution. -/
theorem isToricResolution_iff_of_isProper {X' X : ToricVariety k N} {f : X'.X ⟶ X.X}
    [IsProper X'.X.hom] :
    letI := X'.action
    letI := X.action
    haveI := X'.locallyOfFiniteType
    IsToricResolution k X' X f ↔ IsModHom (splitTorus k N) f ∧ f.left.IsBirational ∧
      HasFiniteQuotientSingularities k X'.X := by
  have := X.isSeparated
  have : IsProper (f.left ≫ X.X.hom) := by rwa [Over.w]
  have : IsProper f.left := IsProper.of_comp f.left X.X.hom
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, this, h.2.2⟩⟩

/-- A dominant open immersion is birational.
Catalogue: rt-def-toric-resolution. -/
theorem Scheme.Hom.isBirational_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (hf : Dense (Set.range f)) : f.IsBirational := by
  refine ⟨f.opensRange, hf, ?_, ?_⟩
  · have : f ⁻¹ᵁ f.opensRange = ⊤ := by simp
    rw [this]
    exact dense_univ
  · refine (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, ⟨fun y => ?_⟩⟩
    obtain ⟨x, hx⟩ := y.2
    exact ⟨⟨x, show f x ∈ f.opensRange from ⟨x, rfl⟩⟩,
      Subtype.ext ((morphismRestrict_base_coe f _ _).trans hx)⟩

namespace HilbertSchemePointsSanity

section Completion

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

/-- The projections `Â → A / J ^ n` of a completion are compatible. -/
theorem factorₐ_evalₐ (J : Ideal A) {m n : ℕ} (h : m ≤ n) (x : AdicCompletion J A) :
    Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h) (AdicCompletion.evalₐ J n x) =
      AdicCompletion.evalₐ J m x := by
  induction x using AdicCompletion.induction_on with
  | _ x =>
    simp only [AdicCompletion.evalₐ_mk]
    refine (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 ?_
    have := (x.property h).symm
    rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this

/-- If `A / J ^ n ≅ S / I ^ n` for all `n`, then `A` and `S` have the same completion. -/
noncomputable def adicCompletionCongr (J : Ideal A) (I : Ideal S)
    (e : ∀ n, (A ⧸ J ^ n) ≃ₐ[A] S ⧸ I ^ n) : AdicCompletion J A ≃ₐ[A] AdicCompletion I S := by
  have he {m n : ℕ} (h : m ≤ n) (x : A ⧸ J ^ n) :
      Ideal.Quotient.factorₐ S (Ideal.pow_le_pow_right h) (e n x) =
        e m (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right h) x) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (congrArg _ ((e n).commutes a)).trans ((e m).commutes a).symm
  refine AlgEquiv.ofAlgHom
    (AdicCompletion.liftAlgHom I (fun n => (e n).toAlgHom.comp (AdicCompletion.evalₐ J n))
      fun {m n} h => AlgHom.ext fun x => ?_)
    (AdicCompletion.liftAlgHom J
      (fun n => (e n).symm.toAlgHom.comp ((AdicCompletion.evalₐ I n).restrictScalars A))
      fun {m n} h => AlgHom.ext fun x => ?_) (AlgHom.ext fun x => ?_) (AlgHom.ext fun x => ?_)
  · exact (he h _).trans (congrArg (e m) (factorₐ_evalₐ J h x))
  · refine (e m).injective ((he h _).symm.trans ?_)
    change Ideal.Quotient.factorₐ S _ (e n ((e n).symm (AdicCompletion.evalₐ I n x))) =
      e m ((e m).symm (AdicCompletion.evalₐ I m x))
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, factorₐ_evalₐ I h x]
  · exact AdicCompletion.ext_evalₐ fun n => by simp
  · exact AdicCompletion.ext_evalₐ fun n => by simp

/-- The ideal `(x_1, …, x_d)` of `k[x_1, …, x_d]` is maximal. -/
theorem isMaximal_idealOfVars (k : Type*) [Field k] (d : ℕ) :
    (MvPolynomial.idealOfVars (Fin d) k).IsMaximal := by
  let ev : MvPolynomial (Fin d) k →ₐ[k] k := MvPolynomial.aeval fun _ => 0
  have hs : Function.Surjective ev := fun c => ⟨MvPolynomial.C c, by simp [ev]⟩
  have key (p : MvPolynomial (Fin d) k) :
      p - MvPolynomial.C (ev p) ∈ MvPolynomial.idealOfVars (Fin d) k := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [ev]
    | add p q hp hq =>
      have := add_mem hp hq
      rwa [sub_add_sub_comm, ← MvPolynomial.C_add, ← map_add] at this
    | mul_X p i _ =>
      simpa [ev] using Ideal.mul_mem_left (MvPolynomial.idealOfVars (Fin d) k) p
        (Ideal.subset_span (Set.mem_range_self i))
  have h : MvPolynomial.idealOfVars (Fin d) k = RingHom.ker ev := by
    refine le_antisymm (Ideal.span_le.2 ?_) fun p hp => ?_
    · rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker, ev]
    · simpa [(RingHom.mem_ker).1 hp] using key p
  rw [h]
  exact RingHom.ker_isMaximal_of_surjective _ hs

/-- The local ring of `𝔸^d` at the origin has the completion `k[[x_1, …, x_d]]`. -/
theorem isFiniteQuotientSingularity_of_isLocalization (k : Type*) [Field k] (d : ℕ)
    (S : Type*) [CommRing S] [IsLocalRing S] [Algebra k S]
    [Algebra (MvPolynomial (Fin d) k) S] [IsScalarTower k (MvPolynomial (Fin d) k) S]
    [(MvPolynomial.idealOfVars (Fin d) k).IsMaximal]
    [IsLocalization.AtPrime S (MvPolynomial.idealOfVars (Fin d) k)] :
    IsFiniteQuotientSingularity k (AdicCompletion (IsLocalRing.maximalIdeal S) S) := by
  have : IsScalarTower k (MvPolynomial (Fin d) k)
      (AdicCompletion (IsLocalRing.maximalIdeal S) S) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply,
      IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d) k) S]
  have e := ((MvPowerSeries.toAdicCompletionAlgEquiv (Fin d) k).trans
    (adicCompletionCongr _ _ (IsLocalization.AtPrime.equivQuotMaximalIdealPow
      (MvPolynomial.idealOfVars (Fin d) k) S))).restrictScalars k
  obtain ⟨d', G, hG, ⟨e'⟩⟩ := MvPowerSeries.isFiniteQuotientSingularity_mvPowerSeries (k := k) d
  exact ⟨d', G, hG, ⟨e.symm.trans e'⟩⟩

end Completion

end HilbertSchemePointsSanity

section DenseTorus

open HilbertSchemePointsSanity ToricSanity PointedCone
open MonoidalCategory NT.Witnesses.AlgebraicGeometry.Toric.Basic

variable (k : Type) [Field k]

/-- The torus `𝔾_m` over an algebraically closed field has finite quotient singularities: it is
smooth, with the complete local rings `k[[x]]` at its closed points.
Catalogue: rt-def-variety-finite-quotient-singularities. -/
theorem hasFiniteQuotientSingularities_gmToricVariety [IsAlgClosed k] :
    haveI := (gmToricVariety k).locallyOfFiniteType
    HasFiniteQuotientSingularities k (gmToricVariety k).X := fun x hx => by
  let := (stalkAlgebraMap (gmToricVariety k).X x).toAlgebra
  let A := MvPolynomial (Fin 1) k
  let R := AddMonoidAlgebra k (Module.Dual ℤ ℤ)
  let p : PrimeSpectrum R := x
  let S := (gmToricVariety k).X.left.presheaf.stalk x
  -- `S` is the localisation of `R = k[T, T⁻¹]` at a maximal ideal `p`
  let ψ : R →+* S := ((gmToricVariety k).X.left.presheaf.germ ⊤ x trivial).hom.comp
    (Scheme.ΓSpecIso (.of R)).inv.hom
  have hψ : ψ.comp (algebraMap k R) = stalkAlgebraMap (gmToricVariety k).X x := by
    have := congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k R)))
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at this
    exact congrArg (((gmToricVariety k).X.left.presheaf.germ ⊤ x trivial).hom.comp ·) this
  let : Algebra R S := ψ.toAlgebra
  have : IsLocalization.AtPrime S p.asIdeal := StructureSheaf.IsLocalization.to_stalk R p
  have hkR : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq' hψ.symm
  have hmax : p.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).1 hx
  -- the coordinate `a` of the point
  let := Ideal.Quotient.field p.asIdeal
  have : Algebra.FiniteType k R := AddMonoidAlgebra.finiteType_of_fg k _
  have : Module.Finite k (R ⧸ p.asIdeal) := finite_of_finite_type_of_isJacobsonRing _ _
  obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := R ⧸ p.asIdeal)).2 (Ideal.Quotient.mk _ (AddMonoidAlgebra.single LinearMap.id 1))
  -- `R` is the localisation of `A = k[x]` at `x + a = T`
  let φ : AddMonoidAlgebra k (dualSemigroup ray) →+* R :=
    AddMonoidAlgebra.mapDomainRingHom k (dualSemigroup ray).subtype
  let h : AddMonoidAlgebra k (dualSemigroup ray) ≃+* A :=
    ((rayChartRingEquiv k).trans (Polynomial.algEquivAevalXAddC a).toRingEquiv).trans
      (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toRingEquiv
  let : Algebra (AddMonoidAlgebra k (dualSemigroup ray)) R := φ.toAlgebra
  have := isLocalization_rayChart k
  have := IsLocalization.isLocalization_of_base_ringEquiv
    (Submonoid.powers (AddMonoidAlgebra.single rayGen (1 : k))) R h
  let : Algebra A R := (φ.comp h.symm.toRingHom).toAlgebra
  have hφ (m : dualSemigroup ray) (c : k) : φ (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single (m : Module.Dual ℤ ℤ) c := AddMonoidAlgebra.mapDomain_single
  have hC (c : k) : algebraMap A R (MvPolynomial.C c) = algebraMap k R c := by
    have : h (AddMonoidAlgebra.single 0 c) = MvPolynomial.C c := by simp [h, rayChartRingEquiv, A]
    rw [← this]
    change φ (h.symm (h _)) = _
    rw [RingEquiv.symm_apply_apply, hφ]
    rfl
  have hX : algebraMap A R (MvPolynomial.X 0) =
      AddMonoidAlgebra.single LinearMap.id 1 - algebraMap k R a := by
    have : h (AddMonoidAlgebra.single rayGen 1) = MvPolynomial.X 0 + MvPolynomial.C a := by
      have : dualSemigroupRayEquiv rayGen = 1 := rfl
      simp [h, rayChartRingEquiv, this, A]
    rw [eq_sub_iff_add_eq, ← hC, ← map_add, ← this]
    change φ (h.symm (h _)) = _
    rw [RingEquiv.symm_apply_apply, hφ]
    rfl
  -- so `S` is the localisation of `A` at `(x)`
  let : Algebra A S := ((algebraMap R S).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k A S := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k R S, ← hC]
    rfl
  have hcomap := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (Submonoid.map h (Submonoid.powers (AddMonoidAlgebra.single rayGen (1 : k)))) S p.asIdeal
  have := isMaximal_idealOfVars k 1
  have hp : p.asIdeal.comap (algebraMap A R) = MvPolynomial.idealOfVars (Fin 1) k := by
    refine (this.eq_of_le (Ideal.IsPrime.ne_top inferInstance) (Ideal.span_le.2 ?_)).symm
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, Subsingleton.elim i 0, hX,
      ← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← ha]
    exact sub_self _
  have : IsLocalization.AtPrime S (MvPolynomial.idealOfVars (Fin 1) k) := by
    convert hcomap
    exact hp.symm
  exact isFiniteQuotientSingularity_of_isLocalization k 1 S

/-- The inclusion `𝔾_m → 𝔸¹` of the dense torus.
Catalogue: rt-def-toric-resolution. -/
noncomputable def gmToAffineLine : (gmToricVariety k).X ⟶ (affineLineToricVariety k).X :=
  affineLineFan.torusHom k rayCone

/-- The inclusion `𝔾_m → 𝔸¹` is an open immersion.
Catalogue: rt-def-toric-resolution. -/
theorem isOpenImmersion_gmToAffineLine : IsOpenImmersion (gmToAffineLine k).left := by
  have h : (gmToAffineLine k).left = Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k (dualSemigroup ray).subtype)) := rfl
  let := (AddMonoidAlgebra.mapDomainRingHom k (dualSemigroup ray).subtype).toAlgebra
  have := isLocalization_rayChart k
  have := IsOpenImmersion.of_isLocalization (AddMonoidAlgebra.single rayGen (1 : k))
    (S := AddMonoidAlgebra k (Module.Dual ℤ ℤ))
  rw [RingHom.algebraMap_toAlgebra] at this
  rw [h]
  exact this

/-- `𝔾_m` is dense in `𝔸¹`.
Catalogue: rt-def-toric-resolution. -/
theorem dense_range_gmToAffineLine : Dense (Set.range (gmToAffineLine k).left) := by
  have := isOpenImmersion_gmToAffineLine k
  have : IrreducibleSpace (PrimeSpectrum (AddMonoidAlgebra k (dualSemigroup ray))) :=
    inferInstance
  have : Nonempty (gmToricVariety k).X.left :=
    inferInstanceAs (Nonempty (PrimeSpectrum (AddMonoidAlgebra k (Module.Dual ℤ ℤ))))
  exact IsOpen.dense (X := PrimeSpectrum (AddMonoidAlgebra k (dualSemigroup ray)))
    (gmToAffineLine k).left.isOpenEmbedding.isOpen_range (Set.range_nonempty _)

/-- The inclusion `𝔾_m → 𝔸¹` is not proper: its image is dense and misses the origin.
Catalogue: rt-def-toric-resolution. -/
theorem not_isProper_gmToAffineLine : ¬ IsProper (gmToAffineLine k).left := fun _ => by
  have hu : Set.range (gmToAffineLine k).left = Set.univ :=
    (gmToAffineLine k).left.isClosedMap.isClosed_range.closure_eq.symm.trans
      (dense_range_gmToAffineLine k).closure_eq
  obtain ⟨q, hq⟩ : (origin k : (affineLineToricVariety k).X.left) ∈
    Set.range (gmToAffineLine k).left := hu ▸ Set.mem_univ _
  let q' : PrimeSpectrum (AddMonoidAlgebra k (Module.Dual ℤ ℤ)) := q
  have h : PrimeSpectrum.comap
      (AddMonoidAlgebra.mapDomainRingHom k (dualSemigroup ray).subtype) q' = origin k := hq
  have hmem : AddMonoidAlgebra.single rayGen (1 : k) ∈ (origin k).asIdeal :=
    (RingHom.mem_ker).2 ((evalOrigin_single k rayGen 1).trans (if_neg one_ne_zero))
  have hT : AddMonoidAlgebra.single LinearMap.id (1 : k) ∈ q'.asIdeal := by
    rw [← h] at hmem
    exact (AddMonoidAlgebra.mapDomain_single (f := (dualSemigroup ray).subtype) (a := rayGen)
      (r := (1 : k))) ▸ (show AddMonoidAlgebra.mapDomain _ _ ∈ q'.asIdeal from hmem)
  refine q'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hT ?_)
  exact IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-LinearMap.id) 1) (by
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def])

/-- The inclusion `𝔾_m → 𝔸¹` is `𝔾_m`-equivariant.
Catalogue: rt-def-toric-resolution. -/
theorem isModHom_gmToAffineLine :
    letI := (gmToricVariety k).action
    letI := (affineLineToricVariety k).action
    IsModHom (splitTorus k ℤ) (gmToAffineLine k) := by
  let := (gmToricVariety k).action
  let := (affineLineToricVariety k).action
  refine ⟨?_⟩
  change MonObj.mul ≫ affineLineFan.torusHom k rayCone = _ ◁ affineLineFan.torusHom k rayCone ≫
    affineLineFan.torusHom k rayCone ▷ _ ≫ MonObj.mul
  rw [IsMonHom.mul_hom, tensorHom_def', Category.assoc]

/-- The inclusion `𝔾_m → 𝔸¹` of the dense torus is equivariant and birational, and `𝔾_m` is smooth,
but it is no toric resolution, since it is not proper.
Catalogue: rt-def-toric-resolution. -/
theorem not_isToricResolution_gmToAffineLine [IsAlgClosed k] :
    letI := (gmToricVariety k).action
    letI := (affineLineToricVariety k).action
    haveI := (gmToricVariety k).locallyOfFiniteType
    (IsModHom (splitTorus k ℤ) (gmToAffineLine k) ∧ (gmToAffineLine k).left.IsBirational ∧
      HasFiniteQuotientSingularities k (gmToricVariety k).X) ∧
    ¬ IsToricResolution k (gmToricVariety k) (affineLineToricVariety k) (gmToAffineLine k) := by
  have := isOpenImmersion_gmToAffineLine k
  exact ⟨⟨isModHom_gmToAffineLine k,
    Scheme.Hom.isBirational_of_isOpenImmersion _ (dense_range_gmToAffineLine k),
    hasFiniteQuotientSingularities_gmToricVariety k⟩,
    fun h => not_isProper_gmToAffineLine k h.2.2.1⟩

end DenseTorus

namespace HilbertSchemePointsSanity

noncomputable section

/-- The fold map `B ⨿ B ⟶ B`. -/
abbrev codiag (B : Scheme.{u}) : B ⨿ B ⟶ B := coprod.desc (𝟙 B) (𝟙 B)

lemma isClosedImmersion_inr (B : Scheme.{u}) : IsClosedImmersion (coprod.inr : B ⟶ B ⨿ B) := by
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  rw [← (isCompl_range_inl_inr B B).compl_eq]
  exact (coprod.inl : B ⟶ B ⨿ B).isOpenEmbedding.isOpen_range.isClosed_compl

lemma bijective_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] : Function.Bijective f :=
  ⟨f.isOpenEmbedding.injective, f.surjective⟩

lemma range_comp_of_isIso {X Y Z : Scheme.{u}} (e : X ⟶ Y) [IsIso e] (f : Y ⟶ Z) :
    Set.range (e ≫ f) = Set.range f := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, (bijective_of_isIso e).2.range_eq,
    Set.image_univ]

lemma range_mk_arrow {Y Z : Scheme.{u}} (h : Y ⟶ Z) [Mono h] :
    Set.range (Subobject.mk h).arrow = Set.range h := by
  rw [← Subobject.underlyingIso_hom_comp_eq_mk, range_comp_of_isIso]

/-- Two open immersions with the same range are the same subobject. -/
lemma mk_eq_mk_of_range {A C P : Scheme.{u}} (a : A ⟶ P) (b : C ⟶ P) [IsOpenImmersion a]
    [IsOpenImmersion b] (h : Set.range a = Set.range b) : Subobject.mk a = Subobject.mk b :=
  Subobject.mk_eq_mk_of_comm a b (IsOpenImmersion.isoOfRangeEq a b h)
    (IsOpenImmersion.isoOfRangeEq_hom_fac a b h)

lemma range_of_fac_isIso {A P S : Scheme.{u}} (a : A ⟶ P) (π : P ⟶ S) [IsIso π] :
    Set.range a = π ⁻¹' Set.range (a ≫ π) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (bijective_of_isIso π).1 hx⟩

variable {X B : Scheme.{u}} (p : X ⟶ B) [IsIso p]

/-- The universal family of the Hilbert scheme of points of `X ≅ B`: the second summand
`B ↪ (B ⨿ B) ×_B X`. -/
noncomputable def pointFamilyι : B ⟶ pullback (codiag B) p :=
  pullback.lift coprod.inr (inv p) (by rw [IsIso.inv_hom_id]; exact coprod.inr_desc _ _)

@[reassoc (attr := simp)]
lemma pointFamilyι_fst : pointFamilyι p ≫ pullback.fst _ _ = coprod.inr :=
  pullback.lift_fst _ _ _

instance : Mono (pointFamilyι p) := mono_of_mono_fac (pointFamilyι_fst p)

lemma pointFamilyι_eq : pointFamilyι p = coprod.inr ≫ inv (pullback.fst (codiag B) p) := by
  rw [IsIso.eq_comp_inv, pointFamilyι_fst]

instance : IsOpenImmersion (pointFamilyι p) := by
  rw [pointFamilyι_eq]; infer_instance

lemma mk_arrow_fst : (Subobject.mk (pointFamilyι p)).arrow ≫ pullback.fst (codiag B) p =
    (Subobject.underlyingIso (pointFamilyι p)).hom ≫ coprod.inr := by
  simp [← Subobject.underlyingIso_hom_comp_eq_mk]

lemma inr_codiag (B : Scheme.{u}) : (coprod.inr : B ⟶ B ⨿ B) ≫ codiag B = 𝟙 B :=
  coprod.inr_desc _ _

lemma inl_codiag (B : Scheme.{u}) : (coprod.inl : B ⟶ B ⨿ B) ≫ codiag B = 𝟙 B :=
  coprod.inl_desc _ _

lemma eq_of_range_inl {T : Scheme.{u}} (v : T ⟶ B ⨿ B)
    (hv : Set.range v ⊆ Set.range (coprod.inl : B ⟶ B ⨿ B)) :
    v = (v ≫ codiag B) ≫ coprod.inl := by
  have h := IsOpenImmersion.lift_fac coprod.inl v hv
  calc v = IsOpenImmersion.lift coprod.inl v hv ≫ coprod.inl := h.symm
    _ = ((IsOpenImmersion.lift coprod.inl v hv ≫ coprod.inl) ≫ codiag B) ≫ coprod.inl := by
      rw [Category.assoc (IsOpenImmersion.lift _ _ _), inl_codiag, Category.comp_id]
    _ = (v ≫ codiag B) ≫ coprod.inl := by rw [h]

lemma eq_of_range_inr {T : Scheme.{u}} (v : T ⟶ B ⨿ B)
    (hv : Set.range v ⊆ Set.range (coprod.inr : B ⟶ B ⨿ B)) :
    v = (v ≫ codiag B) ≫ coprod.inr := by
  have h := IsOpenImmersion.lift_fac coprod.inr v hv
  calc v = IsOpenImmersion.lift coprod.inr v hv ≫ coprod.inr := h.symm
    _ = ((IsOpenImmersion.lift coprod.inr v hv ≫ coprod.inr) ≫ codiag B) ≫ coprod.inr := by
      rw [Category.assoc (IsOpenImmersion.lift _ _ _), inr_codiag, Category.comp_id]
    _ = (v ≫ codiag B) ≫ coprod.inr := by rw [h]

/-- The range of the pulled-back universal family along `f × 𝟙`: the preimage of the
second summand. -/
lemma range_pullback_family {S : Scheme.{u}} (s : S ⟶ B) (f : S ⟶ B ⨿ B) (h₁ h₂) :
    Set.range ((Subobject.pullback (pullback.map s p (codiag B) p f (𝟙 X) (𝟙 B) h₁ h₂)).obj
      (Subobject.mk (pointFamilyι p))).arrow =
      pullback.fst s p ⁻¹' (f ⁻¹' Set.range (coprod.inr : B ⟶ B ⨿ B)) := by
  rw [Subobject.pullback_obj, range_mk_arrow, Scheme.Pullback.range_snd, range_mk_arrow,
    range_of_fac_isIso (pointFamilyι p) (pullback.fst (codiag B) p), pointFamilyι_fst]
  ext x
  simp only [Set.mem_preimage]
  rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]

lemma isFiniteSubschemeFamily_point :
    IsFiniteSubschemeFamily p (codiag B) (Subobject.mk (pointFamilyι p)) := by
  have : IsClosedImmersion (coprod.inr : B ⟶ B ⨿ B) := isClosedImmersion_inr B
  have ha : (Subobject.mk (pointFamilyι p)).arrow =
      (Subobject.underlyingIso (pointFamilyι p)).hom ≫ coprod.inr ≫
        inv (pullback.fst (codiag B) p) := by
    rw [← pointFamilyι_eq, Subobject.underlyingIso_hom_comp_eq_mk]
  rw [IsFiniteSubschemeFamily, mk_arrow_fst, ha]
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The classifying map `S ⟶ B ⨿ B` of a family of finite subschemes `Z ↪ S ×_B X ≅ S`:
`Z` is open and closed in `S`, mapped to the second summand, its complement to the first. -/
lemma existsUnique_point (S : Scheme.{u}) [IsAffine S] (s : S ⟶ B)
    (Z : Subobject (pullback s p)) (hZ : IsFiniteSubschemeFamily p s Z) :
    ∃! f : {f : S ⟶ B ⨿ B // f ≫ codiag B = s},
      (Subobject.pullback (pullback.map s p (codiag B) p f.1 (𝟙 X) (𝟙 B)
        (by simp only [Category.comp_id, f.2])
        (by simp only [Category.comp_id, Category.id_comp]))).obj
          (Subobject.mk (pointFamilyι p)) = Z := by
  obtain ⟨hci, -, hfl, hfp⟩ := hZ
  set g := Z.arrow ≫ pullback.fst s p with hg
  have : Mono g := mono_comp _ _
  have : IsOpenImmersion g := .of_flat_of_mono g
  have : IsClosedImmersion g := inferInstance
  have : IsOpenImmersion Z.arrow := by
    have : Z.arrow = g ≫ inv (pullback.fst s p) := by simp [hg]
    rw [this]; infer_instance
  let V : S.Opens := ⟨(Set.range g)ᶜ, g.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hVg : ∀ x, x ∈ V ↔ x ∉ Set.range g := fun x => Iff.rfl
  have hcompl : IsCompl V.ι.opensRange g.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    constructor
    · rw [disjoint_iff]
      ext x
      simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
        Scheme.Hom.coe_opensRange, TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false,
        iff_false, not_and]
      exact fun h h' => (hVg x).mp h h'
    · rw [codisjoint_iff]
      ext x
      simp only [TopologicalSpace.Opens.coe_sup, Set.mem_union, SetLike.mem_coe,
        Scheme.Hom.coe_opensRange, TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
      by_cases h : x ∈ Set.range g
      · exact Or.inr h
      · exact Or.inl ((hVg x).mpr h)
  let hc := (nonempty_isColimit_binaryCofanMk_of_isCompl V.ι g hcompl).some
  let f : S ⟶ B ⨿ B := hc.desc (BinaryCofan.mk (V.ι ≫ s ≫ coprod.inl) (g ≫ s ≫ coprod.inr))
  have hfV : V.ι ≫ f = V.ι ≫ s ≫ coprod.inl := hc.fac _ ⟨WalkingPair.left⟩
  have hfg : g ≫ f = g ≫ s ≫ coprod.inr := hc.fac _ ⟨WalkingPair.right⟩
  have hfs : f ≫ codiag B = s := by
    refine BinaryCofan.IsColimit.hom_ext hc ?_ ?_
    · change V.ι ≫ f ≫ codiag B = V.ι ≫ s
      rw [← Category.assoc, hfV]
      simp [inl_codiag]
    · change g ≫ f ≫ codiag B = g ≫ s
      rw [← Category.assoc, hfg]
      simp [inr_codiag]
  have hrange : f ⁻¹' Set.range (coprod.inr : B ⟶ B ⨿ B) = Set.range g := by
    ext x
    simp only [Set.mem_preimage]
    by_cases hx : x ∈ Set.range g
    · obtain ⟨z, rfl⟩ := hx
      refine iff_of_true ⟨s (g z), ?_⟩ ⟨z, rfl⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hfg]
    · refine iff_of_false ?_ hx
      rintro ⟨b, hb⟩
      have hxV : x ∈ V := (hVg x).mpr hx
      have : f x = (coprod.inl : B ⟶ B ⨿ B) (s x) := by
        calc f x = (V.ι ≫ f) ⟨x, hxV⟩ := rfl
          _ = (V.ι ≫ s ≫ coprod.inl) ⟨x, hxV⟩ := by rw [hfV]
          _ = (coprod.inl : B ⟶ B ⨿ B) (s x) := rfl
      exact inl_ne_inr B B _ _ (this.symm.trans hb.symm)
  have hZrange : Set.range Z.arrow = pullback.fst s p ⁻¹' Set.range g :=
    range_of_fac_isIso Z.arrow _
  have : IsOpenImmersion (Subobject.mk (pointFamilyι p)).arrow := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk]; infer_instance
  have key : ∀ (f' : S ⟶ B ⨿ B) (h₁ h₂), (Subobject.pullback (pullback.map s p (codiag B) p f'
      (𝟙 X) (𝟙 B) h₁ h₂)).obj (Subobject.mk (pointFamilyι p)) = Z ↔
        f' ⁻¹' Set.range (coprod.inr : B ⟶ B ⨿ B) = Set.range g := by
    intro f' h₁ h₂
    have e := range_pullback_family p s f' h₁ h₂
    constructor
    · intro h
      rw [h, hZrange] at e
      exact (Set.preimage_injective.mpr (bijective_of_isIso (pullback.fst s p)).2 e).symm
    · intro h
      rw [Subobject.pullback_obj, range_mk_arrow] at e
      rw [← Subobject.mk_arrow Z, Subobject.pullback_obj]
      apply mk_eq_mk_of_range
      rw [e, hZrange, h]
  refine ⟨⟨f, hfs⟩, (key f _ _).mpr hrange, ?_⟩
  rintro ⟨f', hf'⟩ hpull
  have hr' := (key f' _ _).mp hpull
  apply Subtype.ext
  refine BinaryCofan.IsColimit.hom_ext hc ?_ ?_
  · change V.ι ≫ f' = V.ι ≫ f
    rw [hfV, eq_of_range_inl (V.ι ≫ f') ?_, Category.assoc, Category.assoc, reassoc_of% hf']
    rintro _ ⟨y, rfl⟩
    have hy : V.ι y ∉ Set.range g := y.2
    have hn : f' (V.ι y) ∉ Set.range (coprod.inr : B ⟶ B ⨿ B) := fun h =>
      hy (hr' ▸ (show V.ι y ∈ f' ⁻¹' Set.range (coprod.inr : B ⟶ B ⨿ B) from h))
    rw [← (isCompl_range_inl_inr B B).compl_eq, Set.mem_compl_iff, not_not] at hn
    rw [Scheme.Hom.comp_apply]
    exact hn
  · change g ≫ f' = g ≫ f
    rw [hfg, eq_of_range_inr (g ≫ f') ?_, Category.assoc, Category.assoc, reassoc_of% hf']
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    have : g z ∈ f' ⁻¹' Set.range (coprod.inr : B ⟶ B ⨿ B) := hr' ▸ ⟨z, rfl⟩
    exact this

/-- The Hilbert scheme of points of a scheme `X ≅ B` over `B` (the Hilbert scheme of a point):
`Σ = B ⨿ B`, the first summand classifying the empty subscheme, the second the whole of `X`. -/
noncomputable def pointHilb : HilbertSchemeOfPoints p where
  carrier := B ⨿ B
  toBase := codiag B
  family := Subobject.mk (pointFamilyι p)
  isFiniteSubschemeFamily_family := isFiniteSubschemeFamily_point p
  existsUnique_classifying := existsUnique_point p

/-- `Γ(Y)` is one-dimensional over a residue field `K = κ(z)` when `Y ≅ Spec K`. -/
lemma finrank_appTop_of_isIso {Z : Scheme.{u}} (z : Z) {Y : Scheme.{u}}
    (φ : Y ⟶ Spec (Z.residueField z)) [IsIso φ] :
    letI := (φ.appTop.hom.comp (Scheme.ΓSpecIso (Z.residueField z)).inv.hom).toAlgebra
    Module.finrank (Z.residueField z) Γ(Y, ⊤) = 1 := by
  let := (φ.appTop.hom.comp (Scheme.ΓSpecIso (Z.residueField z)).inv.hom).toAlgebra
  have : IsIso φ.appTop := inferInstanceAs (IsIso (φ.app ⊤))
  have hb : Function.Bijective (algebraMap (Z.residueField z) Γ(Y, ⊤)) :=
    (ConcreteCategory.bijective_of_isIso φ.appTop).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (Z.residueField z)).inv)
  rw [← (AlgEquiv.ofBijective (Algebra.ofId (Z.residueField z) Γ(Y, ⊤))
    hb).toLinearEquiv.finrank_eq, Module.finrank_self]

/-- `Γ(∅) = 0` has dimension `0` over a residue field. -/
lemma finrank_appTop_of_isEmpty {Z : Scheme.{u}} (z : Z) {Y : Scheme.{u}} [IsEmpty Y]
    (φ : Y ⟶ Spec (Z.residueField z)) :
    letI := (φ.appTop.hom.comp (Scheme.ΓSpecIso (Z.residueField z)).inv.hom).toAlgebra
    Module.finrank (Z.residueField z) Γ(Y, ⊤) = 0 := by
  let := (φ.appTop.hom.comp (Scheme.ΓSpecIso (Z.residueField z)).inv.hom).toAlgebra
  exact Module.finrank_zero_of_subsingleton

/-- The map `𝒟 → Σ` of the universal family of `pointHilb p`: the second summand. -/
lemma pointHilb_family_fst : (pointHilb p).family.arrow ≫ pullback.fst (pointHilb p).toBase p =
    (Subobject.underlyingIso (pointFamilyι p)).hom ≫ coprod.inr :=
  mk_arrow_fst p

end

end HilbertSchemePointsSanity

namespace HilbertSchemeOfPoints

open HilbertSchemePointsSanity

variable {X B : Scheme.{u}} (p : X ⟶ B) [IsIso p]

/-- In the Hilbert scheme of points `B ⨿ B` of `X ≅ B` over `B`, the universal family has
fibres of length `1` over the second summand (which classifies the whole of `X`).
Catalogue: rt-con-hilbert-scheme-points. -/
theorem fiberLength_pointHilb_inr (b : B) :
    (pointHilb p).fiberLength ((coprod.inr : B ⟶ B ⨿ B) b) = 1 := by
  set q := (pointHilb p).family.arrow ≫ pullback.fst (pointHilb p).toBase p with hq
  have : IsOpenImmersion q := by
    rw [hq, pointHilb_family_fst]
    exact (inferInstance : IsOpenImmersion
      ((Subobject.underlyingIso (pointFamilyι p)).hom ≫ (coprod.inr : B ⟶ B ⨿ B)))
  have hr : Set.range q = Set.range (coprod.inr : B ⟶ B ⨿ B) := by
    rw [hq, pointHilb_family_fst]
    exact range_comp_of_isIso (Subobject.underlyingIso (pointFamilyι p)).hom
      (coprod.inr : B ⟶ B ⨿ B)
  obtain ⟨x, hx⟩ : (coprod.inr : B ⟶ B ⨿ B) b ∈ Set.range q := hr ▸ ⟨b, rfl⟩
  have : IsIso (q.fiberToSpecResidueField (q x)) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstanceAs (IsOpenImmersion (pullback.snd _ _)),
      ⟨fun z => ⟨q.asFiber x, Subsingleton.elim _ _⟩⟩⟩
  rw [← hx]
  exact finrank_appTop_of_isIso _ (q.fiberToSpecResidueField (q x))

/-- In the Hilbert scheme of points `B ⨿ B` of `X ≅ B` over `B`, the universal family has
fibres of length `0` off the second summand (over the empty subscheme).
Catalogue: rt-con-hilbert-scheme-points. -/
theorem fiberLength_pointHilb_of_not_mem (y : (pointHilb p).carrier)
    (hy : ∀ b, (coprod.inr : B ⟶ B ⨿ B) b ≠ y) : (pointHilb p).fiberLength y = 0 := by
  set q := (pointHilb p).family.arrow ≫ pullback.fst (pointHilb p).toBase p with hq
  have hr : Set.range q = Set.range (coprod.inr : B ⟶ B ⨿ B) := by
    rw [hq, pointHilb_family_fst]
    exact range_comp_of_isIso (Subobject.underlyingIso (pointFamilyι p)).hom
      (coprod.inr : B ⟶ B ⨿ B)
  have : IsEmpty (q.fiber y) := ⟨fun z => by
    obtain ⟨b, hb⟩ : y ∈ Set.range (coprod.inr : B ⟶ B ⨿ B) := hr ▸ ⟨q.fiberι y z, by
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.fiber_fac]
      simp⟩
    exact hy b hb⟩
  exact finrank_appTop_of_isEmpty _ (q.fiberToSpecResidueField y)

end HilbertSchemeOfPoints

end AlgebraicGeometry

namespace CategoryTheory.Triangulated.FourFunctorFormalism

variable {C : Type u₁} [Category.{v₁} C] [HasTerminal C] {D : C → Type u₂}
  [∀ X, Category.{v₂} (D X)] [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)]
  [∀ X, HasShift (D X) ℤ] [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive]
  [∀ X, Pretriangulated (D X)] {F : FourFunctorFormalism C D} {Λ : D (⊤_ C)} {Ñ N : C}
  {p : Ñ ⟶ N} {d : ℤ} {W : Type*} [Group W] [Linear ℚ (D N)]

/-- For the identity of the point, the Springer sheaf is the shifted coefficient object:
`𝟙_* Λ_pt[d] ≅ Λ[d]`.
Catalogue: rt-con-springer-correspondence. -/
theorem springerSheaf_id_terminal (F : FourFunctorFormalism C D) (Λ : D (⊤_ C)) (d : ℤ) :
    Nonempty (F.springerSheaf Λ (𝟙 (⊤_ C)) d ≅ (shiftFunctor (D (⊤_ C)) d).obj Λ) := by
  have h : terminal.from (⊤_ C) = 𝟙 (⊤_ C) := terminal.hom_ext _ _
  refine ⟨(F.pushforwardId (⊤_ C)).app _ ≪≫ (shiftFunctor (D (⊤_ C)) d).mapIso ?_⟩
  rw [h]
  exact (F.pullbackId (⊤_ C)).app Λ

omit [Linear ℚ (D N)] in
/-- The Springer sheaf commutes with the shift: `p_* Λ_Ñ[d + e] ≅ (p_* Λ_Ñ[d])[e]`.
Catalogue: rt-con-springer-correspondence. -/
theorem springerSheaf_add (F : FourFunctorFormalism C D) (Λ : D (⊤_ C)) (p : Ñ ⟶ N)
    (d e : ℤ) :
    Nonempty (F.springerSheaf Λ p (d + e) ≅
      (shiftFunctor (D N) e).obj (F.springerSheaf Λ p d)) :=
  ⟨(F.pushforward p).mapIso ((shiftFunctorAdd (D Ñ) d e).app _) ≪≫
    ((F.pushforward p).commShiftIso e).app _⟩

/-- In a Springer correspondence `W` acts faithfully on the Springer sheaf.
Catalogue: rt-con-springer-correspondence. -/
theorem SpringerCorrespondence.action_injective (σ : F.SpringerCorrespondence Λ p d W) :
    Function.Injective σ.action := fun w w' h => by
  have h' : MonoidAlgebra.lift ℚ _ W σ.action (MonoidAlgebra.of ℚ W w) =
      MonoidAlgebra.lift ℚ _ W σ.action (MonoidAlgebra.of ℚ W w') := by
    rw [MonoidAlgebra.lift_of, MonoidAlgebra.lift_of, h]
  exact MonoidAlgebra.of_injective (σ.bijective_lift.1 h')

/-- In a Springer correspondence `dim_ℚ End(p_* Λ_Ñ[d]) = |W|`.
Catalogue: rt-con-springer-correspondence. -/
theorem SpringerCorrespondence.finrank_end [Fintype W]
    (σ : F.SpringerCorrespondence Λ p d W) :
    Module.finrank ℚ (End (F.springerSheaf Λ p d)) = Fintype.card W := by
  rw [← (AlgEquiv.ofBijective _ σ.bijective_lift).toLinearEquiv.finrank_eq,
    Module.finrank_eq_card_basis (MonoidAlgebra.basis W ℚ)]

end CategoryTheory.Triangulated.FourFunctorFormalism

