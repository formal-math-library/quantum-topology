import Canon.AlgebraicGeometry.Curve.FiniteField
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Spectrum.Prime.Topology

universe u

open CategoryTheory IsLocalRing Polynomial

namespace AlgebraicGeometry.CurveFiniteFieldSanity

section Points

variable {k : Type u} [Field k]

/-- The structure morphism `Spec R ⟶ Spec k` of a `k`-algebra `R`. -/
noncomputable abbrev specStructure (R : Type u) [CommRing R] [Algebra k R] :
    Spec (.of R) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k R))

/-- On `Spec R`, the structure map `k → k(x)` followed by `k(x) ≅ κ(x.asIdeal)` is
`k → R → κ(x.asIdeal)`. -/
theorem residueFieldIso_hom_structureMap (R : Type u) [CommRing R] [Algebra k R]
    (x : PrimeSpectrum R) (c : k) :
    (Scheme.Spec.residueFieldIso (.of R) x).hom
        (((Scheme.ΓSpecIso (.of k)).inv ≫ (specStructure (k := k) R).appTop ≫
          (Spec (.of R)).Γevaluation x).hom c) =
      algebraMap R x.asIdeal.ResidueField (algebraMap k R c) := by
  have e1 := Scheme.Spec.algebraMap_residueFieldIso_inv (.of R) x
  have e2 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k R))
  have e3 : (Scheme.ΓSpecIso (.of k)).inv ≫ (specStructure (k := k) R).appTop ≫
      (Spec (.of R)).Γevaluation x = CommRingCat.ofHom (algebraMap k R) ≫
        (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).presheaf.germ ⊤ x trivial ≫
          (Spec (.of R)).residue x := by
    rw [reassoc_of% e2]
    rfl
  rw [e3, ← e1]
  exact congrArg (fun g => g.hom (algebraMap R x.asIdeal.ResidueField (algebraMap k R c)))
    (Scheme.Spec.residueFieldIso (.of R) x).inv_hom_id

/-- For a `k`-algebra `R` and a closed point `x` of `Spec R`, `k(x) ≃ R ⧸ x` as `k`-algebras. -/
noncomputable def residueFieldAlgEquiv (R : Type u) [CommRing R] [Algebra k R]
    (x : PrimeSpectrum R) [x.asIdeal.IsMaximal] :
    letI := (specStructure (k := k) R).residueFieldAlgebra x
    (Spec (.of R)).residueField x ≃ₐ[k] R ⧸ x.asIdeal :=
  letI := (specStructure (k := k) R).residueFieldAlgebra x
  AlgEquiv.ofRingEquiv
    (f := (Scheme.Spec.residueFieldIso (.of R) x).commRingCatIsoToRingEquiv.trans
      (RingEquiv.ofBijective _ x.asIdeal.bijective_algebraMap_quotient_residueField).symm)
    fun c => by
      rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq]
      refine (residueFieldIso_hom_structureMap R x c).trans ?_
      rw [RingEquiv.ofBijective_apply, IsScalarTower.algebraMap_apply k R (R ⧸ x.asIdeal),
        ← IsScalarTower.algebraMap_apply R (R ⧸ x.asIdeal) x.asIdeal.ResidueField]

/-- The closed point of `A¹_k = Spec k[X]` cut out by an irreducible polynomial `p`. -/
noncomputable def polyPoint (p : k[X]) (hp : Irreducible p) : PrimeSpectrum k[X] :=
  ⟨Ideal.span {p}, (PrincipalIdealRing.isMaximal_of_irreducible hp).isPrime⟩

instance (p : k[X]) (hp : Irreducible p) : (polyPoint p hp).asIdeal.IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible hp

/-- The generic point `(0)` of `A¹_k = Spec k[X]`. -/
noncomputable def genericPt : PrimeSpectrum k[X] :=
  ⟨⊥, Ideal.isPrime_bot⟩

/-- The maximal ideal `(t - a)` of `k[t]` is a point of `A¹` with values in
`k` (an `F_q`-point when `k = F_q`). -/
theorem polyPoint_X_sub_C_mem_pointsWithResidueField (a : k) :
    polyPoint (X - C a) (irreducible_X_sub_C a) ∈
      (specStructure (k := k) k[X]).pointsWithResidueField k := by
  let _ := (specStructure (k := k) k[X]).residueFieldAlgebra (polyPoint (X - C a)
    (irreducible_X_sub_C a))
  exact ⟨mem_closedPoints_iff.mpr ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
      inferInstance),
    ⟨(residueFieldAlgEquiv k[X] (polyPoint (X - C a) (irreducible_X_sub_C a))).trans
      (quotientSpanXSubCAlgEquiv a)⟩⟩

/-- The generic point of `A¹` is not a point with values in any field `F`: it is not closed. -/
theorem genericPt_notMem_pointsWithResidueField (F : Type u) [Field F] [Algebra k F] :
    genericPt (k := k) ∉ (specStructure (k := k) k[X]).pointsWithResidueField F := by
  rintro ⟨hc, -⟩
  have hmax : (⊥ : Ideal k[X]).IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp (mem_closedPoints_iff.mp hc)
  have hX : Ideal.span {(X : k[X])} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact not_isUnit_X
  exact X_ne_zero (Ideal.span_singleton_eq_bot.mp (hmax.eq_of_le hX bot_le).symm)

/-- `X² + 1` is irreducible over `F_3`. -/
theorem irreducible_X_sq_add_one : Irreducible (X ^ 2 + C 1 : (ZMod 3)[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_X_pow_add_C]
    simp only [Finset.mem_Icc, Nat.one_le_ofNat, Nat.reduceLeDiff, and_self]
  · intro a
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C]
    revert a
    decide

/-- The point `(t² + 1)` of `A¹` over `F_3`, with residue field `F_9`, is not an `F_3`-point. -/
theorem polyPoint_X_sq_add_one_notMem_pointsWithResidueField :
    polyPoint (X ^ 2 + C 1 : (ZMod 3)[X]) irreducible_X_sq_add_one ∉
      (specStructure (k := ZMod 3) (ZMod 3)[X]).pointsWithResidueField (ZMod 3) := by
  let _ := (specStructure (k := ZMod 3) (ZMod 3)[X]).residueFieldAlgebra
    (polyPoint (X ^ 2 + C 1 : (ZMod 3)[X]) irreducible_X_sq_add_one)
  rintro ⟨-, ⟨e⟩⟩
  have h := ((residueFieldAlgEquiv (ZMod 3)[X]
    (polyPoint (X ^ 2 + C 1 : (ZMod 3)[X]) irreducible_X_sq_add_one)).symm.trans
      e).toLinearEquiv.finrank_eq
  rw [Module.finrank_self] at h
  have h2 : Module.finrank (ZMod 3)
      ((ZMod 3)[X] ⧸ Ideal.span {(X ^ 2 + C 1 : (ZMod 3)[X])}) = 2 := by
    rw [finrank_quotient_span_eq_natDegree, natDegree_X_pow_add_C]
  have h3 : (2 : ℕ) = 1 := h2.symm.trans h
  omega

end Points

section FormalCoordinates

variable {O : Type u} [CommRing O] [IsLocalRing O]

/-- An element of `Ô` that vanishes modulo `m^n`, `n ≥ 1`, vanishes at the closed point. -/
theorem evalOneₐ_eq_zero_of_evalₐ_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {y : AdicCompletion (maximalIdeal O) O}
    (hy : AdicCompletion.evalₐ (maximalIdeal O) n y = 0) :
    AdicCompletion.evalOneₐ (maximalIdeal O) y = 0 := by
  have h1 : AdicCompletion.eval (maximalIdeal O) O n y = 0 := by
    rw [← AdicCompletion.factor_evalₐ_eq_eval (maximalIdeal O) y
      (by simp only [smul_eq_mul, Ideal.mul_top, Std.le_refl]), hy, map_zero]
  have h2 : AdicCompletion.eval (maximalIdeal O) O 1 y = 0 := by
    rw [AdicCompletion.eval_apply] at h1 ⊢
    rw [← AdicCompletion.transitionMap_comp_eval_apply (maximalIdeal O) O hn y, h1, map_zero]
  rw [← AdicCompletion.factorₐ_evalₐ_one,
    ← AdicCompletion.factor_eval_eq_evalₐ (maximalIdeal O) y (by
      simp only [pow_one, smul_eq_mul, Ideal.mul_top, Std.le_refl]), h2, map_zero, map_zero]

/-- A generator `u` of the maximal ideal of a local ring `O` is a formal coordinate of `Ô`. -/
theorem algebraMap_mem_formalCoordinates {u : O} (hu : maximalIdeal O = Ideal.span {u}) :
    algebraMap O (AdicCompletion (maximalIdeal O) O) u ∈ formalCoordinates O := by
  have huI : u ∈ maximalIdeal O := hu ▸ Ideal.mem_span_singleton_self u
  apply le_antisymm
  · refine iInf_le_of_le 1 (sup_le ?_ ?_)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
        AlgHom.commutes, Ideal.Quotient.algebraMap_eq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr huI
    · intro y hy
      rw [RingHom.mem_ker] at hy ⊢
      exact evalOneₐ_eq_zero_of_evalₐ_eq_zero le_rfl hy
  · refine le_iInf fun n y hy => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · apply Submodule.mem_sup_right
      rw [RingHom.mem_ker]
      have : Subsingleton (O ⧸ maximalIdeal O ^ 0) :=
        Ideal.Quotient.subsingleton_iff.mpr (by simp only [pow_zero, Ideal.one_eq_top])
      exact Subsingleton.elim _ _
    · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
        (AdicCompletion.evalₐ (maximalIdeal O) n y)
      have hz : y - algebraMap O _ r ∈ RingHom.ker (AdicCompletion.evalₐ (maximalIdeal O) n) := by
        rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, hr, sub_self]
      have hrI : r ∈ maximalIdeal O := by
        have h0 := evalOneₐ_eq_zero_of_evalₐ_eq_zero hn ((RingHom.mem_ker).mp hz)
        rw [map_sub, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, (RingHom.mem_ker).mp hy,
          zero_sub, neg_eq_zero] at h0
        exact Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [hu] at hrI
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hrI
      have hy' : y = algebraMap O _ s * algebraMap O _ u + (y - algebraMap O _ (s * u)) := by
        rw [map_mul]
        ring
      rw [hy']
      exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)) hz

/-- For the source's `O = k[[t]]`: `t` is a formal coordinate. -/
theorem X_mem_formalCoordinates (k : Type u) [Field k] :
    algebraMap (PowerSeries k) (AdicCompletion (maximalIdeal (PowerSeries k)) (PowerSeries k))
      PowerSeries.X ∈ formalCoordinates (PowerSeries k) :=
  algebraMap_mem_formalCoordinates PowerSeries.maximalIdeal_eq_span_X

/-- `t²` vanishes at the point of `k[[t]]` but is not a formal coordinate: it does not
topologically generate `m = (t)`. -/
theorem X_sq_notMem_formalCoordinates (k : Type u) [Field k] :
    algebraMap (PowerSeries k) (AdicCompletion (maximalIdeal (PowerSeries k)) (PowerSeries k))
      (PowerSeries.X ^ 2) ∉ formalCoordinates (PowerSeries k) := by
  intro h
  change ⨅ n : ℕ, _ = _ at h
  have hX : (PowerSeries.X : PowerSeries k) ∈ maximalIdeal (PowerSeries k) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _
  have hmem : algebraMap (PowerSeries k)
      (AdicCompletion (maximalIdeal (PowerSeries k)) (PowerSeries k)) PowerSeries.X ∈
      RingHom.ker (AdicCompletion.evalOneₐ (maximalIdeal (PowerSeries k))) := by
    rw [RingHom.mem_ker, AlgHom.commutes, Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hX
  rw [← h] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Submodule.mem_iInf _).mp hmem 2)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  have h2 := congrArg (AdicCompletion.evalₐ (maximalIdeal (PowerSeries k)) 2) hab
  rw [map_add, map_mul, (RingHom.mem_ker).mp hb, add_zero, AlgHom.commutes, AlgHom.commutes,
    Ideal.Quotient.algebraMap_eq,
    (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.pow_mem_pow hX 2), mul_zero] at h2
  have hX2 := Ideal.Quotient.eq_zero_iff_mem.mp h2.symm
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff] at hX2
  simpa only [PowerSeries.coeff_one_X, one_ne_zero] using hX2 1 (by norm_num)

/-- `1` is never a formal coordinate: it does not vanish at the closed point. -/
theorem one_notMem_formalCoordinates :
    (1 : AdicCompletion (maximalIdeal O) O) ∉ formalCoordinates O := by
  intro h
  change ⨅ n : ℕ, _ = _ at h
  have h1 : (1 : AdicCompletion (maximalIdeal O) O) ∈
      RingHom.ker (AdicCompletion.evalOneₐ (maximalIdeal O)) := by
    rw [← h]
    exact (Submodule.mem_iInf _).mpr fun n => Submodule.mem_sup_left
      (Ideal.mem_span_singleton_self _)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

/-- The degenerate case: for a field `K`, viewed as a local ring with `m = 0`, the only formal
coordinate is `0` (`Aut_x = {0}` at a point whose stalk is a field). -/
theorem formalCoordinates_eq_singleton_zero_of_field (K : Type u) [Field K] :
    formalCoordinates K = {0} := by
  have : IsAdicComplete (maximalIdeal K) K := by
    rw [maximalIdeal_eq_bot]
    infer_instance
  have hker : ∀ y : AdicCompletion (maximalIdeal K) K,
      AdicCompletion.evalOneₐ (maximalIdeal K) y = 0 → y = 0 := by
    intro y hy
    obtain ⟨r, rfl⟩ := (AdicCompletion.of_bijective (maximalIdeal K) K).2 y
    rw [AdicCompletion.evalOneₐ_of, Ideal.Quotient.eq_zero_iff_mem, maximalIdeal_eq_bot,
      Ideal.mem_bot] at hy
    rw [hy, map_zero]
  ext t
  rw [Set.mem_singleton_iff]
  constructor
  · intro h
    change ⨅ n : ℕ, _ = _ at h
    apply hker
    rw [← RingHom.mem_ker, ← h]
    exact (Submodule.mem_iInf _).mpr fun n => Submodule.mem_sup_left
      (Ideal.mem_span_singleton_self _)
  · rintro rfl
    change ⨅ n : ℕ, _ = _
    refine le_antisymm (iInf_le_of_le 1 (sup_le ?_ ?_)) fun y hy => ?_
    · rw [Ideal.span_singleton_eq_bot.mpr rfl]
      exact bot_le
    · intro y hy
      rw [RingHom.mem_ker] at hy ⊢
      exact evalOneₐ_eq_zero_of_evalₐ_eq_zero le_rfl hy
    · rw [hker y ((RingHom.mem_ker).mp hy)]
      exact zero_mem _

/-- If `t` vanishes at the closed point and `t²` is a formal coordinate, then `m = m²`: in a
local ring with `m ≠ m²` (a discrete valuation ring) no square of a function vanishing at the
point is a formal coordinate. -/
theorem maximalIdeal_le_sq_of_sq_mem_formalCoordinates {t : AdicCompletion (maximalIdeal O) O}
    (ht : AdicCompletion.evalOneₐ (maximalIdeal O) t = 0) (h : t ^ 2 ∈ formalCoordinates O) :
    maximalIdeal O ≤ maximalIdeal O ^ 2 := by
  change ⨅ n : ℕ, _ = _ at h
  intro y hy
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal O) 2 t)
  have hrI : r ∈ maximalIdeal O := by
    have hz : AdicCompletion.evalₐ (maximalIdeal O) 2 (t - algebraMap O _ r) = 0 := by
      rw [map_sub, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, hr, sub_self]
    have h0 := evalOneₐ_eq_zero_of_evalₐ_eq_zero (by norm_num) hz
    rw [map_sub, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, ht, zero_sub, neg_eq_zero] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hmem : algebraMap O (AdicCompletion (maximalIdeal O) O) y ∈
      RingHom.ker (AdicCompletion.evalOneₐ (maximalIdeal O)) := by
    rw [RingHom.mem_ker, AlgHom.commutes, Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
  rw [← h] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Submodule.mem_iInf _).mp hmem 2)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  have h2 := congrArg (AdicCompletion.evalₐ (maximalIdeal O) 2) hab
  rw [map_add, map_mul, map_pow, (RingHom.mem_ker).mp hb, add_zero, ← hr, ← map_pow,
    (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.pow_mem_pow hrI 2), mul_zero, AlgHom.commutes,
    Ideal.Quotient.algebraMap_eq] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.mp h2.symm

/-- At a point `x` of a scheme `X`, if `t ∈ O_x` vanishes at `x` and `t²` is a formal coordinate
at `x`, then the maximal ideal of `O_{X,x}` equals its square (so `x` is not a smooth point of a
curve). -/
theorem scheme_maximalIdeal_le_sq_of_sq_mem_formalCoordinates (X : Scheme.{u}) (x : X)
    {t : AdicCompletion (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x)}
    (ht : AdicCompletion.evalOneₐ (maximalIdeal (X.presheaf.stalk x)) t = 0)
    (h : t ^ 2 ∈ X.formalCoordinates x) :
    maximalIdeal (X.presheaf.stalk x) ≤ maximalIdeal (X.presheaf.stalk x) ^ 2 :=
  maximalIdeal_le_sq_of_sq_mem_formalCoordinates ht h

end FormalCoordinates

end AlgebraicGeometry.CurveFiniteFieldSanity
