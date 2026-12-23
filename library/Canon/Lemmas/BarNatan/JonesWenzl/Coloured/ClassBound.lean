/-
The order of the class of a complex of finite length, compared with the Jones–Wenzl element.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.SignedClass
import Canon.Lemmas.BarNatan.JonesWenzl.Model
import Mathlib.RingTheory.HahnSeries.Valuation

/-!
# The class against the Jones–Wenzl element

An element of the Temperley–Lieb algebra over Laurent series with coefficient `1` at the identity
that the generators send deep is deep off the Jones–Wenzl element, up to a constant of the
algebra.  The class of a complex with an unshifted identity and turnbacks has coefficient `1`,
and turnbacks send it deep when their stacks on it have deep models.

## Main results

* `BarNatan.exists_addVal_sub_laurentExpand`: the comparison in the algebra.
* `BarNatan.exists_addVal_signedClass_sub_laurentExpand`: the comparison for complexes.
-/

open CategoryTheory HahnSeries
open scoped LaurentSeries

namespace BarNatan

open TemperleyLiebB (Diagram TL)

/-- Finitely many series have a common lower bound on their orders, which may be taken
nonpositive. -/
theorem exists_le_addVal {ι : Type*} [Finite ι] (f : ι → ℚ⸨X⸩) :
    ∃ c : ℤ, c ≤ 0 ∧ ∀ i, (c : WithTop ℤ) ≤ addVal ℤ ℚ (f i) := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun i => (f i).order).bddBelow
  refine ⟨min B 0, min_le_right _ _, fun i => ?_⟩
  rw [addVal_apply]
  by_cases h : f i = 0
  · simp [h]
  · rw [← order_eq_orderTop_of_ne_zero h, WithTop.coe_le_coe]
    exact (min_le_left _ _).trans (hB ⟨i, rfl⟩)

variable {n : ℕ}

/-- A linear map of the Temperley–Lieb algebra lowers the orders of coefficients boundedly. -/
theorem exists_addVal_linearMap
    (l : TL ℚ⸨X⸩ loopSeries n →ₗ[ℚ⸨X⸩] TL ℚ⸨X⸩ loopSeries n) :
    ∃ c : ℤ, ∀ (M : ℤ) z,
      (∀ E, (M : WithTop ℤ) ≤ addVal ℤ ℚ ((TL.basis ℚ⸨X⸩ loopSeries n).repr z E)) →
        ∀ E, ((M + c : ℤ) : WithTop ℤ) ≤
          addVal ℤ ℚ ((TL.basis ℚ⸨X⸩ loopSeries n).repr (l z) E) := by
  let b := TL.basis ℚ⸨X⸩ loopSeries n
  obtain ⟨c, -, hc⟩ := exists_le_addVal fun y : Diagram n n × Diagram n n =>
    b.repr (l (b y.1)) y.2
  refine ⟨c, fun M z hz E => ?_⟩
  rw [← (TL.basis ℚ⸨X⸩ loopSeries n).sum_repr z, map_sum, map_sum, Finsupp.finsetSum_apply]
  refine AddValuation.map_le_sum _ fun D _ => ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, AddValuation.map_mul, WithTop.coe_add]
  exact add_le_add (hz D) (hc (D, E))

/-- **An element with coefficient `1` at the identity that the generators send deep is deep off
the Jones–Wenzl element**, up to a constant. -/
theorem exists_addVal_sub_laurentExpand (n : ℕ) :
    ∃ c : ℤ, ∀ (M : ℤ) (y : TL ℚ⸨X⸩ loopSeries n), TL.eps ℚ⸨X⸩ loopSeries n y = 1 →
      (∀ i hi E, (M : WithTop ℤ) ≤ addVal ℤ ℚ
        ((TL.basis ℚ⸨X⸩ loopSeries n).repr (TL.gen ℚ⸨X⸩ loopSeries i hi * y) E)) →
      ∀ E, ((M + c : ℤ) : WithTop ℤ) ≤ addVal ℤ ℚ ((TL.basis ℚ⸨X⸩ loopSeries n).repr
        (y - laurentExpand
          (TemperleyLiebB.jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n)) E) := by
  classical
  have hΔ : ∀ j : ℕ, j < n →
      IsUnit ((Polynomial.Chebyshev.S (RatFunc ℚ) j).eval (RatFunc.X + RatFunc.X⁻¹)) :=
    fun j _ => isUnit_eval_S_loopValue j
  let b := TL.basis ℚ⸨X⸩ loopSeries n
  set p : TL ℚ⸨X⸩ loopSeries n := laurentExpand
    (TemperleyLiebB.jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n) with hp
  have hpg : ∀ i hi, p * TL.gen ℚ⸨X⸩ loopSeries i hi = 0 := fun i hi => by
    rw [hp, laurentExpand_eq_mapCoeff, ← TL.mapCoeff_gen _ _ algebraMap_loopValue i hi, ← map_mul,
      TemperleyLiebB.jonesWenzl_mul_gen hΔ i hi, map_zero]
  have hp1 : TL.eps ℚ⸨X⸩ loopSeries n p = 1 := by
    rw [hp, laurentExpand_eq_mapCoeff, TL.eps_mapCoeff, TemperleyLiebB.eps_jonesWenzl, map_one]
  have hex : ∀ D : {D : Diagram n n // D ≠ Diagram.id n}, ∃ (i : ℕ) (hi : i + 1 < n) (c : ℤ),
      ∀ (M : ℤ) (y : TL ℚ⸨X⸩ loopSeries n),
        (∀ E, (M : WithTop ℤ) ≤ addVal ℤ ℚ (b.repr (TL.gen ℚ⸨X⸩ loopSeries i hi * y) E)) →
          ∀ E, ((M + c : ℤ) : WithTop ℤ) ≤
            addVal ℤ ℚ (b.repr ((b.repr (1 - p) D.1 • b D.1) * y) E) := by
    rintro ⟨D, hD⟩
    obtain ⟨i, hi, x, hx⟩ := TL.exists_mul_gen_eq_basis (k := ℚ⸨X⸩) (δ := loopSeries) hD
    obtain ⟨c, hc⟩ := exists_addVal_linearMap (LinearMap.mulLeft ℚ⸨X⸩ (b.repr (1 - p) D • x))
    refine ⟨i, hi, c, fun M y hy E => ?_⟩
    have := hc M _ hy E
    rw [LinearMap.mulLeft_apply, smul_mul_assoc, ← mul_assoc, ← hx, ← smul_mul_assoc] at this
    exact this
  choose i hi c hc using hex
  obtain ⟨B, hB⟩ := (Set.finite_range c).bddBelow
  refine ⟨B, fun M y hy1 hy E => ?_⟩
  have hpy : p * y = p := by
    rw [TL.clasp_mul (fun D hD => TL.mul_basis_eq_zero_of_mul_gen hpg hD) y, hy1, one_smul]
  have hyp : y - p = ∑ D, (b.repr (1 - p) D • b D) * y := by
    conv_lhs => rw [← hpy]
    rw [← Finset.sum_mul, b.sum_repr, sub_mul, one_mul]
  rw [hyp, map_sum, Finsupp.finsetSum_apply]
  refine AddValuation.map_le_sum _ fun D _ => ?_
  by_cases hD : D = Diagram.id n
  · have h0 : b.repr (1 - p) D = 0 := by
      subst hD
      show TL.eps ℚ⸨X⸩ loopSeries n (1 - p) = 0
      rw [map_sub, TL.eps_one, hp1, sub_self]
    rw [h0, zero_smul, zero_mul, map_zero, Finsupp.zero_apply, AddValuation.map_zero]
    exact le_top
  · refine le_trans (WithTop.coe_le_coe.2 ?_) (hc ⟨D, hD⟩ M y (hy _ _) E)
    have := hB ⟨⟨D, hD⟩, rfl⟩
    omega

variable {c : ComplexShape ℤ} {σ : ℤˣ}

/-- A complex with summands in finitely many degrees has finite type. -/
theorem hasFiniteType_of_finite_support {k : ℕ}
    {P : HomologicalComplex (Mat_ (ShiftedDotted ℚ k)) c}
    (h : {i | Nonempty (P.X i).ι}.Finite) : ShiftedDotted.HasFiniteType σ P := fun _ =>
  (h.biUnion fun i _ => Set.finite_range (Sigma.mk i)).subset fun x _ =>
    Set.mem_biUnion (t := fun i => Set.range (Sigma.mk i)) ⟨x.2⟩ ⟨x.2, rfl⟩

variable {P : HomologicalComplex (Mat_ (ShiftedDotted ℚ (n + n))) c}

/-- A class has no order below the least exponents of the summands. -/
theorem le_addVal_classSeries (hP : ShiftedDotted.HasFiniteType σ P)
    (p : CrossinglessPairing (n + n)) {M : ℤ}
    (h : ∀ i x, M ≤ ShiftedDotted.leastExponent σ ((P.X i).X x)) :
    (M : WithTop ℤ) ≤ addVal ℤ ℚ (ShiftedDotted.classSeries hP p) := by
  rw [addVal_apply]
  by_contra hlt
  obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (not_le.1 hlt))
  rw [← he, WithTop.coe_le_coe, not_le] at hlt
  refine coeff_orderTop_ne he.symm ?_
  rw [ShiftedDotted.classSeries, SummableFamily.coeff_hsum]
  exact finsum_eq_zero_of_forall_eq_zero fun x =>
    ShiftedDotted.coeff_classTerm_eq_zero σ P p x (hlt.trans_le (h x.1 x.2))

/-- The class of a complex with the unshifted identity in degree `0` as its only summand without
turnbacks has coefficient `1` at the identity. -/
theorem eps_signedClass (hP : ShiftedDotted.HasFiniteType σ P)
    (hid : ∃ x : Σ p, (P.X p).ι, x.1 = 0 ∧ ((P.X x.1).X x.2).shift = 0 ∧
      IsIdentityTangle ((P.X x.1).X x.2) ∧
      ∀ y, y ≠ x → HasTurnback ((P.X y.1).X y.2).smoothing.toDiagram) :
    TL.eps ℚ⸨X⸩ loopSeries n (signedClass hP) = 1 := by
  obtain ⟨x₀, hdeg, hs, ⟨hd, hl⟩, hother⟩ := hid
  show (TL.basis ℚ⸨X⸩ loopSeries n).repr (signedClass hP) (Diagram.id n) = 1
  rw [repr_signedClass]
  ext m
  rw [ShiftedDotted.classSeries, SummableFamily.coeff_hsum, finsum_eq_single _ x₀]
  · refine (coeff_classTerm_diagramPairing P _ x₀ m).trans ?_
    rw [if_pos hd, hs, hl, mul_zero, pow_zero, mul_one, hdeg]
    simp
  · intro y hy
    exact (coeff_classTerm_diagramPairing P _ y m).trans (if_neg (hother y hy).ne_id)

/-- **The class against the Jones–Wenzl element**: if a complex is equivalent to one of finite
length with the unshifted identity and turnbacks, and every turnback stacked on it has a model
with least exponents at least `M`, its class is `M` deep off the Jones–Wenzl element, up to a
constant. -/
theorem exists_addVal_signedClass_sub_laurentExpand (hc : StepsByOne c) (σ : ℤˣ) (n : ℕ) :
    ∃ d : ℤ, ∀ (M : ℤ) (P : HomologicalComplex (Mat_ (ShiftedDotted ℚ (n + n))) c)
      (hP : ShiftedDotted.HasFiniteType σ P) (hb : boundedAbove P),
      (∃ K, Nonempty (HomotopyEquiv P K) ∧ {i | Nonempty (K.X i).ι}.Finite ∧
        ∃ x : Σ p, (K.X p).ι, x.1 = 0 ∧ ((K.X x.1).X x.2).shift = 0 ∧
          IsIdentityTangle ((K.X x.1).X x.2) ∧
          ∀ y, y ≠ x → HasTurnback ((K.X y.1).X y.2).smoothing.toDiagram) →
      (∀ i (hi : i + 1 < n), HasModel (fun _ X => M ≤ ShiftedDotted.leastExponent σ X)
        (stackComplex hc (turnbackComplex ℚ c i hi) P
          (boundedAbove_turnbackComplex c i hi) hb)) →
      ∀ E, ((M + d : ℤ) : WithTop ℤ) ≤ addVal ℤ ℚ
        (ShiftedDotted.classSeries hP (diagramPairing E) - (TL.basis ℚ⸨X⸩ loopSeries n).repr
          (laurentExpand (TemperleyLiebB.jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n))
            E) := by
  obtain ⟨d, hd⟩ := exists_addVal_sub_laurentExpand n
  refine ⟨d, fun M P hP hb hid hdeep E => ?_⟩
  rw [← repr_signedClass, ← Finsupp.sub_apply, ← map_sub]
  refine hd M _ ?_ (fun i hi D => ?_) E
  · obtain ⟨K, ⟨e⟩, hK, hx⟩ := hid
    rw [signedClass_eq_of_homotopyEquiv hc hP (hasFiniteType_of_finite_support hK) e]
    exact eps_signedClass _ hx
  · obtain ⟨h, he⟩ := exists_signedClass_stack_diagram hc (Diagram.cupCap i hi) hP hb
    obtain ⟨K, ⟨e⟩, hK, hG⟩ := hdeep i hi
    rw [TL.gen_eq, ← he,
      signedClass_eq_of_homotopyEquiv hc h (hasFiniteType_of_finite_support hK) e, repr_signedClass]
    exact le_addVal_classSeries _ _ hG

end BarNatan
