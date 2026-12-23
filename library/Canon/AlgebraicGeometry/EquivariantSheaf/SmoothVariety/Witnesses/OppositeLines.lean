/-
Projective lines on which the torus acts with opposite weights.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProjectiveLine
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.TrivialAction

/-!
# Projective lines with opposite weights

A disjoint union of projective lines is covered by the locus where the first coordinate is not zero
on any line and that where the second one is not zero.  If the torus acts on some of the lines by
the inverse of its action on the others, these two opens meet in an open that no homogeneous
function on either of them cuts out.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.oppositeLines`: the lines with their two charts.
* `FurtherTheory.EquivariantSheaf.isLocalizationAway_oppositeLines`: monomials cut out the
  intersection of the charts.
* `FurtherTheory.EquivariantSheaf.not_isLocalizationAway_of_mem_piece`: homogeneous functions do
  not.
-/

open AlgebraicGeometry GradedRingDiagram ProjectiveLine LaurentPolynomial LaurentCoaction
  TensorProduct

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {R : Type} [CommRing R] [Algebra ℂ R] {e : R} (he : IsIdempotentElem e)

/-- The coaction for which the monomial of exponent `n` has the weight `n` where `e` is one and `-n`
where `e` is zero. -/
def oppositeCoaction (M : AddSubmonoid ℤ) :
    AddMonoidAlgebra R M →ₐ[ℂ] (AddMonoidAlgebra R M)[T;T⁻¹] :=
  (AddMonoidAlgebra.lift R (AddMonoidAlgebra R M)[T;T⁻¹] M
    { toFun := fun n => C (AddMonoidAlgebra.single n.toAdd e) * T (n.toAdd : ℤ) +
        C (AddMonoidAlgebra.single n.toAdd (1 - e)) * T (-(n.toAdd : ℤ))
      map_one' := by
        simp only [toAdd_one, ZeroMemClass.coe_zero, neg_zero, T_zero, mul_one]
        rw [← map_add, ← AddMonoidAlgebra.single_add, add_sub_cancel]
        exact map_one C
      map_mul' := fun m n => by
        have h {a b c : R} (hab : a * b = c) :
            C (AddMonoidAlgebra.single m.toAdd a) * C (AddMonoidAlgebra.single n.toAdd b) =
              C (AddMonoidAlgebra.single (m * n).toAdd c) := by
          rw [← map_mul, AddMonoidAlgebra.single_mul_single, hab]
          rfl
        have h1 := h he
        have h2 := h he.one_sub
        have h3 := (h he.mul_one_sub_self).trans (by rw [AddMonoidAlgebra.single_zero, map_zero])
        have h4 := (h he.one_sub_mul_self).trans (by rw [AddMonoidAlgebra.single_zero, map_zero])
        rw [← h1, ← h2, toAdd_mul, AddSubmonoid.coe_add, neg_add, T_add, T_add]
        linear_combination (-(T (m.toAdd : ℤ) * T (-(n.toAdd : ℤ)))) * h3 -
          T (-(m.toAdd : ℤ)) * T (n.toAdd : ℤ) * h4 }).restrictScalars ℂ

/-- The two parts of a monomial. -/
theorem oppositeCoaction_single {M : AddSubmonoid ℤ} (n : M) (c : R) :
    oppositeCoaction he M (AddMonoidAlgebra.single n c) =
      C (AddMonoidAlgebra.single n (c * e)) * T (n : ℤ) +
        C (AddMonoidAlgebra.single n (c * (1 - e))) * T (-(n : ℤ)) := by
  refine (AddMonoidAlgebra.lift_single _ _ _).trans ?_
  show c • (C (AddMonoidAlgebra.single n e) * T (n : ℤ) +
    C (AddMonoidAlgebra.single n (1 - e)) * T (-(n : ℤ))) = _
  simp only [← single_eq_C_mul_T, smul_add, AddMonoidAlgebra.smul_single, smul_eq_mul]

/-- Functions are sums of monomials that live on lines with the same weight. -/
theorem opposite_induction {M : AddSubmonoid ℤ} {motive : AddMonoidAlgebra R M → Prop}
    (f : AddMonoidAlgebra R M) (hadd : ∀ f g, motive f → motive g → motive (f + g))
    (hsingle : ∀ (n : M) (c : R) (s : ℤ), (∀ (N : AddSubmonoid ℤ) (m : N),
      oppositeCoaction he N (AddMonoidAlgebra.single m c) =
        C (AddMonoidAlgebra.single m c) * T (s * m)) → motive (AddMonoidAlgebra.single n c)) :
    motive f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero =>
    rw [← AddMonoidAlgebra.single_zero 0]
    exact hsingle 0 0 0 fun N m => by simp
  | add f g hf hg => exact hadd f g hf hg
  | single n c =>
    rw [← sub_add_cancel c (c * e), ← mul_one_sub, AddMonoidAlgebra.single_add]
    refine hadd _ _ (hsingle n _ (-1) fun N m => ?_) (hsingle n _ 1 fun N m => ?_)
    · rw [oppositeCoaction_single, mul_assoc, he.one_sub_mul_self, mul_assoc, he.one_sub.eq]
      simp
    · rw [oppositeCoaction_single, mul_assoc, he.eq, mul_assoc, he.mul_one_sub_self]
      simp

/-- It is a coaction. -/
theorem isCoaction_oppositeCoaction (M : AddSubmonoid ℤ) : IsCoaction (oppositeCoaction he M) := by
  refine ⟨fun r => ?_, fun r d => ?_⟩
  · induction r using opposite_induction he with
    | hadd p q hp hq => rw [map_add, map_add, hp, hq]
    | hsingle n c s h => rw [h, eval₂_C_mul_T]; simp
  · induction r using opposite_induction he with
    | hadd p q hp hq =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, hp, hq, map_add,
        add_mul]
    | hsingle n c s h =>
      rw [h, coeff_C_mul_T]
      split_ifs with hd
      · rw [h, hd]
      · simp

/-- **Projective lines on which the torus acts with opposite weights**, covered by the two charts
where one of the coordinates is not zero.  The ring `R` consists of the functions on the set of
lines, and `e` is one on the lines with the weight `1` and zero on those with the weight `-1`. -/
def oppositeLines : GradedRingDiagram {s : Finset (Fin 2) // s.Nonempty} where
  ring U := AddMonoidAlgebra R (lineWeights U)
  res h := AddMonoidAlgebra.mapDomainAlgHom ℂ R (AddSubmonoid.inclusion (monotone_lineWeights h))
  res_self U f := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, hp, hq]
    | single n c => simp; rfl
  res_trans h h' f := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single n c => simp; rfl
  coaction U := oppositeCoaction he (lineWeights U)
  isCoaction U := isCoaction_oppositeCoaction he (lineWeights U)
  res_equivariant h f := by
    induction f using opposite_induction he with
    | hadd p q hp hq => simp only [map_add, hp, hq]
    | hsingle n c s hc =>
      simp only [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
      rw [hc, hc, eval₂_C_mul_T, coe_unitT_zpow]
      simp

variable {U V W : {s : Finset (Fin 2) // s.Nonempty}}

/-! ### Monomials -/

/-- The monomial of exponent `n` on an intersection of charts of all lines. -/
def oppositeMonomial (n : lineWeights U) : (oppositeLines he).ring U := AddMonoidAlgebra.single n 1

theorem oppositeMonomial_zero : oppositeMonomial he (0 : lineWeights U) = 1 := rfl

theorem oppositeMonomial_mul (m n : lineWeights U) :
    oppositeMonomial he m * oppositeMonomial he n = oppositeMonomial he (m + n) :=
  (AddMonoidAlgebra.single_mul_single _ _ _ _).trans (by rw [one_mul]; rfl)

theorem oppositeMonomial_pow (m : lineWeights U) (k : ℕ) :
    oppositeMonomial he m ^ k = oppositeMonomial he (k • m) := by
  induction k with
  | zero => rw [pow_zero, zero_smul, oppositeMonomial_zero]
  | succ k ih => rw [pow_succ, ih, oppositeMonomial_mul, succ_nsmul]

theorem oppositeLines_res_single (h : U ≤ V) (n : lineWeights U) (c : R) :
    (oppositeLines he).res h (AddMonoidAlgebra.single n c) =
      AddMonoidAlgebra.single (AddSubmonoid.inclusion (monotone_lineWeights h) n) c :=
  AddMonoidAlgebra.mapDomain_single

/-- Restriction keeps the exponents. -/
theorem oppositeLines_res_monomial (h : U ≤ V) (n : lineWeights U) :
    (oppositeLines he).res h (oppositeMonomial he n) =
      oppositeMonomial he (AddSubmonoid.inclusion (monotone_lineWeights h) n) :=
  oppositeLines_res_single he h n 1

/-- Restriction is injective. -/
theorem oppositeLines_res_injective (h : U ≤ V) : Function.Injective ((oppositeLines he).res h) :=
  AddMonoidAlgebra.mapDomain_injective (AddSubmonoid.inclusion_injective (monotone_lineWeights h))

/-- A monomial whose powers carry the exponents on `V` to exponents on `U` cuts out `V` in `U`. -/
theorem isLocalizationAway_oppositeLines (h : U ≤ V) (m : lineWeights U)
    (hm : -(m : ℤ) ∈ lineWeights V)
    (hV : ∀ n ∈ lineWeights V, ∃ k : ℕ, k • (m : ℤ) + n ∈ lineWeights U) :
    letI := ((oppositeLines he).res h).toRingHom.toAlgebra
    IsLocalization.Away (oppositeMonomial he m) ((oppositeLines he).ring V) := by
  let _ := ((oppositeLines he).res h).toRingHom.toAlgebra
  have hu : IsUnit (algebraMap ((oppositeLines he).ring U) ((oppositeLines he).ring V)
      (oppositeMonomial he m)) := by
    refine .of_mul_eq_one (oppositeMonomial he ⟨_, hm⟩) ?_
    refine (congrArg (· * _) (oppositeLines_res_monomial he h m)).trans ?_
    rw [oppositeMonomial_mul]
    exact congrArg (oppositeMonomial he) (Subtype.ext (add_neg_cancel (m : ℤ)))
  refine ⟨?_, fun z => ?_, fun {x z} hxz =>
    ⟨1, congrArg _ (oppositeLines_res_injective he h hxz)⟩⟩
  · rintro ⟨_, n, rfl⟩
    exact (map_pow (algebraMap ((oppositeLines he).ring U) ((oppositeLines he).ring V)) _ n).symm ▸
      hu.pow n
  · have key : ∃ (k : ℕ) (a : (oppositeLines he).ring U),
        (oppositeLines he).res h (oppositeMonomial he m ^ k) * z = (oppositeLines he).res h a := by
      refine AddMonoidAlgebra.induction_linear (R := R) (M := lineWeights V)
        (motive := fun z : (oppositeLines he).ring V => ∃ (k : ℕ) (a : (oppositeLines he).ring U),
          (oppositeLines he).res h (oppositeMonomial he m ^ k) * z = (oppositeLines he).res h a) z
        ⟨0, 0, ?_⟩ ?_ fun n c => ?_
      · rw [map_zero]
        exact mul_zero _
      · rintro (p q : (oppositeLines he).ring V) ⟨k, a, ha⟩ ⟨l, b, hb⟩
        refine ⟨k + l, oppositeMonomial he m ^ l * a + oppositeMonomial he m ^ k * b, ?_⟩
        show _ * ((p + q : (oppositeLines he).ring V)) = _
        rw [map_add, map_mul, map_mul, ← ha, ← hb, pow_add, map_mul]
        ring
      · obtain ⟨k, hk⟩ := hV n n.2
        refine ⟨k, AddMonoidAlgebra.single ⟨_, hk⟩ c, ?_⟩
        rw [oppositeMonomial_pow, oppositeLines_res_monomial, oppositeLines_res_single]
        refine (AddMonoidAlgebra.single_mul_single _ _ _ _).trans ?_
        rw [one_mul]
        rfl
    obtain ⟨k, a, ha⟩ := key
    exact ⟨⟨a, _, k, rfl⟩, (mul_comm _ _).trans ha⟩

/-! ### The cover -/

theorem mem_lineWeights {n : ℤ} :
    n ∈ lineWeights U ↔ ((1 : Fin 2) ∉ U.1 → 0 ≤ n) ∧ ((0 : Fin 2) ∉ U.1 → n ≤ 0) :=
  Iff.rfl

/-- On the intersection of both charts every exponent is allowed. -/
theorem mem_lineWeights_of_eq_univ (hU : U.1 = Finset.univ) (n : ℤ) : n ∈ lineWeights U :=
  ⟨fun h => absurd (hU ▸ Finset.mem_univ _) h, fun h => absurd (hU ▸ Finset.mem_univ _) h⟩

/-- On each intersection of charts the powers of one monomial have the largest poles. -/
theorem exists_nsmul_add_mem_lineWeights (U : {s : Finset (Fin 2) // s.Nonempty}) :
    ∃ m : lineWeights U, ∀ n : ℤ, ∃ k : ℕ, k • (m : ℤ) + n ∈ lineWeights U := by
  by_cases h0 : 0 ∈ U.1
  · refine ⟨⟨1, mem_lineWeights.2 ⟨fun _ => zero_le_one, fun h => absurd h0 h⟩⟩, fun n =>
      ⟨n.natAbs, mem_lineWeights.2 ⟨fun _ => ?_, fun h => absurd h0 h⟩⟩⟩
    show 0 ≤ n.natAbs • (1 : ℤ) + n
    rw [nsmul_eq_mul, mul_one]
    omega
  · have h1 : 1 ∈ U.1 := by
      obtain ⟨i, hi⟩ := U.2
      obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
      exacts [absurd hi h0, hi]
    refine ⟨⟨-1, mem_lineWeights.2 ⟨fun h => absurd h1 h, fun _ => by decide⟩⟩, fun n =>
      ⟨n.natAbs, mem_lineWeights.2 ⟨fun h => absurd h1 h, fun _ => ?_⟩⟩⟩
    show n.natAbs • (-1 : ℤ) + n ≤ 0
    rw [nsmul_eq_mul, mul_neg_one]
    omega

/-- The intersections with a member inside `U` are cut out by one function on `U`. -/
theorem exists_function_oppositeLines (h : U ≤ V) : ∃ g : (oppositeLines he).ring U,
    ∀ {W T : {s : Finset (Fin 2) // s.Nonempty}} (hW : U ≤ W) (hT : W ≤ T), IsLUB {V, W} T →
      letI := ((oppositeLines he).res hT).toRingHom.toAlgebra
      IsLocalization.Away ((oppositeLines he).res hW g) ((oppositeLines he).ring T) := by
  by_cases hV : V.1 = Finset.univ
  · obtain ⟨m, hm⟩ := exists_nsmul_add_mem_lineWeights U
    refine ⟨oppositeMonomial he m, fun {W T} hW hT hlub => ?_⟩
    rw [oppositeLines_res_monomial]
    exact isLocalizationAway_oppositeLines he hT _ (mem_lineWeights_of_eq_univ
      (Finset.univ_subset_iff.1 (hV ▸ hlub.1 (Set.mem_insert _ _))) _)
      fun n _ => (hm n).imp fun k hk => monotone_lineWeights hW hk
  · refine ⟨oppositeMonomial he 0, fun {W T} hW hT hlub => ?_⟩
    have h1 : ∀ A B : Finset (Fin 2), A.Nonempty → A ⊆ B → B ≠ Finset.univ → B ⊆ A := by decide
    have h2 : T ≤ W := hlub.2 (by
      rintro _ (rfl | rfl)
      exacts [(h1 _ _ U.2 h hV).trans hW, le_rfl])
    rw [oppositeLines_res_monomial]
    refine isLocalizationAway_oppositeLines he hT _ ?_ fun n hn => ⟨0, ?_⟩
    · exact (neg_zero (G := ℤ)).symm ▸ zero_mem _
    · rw [zero_smul, zero_add]
      exact monotone_lineWeights h2 hn

omit [Algebra ℂ R] in
/-- A chart of all lines is the affine line over `R`. -/
theorem smooth_lineWeights_singleton (i : Fin 2) :
    Algebra.Smooth R (AddMonoidAlgebra R (lineWeights ⟨{i}, Finset.singleton_nonempty i⟩)) := by
  have key {M : AddSubmonoid ℤ} (s : ℤ) (hs : s * s = 1) (hM : ∀ n, n ∈ M ↔ 0 ≤ s * n) :
      Algebra.Smooth R (AddMonoidAlgebra R M) := by
    let f : ℕ ≃+ M :=
      { toFun := fun n => ⟨s * n, (hM _).2 (by rw [← mul_assoc, hs, one_mul]; positivity)⟩
        invFun := fun m => (s * m).toNat
        left_inv := fun n => by
          show (s * (s * n)).toNat = n
          rw [← mul_assoc, hs, one_mul, Int.toNat_natCast]
        right_inv := fun m => Subtype.ext (by
          show s * ((s * m).toNat : ℤ) = m
          rw [Int.toNat_of_nonneg ((hM m).1 m.2), ← mul_assoc, hs, one_mul])
        map_add' := fun m n => Subtype.ext (by push_cast; exact mul_add s _ _) }
    have : Algebra.Smooth R (Polynomial R) := {}
    exact .of_equiv ((Polynomial.toFinsuppIsoAlg R).trans (AddMonoidAlgebra.domCongr R R f))
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  · exact key 1 rfl fun n => by
      rw [mem_lineWeights]
      simp
  · exact key (-1) rfl fun n => by
      rw [mem_lineWeights]
      simp

/-- The members of the cover are smooth. -/
theorem smooth_oppositeLines [Algebra.Smooth ℂ R] (U : {s : Finset (Fin 2) // s.Nonempty}) :
    Algebra.Smooth ℂ ((oppositeLines he).ring U) := by
  obtain ⟨i, hi⟩ := U.2
  let S : {s : Finset (Fin 2) // s.Nonempty} := ⟨{i}, Finset.singleton_nonempty i⟩
  have hS : S ≤ U := Finset.singleton_subset_iff.2 hi
  let _ := ((oppositeLines he).res hS).toRingHom.toAlgebra
  obtain ⟨g, hg⟩ := exists_function_oppositeLines he hS
  have h1 : IsLocalization.Away ((oppositeLines he).res le_rfl g) ((oppositeLines he).ring U) :=
    hg le_rfl hS ⟨by rintro _ (rfl | rfl); exacts [le_rfl, hS], fun T hT => hT (Set.mem_insert _ _)⟩
  have h2 : Algebra.Smooth ((oppositeLines he).ring S) ((oppositeLines he).ring U) :=
    .of_isLocalization_Away ((oppositeLines he).res le_rfl g)
  have h3 : Algebra.Smooth ℂ ((oppositeLines he).ring S) := by
    have h4 := smooth_lineWeights_singleton (R := R) i
    exact .comp ℂ R (AddMonoidAlgebra R (lineWeights S))
  have h5 : IsScalarTower ℂ ((oppositeLines he).ring S) ((oppositeLines he).ring U) :=
    .of_algebraMap_eq fun c => (((oppositeLines he).res hS).commutes c).symm
  exact .comp ℂ ((oppositeLines he).ring S) ((oppositeLines he).ring U)

/-- The functions on an intersection are generated by those on the two opens. -/
theorem separated_oppositeLines (hU : U ≤ W) (hV : V ≤ W) (h : IsLUB {U, V} W) :
    ((oppositeLines he).res hU).range ⊔ ((oppositeLines he).res hV).range = ⊤ := by
  have hW (i : Fin 2) (hi : i ∈ W.1) : i ∈ U.1 ∨ i ∈ V.1 := by
    have h1 : W ≤ ⟨U.1 ∪ V.1, U.2.mono Finset.subset_union_left⟩ := h.2 (by
      rintro _ (rfl | rfl)
      exacts [Finset.subset_union_left, Finset.subset_union_right])
    exact Finset.mem_union.1 (h1 hi)
  refine eq_top_iff.2 fun f _ => ?_
  refine AddMonoidAlgebra.induction_linear (R := R) (M := lineWeights W)
    (motive := fun f : (oppositeLines he).ring W =>
      f ∈ ((oppositeLines he).res hU).range ⊔ ((oppositeLines he).res hV).range) f
    (zero_mem _) (fun _ _ hf hg => add_mem hf hg) fun n c => ?_
  have h2 : (n : ℤ) ∈ lineWeights U ∨ (n : ℤ) ∈ lineWeights V := by
    obtain hn | hn := le_total 0 (n : ℤ)
    · have h3 {A : {s : Finset (Fin 2) // s.Nonempty}} (h : 0 ∈ A.1) : (n : ℤ) ∈ lineWeights A :=
        mem_lineWeights.2 ⟨fun _ => hn, fun h' => absurd h h'⟩
      by_cases h4 : 0 ∈ W.1
      · exact (hW 0 h4).imp h3 h3
      · exact .inl (mem_lineWeights.2 ⟨fun _ => hn, fun _ => (mem_lineWeights.1 n.2).2 h4⟩)
    · have h3 {A : {s : Finset (Fin 2) // s.Nonempty}} (h : 1 ∈ A.1) : (n : ℤ) ∈ lineWeights A :=
        mem_lineWeights.2 ⟨fun h' => absurd h h', fun _ => hn⟩
      by_cases h4 : 1 ∈ W.1
      · exact (hW 1 h4).imp h3 h3
      · exact .inl (mem_lineWeights.2 ⟨fun _ => (mem_lineWeights.1 n.2).1 h4, fun _ => hn⟩)
  obtain h3 | h3 := h2
  · exact le_sup_left (a := ((oppositeLines he).res hU).range)
      ⟨AddMonoidAlgebra.single ⟨n, h3⟩ c, oppositeLines_res_single he hU ⟨n, h3⟩ c⟩
  · exact le_sup_right (b := ((oppositeLines he).res hV).range)
      ⟨AddMonoidAlgebra.single ⟨n, h3⟩ c, oppositeLines_res_single he hV ⟨n, h3⟩ c⟩

/-! ### The ratios of the coordinates -/

theorem sub_mem_lineWeights (i j : Fin 2) :
    (j : ℤ) - (i : ℤ) ∈ lineWeights ⟨{i}, Finset.singleton_nonempty i⟩ :=
  mem_lineWeights.2 (by revert i j; decide)

/-- The ratio of the coordinates with the indices `j` and `i` on the chart `i` of all lines. -/
def oppositeRatio (i j : Fin 2) : (oppositeLines he).ring ⟨{i}, Finset.singleton_nonempty i⟩ :=
  oppositeMonomial he ⟨_, sub_mem_lineWeights i j⟩

theorem oppositeRatio_self (i : Fin 2) : oppositeRatio he i i = 1 :=
  congrArg (oppositeMonomial he) (Subtype.ext (sub_self (i : ℤ)))

/-- The ratios multiply. -/
theorem oppositeRatio_mul (i j k : Fin 2) (S : {s : Finset (Fin 2) // s.Nonempty})
    (hi : ⟨{i}, Finset.singleton_nonempty i⟩ ≤ S) (hj : ⟨{j}, Finset.singleton_nonempty j⟩ ≤ S) :
    (oppositeLines he).res hi (oppositeRatio he i j) *
      (oppositeLines he).res hj (oppositeRatio he j k) =
        (oppositeLines he).res hi (oppositeRatio he i k) := by
  rw [oppositeRatio, oppositeRatio, oppositeRatio, oppositeLines_res_monomial,
    oppositeLines_res_monomial, oppositeLines_res_monomial, oppositeMonomial_mul]
  exact congrArg (oppositeMonomial he) (Subtype.ext (by
    show ((j : ℤ) - i) + ((k : ℤ) - j) = k - i
    ring))

/-- The intersection of some charts is the locus in each where the others' coordinates are not
zero. -/
theorem isLocalizationAway_prod_oppositeRatio (i : Fin 2) (S : {s : Finset (Fin 2) // s.Nonempty})
    (hi : ⟨{i}, Finset.singleton_nonempty i⟩ ≤ S) :
    letI := ((oppositeLines he).res hi).toRingHom.toAlgebra
    IsLocalization.Away (∏ j ∈ S.1, oppositeRatio he i j) ((oppositeLines he).ring S) := by
  have h1 : ∃ m : lineWeights ⟨{i}, Finset.singleton_nonempty i⟩,
      ∏ j ∈ S.1, oppositeRatio he i j = oppositeMonomial he m ∧ -(m : ℤ) ∈ lineWeights S ∧
        ∀ n ∈ lineWeights S, ∃ k : ℕ,
          k • (m : ℤ) + n ∈ lineWeights ⟨{i}, Finset.singleton_nonempty i⟩ := by
    obtain ⟨S, hS⟩ := S
    obtain rfl | rfl := (by decide : ∀ (i : Fin 2) (S : Finset (Fin 2)), {i} ⊆ S →
      S = {i} ∨ S = Finset.univ) i S hi
    · refine ⟨0, ?_, ?_, fun n hn => ⟨0, ?_⟩⟩
      · rw [Finset.prod_singleton, oppositeRatio_self, oppositeMonomial_zero]
      · exact (neg_zero (G := ℤ)).symm ▸ zero_mem _
      · rwa [zero_smul, zero_add]
    · refine ⟨_, (Fin.prod_univ_two _).trans (oppositeMonomial_mul he _ _),
        mem_lineWeights_of_eq_univ rfl _, fun n _ => ⟨n.natAbs, mem_lineWeights.2 ?_⟩⟩
      obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
      · refine ⟨fun _ => ?_, fun h => absurd (Finset.mem_singleton_self _) h⟩
        show 0 ≤ n.natAbs • ((0 - 0 : ℤ) + (1 - 0)) + n
        rw [nsmul_eq_mul]
        omega
      · refine ⟨fun h => absurd (Finset.mem_singleton_self _) h, fun _ => ?_⟩
        show n.natAbs • ((0 - 1 : ℤ) + (1 - 1)) + n ≤ 0
        rw [nsmul_eq_mul]
        omega
  obtain ⟨m, h2, h3, h4⟩ := h1
  rw [h2]
  exact isLocalizationAway_oppositeLines he hi m h3 h4

/-- The functions on a chart are finite over the algebra which the ratios generate. -/
theorem finite_adjoin_oppositeRatio [Module.Finite ℂ R] (i : Fin 2) :
    Module.Finite (Algebra.adjoin ℂ (Set.range (oppositeRatio he i)))
      ((oppositeLines he).ring ⟨{i}, Finset.singleton_nonempty i⟩) := by
  let f : R →ₗ[ℂ] (oppositeLines he).ring ⟨{i}, Finset.singleton_nonempty i⟩ :=
    { toFun := fun c => AddMonoidAlgebra.single 0 c
      map_add' := fun a b => AddMonoidAlgebra.single_add _ _ _
      map_smul' := fun a b => (AddMonoidAlgebra.smul_single _ _ _).symm }
  refine Module.Finite.of_surjective (f.liftBaseChange
    (Algebra.adjoin ℂ (Set.range (oppositeRatio he i)))) fun x => ?_
  have h1 (n : lineWeights ⟨{i}, Finset.singleton_nonempty i⟩) :
      oppositeMonomial he n ∈ Algebra.adjoin ℂ (Set.range (oppositeRatio he i)) := by
    have h2 : ∃ (k : ℕ) (j : Fin 2), k • ((j : ℤ) - (i : ℤ)) = n := by
      have h3 := mem_lineWeights.1 n.2
      obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
      · have h4 := h3.1 (by decide)
        refine ⟨(n : ℤ).toNat, 1, ?_⟩
        show (n : ℤ).toNat • (1 - 0 : ℤ) = n
        rw [nsmul_eq_mul]
        omega
      · have h4 := h3.2 (by decide)
        refine ⟨(-n : ℤ).toNat, 0, ?_⟩
        show (-n : ℤ).toNat • (0 - 1 : ℤ) = n
        rw [nsmul_eq_mul]
        omega
    obtain ⟨k, j, hk⟩ := h2
    rw [show n = k • ⟨_, sub_mem_lineWeights i j⟩ from Subtype.ext hk.symm, ← oppositeMonomial_pow]
    exact pow_mem (Algebra.subset_adjoin (Set.mem_range_self (f := oppositeRatio he i) j)) k
  refine AddMonoidAlgebra.induction_linear (R := R)
    (M := lineWeights ⟨{i}, Finset.singleton_nonempty i⟩)
    (motive := fun x : (oppositeLines he).ring ⟨{i}, Finset.singleton_nonempty i⟩ =>
      ∃ a, f.liftBaseChange (Algebra.adjoin ℂ (Set.range (oppositeRatio he i))) a = x) x
    ⟨0, map_zero _⟩ ?_ fun n c => ⟨(⟨_, h1 n⟩ : Algebra.adjoin ℂ _) ⊗ₜ c, ?_⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩
  · rw [LinearMap.liftBaseChange_tmul]
    refine (AddMonoidAlgebra.single_mul_single _ _ _ _).trans ?_
    rw [one_mul, add_zero]

/-! ### Homogeneous functions -/

/-- The coefficients of the part of weight `d`. -/
theorem coeff_coeff_oppositeCoaction {M : AddSubmonoid ℤ} (f : AddMonoidAlgebra R M) (d : ℤ)
    (n : M) : ((oppositeCoaction he M f).coeff d).coeff n =
      (if d = n then f.coeff n * e else 0) + if d = -n then f.coeff n * (1 - e) else 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    split_ifs <;> ring
  | single m c =>
    rw [oppositeCoaction_single, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul_T,
      coeff_C_mul_T, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    by_cases hm : m = n
    · subst hm
      congr 1 <;> split_ifs <;> simp
    · congr 1 <;> split_ifs <;> simp [hm]

/-- **No homogeneous function on the first chart cuts out the intersection of the charts**, if the
torus acts with both weights. -/
theorem not_isLocalizationAway_of_mem_piece (h0 : e ≠ 0) (h1 : e ≠ 1) {d : ℤ}
    {g : (oppositeLines he).ring ⟨{0}, Finset.singleton_nonempty 0⟩}
    (hg : g ∈ (oppositeLines he).piece _ d)
    (h : (⟨{0}, Finset.singleton_nonempty 0⟩ : {s : Finset (Fin 2) // s.Nonempty}) ≤
      ⟨Finset.univ, Finset.univ_nonempty⟩) :
    letI := ((oppositeLines he).res h).toRingHom.toAlgebra
    ¬IsLocalization.Away g ((oppositeLines he).ring ⟨Finset.univ, Finset.univ_nonempty⟩) := by
  intro hloc
  let _ := ((oppositeLines he).res h).toRingHom.toAlgebra
  have hu : IsUnit ((oppositeLines he).res h g) := hloc.algebraMap_isUnit
  let f : AddMonoidAlgebra R (lineWeights ⟨{0}, Finset.singleton_nonempty 0⟩) := g
  have hcoeff (n) : f.coeff n = (if d = n then f.coeff n * e else 0) +
      if d = -n then f.coeff n * (1 - e) else 0 := by
    rw [← coeff_coeff_oppositeCoaction he, show oppositeCoaction he _ f = C f * T d from hg,
      coeff_C_mul_T, if_pos rfl]
  have hpos (n : lineWeights ⟨{0}, Finset.singleton_nonempty 0⟩) : 0 ≤ (n : ℤ) :=
    (mem_lineWeights.1 n.2).1 (by decide)
  let k := AddMonoidAlgebra.mapDomainAlgHom R R (AddSubmonoid.inclusion (monotone_lineWeights h))
  have hkill (c : R) (hc : ∀ n, f.coeff n * c = 0) : c = 0 := by
    have h2 : c • f = 0 := by
      ext n
      simpa [mul_comm] using hc n
    obtain ⟨(v : AddMonoidAlgebra R (lineWeights ⟨Finset.univ, Finset.univ_nonempty⟩)), hv⟩ :=
      hu.exists_right_inv
    have h3 : c • (1 : AddMonoidAlgebra R (lineWeights ⟨Finset.univ, Finset.univ_nonempty⟩)) =
        0 := by
      rw [← show k f * v = 1 from hv, ← smul_mul_assoc, ← map_smul, h2, map_zero, zero_mul]
    simpa [AddMonoidAlgebra.one_def] using congrArg (fun x => x.coeff 0) h3
  obtain hd | rfl | hd := lt_trichotomy d 0
  · refine h0 (hkill e fun n => ?_)
    have h2 := hpos n
    rw [hcoeff, if_neg (by omega), zero_add]
    split_ifs
    · rw [mul_assoc, he.one_sub_mul_self, mul_zero]
    · exact zero_mul e
  · have h2 : f = AddMonoidAlgebra.single 0 (f.coeff 0) := by
      ext n
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with hn
      · rw [hn]
      · have h3 : (n : ℤ) ≠ 0 := fun h => hn (Subtype.ext h.symm)
        rw [hcoeff, if_neg (Ne.symm h3), if_neg (by omega), add_zero]
    let m : lineWeights ⟨Finset.univ, Finset.univ_nonempty⟩ :=
      ⟨-1, mem_lineWeights_of_eq_univ rfl _⟩
    obtain ⟨l, a, ha⟩ := IsLocalization.Away.surj g (oppositeMonomial he m)
    have h3 : k f ^ l = AddMonoidAlgebra.single 0 (f.coeff 0 ^ l) := by
      rw [h2]
      refine (congrArg (· ^ l) AddMonoidAlgebra.mapDomain_single).trans ?_
      simp [AddMonoidAlgebra.single_pow]
    have h4 : f.coeff 0 ^ l = 0 := by
      have h5 : AddMonoidAlgebra.single m 1 * k f ^ l = k a := ha
      rw [h3, AddMonoidAlgebra.single_mul_single, add_zero, one_mul] at h5
      have h6 := congrArg (fun x => x.coeff m) h5
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h6
      refine h6.trans (Finsupp.mapDomain_of_notMem_range _ _ ?_)
      rintro ⟨n, hn⟩
      have h7 : (n : ℤ) = -1 := congrArg Subtype.val hn
      have h8 := hpos n
      omega
    have h5 : IsUnit (k f ^ l) := hu.pow l
    rw [h3, h4, AddMonoidAlgebra.single_zero, isUnit_zero_iff] at h5
    have h6 : (0 : R) = 1 := by
      simpa [AddMonoidAlgebra.one_def] using congrArg (fun x => x.coeff 0) h5
    exact h0 (by rw [← mul_one e, ← h6, mul_zero])
  · refine h1 (sub_eq_zero.1 (hkill (1 - e) fun n => ?_)).symm
    have h2 := hpos n
    rw [hcoeff, if_neg (c := d = -n) (by omega), add_zero]
    split_ifs
    · rw [mul_assoc, he.mul_one_sub_self, mul_zero]
    · exact zero_mul _

end FurtherTheory.EquivariantSheaf

end
