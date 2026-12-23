import Canon.Algebra.FreeAlgebra.Completion
import Canon.Algebra.Lie.BakerCampbellHausdorff

noncomputable section

namespace FreeAlgebra

variable (R : Type*) [CommRing R] (X : Type*)

/-- The degree-`k` homogeneous component of a noncommutative polynomial: the `k`-th coefficient of
its image `∑ₖ pₖ tᵏ` in `powerSeriesCompletion R X`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §A.3.1, p. 486
(auxiliary; the printed notion is the graded completion).
Catalogue: qt-not-notation-for-the-graded-completion-of-the-free-algebra. -/
def homogeneousComponent (k : ℕ) : FreeAlgebra R X →+ FreeAlgebra R X :=
  (PowerSeries.coeff k).toAddMonoidHom.comp
    ((powerSeriesCompletion R X).val.comp (toCompletion R X)).toAddMonoidHom

variable {R X}

theorem homogeneousComponent_apply (k : ℕ) (p : FreeAlgebra R X) :
    homogeneousComponent R X k p = PowerSeries.coeff k (toCompletion R X p : PowerSeries _) :=
  rfl

theorem homogeneousComponent_mem (k : ℕ) (p : FreeAlgebra R X) :
    homogeneousComponent R X k p ∈ Submodule.span R (Set.range (ι R)) ^ k :=
  (toCompletion R X p).2 k

theorem toCompletion_of_mem_span {v : FreeAlgebra R X}
    (hv : v ∈ Submodule.span R (Set.range (ι R))) :
    (toCompletion R X v : PowerSeries (FreeAlgebra R X)) = PowerSeries.monomial 1 v := by
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨x, rfl⟩ := hx; exact toCompletion_ι R X x
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

theorem toCompletion_of_mem_pow {j : ℕ} {v : FreeAlgebra R X}
    (hv : v ∈ Submodule.span R (Set.range (ι R)) ^ j) :
    (toCompletion R X v : PowerSeries (FreeAlgebra R X)) = PowerSeries.monomial j v := by
  induction hv using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, Subalgebra.coe_algebraMap, PowerSeries.algebraMap_apply,
      PowerSeries.monomial_zero_eq_C]
  | add x y i _ _ hx hy => simp [hx, hy]
  | mem_mul m hm i x _ hx =>
    rw [map_mul, Subalgebra.coe_mul, hx, toCompletion_of_mem_span hm,
      PowerSeries.monomial_mul_monomial, Nat.succ_eq_add_one, add_comm]

theorem homogeneousComponent_of_mem_pow {j : ℕ} {v : FreeAlgebra R X}
    (hv : v ∈ Submodule.span R (Set.range (ι R)) ^ j) (k : ℕ) :
    homogeneousComponent R X k v = if k = j then v else 0 := by
  rw [homogeneousComponent_apply, toCompletion_of_mem_pow hv, PowerSeries.coeff_monomial]

theorem homogeneousComponent_zero (p : FreeAlgebra R X) :
    homogeneousComponent R X 0 p = algebraMap R _ (algebraMapInv p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [homogeneousComponent_apply, AlgHom.commutes, Subalgebra.coe_algebraMap,
      PowerSeries.algebraMap_apply, PowerSeries.coeff_zero_C, algebraMap_leftInverse]
  | grade1 x =>
    rw [homogeneousComponent_apply, toCompletion_ι, PowerSeries.coeff_monomial, if_neg (by omega),
      algebraMapInv, lift_ι_apply, Pi.zero_apply, map_zero]
  | mul a b ha hb =>
    rw [homogeneousComponent_apply, map_mul, Subalgebra.coe_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← homogeneousComponent_apply, ← homogeneousComponent_apply, ha, hb, map_mul, map_mul]
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add]

theorem homogeneousComponent_eq_zero_of_mem_pow {n : ℕ} {p : FreeAlgebra R X}
    (hp : p ∈ augmentationIdeal R X ^ n) {k : ℕ} (hk : k < n) :
    homogeneousComponent R X k p = 0 := by
  induction n generalizing p k with
  | zero => omega
  | succ n ih =>
    rw [Submodule.pow_succ] at hp
    refine Submodule.mul_induction_on (C := fun p => homogeneousComponent R X k p = 0) hp
      (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [homogeneousComponent_apply, map_mul, Subalgebra.coe_mul, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Finset.mem_antidiagonal] at hq
      rcases Nat.eq_zero_or_pos q.2 with h | h
      · rw [← homogeneousComponent_apply (k := q.2), h, homogeneousComponent_zero,
          RingHom.mem_ker.1 hb, map_zero, mul_zero]
      · rw [← homogeneousComponent_apply (k := q.1), ih ha (by omega), zero_mul]
    · rw [map_add, hx, hy, add_zero]

theorem span_le_augmentationIdeal {v : FreeAlgebra R X}
    (hv : v ∈ Submodule.span R (Set.range (ι R))) : v ∈ augmentationIdeal R X := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    rw [RingHom.mem_ker, algebraMapInv, lift_ι_apply, Pi.zero_apply]
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx => rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hx

theorem mem_augmentationIdeal_pow_of_mem_pow {j : ℕ} {v : FreeAlgebra R X}
    (hv : v ∈ Submodule.span R (Set.range (ι R)) ^ j) {n : ℕ} (hn : n ≤ j) :
    v ∈ augmentationIdeal R X ^ n := by
  induction hv using Submodule.pow_induction_on_left' generalizing n with
  | algebraMap r =>
    rw [Nat.le_zero.1 hn, Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | add x y i _ _ hx hy => exact add_mem (hx hn) (hy hn)
  | mem_mul m hm i x _ hx =>
    rcases n with _ | n
    · rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · rw [zero_add, Submodule.pow_one]
      exact Ideal.mul_mem_right _ _ (span_le_augmentationIdeal hm)
    · rw [Submodule.pow_succ' _ hn'.ne']
      exact Submodule.mul_mem_mul (span_le_augmentationIdeal hm) (hx (by omega))

variable (R X) in
/-- The polynomial `∑ₖ pₖ tᵏ` of the homogeneous components of `p`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §A.3.1, p. 486
(auxiliary; the printed notion is the graded completion).
Catalogue: qt-not-notation-for-the-graded-completion-of-the-free-algebra. -/
def toPolynomial : FreeAlgebra R X →ₐ[R] Polynomial (FreeAlgebra R X) :=
  lift R fun x => Polynomial.monomial 1 (ι R x)

theorem coe_toPolynomial (p : FreeAlgebra R X) :
    ((toPolynomial R X p : Polynomial _) : PowerSeries _) =
      (toCompletion R X p : PowerSeries (FreeAlgebra R X)) := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Subalgebra.coe_algebraMap, Polynomial.algebraMap_apply,
      Polynomial.coe_C, PowerSeries.algebraMap_apply]
  | grade1 x => rw [toPolynomial, lift_ι_apply, Polynomial.coe_monomial, toCompletion_ι]
  | mul a b ha hb => rw [map_mul, Polynomial.coe_mul, ha, hb, map_mul, Subalgebra.coe_mul]
  | add a b ha hb => rw [map_add, Polynomial.coe_add, ha, hb, map_add, Subalgebra.coe_add]

theorem eval₂_toPolynomial (p : FreeAlgebra R X) :
    Polynomial.eval₂RingHom' (RingHom.id _) 1 (fun a => Commute.one_right a)
      (toPolynomial R X p) = p := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Polynomial.algebraMap_apply]
    exact Polynomial.eval₂_C _ _
  | grade1 x =>
    rw [toPolynomial, lift_ι_apply]
    exact (Polynomial.eval₂_monomial _ _).trans (by rw [one_pow, mul_one, RingHom.id_apply])
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem sub_sum_homogeneousComponent_mem (p : FreeAlgebra R X) (n : ℕ) :
    p - ∑ k ∈ Finset.range n, homogeneousComponent R X k p ∈ augmentationIdeal R X ^ n := by
  set N := max n ((toPolynomial R X p).natDegree + 1)
  have hN : (toPolynomial R X p).natDegree < N := by omega
  have hp : p = ∑ k ∈ Finset.range N, homogeneousComponent R X k p := by
    conv_lhs => rw [← eval₂_toPolynomial p]
    refine (Polynomial.eval₂_eq_sum_range' _ hN _).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [one_pow, mul_one, RingHom.id_apply, homogeneousComponent_apply, ← coe_toPolynomial,
      Polynomial.coeff_coe]
  have hs : p - ∑ k ∈ Finset.range n, homogeneousComponent R X k p =
      ∑ k ∈ Finset.Ico n N, homogeneousComponent R X k p := by
    rw [sub_eq_iff_eq_add', Finset.sum_range_add_sum_Ico _ (le_max_left n _)]; exact hp
  rw [hs]
  exact Submodule.sum_mem _ fun k hk => mem_augmentationIdeal_pow_of_mem_pow
    (homogeneousComponent_mem k p) (Finset.mem_Ico.1 hk).1

theorem homogeneousComponent_congr {n k : ℕ} (hk : k < n) {p q : FreeAlgebra R X}
    (h : Ideal.Quotient.mk (augmentationIdeal R X ^ n) p = Ideal.Quotient.mk _ q) :
    homogeneousComponent R X k p = homogeneousComponent R X k q := by
  rw [Ideal.Quotient.eq] at h
  rw [← sub_eq_zero, ← map_sub, homogeneousComponent_eq_zero_of_mem_pow h hk]

theorem mk_eq_of_mem_completion {f : ∀ n : ℕ, Truncation R X n} (hf : f ∈ completion R X)
    {m n : ℕ} (h : m ≤ n) {p : FreeAlgebra R X}
    (hp : Ideal.Quotient.mk (augmentationIdeal R X ^ n) p = f n) :
    Ideal.Quotient.mk (augmentationIdeal R X ^ m) p = f m := by
  induction n, h using Nat.le_induction with
  | base => exact hp
  | succ n _ ih =>
    apply ih
    rw [← (mem_completion R X).1 hf n, ← hp, Ideal.Quotient.factor_mk]

variable (R X) in
/-- The series `∑ₖ fₖ tᵏ` of a compatible family `f`: its degree-`k` term is the degree-`k`
component of any lift of `f (k + 1)`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §A.3.1, p. 486
(auxiliary; the printed notion is the graded completion).
Catalogue: qt-not-notation-for-the-graded-completion-of-the-free-algebra. -/
def completionSeries (f : completion R X) : PowerSeries (FreeAlgebra R X) :=
  PowerSeries.mk fun k =>
    homogeneousComponent R X k (Function.surjInv Ideal.Quotient.mk_surjective (f.1 (k + 1)))

theorem coeff_completionSeries (f : completion R X) {n k : ℕ} (hk : k < n) {p : FreeAlgebra R X}
    (hp : Ideal.Quotient.mk (augmentationIdeal R X ^ n) p = f.1 n) :
    PowerSeries.coeff k (completionSeries R X f) =
      PowerSeries.coeff k (toCompletion R X p : PowerSeries (FreeAlgebra R X)) := by
  rw [completionSeries, PowerSeries.coeff_mk, ← homogeneousComponent_apply]
  refine homogeneousComponent_congr (Nat.lt_succ_self k) ?_
  rw [Function.surjInv_eq Ideal.Quotient.mk_surjective, mk_eq_of_mem_completion f.2 hk hp]

variable (R X) in
/-- The algebra map from the inverse limit to the series: the degree-`k` term of the image of a
compatible family `f` is the degree-`k` component of a lift of `f (k + 1)`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §A.3.1, p. 486
(auxiliary; the printed notion is the graded completion).
Catalogue: qt-not-notation-for-the-graded-completion-of-the-free-algebra. -/
def completionToPowerSeriesCompletion : completion R X →ₐ[R] powerSeriesCompletion R X where
  toFun f := ⟨completionSeries R X f, fun k => by
    rw [completionSeries, PowerSeries.coeff_mk]; exact homogeneousComponent_mem _ _⟩
  map_one' := by
    refine Subtype.ext (PowerSeries.ext fun k => ?_)
    rw [coeff_completionSeries 1 (Nat.lt_succ_self k) (p := 1) (by rw [map_one]; rfl), map_one]
  map_mul' f g := by
    refine Subtype.ext (PowerSeries.ext fun k => ?_)
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.1 (k + 1))
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (g.1 (k + 1))
    rw [coeff_completionSeries (f * g) (Nat.lt_succ_self k) (p := p * q)
      (by rw [map_mul, hp, hq]; rfl), map_mul, Subalgebra.coe_mul, Subalgebra.coe_mul,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [coeff_completionSeries f (n := k + 1) (by omega) hp,
      coeff_completionSeries g (n := k + 1) (by omega) hq]
  map_zero' := by
    refine Subtype.ext (PowerSeries.ext fun k => ?_)
    rw [coeff_completionSeries 0 (Nat.lt_succ_self k) (p := 0) (by rw [map_zero]; rfl), map_zero]
  map_add' f g := by
    refine Subtype.ext (PowerSeries.ext fun k => ?_)
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.1 (k + 1))
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (g.1 (k + 1))
    rw [coeff_completionSeries (f + g) (Nat.lt_succ_self k) (p := p + q)
      (by rw [map_add, hp, hq]; rfl), map_add, Subalgebra.coe_add, Subalgebra.coe_add, map_add,
      map_add, coeff_completionSeries f (Nat.lt_succ_self k) hp,
      coeff_completionSeries g (Nat.lt_succ_self k) hq]
  commutes' r := by
    refine Subtype.ext (PowerSeries.ext fun k => ?_)
    rw [coeff_completionSeries _ (Nat.lt_succ_self k) (p := algebraMap R _ r)
      (by rw [Ideal.Quotient.mk_algebraMap]; rfl), AlgHom.commutes]

theorem completionToPowerSeriesCompletion_injective :
    Function.Injective (completionToPowerSeriesCompletion R X) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun n => ?_)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.1 n)
  have h0 : ∀ k < n, homogeneousComponent R X k p = 0 := fun k hk => by
    rw [homogeneousComponent_apply, ← coeff_completionSeries f hk hp]
    exact congrArg (fun g : powerSeriesCompletion R X => PowerSeries.coeff k
      (g : PowerSeries (FreeAlgebra R X))) hf
  have h := sub_sum_homogeneousComponent_mem p n
  rw [Finset.sum_eq_zero fun k hk => h0 k (Finset.mem_range.1 hk), sub_zero] at h
  rw [← hp, Ideal.Quotient.eq_zero_iff_mem.2 h]
  rfl

theorem completionToPowerSeriesCompletion_surjective :
    Function.Surjective (completionToPowerSeriesCompletion R X) := by
  intro g
  have hg : ∀ k, PowerSeries.coeff k (g : PowerSeries (FreeAlgebra R X)) ∈
      Submodule.span R (Set.range (ι R)) ^ k := g.2
  refine ⟨ ⟨fun n => Ideal.Quotient.mk _
    (∑ k ∈ Finset.range n, PowerSeries.coeff k (g : PowerSeries (FreeAlgebra R X))),
    (mem_completion R X).2 fun n => ?_⟩, Subtype.ext (PowerSeries.ext fun k => ?_)⟩
  · rw [Ideal.Quotient.factor_mk, Finset.sum_range_succ, map_add,
      Ideal.Quotient.eq_zero_iff_mem.2 (mem_augmentationIdeal_pow_of_mem_pow (hg n) le_rfl),
      add_zero]
  · change PowerSeries.coeff k (completionSeries R X _) = _
    rw [coeff_completionSeries _ (Nat.lt_succ_self k) rfl, ← homogeneousComponent_apply,
      map_sum, Finset.sum_congr rfl fun j _ => homogeneousComponent_of_mem_pow (hg j) k,
      Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.lt_succ_self k))]

variable (R X) in
/-- The agreement of the two realisations of the graded completion `R⟨⟨X⟩⟩`: the inverse limit
`FreeAlgebra.completion R X` of the truncations `R⟨X⟩ ⧸ J^n` and the series
`FreeAlgebra.powerSeriesCompletion R X` with degree-`n` coefficients are isomorphic `R`-algebras;
the degree-`k` term of the image of a compatible family `f` is the degree-`k` homogeneous
component of any lift of `f (k + 1)`. The isomorphism is ours: the cited page only names the graded
completion and prints no comparison of realisations.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §A.3.1, p. 486.
Catalogue: qt-not-notation-for-the-graded-completion-of-the-free-algebra. -/
def completionEquivPowerSeriesCompletion :
    completion R X ≃ₐ[R] powerSeriesCompletion R X :=
  AlgEquiv.ofBijective (completionToPowerSeriesCompletion R X)
    ⟨completionToPowerSeriesCompletion_injective, completionToPowerSeriesCompletion_surjective⟩

end FreeAlgebra
