/-
The specialisation of the parameters of the polynomial representation.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Representation
import Canon.Lemmas.DAHA.TypeA.Stable.StableValues
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Specialisation of the parameters

For parameters `c₀`, `v₀` in a field `K₀` and `c`, `v` in a field `K` the pairs of values of the
integer Laurent polynomials in two variables form a subring of `K₀ × K`; if the monomials in
`c₀`, `v₀` are independent it is the graph of a partial map.  A Laurent polynomial lifts another
if the coefficients are such pairs, and the operators of the polynomial representation at the two
parameters carry liftings to liftings.

## Main definitions

* `DAHA.TypeA.parameterPairs`: the subring of pairs.
* `DAHA.TypeA.LaurentLifts`, `DAHA.TypeA.OperatorLifts`, `DAHA.TypeA.AlgebraLifts`: liftings of
  Laurent polynomials, operators and elements of the algebra.

## Main results

* `DAHA.TypeA.algebraLifts_yLaurent`: `f(Y)` lifts when `f` does.
* `DAHA.TypeA.laurentLifts_minusTwist`: the twist lifts.
-/

noncomputable section

namespace DAHA.TypeA

variable {K₀ K : Type*} [Field K₀] [Field K] {n : ℕ}

/-- An algebra map of Laurent polynomials sends an inverse monomial to the inverse. -/
theorem algHom_mon_neg {R : Type*} [Ring R] [_root_.Algebra K R] (F : Laurent K n →ₐ[K] R)
    {a : Exponent n} {u : Rˣ} (h : F (mon a) = u) : F (mon (-a)) = ↑u⁻¹ := by
  refine left_inv_eq_right_inv (a := (u : R)) ?_ (Units.mul_inv u)
  rw [← h, ← map_mul, mon_mul, neg_add_cancel, mon_zero, map_one]

/-- The divided difference of a monomial. -/
theorem dividedDifference_basisMon (i : Fin n) (a : Exponent n) :
    dividedDifference i (mon a : Laurent K n) =
      mon a * geomQuotient (root i) (a i.succ - a i.castSucc) := by
  have h : (mon a : Laurent K n) = AddMonoidAlgebra.basis (Exponent n) K a := by
    simp [mon, AddMonoidAlgebra.basis_apply]
  conv_lhs => rw [dividedDifference, h, Module.Basis.constr_basis]

/-- The inverse shift of a monomial. -/
theorem shift_symm_basisMon (q e : Kˣ) (a : Exponent n) :
    (scaledShift q e).symm (mon a : Laurent K n) =
      (↑(shiftScalar q e ((rotate n).symm a))⁻¹ : K) • mon ((rotate n).symm a) := by
  simp [scaledShift_symm_single, shiftInvHom, mon, AddMonoidAlgebra.smul_single]

/-- The image of `X_(k+1)` under `τ₋`. -/
theorem map_xHom_x {q e v : Kˣ} (c : Kˣ) (k : ℕ) :
    Units.map ((xHom c : ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) :
      ScaledAlgebra n q e v →* ScaledAlgebra n q e v) (x k) =
      Words.lift tUnit (scalar _ c * y 0 * xUnit) k := by
  obtain ⟨hx, -, ht⟩ := xHom_apply (n := n) (q := q) (e := e) (v := v) c
  rw [x, Words.map_lift, hx]
  exact congrArg (fun t => Words.lift t _ k) (funext ht)

/-! ### The pairs of values -/

/-- The substitution of two units into the integer Laurent polynomials in two variables. -/
def parameterEval (c v : Kˣ) : AddMonoidAlgebra ℤ (ℤ × ℤ) →+* K :=
  (AddMonoidAlgebra.lift ℤ K (ℤ × ℤ)
    { toFun := fun p => ((c ^ p.toAdd.1 * v ^ p.toAdd.2 : Kˣ) : K)
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, Units.val_mul]
        ring }).toRingHom

/-- The value of a monomial. -/
theorem parameterEval_single (c v : Kˣ) (p : ℤ × ℤ) :
    parameterEval c v (AddMonoidAlgebra.single p 1) = ((c ^ p.1 * v ^ p.2 : Kˣ) : K) := by
  simp [parameterEval, AddMonoidAlgebra.lift_single]

/-- The pairs of values of one integer Laurent polynomial at two parameters. -/
def parameterPairs (c₀ v₀ : K₀ˣ) (c v : Kˣ) : Subring (K₀ × K) :=
  ((parameterEval c₀ v₀).prod (parameterEval c v)).range

/-- Independent parameters determine the polynomial. -/
theorem parameterEval_injective {c v : Kˣ} (h : IndependentParameters c v) :
    Function.Injective (parameterEval c v) := by
  intro f g hfg
  refine AddMonoidAlgebra.ext (h ?_)
  simp only [parameterEval, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AddMonoidAlgebra.lift_apply] at hfg
  simpa only [Finsupp.linearCombination_apply, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd] using hfg

/-- **Independent parameters make the pairs the graph of a map.** -/
theorem parameterPairs_unique {c₀ v₀ : K₀ˣ} {c v : Kˣ} (h : IndependentParameters c₀ v₀) {x : K₀}
    {y y' : K} (hy : (x, y) ∈ parameterPairs c₀ v₀ c v)
    (hy' : (x, y') ∈ parameterPairs c₀ v₀ c v) : y = y' := by
  obtain ⟨R, hR⟩ := hy
  obtain ⟨R', hR'⟩ := hy'
  simp only [RingHom.prod_apply, Prod.mk.injEq] at hR hR'
  rw [← hR.2, ← hR'.2, parameterEval_injective h (hR.1.trans hR'.1.symm)]

/-- The units `u₀`, `u` and their inverses are pairs of values in `S`. -/
def UnitLifts (S : Subring (K₀ × K)) (u₀ : K₀ˣ) (u : Kˣ) : Prop :=
  ((u₀ : K₀), (u : K)) ∈ S ∧ ((↑u₀⁻¹ : K₀), (↑u⁻¹ : K)) ∈ S

variable {S : Subring (K₀ × K)}

/-- Lifts of units multiply. -/
theorem UnitLifts.mul {u₀ w₀ : K₀ˣ} {u w : Kˣ} (h : UnitLifts S u₀ u) (h' : UnitLifts S w₀ w) :
    UnitLifts S (u₀ * w₀) (u * w) := by
  refine ⟨?_, ?_⟩
  · simpa only [Units.val_mul, Prod.mk_mul_mk] using S.mul_mem h.1 h'.1
  · simpa only [mul_inv_rev, Units.val_mul, Prod.mk_mul_mk] using S.mul_mem h'.2 h.2

/-- One lifts one. -/
theorem unitLifts_one : UnitLifts S (1 : K₀ˣ) (1 : Kˣ) := by
  refine ⟨?_, ?_⟩
  · rw [Units.val_one, Units.val_one]
    exact S.one_mem
  · rw [inv_one, inv_one, Units.val_one, Units.val_one]
    exact S.one_mem

/-- Lifts of units invert. -/
theorem UnitLifts.inv {u₀ : K₀ˣ} {u : Kˣ} (h : UnitLifts S u₀ u) : UnitLifts S u₀⁻¹ u⁻¹ :=
  ⟨h.2, by simpa using h.1⟩

/-- Lifts of units have powers. -/
theorem UnitLifts.zpow {u₀ : K₀ˣ} {u : Kˣ} (h : UnitLifts S u₀ u) (m : ℤ) :
    UnitLifts S (u₀ ^ m) (u ^ m) := by
  induction m with
  | zero => simpa using unitLifts_one
  | succ k ih => simpa only [zpow_add_one] using ih.mul h
  | pred k ih => simpa only [zpow_sub_one] using ih.mul h.inv

/-- Lifts of finite products of units. -/
theorem UnitLifts.prod {ι : Type*} (s : Finset ι) {u₀ : ι → K₀ˣ} {u : ι → Kˣ}
    (h : ∀ i ∈ s, UnitLifts S (u₀ i) (u i)) : UnitLifts S (∏ i ∈ s, u₀ i) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using unitLifts_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The two parameters and their inverses are pairs of values. -/
theorem unitLifts_parameters (c₀ v₀ : K₀ˣ) (c v : Kˣ) :
    UnitLifts (parameterPairs c₀ v₀ c v) c₀ c ∧ UnitLifts (parameterPairs c₀ v₀ c v) v₀ v := by
  have h : ∀ a b : ℤ, (((c₀ ^ a * v₀ ^ b : K₀ˣ) : K₀), ((c ^ a * v ^ b : Kˣ) : K)) ∈
      parameterPairs c₀ v₀ c v := fun a b =>
    ⟨AddMonoidAlgebra.single (a, b) 1, by simp [parameterEval_single]⟩
  exact ⟨⟨by simpa using h 1 0, by simpa using h (-1) 0⟩,
    by simpa using h 0 1, by simpa using h 0 (-1)⟩

/-! ### Laurent polynomials -/

/-- The coefficients of `f` and `g` are pairs of values in `S`. -/
def LaurentLifts (S : Subring (K₀ × K)) (f : Laurent K₀ n) (g : Laurent K n) : Prop :=
  ∀ a, (f.coeff a, g.coeff a) ∈ S

/-- Zero lifts zero. -/
theorem laurentLifts_zero : LaurentLifts S (0 : Laurent K₀ n) 0 := fun a => by
  rw [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_zero]
  exact S.zero_mem

/-- A monomial lifts itself. -/
theorem laurentLifts_mon (a : Exponent n) :
    LaurentLifts S (mon a : Laurent K₀ n) (mon a) := fun b => by
  classical
  simp only [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  exacts [S.one_mem, S.zero_mem]

/-- Lifts add. -/
theorem LaurentLifts.add {f f' : Laurent K₀ n} {g g' : Laurent K n} (h : LaurentLifts S f g)
    (h' : LaurentLifts S f' g') : LaurentLifts S (f + f') (g + g') :=
  fun a => S.add_mem (h a) (h' a)

/-- Lifts of negatives. -/
theorem LaurentLifts.neg {f : Laurent K₀ n} {g : Laurent K n} (h : LaurentLifts S f g) :
    LaurentLifts S (-f) (-g) :=
  fun a => S.neg_mem (h a)

/-- Lifts of differences. -/
theorem LaurentLifts.sub {f f' : Laurent K₀ n} {g g' : Laurent K n} (h : LaurentLifts S f g)
    (h' : LaurentLifts S f' g') : LaurentLifts S (f - f') (g - g') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Lifts of multiples. -/
theorem LaurentLifts.smul {x : K₀} {y : K} {f : Laurent K₀ n} {g : Laurent K n}
    (hc : (x, y) ∈ S) (h : LaurentLifts S f g) : LaurentLifts S (x • f) (y • g) :=
  fun a => S.mul_mem hc (h a)

/-- Lifts of finite sums. -/
theorem LaurentLifts.sum {ι : Type*} {s : Finset ι} {f : ι → Laurent K₀ n} {g : ι → Laurent K n}
    (h : ∀ i ∈ s, LaurentLifts S (f i) (g i)) :
    LaurentLifts S (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => exact laurentLifts_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Both polynomials are sums of monomials over one finite set of exponents. -/
theorem exists_sum_smul_mon (f : Laurent K₀ n) (g : Laurent K n) :
    ∃ s : Finset (Exponent n),
      f = ∑ a ∈ s, f.coeff a • mon a ∧ g = ∑ a ∈ s, g.coeff a • mon a := by
  classical
  refine ⟨f.coeff.support ∪ g.coeff.support, ?_, ?_⟩
  · conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
    rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun a _ => by simp)]
    exact Finset.sum_congr rfl fun a _ => by simp [mon, AddMonoidAlgebra.smul_single]
  · conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single g]
    rw [Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (fun a _ => by simp)]
    exact Finset.sum_congr rfl fun a _ => by simp [mon, AddMonoidAlgebra.smul_single]

/-- Lifts of products. -/
theorem LaurentLifts.mul {f f' : Laurent K₀ n} {g g' : Laurent K n} (h : LaurentLifts S f g)
    (h' : LaurentLifts S f' g') : LaurentLifts S (f * f') (g * g') := by
  obtain ⟨s, hf, hg⟩ := exists_sum_smul_mon f g
  obtain ⟨t, hf', hg'⟩ := exists_sum_smul_mon f' g'
  rw [hf, hg, hf', hg', Finset.sum_mul_sum, Finset.sum_mul_sum]
  refine .sum fun a _ => .sum fun b _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mon_mul, mon_mul]
  exact (laurentLifts_mon _).smul (S.mul_mem (h a) (h' b))

/-- The values of lifts at two characters with lifted values of the monomials. -/
theorem LaurentLifts.map_mem {χ₀ : Laurent K₀ n →ₐ[K₀] K₀} {χ : Laurent K n →ₐ[K] K}
    (hχ : ∀ a, (χ₀ (mon a), χ (mon a)) ∈ S) {f : Laurent K₀ n} {g : Laurent K n}
    (h : LaurentLifts S f g) : (χ₀ f, χ g) ∈ S := by
  obtain ⟨s, hf, hg⟩ := exists_sum_smul_mon f g
  rw [hf, hg, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [show ((∑ a ∈ s, f.coeff a * χ₀ (mon a), ∑ a ∈ s, g.coeff a * χ (mon a)) : K₀ × K) =
    ∑ a ∈ s, ((f.coeff a * χ₀ (mon a), g.coeff a * χ (mon a)) : K₀ × K) from
      Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])]
  exact S.sum_mem fun a _ => S.mul_mem (h a) (hχ a)

/-! ### Operators -/

/-- The operator `L` carries liftings to liftings over `L'`. -/
def OperatorLifts (S : Subring (K₀ × K)) (L : Module.End K₀ (Laurent K₀ n))
    (L' : Module.End K (Laurent K n)) : Prop :=
  ∀ f g, LaurentLifts S f g → LaurentLifts S (L f) (L' g)

/-- It is enough to look at monomials. -/
theorem operatorLifts_of_mon {L : Module.End K₀ (Laurent K₀ n)}
    {L' : Module.End K (Laurent K n)}
    (h : ∀ a, LaurentLifts S (L (mon a)) (L' (mon a))) : OperatorLifts S L L' := by
  intro f g hfg
  obtain ⟨s, hf, hg⟩ := exists_sum_smul_mon f g
  rw [hf, hg, map_sum, map_sum]
  exact .sum fun a _ => by rw [map_smul, map_smul]; exact (h a).smul (hfg a)

/-- Both an invertible operator and its inverse lift. -/
def UnitOperatorLifts (S : Subring (K₀ × K)) (W : (Module.End K₀ (Laurent K₀ n))ˣ)
    (W' : (Module.End K (Laurent K n))ˣ) : Prop :=
  OperatorLifts S W.val W'.val ∧ OperatorLifts S (W⁻¹).val (W'⁻¹).val

variable {v₀ q₀ e₀ : K₀ˣ} {v q e : Kˣ}

/-- The Demazure–Lusztig operators lift. -/
theorem unitOperatorLifts_heckeUnit (hv : UnitLifts S v₀ v) (i : ℕ) :
    UnitOperatorLifts S (heckeUnit (n := n) v₀ i) (heckeUnit (n := n) v i) := by
  by_cases hi : i < n
  swap
  · simp only [UnitOperatorLifts, heckeUnit, dif_neg hi, inv_one, Units.val_one]
    exact ⟨fun f g h => h, fun f g h => h⟩
  have hc : ((v₀ : K₀) - ↑v₀⁻¹, (v : K) - ↑v⁻¹) ∈ S := by
    simpa only [Prod.mk_sub_mk] using S.sub_mem hv.1 hv.2
  have hgeom : ∀ (α a : Exponent n) (d : ℤ),
      LaurentLifts S (mon a * geomQuotient α d : Laurent K₀ n) (mon a * geomQuotient α d) := by
    intro α a d
    refine (laurentLifts_mon a).mul ?_
    rcases d with d | d
    · simp only [geomQuotient]
      exact .sum fun k _ => laurentLifts_mon _
    · simp only [geomQuotient]
      exact (LaurentLifts.sum fun k _ => laurentLifts_mon _).neg
  have hT : OperatorLifts S (demazureLusztig v₀ (⟨i, hi⟩ : Fin n))
      (demazureLusztig v (⟨i, hi⟩ : Fin n)) := operatorLifts_of_mon fun a => by
    simp only [demazureLusztig, LinearMap.add_apply, LinearMap.smul_apply,
      AlgEquiv.toLinearMap_apply, simpleSwap_mon, dividedDifference_basisMon]
    exact ((laurentLifts_mon _).smul hv.1).add ((hgeom _ _ _).smul hc)
  refine ⟨fun f g h => ?_, fun f g h => ?_⟩
  · rw [heckeUnit_apply v₀ hi, heckeUnit_apply v hi]
    exact hT f g h
  · rw [heckeUnit_inv_apply v₀ hi, heckeUnit_inv_apply v hi]
    exact (hT f g h).sub (h.smul hc)

/-- The shift lifts. -/
theorem unitOperatorLifts_shiftUnit (hq : UnitLifts S q₀ q) (he : UnitLifts S e₀ e) :
    UnitOperatorLifts S (shiftUnit (n := n) q₀ e₀) (shiftUnit (n := n) q e) := by
  have hs : ∀ a : Exponent n, UnitLifts S (shiftScalar q₀ e₀ a) (shiftScalar q e a) := fun a =>
    (he.zpow _).mul (hq.zpow _)
  refine ⟨operatorLifts_of_mon fun a => ?_, operatorLifts_of_mon fun a => ?_⟩
  · rw [shiftUnit_apply, shiftUnit_apply, shift_mon, shift_mon]
    exact (laurentLifts_mon _).smul (hs a).1
  · show LaurentLifts S ((scaledShift q₀ e₀).symm (mon a)) ((scaledShift q e).symm (mon a))
    rw [shift_symm_basisMon, shift_symm_basisMon]
    exact (laurentLifts_mon _).smul (hs _).2

/-! ### The algebra -/

/-- The actions of two elements of the algebras carry liftings to liftings. -/
def AlgebraLifts (S : Subring (K₀ × K)) (H : ScaledAlgebra n q₀ e₀ v₀) (H' : ScaledAlgebra n q e v) : Prop :=
  OperatorLifts S (scaledRep n q₀ e₀ v₀ H) (scaledRep n q e v H')

/-- Both an invertible element and its inverse lift. -/
def UnitAlgebraLifts (S : Subring (K₀ × K)) (W : (ScaledAlgebra n q₀ e₀ v₀)ˣ)
    (W' : (ScaledAlgebra n q e v)ˣ) : Prop :=
  AlgebraLifts S (W : ScaledAlgebra n q₀ e₀ v₀) (W' : ScaledAlgebra n q e v) ∧
    AlgebraLifts S (↑W⁻¹ : ScaledAlgebra n q₀ e₀ v₀) (↑W'⁻¹ : ScaledAlgebra n q e v)

/-- Lifts of products. -/
theorem AlgebraLifts.mul {H J : ScaledAlgebra n q₀ e₀ v₀} {H' J' : ScaledAlgebra n q e v}
    (h : AlgebraLifts S H H') (h' : AlgebraLifts S J J') : AlgebraLifts S (H * J) (H' * J') := by
  intro f g hfg
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  exact h _ _ (h' f g hfg)

/-- One lifts one. -/
theorem algebraLifts_one : AlgebraLifts S (1 : ScaledAlgebra n q₀ e₀ v₀) (1 : ScaledAlgebra n q e v) := by
  intro f g hfg
  rwa [map_one, map_one, Module.End.one_apply, Module.End.one_apply]

/-- Lifts of multiples. -/
theorem AlgebraLifts.smul {x : K₀} {y : K} {H : ScaledAlgebra n q₀ e₀ v₀} {H' : ScaledAlgebra n q e v}
    (hc : (x, y) ∈ S) (h : AlgebraLifts S H H') : AlgebraLifts S (x • H) (y • H') := by
  intro f g hfg
  rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
  exact (h _ _ hfg).smul hc

/-- Lifts of finite sums. -/
theorem AlgebraLifts.sum {ι : Type*} {s : Finset ι} {H : ι → ScaledAlgebra n q₀ e₀ v₀}
    {H' : ι → ScaledAlgebra n q e v} (h : ∀ i ∈ s, AlgebraLifts S (H i) (H' i)) :
    AlgebraLifts S (∑ i ∈ s, H i) (∑ i ∈ s, H' i) := by
  intro f g hfg
  rw [map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  exact .sum fun i hi => h i hi f g hfg

/-- Lifts of invertible elements multiply. -/
theorem UnitAlgebraLifts.mul {W V : (ScaledAlgebra n q₀ e₀ v₀)ˣ} {W' V' : (ScaledAlgebra n q e v)ˣ}
    (h : UnitAlgebraLifts S W W') (h' : UnitAlgebraLifts S V V') :
    UnitAlgebraLifts S (W * V) (W' * V') := by
  refine ⟨?_, ?_⟩
  · simpa only [Units.val_mul] using h.1.mul h'.1
  · simpa only [mul_inv_rev, Units.val_mul] using h'.2.mul h.2

/-- Lifts of invertible elements invert. -/
theorem UnitAlgebraLifts.inv {W : (ScaledAlgebra n q₀ e₀ v₀)ˣ} {W' : (ScaledAlgebra n q e v)ˣ}
    (h : UnitAlgebraLifts S W W') : UnitAlgebraLifts S W⁻¹ W'⁻¹ :=
  ⟨h.2, by simpa using h.1⟩

/-- The unit one lifts one. -/
theorem unitAlgebraLifts_one :
    UnitAlgebraLifts S (1 : (ScaledAlgebra n q₀ e₀ v₀)ˣ) (1 : (ScaledAlgebra n q e v)ˣ) := by
  refine ⟨?_, ?_⟩ <;> simpa using algebraLifts_one

/-- A scalar lifts. -/
theorem unitAlgebraLifts_scalar {u₀ : K₀ˣ} {u : Kˣ} (h : UnitLifts S u₀ u) :
    UnitAlgebraLifts S (scalar (ScaledAlgebra n q₀ e₀ v₀) u₀) (scalar (ScaledAlgebra n q e v) u) := by
  refine ⟨?_, ?_⟩
  · simpa [scalar, Algebra.algebraMap_eq_smul_one] using algebraLifts_one.smul h.1
  · simpa [scalar, Algebra.algebraMap_eq_smul_one, ← map_inv] using algebraLifts_one.smul h.2

/-- An element lifts if its action does. -/
theorem unitAlgebraLifts_of_map {W : (ScaledAlgebra n q₀ e₀ v₀)ˣ} {W' : (ScaledAlgebra n q e v)ˣ}
    {U : (Module.End K₀ (Laurent K₀ n))ˣ} {U' : (Module.End K (Laurent K n))ˣ}
    (hU : Units.map (scaledRep n q₀ e₀ v₀ :
      ScaledAlgebra n q₀ e₀ v₀ →* Module.End K₀ (Laurent K₀ n)) W = U)
    (hU' : Units.map (scaledRep n q e v :
      ScaledAlgebra n q e v →* Module.End K (Laurent K n)) W' = U')
    (h : UnitOperatorLifts S U U') : UnitAlgebraLifts S W W' := by
  subst hU hU'
  exact h

/-- The generators lift. -/
theorem unitAlgebraLifts_generators (hq : UnitLifts S q₀ q) (he : UnitLifts S e₀ e)
    (hv : UnitLifts S v₀ v) :
    UnitAlgebraLifts S (xUnit : (ScaledAlgebra n q₀ e₀ v₀)ˣ) (xUnit : (ScaledAlgebra n q e v)ˣ) ∧
      UnitAlgebraLifts S (piUnit : (ScaledAlgebra n q₀ e₀ v₀)ˣ) (piUnit : (ScaledAlgebra n q e v)ˣ) ∧
        ∀ i, UnitAlgebraLifts S (tUnit i : (ScaledAlgebra n q₀ e₀ v₀)ˣ)
          (tUnit i : (ScaledAlgebra n q e v)ˣ) := by
  obtain ⟨hx, hp, ht⟩ := polynomialRep_units n q₀ e₀ v₀
  obtain ⟨hx', hp', ht'⟩ := polynomialRep_units n q e v
  refine ⟨unitAlgebraLifts_of_map hx hx' ⟨fun f g h => ?_, fun f g h => ?_⟩,
    unitAlgebraLifts_of_map hp hp' (unitOperatorLifts_shiftUnit hq he),
    fun i => unitAlgebraLifts_of_map (ht i) (ht' i) (unitOperatorLifts_heckeUnit hv i)⟩
  · rw [monUnit_apply, monUnit_apply]
    exact (laurentLifts_mon _).mul h
  · exact (laurentLifts_mon (-eps 0)).mul h

/-- A property of pairs that is closed under products holds on the descending words. -/
theorem unitAlgebraLifts_down {t : ℕ → (ScaledAlgebra n q₀ e₀ v₀)ˣ} {t' : ℕ → (ScaledAlgebra n q e v)ˣ}
    (ht : ∀ i, UnitAlgebraLifts S (t i) (t' i)) (k : ℕ) :
    UnitAlgebraLifts S (Words.down t k) (Words.down t' k) := by
  induction k with
  | zero => exact unitAlgebraLifts_one
  | succ k ih => exact (ht k).mul ih

/-- The words `X_(k+1)` lift. -/
theorem unitAlgebraLifts_lift {t : ℕ → (ScaledAlgebra n q₀ e₀ v₀)ˣ} {t' : ℕ → (ScaledAlgebra n q e v)ˣ}
    {x₀ : (ScaledAlgebra n q₀ e₀ v₀)ˣ} {x' : (ScaledAlgebra n q e v)ˣ}
    (ht : ∀ i, UnitAlgebraLifts S (t i) (t' i)) (hx : UnitAlgebraLifts S x₀ x') (k : ℕ) :
    UnitAlgebraLifts S (Words.lift t x₀ k) (Words.lift t' x' k) := by
  induction k with
  | zero => rwa [Words.lift_zero, Words.lift_zero]
  | succ k ih =>
    rw [Words.lift_succ, Words.lift_succ]
    exact ((ht k).mul ih).mul (ht k)

/-- The elements `Y_(k+1)` lift. -/
theorem unitAlgebraLifts_y (hq : UnitLifts S q₀ q) (he : UnitLifts S e₀ e)
    (hv : UnitLifts S v₀ v) (k : ℕ) :
    UnitAlgebraLifts S (y k : (ScaledAlgebra n q₀ e₀ v₀)ˣ) (y k : (ScaledAlgebra n q e v)ˣ) := by
  obtain ⟨-, hp, ht⟩ := unitAlgebraLifts_generators (n := n) hq he hv
  induction k with
  | zero => exact hp.mul (unitAlgebraLifts_down ht n)
  | succ k ih => exact ((ht k).inv.mul ih).mul (ht k).inv

/-- An algebra map of monomials lifts if it does on the variables and their inverses. -/
theorem algebraLifts_of_eps {F₀ : Laurent K₀ n →ₐ[K₀] ScaledAlgebra n q₀ e₀ v₀}
    {F : Laurent K n →ₐ[K] ScaledAlgebra n q e v}
    (h : ∀ j, AlgebraLifts S (F₀ (mon (eps j))) (F (mon (eps j))) ∧
      AlgebraLifts S (F₀ (mon (-eps j))) (F (mon (-eps j))))
    {f : Laurent K₀ n} {g : Laurent K n} (hfg : LaurentLifts S f g) :
    AlgebraLifts S (F₀ f) (F g) := by
  let H : AddSubgroup (Exponent n) :=
    { carrier := {b | AlgebraLifts S (F₀ (mon b)) (F (mon b)) ∧
        AlgebraLifts S (F₀ (mon (-b))) (F (mon (-b)))}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, neg_zero, mon_zero, map_one]
        exact ⟨algebraLifts_one, algebraLifts_one⟩
      add_mem' := fun {b c} hb hc => by
        simp only [Set.mem_ofPred_eq, neg_add, ← mon_mul, map_mul] at *
        exact ⟨hb.1.mul hc.1, hb.2.mul hc.2⟩
      neg_mem' := fun {b} hb => by
        simp only [Set.mem_ofPred_eq, neg_neg] at *
        exact hb.symm }
  have key : ∀ a : Exponent n, a ∈ H := fun a => by
    have ha : a = ∑ j, a j • eps j := by
      funext k
      simp [eps, Finset.sum_apply, Pi.single_apply]
    rw [ha]
    exact H.sum_mem fun j _ => H.zsmul_mem (h j) _
  obtain ⟨s, hf, hg⟩ := exists_sum_smul_mon f g
  rw [hf, hg, map_sum, map_sum]
  exact .sum fun a _ => by rw [map_smul, map_smul]; exact (key a).1.smul (hfg a)

/-- **`f(Y)` lifts when `f` does.** -/
theorem algebraLifts_yLaurent (hq : UnitLifts S q₀ q) (he : UnitLifts S e₀ e)
    (hv : UnitLifts S v₀ v) {f : Laurent K₀ n} {g : Laurent K n} (hfg : LaurentLifts S f g) :
    AlgebraLifts S (yLaurent f : ScaledAlgebra n q₀ e₀ v₀) (yLaurent g : ScaledAlgebra n q e v) :=
  algebraLifts_of_eps (fun j => by
    rw [yLaurent_mon_eps, yLaurent_mon_eps,
      algHom_mon_neg yLaurent (yLaurent_mon_eps j), algHom_mon_neg yLaurent (yLaurent_mon_eps j)]
    exact unitAlgebraLifts_y hq he hv j) hfg

/-- **The twist `f ↦ τ₋(f(X)) 1` lifts.** -/
theorem laurentLifts_minusTwist {c₀ : K₀ˣ} {c : Kˣ} (hc : UnitLifts S c₀ c)
    (hq : UnitLifts S q₀ q) (he : UnitLifts S e₀ e) (hv : UnitLifts S v₀ v)
    {f : Laurent K₀ n} {g : Laurent K n} (hfg : LaurentLifts S f g) :
    LaurentLifts S (minusTwist (q := q₀) (e := e₀) (v := v₀) c₀ f)
      (minusTwist (q := q) (e := e) (v := v) c g) := by
  obtain ⟨hx, -, ht⟩ := unitAlgebraLifts_generators (n := n) hq he hv
  have h1 : LaurentLifts S (1 : Laurent K₀ n) 1 := by
    simpa [mon_zero] using laurentLifts_mon (S := S) (0 : Exponent n)
  refine algebraLifts_of_eps (F₀ := (minusEquiv c₀ :
      ScaledAlgebra n q₀ e₀ v₀ ≃ₐ[K₀] ScaledAlgebra n q₀ e₀ v₀).toAlgHom.comp scaledOfLaurent)
    (F := (minusEquiv c : ScaledAlgebra n q e v ≃ₐ[K] ScaledAlgebra n q e v).toAlgHom.comp scaledOfLaurent)
    (fun j => ?_) hfg 1 1 h1
  have hj := unitAlgebraLifts_lift ht
    (((unitAlgebraLifts_scalar hc).mul (unitAlgebraLifts_y hq he hv 0)).mul hx) (j : ℕ)
  rw [← map_xHom_x, ← map_xHom_x] at hj
  refine ⟨?_, ?_⟩
  · show AlgebraLifts S (xHom c₀ (scaledOfLaurent (mon (eps j)))) (xHom c (scaledOfLaurent (mon (eps j))))
    rw [ofLaurent_mon_eps, ofLaurent_mon_eps]
    exact hj.1
  · show AlgebraLifts S (xHom c₀ (scaledOfLaurent (mon (-eps j)))) (xHom c (scaledOfLaurent (mon (-eps j))))
    rw [algHom_mon_neg scaledOfLaurent (ofLaurent_mon_eps j),
      algHom_mon_neg scaledOfLaurent (ofLaurent_mon_eps j)]
    exact hj.2

end DAHA.TypeA
