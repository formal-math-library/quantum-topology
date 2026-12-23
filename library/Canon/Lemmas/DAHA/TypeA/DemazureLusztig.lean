/-
The Demazure–Lusztig operators satisfy the relations of the double affine Hecke algebra.
-/
import Canon.DAHA.TypeA.Operators
import Canon.Lemmas.DAHA.TypeA.ExtendedWords
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Relations of the Demazure–Lusztig operators

The operator `T_i` is determined by
`(z - 1) T_i f = v (z - 1) s_i f + (v - v⁻¹) (s_i f - f)`, where `z` is the monomial of the root.
The braid relation is checked in the fraction field of the Laurent polynomials.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

/-- The product of monomials. -/
theorem mon_mul (a b : Exponent n) : (mon a * mon b : Laurent K n) = mon (a + b) := by
  simp [mon, AddMonoidAlgebra.single_mul_single]

/-- The monomial of zero is `1`. -/
theorem mon_zero : (mon 0 : Laurent K n) = 1 := AddMonoidAlgebra.one_def.symm

/-- The exchange on monomials. -/
theorem simpleSwap_mon (i : Fin n) (a : Exponent n) :
    simpleSwap i (mon a : Laurent K n) = mon (swapExponent i a) := by
  simp [simpleSwap, mon]

/-- Telescoping of the geometric sum. -/
theorem geomQuotient_mul (α : Exponent n) (d : ℤ) :
    geomQuotient α d * ((mon α : Laurent K n) - 1) = mon (d • α) - 1 := by
  have key : ∀ (k : ℤ), (mon (k • α) : Laurent K n) * (mon α - 1) =
      mon ((k + 1) • α) - mon (k • α) := fun k => by
    rw [mul_sub, mon_mul, mul_one, add_smul, one_smul]
  cases d with
  | ofNat d =>
    rw [geomQuotient, Finset.sum_mul]
    simp only [key]
    have h := Finset.sum_range_sub (fun k : ℕ => (mon ((k : ℤ) • α) : Laurent K n)) d
    push_cast at h
    simpa [mon_zero] using h
  | negSucc d =>
    rw [geomQuotient, neg_mul, Finset.sum_mul]
    simp only [key]
    have h := Finset.sum_range_sub' (fun k : ℕ => (mon ((-(k : ℤ)) • α) : Laurent K n)) (d + 1)
    have e : ∀ k : ℕ, -((k : ℤ) + 1) + 1 = -(k : ℤ) := fun k => by ring
    simp only [e]
    push_cast at h
    rw [h]
    simp [mon_zero, Int.negSucc_eq]

/-- The defining property of the divided difference. -/
theorem dividedDifference_spec (i : Fin n) (f : Laurent K n) :
    ((mon (root i) : Laurent K n) - 1) * dividedDifference i f = simpleSwap i f - f := by
  have : (LinearMap.mulLeft K ((mon (root i) : Laurent K n) - 1)).comp (dividedDifference i) =
      (simpleSwap i).toLinearMap - LinearMap.id := by
    refine (AddMonoidAlgebra.basis (Exponent n) K).ext fun a => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, dividedDifference,
      LinearMap.sub_apply, AlgEquiv.toLinearMap_apply, LinearMap.id_apply]
    rw [Module.Basis.constr_basis, AddMonoidAlgebra.basis_apply]
    change _ = simpleSwap i (mon a) - mon a
    rw [simpleSwap_mon, mul_left_comm, mul_comm _ (geomQuotient _ _), geomQuotient_mul, mul_sub,
      mon_mul, mul_one]
    congr 2
    funext j
    have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
    by_cases h1 : j = i.castSucc
    · subst h1
      simp [swapExponent, root, eps, hne]
    · by_cases h2 : j = i.succ
      · subst h2
        simp [swapExponent, root, eps, hne.symm]
      · simp [swapExponent, root, eps, h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  exact LinearMap.congr_fun this f

/-- The monomial of a non-zero exponent is not `1`. -/
theorem mon_sub_one_ne_zero {α : Exponent n} (h : α ≠ 0) : (mon α : Laurent K n) - 1 ≠ 0 := by
  intro h0
  rw [sub_eq_zero, ← mon_zero] at h0
  exact h (AddMonoidAlgebra.single_left_injective one_ne_zero h0)

/-- A root is non-zero. -/
theorem root_ne_zero (i : Fin n) : root i ≠ 0 := fun h => by
  have := congrFun h i.castSucc
  simp [root, eps, (Fin.castSucc_lt_succ).ne] at this

/-- The defining property of the Demazure–Lusztig operator. -/
theorem demazureLusztig_spec (v : Kˣ) (i : Fin n) (f : Laurent K n) :
    ((mon (root i) : Laurent K n) - 1) * demazureLusztig v i f =
      (v : K) • (((mon (root i) : Laurent K n) - 1) * simpleSwap i f) +
        ((v : K) - ↑v⁻¹) • (simpleSwap i f - f) := by
  simp only [demazureLusztig, LinearMap.add_apply, LinearMap.smul_apply,
    AlgEquiv.toLinearMap_apply, mul_add, mul_smul_comm, dividedDifference_spec]

/-- An algebra endomorphism that carries `s_i` to `s_j` and the root `i` to the root `j` carries
`T_i` to `T_j`. -/
theorem intertwine (v : Kˣ) (P : Laurent K n →ₐ[K] Laurent K n) {i j : Fin n}
    (hz : P (mon (root i)) = mon (root j))
    (hs : ∀ f, P (simpleSwap i f) = simpleSwap j (P f)) (f : Laurent K n) :
    P (demazureLusztig v i f) = demazureLusztig v j (P f) := by
  refine mul_left_cancel₀ (mon_sub_one_ne_zero (K := K) (root_ne_zero j)) ?_
  have h1 := congrArg P (demazureLusztig_spec v i f)
  simp only [map_mul, map_sub, map_one, map_add, map_smul, hz, hs] at h1
  rw [h1, demazureLusztig_spec]

/-- `T_i` commutes with multiplication by an element fixed by `s_i`. -/
theorem demazureLusztig_mul (v : Kˣ) (i : Fin n) {g : Laurent K n} (hg : simpleSwap i g = g)
    (f : Laurent K n) : demazureLusztig v i (g * f) = g * demazureLusztig v i f := by
  refine mul_left_cancel₀ (mon_sub_one_ne_zero (K := K) (root_ne_zero i)) ?_
  rw [demazureLusztig_spec, mul_left_comm, demazureLusztig_spec, map_mul, hg]
  simp only [mul_add, mul_smul_comm, mul_sub]
  ring_nf

section FractionField

variable (K n)

/-- The field of rational functions. -/
abbrev Rational : Type _ := FractionRing (Laurent K n)

/-- The inclusion of the Laurent polynomials in the rational functions. -/
abbrev incl : Laurent K n →+* Rational K n := algebraMap _ _

variable {K n}

/-- The exchange `s_i` of rational functions. -/
def rationalSwap (i : Fin n) : Rational K n ≃+* Rational K n :=
  IsFractionRing.ringEquivOfRingEquiv
    (simpleSwap (K := K) i : Laurent K n ≃ₐ[K] Laurent K n).toRingEquiv

/-- The exchange of rational functions extends that of the polynomials. -/
theorem rationalSwap_incl (i : Fin n) (f : Laurent K n) :
    rationalSwap i (incl K n f) = incl K n (simpleSwap i f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (K := Rational K n) (L := Rational K n) (simpleSwap i).toRingEquiv f

/-- A scalar as a rational function. -/
def const (c : K) : Rational K n := incl K n (algebraMap K (Laurent K n) c)

/-- The exchange fixes the scalars. -/
theorem rationalSwap_const (i : Fin n) (c : K) : rationalSwap i (const c : Rational K n) = const c :=
  (rationalSwap_incl i _).trans (congrArg _ ((simpleSwap i).commutes c))

/-- Equal maps on the polynomials give equal maps on the rational functions. -/
theorem rational_ext {f g : Rational K n →+* Rational K n}
    (h : ∀ a, f (incl K n a) = g (incl K n a)) (x : Rational K n) : f x = g x :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors (Laurent K n))
    (RingHom.ext h)) x

/-- The Demazure–Lusztig operator on the rational functions. -/
def rationalT (v : Kˣ) (i : Fin n) (f : Rational K n) : Rational K n :=
  const (v : K) * rationalSwap i f +
    (const (v : K) - const (↑v⁻¹ : K)) * (rationalSwap i f - f) /
      (incl K n (mon (root i)) - 1)

/-- The inclusion commutes with the operators. -/
theorem incl_demazureLusztig (v : Kˣ) (i : Fin n) (f : Laurent K n) :
    incl K n (demazureLusztig v i f) = rationalT v i (incl K n f) := by
  have hne : incl K n (mon (root i)) - 1 ≠ 0 := by
    rw [← map_one (incl K n), ← map_sub]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      (mon_sub_one_ne_zero (root_ne_zero i))
  have h := congrArg (incl K n) (demazureLusztig_spec v i f)
  simp only [map_mul, map_add, map_sub, map_one, Algebra.smul_def] at h
  rw [rationalT, rationalSwap_incl]
  field_simp
  simp only [const] at h ⊢
  linear_combination h

/-- The inclusion of the monomial of a root is not `1`. -/
theorem incl_sub_one_ne {α : Exponent n} (h : α ≠ 0) : incl K n (mon α) - 1 ≠ 0 := by
  rw [← map_one (incl K n), ← map_sub]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (mon_sub_one_ne_zero h)

/-- The exchange on the inclusion of monomials. -/
theorem rationalSwap_mon (i : Fin n) (a : Exponent n) :
    rationalSwap i (incl K n (mon a)) = incl K n (mon (swapExponent i a)) := by
  rw [rationalSwap_incl, simpleSwap_mon]

/-- An exponent with sign changed gives the inverse monomial. -/
theorem incl_mon_neg (a : Exponent n) : incl K n (mon (-a)) = (incl K n (mon a))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, mon_mul, neg_add_cancel, mon_zero, map_one]

/-- The root changes sign under its exchange. -/
theorem swap_root_self (i : Fin n) : swapExponent i (root i) = -root i := by
  funext j
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
  by_cases h1 : j = i.castSucc
  · subst h1
    simp [swapExponent, root, eps, hne, hne.symm]
  · by_cases h2 : j = i.succ
    · subst h2
      simp [swapExponent, root, eps, hne, hne.symm]
    · simp [swapExponent, root, eps, h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The exchanges are involutions of the rational functions. -/
theorem rationalSwap_self (i : Fin n) (x : Rational K n) :
    rationalSwap i (rationalSwap i x) = x := by
  refine rational_ext (f := (rationalSwap i).toRingHom.comp (rationalSwap i).toRingHom)
    (g := RingHom.id _) (fun a => ?_) x
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingHom.id_apply, rationalSwap_incl]
  congr 1
  have : ((simpleSwap i).toAlgHom.comp (simpleSwap i).toAlgHom) = AlgHom.id K (Laurent K n) := by
    refine AddMonoidAlgebra.algHom_ext (fun b => ?_) (Subsingleton.elim _ _)
    show simpleSwap i (simpleSwap i (mon b)) = mon b
    rw [simpleSwap_mon, simpleSwap_mon]
    exact congrArg mon ((swapExponent i).left_inv b)
  exact AlgHom.congr_fun this a

/-- The quadratic relation. -/
theorem demazureLusztig_quadratic (v : Kˣ) (i : Fin n) (f : Laurent K n) :
    demazureLusztig v i (demazureLusztig v i f) =
      ((v : K) - ↑v⁻¹) • demazureLusztig v i f + f := by
  refine IsFractionRing.injective (Laurent K n) (Rational K n) ?_
  change incl K n _ = incl K n _
  rw [map_add, Algebra.smul_def, map_mul, incl_demazureLusztig, incl_demazureLusztig,
    show incl K n (algebraMap K (Laurent K n) ((v : K) - ↑v⁻¹)) =
      const (v : K) - const (↑v⁻¹ : K) by simp [const]]
  have hv : const (v : K) * const (↑v⁻¹ : K) = (1 : Rational K n) := by
    rw [const, const, ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
      map_one]
  have hz := incl_sub_one_ne (K := K) (root_ne_zero i)
  have hz' : (incl K n (mon (root i)))⁻¹ - 1 ≠ 0 := by
    rw [← incl_mon_neg]; exact incl_sub_one_ne (neg_ne_zero.2 (root_ne_zero i))
  have hz0 : incl K n (mon (root i)) ≠ 0 := fun h0 => hz' (by
    exact absurd (by rw [← map_one (incl K n), ← mon_zero, ← neg_add_cancel (root i), ← mon_mul,
      map_mul, h0, mul_zero]) (one_ne_zero (α := Rational K n)))
  simp only [rationalT, map_add, map_mul, map_div₀, map_sub, map_one, rationalSwap_const,
    rationalSwap_self, rationalSwap_mon, swap_root_self, incl_mon_neg]
  have hz1 : 1 - incl K n (mon (root i)) ≠ 0 := fun h0 => hz (by linear_combination -h0)
  field_simp
  linear_combination (incl K n (mon (root i)) - 1) ^ 2 * (1 - incl K n (mon (root i))) *
    incl K n f * hv

/-- The braid relation of two operators, given the rules for their exchanges. -/
theorem demazureLusztig_braid (v : Kˣ) {i j : Fin n}
    (hij : swapExponent i (root j) = root i + root j)
    (hji : swapExponent j (root i) = root i + root j)
    (hb : ∀ a, swapExponent i (swapExponent j (swapExponent i a)) =
      swapExponent j (swapExponent i (swapExponent j a))) (f : Laurent K n) :
    demazureLusztig v i (demazureLusztig v j (demazureLusztig v i f)) =
      demazureLusztig v j (demazureLusztig v i (demazureLusztig v j f)) := by
  refine IsFractionRing.injective (Laurent K n) (Rational K n) ?_
  change incl K n _ = incl K n _
  simp only [incl_demazureLusztig]
  generalize incl K n f = g
  obtain ⟨a, ha⟩ : ∃ a, a = incl K n (mon (root i)) := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, b = incl K n (mon (root j)) := ⟨_, rfl⟩
  have hsum : root i + root j ≠ 0 := hij ▸ fun h => root_ne_zero j (by
    have := congrArg (swapExponent i).symm h
    simpa using this)
  have h1 : a - 1 ≠ 0 := ha ▸ incl_sub_one_ne (root_ne_zero i)
  have h2 : b - 1 ≠ 0 := hb' ▸ incl_sub_one_ne (root_ne_zero j)
  have h3 : a * b - 1 ≠ 0 := by
    rw [ha, hb', ← map_mul, mon_mul]; exact incl_sub_one_ne hsum
  have h4 : a⁻¹ - 1 ≠ 0 := by
    rw [ha, ← incl_mon_neg]; exact incl_sub_one_ne (neg_ne_zero.2 (root_ne_zero i))
  have h5 : b⁻¹ - 1 ≠ 0 := by
    rw [hb', ← incl_mon_neg]; exact incl_sub_one_ne (neg_ne_zero.2 (root_ne_zero j))
  have sab : rationalSwap i b = a * b := by
    rw [hb', rationalSwap_mon, hij, ha, ← map_mul, mon_mul]
  have sba : rationalSwap j a = a * b := by
    rw [ha, rationalSwap_mon, hji, hb', ← map_mul, mon_mul]
  have saa : rationalSwap i a = a⁻¹ := by
    rw [ha, rationalSwap_mon, swap_root_self, incl_mon_neg]
  have sbb : rationalSwap j b = b⁻¹ := by
    rw [hb', rationalSwap_mon, swap_root_self, incl_mon_neg]
  have a0 : a ≠ 0 := fun h => h4 (by
    exact absurd (by rw [← map_one (incl K n), ← mon_zero, ← neg_add_cancel (root i), ← mon_mul,
      map_mul, ← ha, h, mul_zero]) (one_ne_zero (α := Rational K n)))
  have b0 : b ≠ 0 := fun h => h5 (by
    exact absurd (by rw [← map_one (incl K n), ← mon_zero, ← neg_add_cancel (root j), ← mon_mul,
      map_mul, ← hb', h, mul_zero]) (one_ne_zero (α := Rational K n)))
  have sb : ∀ x : Rational K n, rationalSwap i (rationalSwap j (rationalSwap i x)) =
      rationalSwap j (rationalSwap i (rationalSwap j x)) := by
    refine rational_ext
      (f := (rationalSwap i).toRingHom.comp ((rationalSwap j).toRingHom.comp
        (rationalSwap i).toRingHom))
      (g := (rationalSwap j).toRingHom.comp ((rationalSwap i).toRingHom.comp
        (rationalSwap j).toRingHom)) fun c => ?_
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      rationalSwap_incl]
    congr 1
    have : (simpleSwap i).toAlgHom.comp ((simpleSwap j).toAlgHom.comp (simpleSwap i).toAlgHom) =
        ((simpleSwap j).toAlgHom.comp ((simpleSwap i).toAlgHom.comp (simpleSwap j).toAlgHom) :
          Laurent K n →ₐ[K] Laurent K n) := by
      refine AddMonoidAlgebra.algHom_ext (fun d => ?_) (Subsingleton.elim _ _)
      show simpleSwap i (simpleSwap j (simpleSwap i (mon d))) =
        simpleSwap j (simpleSwap i (simpleSwap j (mon d)))
      simp only [simpleSwap_mon]
      exact congrArg mon (hb d)
    exact AlgHom.congr_fun this c
  have hab : a⁻¹ * (a * b) = b := by field_simp
  have hba : (a * b) * b⁻¹ = a := by field_simp
  simp only [rationalT, ← ha, ← hb', map_add, map_mul, map_div₀, map_sub, map_one,
    rationalSwap_const, rationalSwap_self, saa, sab, sba, sbb]
  rw [sb g, hab, hba]
  have h6 : 1 - a ≠ 0 := fun h0 => h1 (by linear_combination -h0)
  have h7 : 1 - b ≠ 0 := fun h0 => h2 (by linear_combination -h0)
  generalize const (v : K) = c
  generalize const (↑v⁻¹ : K) = d
  generalize rationalSwap j (rationalSwap i (rationalSwap j g)) = g3
  generalize rationalSwap j (rationalSwap i g) = g2
  generalize rationalSwap i (rationalSwap j g) = g2'
  generalize rationalSwap j g = g1
  generalize rationalSwap i g = g1'
  have h8 : b * a - 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

/-- Two operators whose exchanges fix each other's roots commute. -/
theorem demazureLusztig_far (v : Kˣ) {i j : Fin n}
    (hij : swapExponent i (root j) = root j) (hji : swapExponent j (root i) = root i)
    (hb : ∀ a, swapExponent i (swapExponent j a) = swapExponent j (swapExponent i a))
    (f : Laurent K n) :
    demazureLusztig v i (demazureLusztig v j f) = demazureLusztig v j (demazureLusztig v i f) := by
  refine IsFractionRing.injective (Laurent K n) (Rational K n) ?_
  change incl K n _ = incl K n _
  simp only [incl_demazureLusztig]
  generalize incl K n f = g
  have sb : ∀ x, rationalSwap i (rationalSwap j x) =
      (rationalSwap j (rationalSwap i x) : Rational K n) := by
    refine rational_ext
      (f := (rationalSwap i).toRingHom.comp (rationalSwap j).toRingHom)
      (g := (rationalSwap j).toRingHom.comp (rationalSwap i).toRingHom) fun c => ?_
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      rationalSwap_incl]
    congr 1
    have : (simpleSwap i).toAlgHom.comp (simpleSwap j).toAlgHom =
        ((simpleSwap j).toAlgHom.comp (simpleSwap i).toAlgHom :
          Laurent K n →ₐ[K] Laurent K n) := by
      refine AddMonoidAlgebra.algHom_ext (fun d => ?_) (Subsingleton.elim _ _)
      show simpleSwap i (simpleSwap j (mon d)) = simpleSwap j (simpleSwap i (mon d))
      simp only [simpleSwap_mon]
      exact congrArg mon (hb d)
    exact AlgHom.congr_fun this c
  have hz := incl_sub_one_ne (K := K) (root_ne_zero i)
  have hw := incl_sub_one_ne (K := K) (root_ne_zero j)
  simp only [rationalT, map_add, map_mul, map_div₀, map_sub, map_one, rationalSwap_const,
    rationalSwap_mon, hij, hji, sb]
  field_simp
  ring

/-- The relation `T_i X_(i+1) T_i = X_(i+2)`. -/
theorem demazureLusztig_eps (v : Kˣ) (i : Fin n) (f : Laurent K n) :
    demazureLusztig v i (mon (eps i.castSucc) * demazureLusztig v i f) =
      mon (eps i.succ) * f := by
  have hs : swapExponent i (eps i.castSucc) = eps i.succ := by
    funext j
    by_cases h1 : j = i.succ
    · subst h1; simp [swapExponent, eps]
    · by_cases h2 : j = i.castSucc
      · subst h2; simp [swapExponent, eps, h1, Ne.symm h1]
      · simp [swapExponent, eps, h1, h2, Equiv.swap_apply_of_ne_of_ne h2 h1]
  have he : eps i.castSucc = root i + eps i.succ := by simp [root]
  refine IsFractionRing.injective (Laurent K n) (Rational K n) ?_
  change incl K n _ = incl K n _
  simp only [incl_demazureLusztig, map_mul]
  generalize incl K n f = g
  have hz := incl_sub_one_ne (K := K) (root_ne_zero i)
  have hz' : (incl K n (mon (root i)))⁻¹ - 1 ≠ 0 := by
    rw [← incl_mon_neg]; exact incl_sub_one_ne (neg_ne_zero.2 (root_ne_zero i))
  have hz0 : incl K n (mon (root i)) ≠ 0 := fun h0 => hz' (by
    exact absurd (by rw [← map_one (incl K n), ← mon_zero, ← neg_add_cancel (root i), ← mon_mul,
      map_mul, h0, mul_zero]) (one_ne_zero (α := Rational K n)))
  have hv : const (v : K) * const (↑v⁻¹ : K) = (1 : Rational K n) := by
    rw [const, const, ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
      map_one]
  have hx : incl K n (mon (eps i.castSucc)) =
      incl K n (mon (root i)) * incl K n (mon (eps i.succ)) := by
    rw [← map_mul, mon_mul, ← he]
  have hxs : rationalSwap i (incl K n (mon (eps i.succ))) =
      incl K n (mon (root i)) * incl K n (mon (eps i.succ)) := by
    rw [rationalSwap_mon, ← hx]
    congr 2
    rw [← hs]
    exact (swapExponent i).symm_apply_apply _
  simp only [rationalT, map_add, map_mul, map_div₀, map_sub, map_one, rationalSwap_const,
    rationalSwap_self, rationalSwap_mon, swap_root_self, incl_mon_neg, hx, hxs]
  have hz1 : 1 - incl K n (mon (root i)) ≠ 0 := fun h0 => hz (by linear_combination -h0)
  field_simp
  linear_combination (incl K n (mon (eps i.succ))) * g *
    (incl K n (mon (root i)) - 1) ^ 2 * (1 - incl K n (mon (root i))) * hv

end FractionField

end DAHA.TypeA
