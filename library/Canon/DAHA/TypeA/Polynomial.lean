/-
The polynomial representation of the type A double affine Hecke algebra and the evaluation map.
-/
import Canon.DAHA.TypeA.WeightLaurent
import Canon.Lemmas.DAHA.TypeA.PolynomialRels
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Module.Submodule.RestrictScalars

/-!
# The polynomial representation

## Main definitions

* `DAHA.TypeA.polynomialRep`: the action of `ScaledAlgebra n q e v` on Laurent polynomials.
* `DAHA.TypeA.ofLaurent`: the map `f ↦ f(X)` into the algebra.
* `DAHA.TypeA.evaluation`: the coinvariant `H ↦ {H}_ev`, that is `(H 1)(t^(-ρ))`.
* `DAHA.TypeA.weightPolynomialRep`, `DAHA.TypeA.weightEvaluation`: the same on the weight
  lattice, where `X_1 ⋯ X_N = 1`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-- The action of the scaled algebra on Laurent polynomials in `N = n + 1` variables: `X_1` acts by
multiplication, `T_i` by the Demazure–Lusztig operator and `π` by the scaled cyclic shift.  At
`e = 1` it is `DAHA.TypeA.polynomialRep`; at `e^N = q` it leaves the multiples of `X_1 ⋯ X_N - 1`
invariant and induces `DAHA.TypeA.weightPolynomialRep`. -/
def scaledRep (n : ℕ) (q e v : Kˣ) :
    ScaledAlgebra n q e v →ₐ[K] Module.End K (Laurent K n) :=
  liftHom (heckeUnit v) (monUnit (eps 0)) (shiftUnit q e)
    (fun i h => by simp [heckeUnit, Nat.not_lt.2 h])
    (fun i h => by
      have := demazureLusztig_end_quadratic (K := K) v (⟨i, h⟩ : Fin n)
      simpa [heckeUnit, h] using this)
    (operator_rels q e v)

/-- The polynomial representation of the algebra of `GL_N`, the basic module on Laurent polynomials
in `N = n + 1` variables: `X_1` acts by multiplication, `T_i` by the Demazure–Lusztig operator and
`π` by `X_i ↦ X_(i+1)`, `X_N ↦ q⁻¹ X_1`.

See more: gorsky-negut-refined-knot-invariants p.7
See more: cherednik-jones-polynomials-torus p.7
Convention: the GL_N form on Laurent polynomials, the X_i being invertible; Cherednik's representation of HH on K[P] is `weightPolynomialRep`; π⁻¹ acts by γ = s_(N-1)⋯s_1∂_1 (`polynomialRep_gamma`). -/
abbrev polynomialRep (n : ℕ) (q v : Kˣ) : Algebra n q v →ₐ[K] Module.End K (Laurent K n) :=
  scaledRep n q 1 v

/-- The values of the polynomial representation on the generators. -/
theorem polynomialRep_units (n : ℕ) (q e v : Kˣ) :
    Units.map (scaledRep n q e v : ScaledAlgebra n q e v →* Module.End K (Laurent K n)) xUnit =
        monUnit (eps 0) ∧
      Units.map (scaledRep n q e v : ScaledAlgebra n q e v →* Module.End K (Laurent K n)) piUnit =
        shiftUnit q e ∧
      ∀ i, Units.map (scaledRep n q e v : ScaledAlgebra n q e v →* Module.End K (Laurent K n))
        (tUnit i) = heckeUnit v i :=
  liftHom_unit _ _ _ _ _ _

/-- The powers of different `X_i` commute. -/
theorem x_pairwise : Pairwise fun i j : Fin (n + 1) => ∀ a b : Multiplicative ℤ,
    Commute (zpowersHom (ScaledAlgebra n q e v)ˣ (x i.val) a)
      (zpowersHom (ScaledAlgebra n q e v)ˣ (x j.val) b) :=
  fun i j _ a b => ((rels.lift_comm (Nat.le_of_lt_succ i.2)
    (Nat.le_of_lt_succ j.2)).zpow_zpow a.toAdd b.toAdd)

/-- The element `X^a` as an invertible element of the algebra. -/
def xMonomial : Multiplicative (Exponent n) →* (ScaledAlgebra n q e v)ˣ :=
  (MonoidHom.noncommPiCoprod (fun i : Fin (n + 1) => zpowersHom (ScaledAlgebra n q e v)ˣ (x i.val))
      x_pairwise).comp
    (MulEquiv.piMultiplicative fun _ : Fin (n + 1) => ℤ).toMonoidHom

/-- The map `f ↦ f(X_1, …, X_N)` from Laurent polynomials to the scaled algebra, the commuting
invertible elements `X_i` substituted for the variables. -/
def scaledOfLaurent : Laurent K n →ₐ[K] ScaledAlgebra n q e v :=
  AddMonoidAlgebra.lift K (ScaledAlgebra n q e v) (Exponent n)
    ((Units.coeHom _).comp xMonomial)

/-- The map `f ↦ f(X_1, …, X_N)` from Laurent polynomials in `N = n + 1` variables to the algebra of
`GL_N`, the commuting invertible elements `X_i` substituted for the variables; so `f(X)` acts on the
polynomial representation as multiplication by `f`.

See more: gorsky-negut-refined-knot-invariants p.7
See more: cherednik-jones-polynomials-torus p.7
Convention: the variables are the coordinates ε_i of ℤ^N (GL_N), X_(ω_k) = X_1⋯X_k; for a weight b of A_n, X_b is the image in `WeightAlgebra` of any lift (`ofLaurent_fundamental`); exponents are not affine, X_[b,j] being the multiple q^j X_b. -/
abbrev ofLaurent : Laurent K n →ₐ[K] Algebra n q v := scaledOfLaurent

/-- The value at `X_i = t^(-(N+1-2i)/2)` of an element of the scaled algebra applied to `1`.  At
`e = 1` it is `DAHA.TypeA.evaluation`; at `e^N = q` it is `DAHA.TypeA.weightEvaluation` after
passage to the weight lattice. -/
def scaledEvaluation (n : ℕ) (q e v : Kˣ) : ScaledAlgebra n q e v →ₗ[K] K :=
  (evalRho v).toLinearMap ∘ₗ LinearMap.applyₗ (1 : Laurent K n) ∘ₗ
    (scaledRep n q e v).toLinearMap

/-- The evaluation `{H} = H(1)(t^(-ρ))` on the algebra of `GL_N`: the value at
`X_i = t^(-(N+1-2i)/2)` of `H` applied to `1` in the polynomial representation.

See more: cherednik-jones-polynomials-torus p.8
See more: gorsky-negut-refined-knot-invariants p.8
Convention: Cherednik's functional in the form of GL_N, t^(-(N-1)d/2) times Gorsky–Neguț's ε_N(H(1)) for H(1) symmetric of degree d (`evaluation_epsilon`); `weightEvaluation` is the form on P. -/
abbrev evaluation (n : ℕ) (q v : Kˣ) : Algebra n q v →ₗ[K] K := scaledEvaluation n q 1 v

variable (K n) in
/-- The ideal `weightIdeal` as a subspace over `K`. -/
abbrev weightKernel : Submodule K (Laurent K n) := (weightIdeal K n).restrictScalars K

/-- The endomorphisms that commute with multiplication by `X_1 ⋯ X_N`. -/
abbrev commutant (K : Type*) [Field K] (n : ℕ) : Subalgebra K (Module.End K (Laurent K n)) :=
  Subalgebra.centralizer K {LinearMap.mulLeft K (mon (fun _ => 1))}

/-- An endomorphism that commutes with multiplication by `X_1 ⋯ X_N` maps the multiples of
`X_1 ⋯ X_N - 1` to themselves. -/
theorem commutant_kernel (f : commutant K n) :
    weightKernel K n ≤ (weightKernel K n).comap f.1 := by
  rintro _ ⟨g, rfl⟩
  refine ⟨f.1 g, ?_⟩
  have h : f.1 (mon (fun _ => 1) * g) = mon (fun _ => 1) * f.1 g :=
    (LinearMap.congr_fun (Subalgebra.mem_centralizer_iff K |>.1 f.2 _ rfl) g).symm
  simp only [LinearMap.mulLeft_apply, sub_mul, one_mul, map_sub, h]

/-- The descent to the quotient as a map of algebras. -/
def descendEndHom : commutant K n →ₐ[K] Module.End K (WeightLaurent K n) where
  toFun f := Submodule.mapQ (weightKernel K n) (weightKernel K n) f.1 (commutant_kernel f)
  map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)
  map_mul' _ _ := Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)
  map_zero' := Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)
  map_add' _ _ := Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)
  commutes' _ := Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

/-- The value at `X_i = t^(-(N+1-2i)/2)` on the quotient. -/
def weightEvalRho (v : Kˣ) : WeightLaurent K n →ₗ[K] K :=
  Submodule.liftQ (weightKernel K n) (evalRho v).toLinearMap <| by
    rintro _ ⟨g, rfl⟩
    have h : ∀ m : ℕ, ∑ j : Fin (m + 1), (2 * (j : ℤ) - m) = 0 := fun m => by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul] at ih ⊢
        push_cast at ih ⊢
        linear_combination ih
    simp [evalRho, mon, rhoScalar, h n]

variable {u : Kˣ}

/-- Conjugation by an invertible element. -/
def conj {A : Type*} [Ring A] [_root_.Algebra K A] (C : Aˣ) : A →ₐ[K] A where
  toFun a := C * a * ↑C⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_assoc]
  map_zero' := by simp
  map_add' a b := by simp [mul_add, add_mul]
  commutes' c := by simp [mul_assoc, Algebra.commutes c (↑C⁻¹ : A)]

/-- The polynomial representation commutes with multiplication by `X_1 ⋯ X_N` when `e^N = q`. -/
theorem polynomialRep_mem_centralizer (a : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) :
    scaledRep n (u ^ (2 * (n + 1))) (u ^ 2) v a ∈ Subalgebra.centralizer K
      ({LinearMap.mulLeft K (mon (fun _ => 1))} : Set (Module.End K (Laurent K n))) := by
  rw [Subalgebra.mem_centralizer_iff]
  set ρ := scaledRep n (u ^ (2 * (n + 1))) (u ^ 2) v
  let C : (Module.End K (Laurent K n))ˣ := monUnit fun _ => 1
  let φ : Module.End K (Laurent K n) →ₐ[K] Module.End K (Laurent K n) := conj C
  have key : φ.comp ρ = ρ := by
    have fix : ∀ w : (Module.End K (Laurent K n))ˣ, Commute C w → φ (w : Module.End K _) = w :=
      fun w hw => by
        show (C : Module.End K (Laurent K n)) * w * (↑C⁻¹ : Module.End K (Laurent K n)) = w
        rw [← Units.val_mul, ← Units.val_mul, hw.eq, mul_inv_cancel_right]
    obtain ⟨hx, hp, ht⟩ := polynomialRep_units n (u ^ (2 * (n + 1))) (u ^ 2) v
    refine hom_ext ?_ ?_ fun i hi => ?_
    · show φ (Units.map ρ.toRingHom.toMonoidHom xUnit).val = (Units.map ρ.toRingHom.toMonoidHom xUnit).val
      rw [show Units.map ρ.toRingHom.toMonoidHom xUnit = monUnit (eps 0) from hx]
      exact fix _ (Units.ext (LinearMap.ext fun f => mul_left_comm _ _ f))
    · show φ (Units.map ρ.toRingHom.toMonoidHom piUnit).val = (Units.map ρ.toRingHom.toMonoidHom piUnit).val
      rw [show Units.map ρ.toRingHom.toMonoidHom piUnit = shiftUnit _ _ from hp]
      refine fix _ (Units.ext (LinearMap.ext fun f => ?_))
      show mon _ * scaledShift _ _ f = scaledShift _ _ (mon _ * f)
      rw [map_mul, shift_mon]
      have h1 : rotate n (fun _ => (1 : ℤ)) = fun _ => 1 := rfl
      have h2 : shiftScalar (u ^ (2 * (n + 1))) (u ^ 2) (fun _ : Fin (n + 1) => (1 : ℤ)) = 1 := by
        simp [shiftScalar, mul_comm 2 (n + 1)]
        group
      rw [h1, h2, Units.val_one, one_smul]
    · show φ (Units.map ρ.toRingHom.toMonoidHom (tUnit i)).val = (Units.map ρ.toRingHom.toMonoidHom (tUnit i)).val
      rw [show Units.map ρ.toRingHom.toMonoidHom (tUnit i) = heckeUnit v i from ht i]
      refine fix _ (Units.ext (LinearMap.ext fun f => ?_))
      show mon _ * (heckeUnit v i).val f = (heckeUnit v i).val (mon _ * f)
      rw [heckeUnit_apply v hi, heckeUnit_apply v hi, demazureLusztig_mul]
      rw [simpleSwap_mon]
      rfl
  refine fun g hg => ?_
  rw [Set.mem_singleton_iff.1 hg]
  have h : (C : Module.End K _) * ρ a * (↑C⁻¹ : Module.End K _) = ρ a := AlgHom.congr_fun key a
  calc (C : Module.End K _) * ρ a
      = (C : Module.End K _) * ρ a * (↑C⁻¹ : Module.End K _) * (C : Module.End K _) :=
        (Units.inv_mul_cancel_right _ C).symm
    _ = ρ a * (C : Module.End K _) := by rw [h]

/-- The action of the algebra with `e^N = q` on the quotient by `X_1 ⋯ X_N - 1`. -/
def preWeightRep (n : ℕ) (u v : Kˣ) :
    ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →ₐ[K] Module.End K (WeightLaurent K n) :=
  descendEndHom.comp
    ((scaledRep n _ _ v).codRestrict _ polynomialRep_mem_centralizer)

/-- The action of `X_1 ⋯ X_k` is multiplication by the monomial of the first `k` unit vectors. -/
theorem liftProd_apply (v : Kˣ) (k : ℕ) (hk : k ≤ n + 1) (f : Laurent K n) :
    (Words.liftProd (heckeUnit (n := n) v) (monUnit (eps 0)) k :
      (Module.End K (Laurent K n))ˣ).val f =
      mon (fun j => if (j : ℕ) < k then 1 else 0) * f := by
  induction k generalizing f with
  | zero => simp [Words.liftProd, ← Pi.zero_def, mon_zero]
  | succ k ih =>
    rw [Words.liftProd, Units.val_mul, Module.End.mul_apply, lift_apply v k (by omega),
      ih (by omega), ← mul_assoc, mon_mul]
    congr 2
    funext j
    by_cases h : (j : ℕ) = k
    · simp [eps, Fin.ext_iff, h, Pi.single_apply]
    · simp [eps, Fin.ext_iff, h]
      split_ifs <;> omega

/-- The iterated shift on a variable. -/
theorem shiftUnit_pow_eps (q e : Kˣ) (j : Fin (n + 1)) (k : ℕ) :
    ((shiftUnit q e : (Module.End K (Laurent K n))ˣ) ^ k).val (mon (eps j)) =
      ((e ^ k * q⁻¹ ^ (((j : ℕ) + k) / (n + 1)) : Kˣ) : K) •
        mon (eps ⟨((j : ℕ) + k) % (n + 1), Nat.mod_lt _ n.succ_pos⟩) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt j.2, Nat.div_eq_of_lt j.2]
  | succ k ih =>
    rw [pow_succ', Units.val_mul, Module.End.mul_apply, ih, map_smul, shiftUnit_apply, shift_mon,
      shiftScalar_eps, rotate_eps, smul_smul, ← Units.val_mul]
    have hd := Nat.div_add_mod ((j : ℕ) + k) (n + 1)
    have hm := Nat.mod_lt ((j : ℕ) + k) n.succ_pos
    set r := ((j : ℕ) + k) % (n + 1) with hr
    set d := ((j : ℕ) + k) / (n + 1) with hd'
    by_cases h : r = n
    · have e1 : ((j : ℕ) + (k + 1)) = (n + 1) * (d + 1) := by rw [mul_add, mul_one]; omega
      congr 1
      · congr 1
        rw [if_pos (Fin.ext h), e1, Nat.mul_div_cancel_left _ n.succ_pos, pow_succ, pow_succ]
        exact mul_mul_mul_comm _ _ _ _
      · congr 2
        apply Fin.ext
        rw [coe_finRotate]
        simp [Fin.ext_iff, e1, ← hr, h]
    · have e1 : ((j : ℕ) + (k + 1)) = (r + 1) + (n + 1) * d := by omega
      congr 1
      · congr 1
        rw [if_neg (fun h' => h (congrArg Fin.val h')), e1, Nat.add_mul_div_left _ _ n.succ_pos,
          Nat.div_eq_of_lt (show r + 1 < n + 1 by omega), zero_add, pow_succ]
        exact mul_right_comm _ _ _
      · congr 2
        apply Fin.ext
        rw [coe_finRotate]
        simp only [Fin.ext_iff, Fin.val_last, ← hr, if_neg h, e1, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (show r + 1 < n + 1 by omega)]

/-- The power `π^N` acts as `1` when `e^N = q`. -/
theorem shiftUnit_pow (u : Kˣ) (f : Laurent K n) :
    ((shiftUnit (u ^ (2 * (n + 1))) (u ^ 2) : (Module.End K (Laurent K n))ˣ) ^ (n + 1)).val f =
      f := by
  let S : Laurent K n →ₐ[K] Laurent K n :=
    (scaledShift (u ^ (2 * (n + 1))) (u ^ 2)).toAlgHom
  have hpow : ∀ k g, ((shiftUnit (u ^ (2 * (n + 1))) (u ^ 2) :
      (Module.End K (Laurent K n))ˣ) ^ k).val g = (S^[k]) g := fun k => by
    induction k with
    | zero => intro g; rfl
    | succ k ih =>
      intro g
      rw [pow_succ', Units.val_mul, Module.End.mul_apply, Function.iterate_succ_apply', ih]
      rfl
  have hmul : ∀ k g h, (S^[k]) (g * h) = (S^[k]) g * (S^[k]) h :=
    fun k => iterate_map_mul S k
  have hone : ∀ k, (S^[k]) 1 = 1 := fun k => iterate_map_one S k
  suffices h : ∀ a, (S^[n + 1]) (mon a) = mon a by
    rw [hpow]
    have hl : ((shiftUnit (u ^ (2 * (n + 1))) (u ^ 2) :
        (Module.End K (Laurent K n))ˣ) ^ (n + 1)).val = LinearMap.id := by
      refine (AddMonoidAlgebra.basis (Exponent n) K).ext fun a => ?_
      rw [AddMonoidAlgebra.basis_apply, hpow]
      exact h a
    rw [← hpow, hl]; rfl
  let φ : Exponent n →+ Additive (Laurent K n) :=
    { toFun := fun a => Additive.ofMul ((S^[n + 1]) (mon a))
      map_zero' := by rw [mon_zero, hone]; rfl
      map_add' := fun a b => by rw [← mon_mul, hmul]; rfl }
  let ψ : Exponent n →+ Additive (Laurent K n) :=
    { toFun := fun a => Additive.ofMul (mon a)
      map_zero' := by rw [mon_zero]; rfl
      map_add' := fun a b => by rw [← mon_mul]; rfl }
  have : φ = ψ := by
    refine AddMonoidHom.functions_ext' _ φ ψ fun j => AddMonoidHom.ext_int ?_
    show Additive.ofMul ((S^[n + 1]) (mon (eps j))) = Additive.ofMul (mon (eps j))
    rw [← hpow, shiftUnit_pow_eps]
    congr 1
    have hd : ((j : ℕ) + (n + 1)) / (n + 1) = 1 := by
      rw [Nat.add_div_right _ n.succ_pos, Nat.div_eq_of_lt j.2]
    simp [hd, Nat.mod_eq_of_lt j.2, ← pow_mul]
  intro a
  exact Additive.ofMul.injective (DFunLike.congr_fun this a)

/-- The product `X_1 ⋯ X_N` acts as `1` on the quotient. -/
theorem preWeightRep_prod (f : Laurent K n) :
    preWeightRep n u v (Words.liftProd tUnit xUnit (n + 1) :
        (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) (Submodule.Quotient.mk f) =
      preWeightRep n u v 1 (Submodule.Quotient.mk f) := by
  obtain ⟨hx, -, ht⟩ := polynomialRep_units n (u ^ (2 * (n + 1))) (u ^ 2) v
  rw [map_one, Module.End.one_apply]
  refine (Submodule.Quotient.eq _).2 ⟨f, ?_⟩
  have hP : (scaledRep n (u ^ (2 * (n + 1))) (u ^ 2) v)
      (Words.liftProd tUnit xUnit (n + 1) :
        (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) f = mon (fun _ => 1) * f := by
    have h := liftProd_apply (n := n) v (n + 1) le_rfl f
    rw [← hx, ← show _ = heckeUnit v from funext ht] at h
    refine Eq.trans ?_ (h.trans (congrArg (fun a => mon a * f) (funext fun j => if_pos j.2)))
    exact LinearMap.congr_fun (congrArg Units.val (Words.map_liftProd
      (Units.map (scaledRep n (u ^ (2 * (n + 1))) (u ^ 2) v :
        ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →* Module.End K (Laurent K n)))
      tUnit xUnit (n + 1))) f
  rw [LinearMap.mulLeft_apply, sub_mul, one_mul]
  exact congrArg (· - f) hP.symm

/-- The power `π^N` acts as `1` on the quotient. -/
theorem preWeightRep_pi (f : Laurent K n) :
    preWeightRep n u v ((piUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) ^ (n + 1) :
        (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) (Submodule.Quotient.mk f) =
      preWeightRep n u v 1 (Submodule.Quotient.mk f) := by
  obtain ⟨-, hp, -⟩ := polynomialRep_units n (u ^ (2 * (n + 1))) (u ^ 2) v
  rw [map_one, Module.End.one_apply]
  refine congrArg Submodule.Quotient.mk ?_
  refine Eq.trans ?_ (shiftUnit_pow u f)
  rw [← hp, ← map_pow]
  rfl

/-- The polynomial representation on the weight lattice.

See more: cherednik-jones-polynomials-torus p.7
See more: standard textbooks -/
def weightPolynomialRep (n : ℕ) (u v : Kˣ) :
    WeightAlgebra n u v →ₐ[K] Module.End K (WeightLaurent K n) :=
  RingQuot.liftAlgHom K ⟨preWeightRep n u v, fun a b hab => by
    refine LinearMap.ext fun w => ?_
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (weightIdeal K n) w
    cases hab with
    | prod_x => exact preWeightRep_prod f
    | pi_pow => exact preWeightRep_pi f⟩

/-- The evaluation `{H}_ev` on the weight lattice: `(H 1)(t^(-ρ))`.

See more: cherednik-jones-polynomials-torus p.8
See more: standard textbooks -/
def weightEvaluation (n : ℕ) (u v : Kˣ) : WeightAlgebra n u v →ₗ[K] K :=
  weightEvalRho v ∘ₗ LinearMap.applyₗ (Submodule.Quotient.mk 1 : WeightLaurent K n) ∘ₗ
    (weightPolynomialRep n u v).toLinearMap

end DAHA.TypeA
