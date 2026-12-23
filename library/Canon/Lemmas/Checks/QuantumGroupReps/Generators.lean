/-
The restricted quantum group over a ring in which the quantum integers are invertible, by the
Drinfeld–Jimbo generators.
-/
import Canon.Lemmas.QuantumGroup.RestrictedBaseChange
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RMatrix.Transfer

/-!
# The restricted quantum group where the quantum integers are invertible

Let `k` be a commutative ring with a unit `q` such that the quantum factorials at `q ^ d_i` are
invertible, as for `k = ℂ⟦ħ⟧` and `q = exp ħ`.  Then the divided powers of the restricted quantum
group are multiples of powers, and an action of it is the same as operators `E_i`, `F_i`, `K_μ`
that satisfy the Drinfeld–Jimbo relations.

* `Checks.QuantumGroupReps.SatisfiesRelations R q E F K`: the relations, in an algebra over `k`.
* `Checks.QuantumGroupReps.existsUnique_algHom`: such elements of an algebra over `k` that embeds
  in an algebra over a field give exactly one algebra map from the restricted quantum group.
-/

open QuantumGroup QuantumGroup.RestrictedUq TensorProduct

namespace Checks.QuantumGroupReps

variable {I Y : Type*} [AddCommGroup Y] {C : CartanDatum I} (R : LatticeDatum C Y)
  {k : Type*} [CommRing k] (q : kˣ)

/-- The elements `E i`, `F i`, `K μ` of an algebra over a commutative ring `k` satisfy the
**Drinfeld–Jimbo relations** of the lattice data `R` at the unit `q`, the commutator of `E i` and
`F i` with its denominator cleared. -/
structure SatisfiesRelations {A : Type*} [Ring A] [Algebra k A] (E F : I → A) (K : Y → A) :
    Prop where
  K_zero : K 0 = 1
  K_mul : ∀ μ ν, K μ * K ν = K (μ + ν)
  K_E : ∀ μ i, K μ * E i = ((q ^ R.pairing i μ : kˣ) : k) • (E i * K μ)
  K_F : ∀ μ i, K μ * F i = ((q ^ (-R.pairing i μ) : kˣ) : k) • (F i * K μ)
  E_F : ∀ i, (((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k)) • (E i * F i - F i * E i) =
    K (R.root i) - K (-R.root i)
  E_F_of_ne : ∀ i j, i ≠ j → E i * F j = F j * E i
  serre_E : ∀ i j, i ≠ j → qSerre k (q ^ C.d i) (C.serreExp i j) (E i) (E j) = 0
  serre_F : ∀ i j, i ≠ j → qSerre k (q ^ C.d i) (C.serreExp i j) (F i) (F j) = 0

/-- The generators of the restricted quantum group satisfy the relations. -/
theorem satisfiesRelations_restrictedUq :
    SatisfiesRelations R q (fun i => E R k q i 1) (fun i => F R k q i 1) (K R k q) where
  K_zero := RestrictedUq.K_zero R k q
  K_mul := K_mul_K R k q
  K_E μ i := by rw [K_mul_E, pow_one]
  K_F μ i := by rw [K_mul_F, pow_one]
  E_F i := by
    have h := sub_inv_smul_kBinomial_one R k q i 0
    rw [← E_mul_F_sub] at h
    simpa using h
  E_F_of_ne _ _ h := E_mul_F_comm R k q h
  serre_E _ _ h := qSerre_E R k q h
  serre_F _ _ h := qSerre_F R k q h

section Lift

variable {R q}
variable {L : Type*} [Field L] [Algebra k L] {A A' : Type*} [Ring A] [Algebra k A] [Ring A']
  [Algebra k A'] [Algebra L A'] [IsScalarTower k L A']
  {E F : I → A} {K : Y → A} (σ : RatFunc ℚ →+* L)
  (hσ : Units.map (σ : RatFunc ℚ →* L) (genericParameter ℚ) = Units.map (algebraMap k L : k →* L) q)

include hσ in
/-- Elements of an algebra over `k` that satisfy the relations, mapped to an algebra over a field
into which `ℚ(X)` maps by `X ↦ q`, give a ring homomorphism from the quantum group over
`ℚ(X)`. -/
theorem exists_ringHom_of_satisfiesRelations (h : SatisfiesRelations R q E F K) (j : A →ₐ[k] A') :
    ∃ Φ : Uq (RatFunc ℚ) (genericParameter ℚ) R →+* A', (∀ c x, Φ (c • x) = σ c • Φ x) ∧
      (∀ i, Φ (Uq.E _ _ R i) = j (E i)) ∧ (∀ i, Φ (Uq.F _ _ R i) = j (F i)) ∧
      ∀ μ, Φ (Uq.K _ _ R μ) = j (K μ) := by
  let _ : Algebra (RatFunc ℚ) A' := ((algebraMap L A').comp σ).toAlgebra'
    fun c x => Algebra.commutes (σ c) x
  have hsmul : ∀ (c : RatFunc ℚ) (x : A'), c • x = σ c • x := fun c x => by
    rw [Algebra.smul_def, Algebra.smul_def]
    rfl
  have hpow : ∀ (n : ℤ) (x : A), ((genericParameter ℚ ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) • j x =
      j (((q ^ n : kˣ) : k) • x) := fun n x => by
    have h1 : σ ((genericParameter ℚ ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
        algebraMap k L ((q ^ n : kˣ) : k) := by
      have h2 := congrArg (fun u : Lˣ => ((u ^ n : Lˣ) : L)) hσ
      simp only [← map_zpow] at h2
      exact h2
    rw [hsmul, h1, algebraMap_smul, map_smul]
  have hbin : ∀ (d : ℕ) (n l : ℕ), σ (qBinomial (genericParameter ℚ ^ d) n l) =
      algebraMap k L (qBinomial (q ^ d) n l) := fun d n l => by
    rw [map_qBinomial, map_qBinomial, map_pow, map_pow]
    exact congrArg (fun u : Lˣ => qBinomial (u ^ d) n l) hσ
  have hserre : ∀ (d n : ℕ) (x y : A), qSerre (RatFunc ℚ) (genericParameter ℚ ^ d) n (j x) (j y) =
      j (qSerre k (q ^ d) n x y) := fun d n x y => by
    rw [map_qSerre]
    unfold qSerre
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hsmul, map_mul, map_pow, map_neg, map_one, hbin,
      ← algebraMap_smul L ((-1 : k) ^ l * qBinomial (q ^ d) n l), map_mul, map_pow, map_neg,
      map_one]
  refine ⟨(Uq.lift (k := RatFunc ℚ) (q := genericParameter ℚ) (R := R) (fun i => j (E i))
    (fun i => j (F i)) (fun μ => j (K μ)) (by rw [h.K_zero, map_one])
    (fun μ ν => by rw [← map_mul, h.K_mul])
    (fun μ i => by rw [← map_mul, h.K_E, ← map_mul, hpow])
    (fun μ i => by rw [← map_mul, h.K_F, ← map_mul, hpow])
    (fun i => ?_)
    (fun i i' hi => by rw [← map_mul, h.E_F_of_ne i i' hi, map_mul])
    (fun i i' hi => by rw [hserre, h.serre_E i i' hi, map_zero])
    (fun i i' hi => by rw [hserre, h.serre_F i i' hi, map_zero])).toRingHom,
    fun c x => ?_, fun i => ?_, fun i => ?_, fun μ => ?_⟩
  · have hne : ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        (((genericParameter ℚ ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 :=
      val_sub_val_inv_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
        (C.d_pos i).ne')
    have h1 := hpow (C.d i)
    have h2 := hpow (-(C.d i : ℤ))
    simp only [zpow_natCast, zpow_neg] at h1 h2
    rw [eq_inv_smul_iff₀ hne]
    simp only [← map_mul, ← map_sub]
    rw [← h.E_F, sub_smul, sub_smul, h1, h2, ← map_sub]
  · exact (map_smul (Uq.lift (k := RatFunc ℚ) _ _ _ _ _ _ _ _ _ _ _) c x).trans (hsmul _ _)
  · exact Uq.lift_E _ _ _ _ _ _ _ _ _ _ _ i
  · exact Uq.lift_F _ _ _ _ _ _ _ _ _ _ _ i
  · exact Uq.lift_K _ _ _ _ _ _ _ _ _ _ _ μ

/-- Where the quantum factorials are invertible, two algebra maps out of the restricted quantum
group that agree on the `E_i^(1)`, the `F_i^(1)` and the `K_μ` are equal. -/
theorem algHom_ext_of_isUnit (hfac : ∀ i n, IsUnit (qFactorial (q ^ C.d i) n))
    {φ ψ : RestrictedUq R k q →ₐ[k] A}
    (hE : ∀ i, φ (RestrictedUq.E R k q i 1) = ψ (RestrictedUq.E R k q i 1))
    (hF : ∀ i, φ (RestrictedUq.F R k q i 1) = ψ (RestrictedUq.F R k q i 1))
    (hK : ∀ μ, φ (RestrictedUq.K R k q μ) = ψ (RestrictedUq.K R k q μ)) : φ = ψ := by
  refine RestrictedUq.algHom_ext R k q (fun i n => ?_) (fun i n => ?_) hK
  · rw [E_eq_dividedPower R k q i n (hfac i n), dividedPowerB, map_smul, map_smul, map_pow,
      map_pow, hE]
  · rw [F_eq_dividedPower R k q i n (hfac i n), dividedPowerB, map_smul, map_smul, map_pow,
      map_pow, hF]

/-- Where the quantum factorials are invertible, a linear map between two representations of the
restricted quantum group that commutes with the `E_i^(1)`, the `F_i^(1)` and the `K_μ` commutes
with the whole algebra. -/
theorem comp_eq_comp_of_isUnit {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (hfac : ∀ i n, IsUnit (qFactorial (q ^ C.d i) n))
    {ρ : RestrictedUq R k q →ₐ[k] Module.End k V} {ρ' : RestrictedUq R k q →ₐ[k] Module.End k W}
    {f : V →ₗ[k] W}
    (hE : ∀ i, f ∘ₗ ρ (RestrictedUq.E R k q i 1) = ρ' (RestrictedUq.E R k q i 1) ∘ₗ f)
    (hF : ∀ i, f ∘ₗ ρ (RestrictedUq.F R k q i 1) = ρ' (RestrictedUq.F R k q i 1) ∘ₗ f)
    (hK : ∀ μ, f ∘ₗ ρ (RestrictedUq.K R k q μ) = ρ' (RestrictedUq.K R k q μ) ∘ₗ f)
    (a : RestrictedUq R k q) : f ∘ₗ ρ a = ρ' a ∘ₗ f := by
  let S : Subalgebra k (RestrictedUq R k q) :=
    { carrier := {a | f ∘ₗ ρ a = ρ' a ∘ₗ f}
      mul_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]
      add_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, map_add, LinearMap.comp_add, ha, hb, LinearMap.add_comp]
      algebraMap_mem' := fun c => LinearMap.ext fun v => by simp }
  have hS : Algebra.adjoin k (Set.range (fun p : I × ℕ => RestrictedUq.E R k q p.1 p.2) ∪
      Set.range (fun p : I × ℕ => RestrictedUq.F R k q p.1 p.2) ∪
      Set.range (RestrictedUq.K R k q)) ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro x ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩)
    · change RestrictedUq.E R k q i n ∈ S
      rw [E_eq_dividedPower R k q i n (hfac i n)]
      exact S.smul_mem (S.pow_mem (hE i) n) _
    · change RestrictedUq.F R k q i n ∈ S
      rw [F_eq_dividedPower R k q i n (hfac i n)]
      exact S.smul_mem (S.pow_mem (hF i) n) _
    · exact hK μ
  rw [adjoin_generators] at hS
  exact hS Algebra.mem_top

include hσ in
/-- **The restricted quantum group where the quantum integers are invertible.**  Let the quantum
factorials at the `q ^ d_i` be invertible in `k`, and let `ℚ(X)` map to a field over `k` by
`X ↦ q`.  Elements `E i`, `F i`, `K μ` of an algebra `A` over `k`, which embeds in an algebra over
the field, that satisfy the Drinfeld–Jimbo relations give exactly one algebra map from the
restricted quantum group to `A` that sends `E_i^(1)`, `F_i^(1)` and `K_μ` to them. -/
theorem existsUnique_algHom (h : SatisfiesRelations R q E F K)
    (hfac : ∀ i n, IsUnit (qFactorial (q ^ C.d i) n)) (j : A →ₐ[k] A')
    (hj : Function.Injective j) :
    ∃! φ : RestrictedUq R k q →ₐ[k] A, (∀ i, φ (RestrictedUq.E R k q i 1) = E i) ∧
      (∀ i, φ (RestrictedUq.F R k q i 1) = F i) ∧ ∀ μ, φ (RestrictedUq.K R k q μ) = K μ := by
  suffices hex : ∃ φ : RestrictedUq R k q →ₐ[k] A, (∀ i, φ (RestrictedUq.E R k q i 1) = E i) ∧
      (∀ i, φ (RestrictedUq.F R k q i 1) = F i) ∧ ∀ μ, φ (RestrictedUq.K R k q μ) = K μ by
    obtain ⟨φ, hφ⟩ := hex
    exact ⟨φ, hφ, fun φ' hφ' => algHom_ext_of_isUnit hfac
      (fun i => (hφ'.1 i).trans (hφ.1 i).symm) (fun i => (hφ'.2.1 i).trans (hφ.2.1 i).symm)
      fun μ => (hφ'.2.2 μ).trans (hφ.2.2 μ).symm⟩
  obtain ⟨Φ, hΦ, hE, hF, hK⟩ := exists_ringHom_of_satisfiesRelations σ hσ h j
  have hspec : ∀ a : laurentSubalgebra ℤ ℚ,
      σ (a : RatFunc ℚ) = algebraMap k L (specializationHom k q a) := fun a => by
    have h1 := RingHom.congr_fun (comp_specializationHom (algebraMap k L) q) a
    have h2 := RingHom.congr_fun (comp_specializationHom σ (genericParameter ℚ)) a
    rw [hσ, ← h1] at h2
    refine Eq.trans (congrArg σ ?_) h2
    have key : ∀ (i₁ i₂ : Algebra ℤ (RatFunc ℚ)) (f : LaurentPolynomial ℤ),
        @laurentAEval ℤ (RatFunc ℚ) _ _ i₁ (genericParameter ℚ) f =
          @laurentAEval ℤ (RatFunc ℚ) _ _ i₂ (genericParameter ℚ) f := fun i₁ i₂ f => by
      rw [Subsingleton.elim i₁ i₂]
    exact (coe_laurentEquivAdjoin_symm (genericParameter ℚ)
      transcendental_int_ratFunc_X a).symm.trans (key _ _ _)
  have hdiv : ∀ (i : I) (n : ℕ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) (a : A), Φ x = j a →
      Φ (dividedPowerB (genericParameter ℚ ^ C.d i) x n) = j (dividedPowerB (q ^ C.d i) a n) :=
    fun i n x a hx => by
    have hgen : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
      qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
        (C.d_pos i).ne') n
    have hfacσ : σ (qFactorial (genericParameter ℚ ^ C.d i) n) =
        algebraMap k L (qFactorial (q ^ C.d i) n) := by
      rw [map_qFactorial, map_qFactorial, map_pow, map_pow]
      exact congrArg (fun u : Lˣ => qFactorial (u ^ C.d i) n) hσ
    refine smul_right_injective A' ((map_ne_zero σ).mpr hgen) ?_
    change σ _ • Φ _ = σ _ • j _
    rw [← hΦ, qFactorial_smul_dividedPower _ _ hgen, hfacσ, algebraMap_smul, ← map_smul,
      qFactorial_smul_dividedPower_of_isUnit _ _ (hfac i n), map_pow, map_pow, hx]
  have hmem : ∀ u : Uq.lusztigForm ℤ ℚ R, ∃ a : A, j a = Φ u := by
    rintro ⟨u, hu⟩
    refine Algebra.adjoin_induction (p := fun u _ => ∃ a : A, j a = Φ u) ?_ ?_ ?_ ?_ hu
    · rintro x ((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩)
      · exact ⟨_, (hdiv i n _ _ (hE i)).symm⟩
      · exact ⟨_, (hdiv i n _ _ (hF i)).symm⟩
      · exact ⟨_, (hK μ).symm⟩
    · intro a
      refine ⟨algebraMap k A (specializationHom k q a), ?_⟩
      rw [Algebra.algebraMap_eq_smul_one a]
      refine Eq.trans ?_ (hΦ (a : RatFunc ℚ) 1).symm
      rw [hspec, map_one, AlgHom.commutes, algebraMap_smul, Algebra.algebraMap_eq_smul_one]
    · rintro x y - - ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    · rintro x y - - ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a * b, by rw [map_mul, map_mul, ha, hb]⟩
  choose ψ hψ using hmem
  have hψ_eq : ∀ {u : Uq.lusztigForm ℤ ℚ R} {a : A}, Φ u = j a → ψ u = a := fun hu =>
    hj ((hψ _).trans hu)
  let _ := specializationAlgebra k q
  let _ : Algebra (laurentSubalgebra ℤ ℚ) A := Algebra.compHom A (specializationHom k q)
  have : IsScalarTower (laurentSubalgebra ℤ ℚ) k A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ψ' : Uq.lusztigForm ℤ ℚ R →ₐ[laurentSubalgebra ℤ ℚ] A :=
    { toFun := ψ
      map_one' := hψ_eq (by simp)
      map_mul' := fun x y => hψ_eq (by rw [map_mul, hψ, hψ]; exact map_mul Φ _ _)
      map_zero' := hψ_eq (by simp)
      map_add' := fun x y => hψ_eq (by rw [map_add, hψ, hψ]; exact map_add Φ _ _)
      commutes' := fun a => hψ_eq (by
        rw [Algebra.algebraMap_eq_smul_one a]
        refine (hΦ (a : RatFunc ℚ) 1).trans ?_
        rw [hspec, map_one, algebraMap_smul, ← Algebra.algebraMap_eq_smul_one]
        exact (AlgHom.commutes j _).symm) }
  let φ : RestrictedUq R k q →ₐ[k] A :=
    (Algebra.TensorProduct.lift (Algebra.ofId k A) ψ'
        fun b _ => Algebra.commute_algebraMap_left b _ :
      k ⊗[laurentSubalgebra ℤ ℚ] Uq.lusztigForm ℤ ℚ R →ₐ[k] A)
  have hφ : ∀ u, φ (ofLusztigForm R k q u) = ψ u := fun u => by
    refine (Algebra.TensorProduct.lift_tmul _ _ _ 1 u).trans ?_
    rw [map_one, one_mul]
    rfl
  refine ⟨φ, fun i => ?_, fun i => ?_, fun μ => (hφ _).trans (hψ_eq (hK μ))⟩
  · exact (hφ _).trans (hψ_eq ((congrArg Φ (dividedPower_one _ _)).trans (hE i)))
  · exact (hφ _).trans (hψ_eq ((congrArg Φ (dividedPower_one _ _)).trans (hF i)))

end Lift

end Checks.QuantumGroupReps
