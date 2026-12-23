import Canon.AlgebraicGeometry.DModule.Twisted
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section

open exteriorPower

namespace Algebra

section AlmostPolynomial

variable {R A Λ M : Type*} [CommRing R] [CommRing A] [Algebra R A] [Ring Λ] [Algebra R Λ]
  [AddCommGroup M] [Module A M] [Module.Projective A M] [Module.Finite A M]

/-- Non-instance: if `Gr_1(Λ) ≅ M = 𝒪_X` (rank one) then `Λ_1 ≠ Λ_0`; the structure records
`Gr(Λ) ≅ Sym(M)`, not merely a filtration. -/
theorem AlmostPolynomial.not_le_zero_of_rank_one [Nontrivial A] (P : AlmostPolynomial R A Λ A) :
    ¬ P.F 1 ≤ P.F 0 := by
  intro hle
  obtain ⟨x, hx⟩ := (P.mem_pow_iff 1 (SymmetricAlgebra.ι A A 1)).1
    (by rw [pow_one]; exact ⟨1, rfl⟩)
  have h0 : P.symbol 1 x = 0 := (P.symbol_eq_zero_iff 1 x).2 (Or.inr ⟨0, zero_lt_one, hle x.2⟩)
  have := congrArg (SymmetricAlgebra.lift (LinearMap.id : A →ₗ[A] A)) (hx.symm.trans h0)
  simp [SymmetricAlgebra.lift_ι_apply] at this

/-- Degenerate case: `Λ = 𝒪_X` with `H = 0` (`Λ_i = 𝒪_X` for all `i`, `Gr(Λ) = 𝒪_X = Sym(0)`,
`ψ = 0`) is split almost polynomial. -/
theorem SplitAlmostPolynomial.nonempty_self (A : Type*) [CommRing A] :
    Nonempty (SplitAlmostPolynomial A A A (Fin 0 → A)) := by
  have hbot : LinearMap.range (SymmetricAlgebra.ι A (Fin 0 → A)) = ⊥ :=
    LinearMap.range_eq_bot.2 <| LinearMap.ext fun m => by
      rw [Subsingleton.elim m 0, map_zero, LinearMap.zero_apply]
  let alg : (⊤ : AddSubgroup A) →+ SymmetricAlgebra A (Fin 0 → A) :=
    (algebraMap A (SymmetricAlgebra A (Fin 0 → A))).toAddMonoidHom.comp (⊤ : AddSubgroup A).subtype
  refine ⟨{
    ι := AlgHom.id A A
    F := fun _ => ⊤
    mono := fun _ _ _ => le_rfl
    mul_mem := fun _ _ => AddSubgroup.mem_top _
    exhaustive := fun x => ⟨0, AddSubgroup.mem_top x⟩
    mem_zero_iff := fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => AddSubgroup.mem_top x⟩
    symbol := fun n => if n = 0 then alg else 0
    symbol_ι := fun a => by simp [alg]
    symbol_mul := fun {m n} x y => by
      rcases m with _ | m <;> rcases n with _ | n <;> simp [alg]
    symbol_eq_zero_iff := fun n x => by
      rcases n with _ | n
      · simp [alg, SymmetricAlgebra.algebraMap_eq_zero_iff]
      · rw [if_neg (Nat.succ_ne_zero n), AddMonoidHom.zero_apply]
        exact ⟨fun _ => Or.inr ⟨0, n.succ_pos, AddSubgroup.mem_top _⟩, fun _ => rfl⟩
    mem_pow_iff := fun n s => by
      rcases n with _ | n
      · rw [pow_zero, Submodule.mem_one]
        exact ⟨fun ⟨y, hy⟩ => ⟨⟨y, AddSubgroup.mem_top y⟩, by simpa [alg] using hy⟩,
          fun ⟨x, hx⟩ => ⟨x, by simpa [alg] using hx⟩⟩
      · rw [hbot, pow_succ, Submodule.mul_bot, Submodule.mem_bot]
        exact ⟨fun h => ⟨0, by simp [h]⟩, fun ⟨x, hx⟩ => by simpa using hx.symm⟩
    ψ := 0
    ψ_mem := fun _ => AddSubgroup.mem_top _
    ψ_smul := fun a m => by simp
    symbol_ψ := fun m => by
      simp only [if_neg one_ne_zero, AddMonoidHom.zero_apply]
      rw [Subsingleton.elim m 0, map_zero]
  }⟩

/-- Characterisation (`Λ_1 ≅ H^* ⊕ 𝒪_X` via `ψ`, Theorem 2.11): every `x ∈ Λ_1` is `ψ(m) + ι(a)`. -/
theorem SplitAlmostPolynomial.exists_eq_ψ_add_ι (P : SplitAlmostPolynomial R A Λ M) {x : Λ}
    (hx : x ∈ P.F 1) : ∃ (m : M) (a : A), x = P.ψ m + P.ι a := by
  have hs := (P.mem_pow_iff 1 (P.symbol 1 ⟨x, hx⟩)).2 ⟨_, rfl⟩
  rw [pow_one] at hs
  obtain ⟨m, hm⟩ := hs
  have h0 : P.symbol 1 (⟨x, hx⟩ - ⟨P.ψ m, P.ψ_mem m⟩) = 0 := by
    rw [map_sub, P.symbol_ψ, hm, sub_self]
  rcases (P.symbol_eq_zero_iff 1 _).1 h0 with h | ⟨j, hj, hmem⟩
  · refine ⟨m, 0, ?_⟩
    rw [map_zero, add_zero, ← sub_eq_zero]
    exact h
  · obtain rfl := Nat.lt_one_iff.1 hj
    obtain ⟨a, ha⟩ := (P.mem_zero_iff _).1 hmem
    refine ⟨m, a, ?_⟩
    rw [ha, AddSubgroup.coe_sub]
    simp

/-- Characterisation (`ψ` splits `Λ_1 → Gr_1`): `ψ(M) ∩ Λ_0 = 0`. -/
theorem SplitAlmostPolynomial.eq_zero_of_ψ_mem_zero (P : SplitAlmostPolynomial R A Λ M) {m : M}
    (hm : P.ψ m ∈ P.F 0) : m = 0 := by
  have h0 : SymmetricAlgebra.ι A M m = 0 := by
    rw [← P.symbol_ψ]
    exact (P.symbol_eq_zero_iff 1 _).2 (Or.inr ⟨0, zero_lt_one, hm⟩)
  refine (Module.forall_dual_apply_eq_zero_iff A m).1 fun φ => ?_
  have := congrArg (SymmetricAlgebra.lift φ) h0
  rwa [SymmetricAlgebra.lift_ι_apply, map_zero] at this

/-- The Leibniz defect of `φ` lies in `Λ_0 = 𝒪_X`: `[ψ(x), ι(a)] ∈ Λ_0` (so `φ(ae) - aφ(e)` is
`δ(a) ⊗ e`, `𝒪_X`-valued). -/
theorem SplitAlmostPolynomial.commutator_mem_zero (P : SplitAlmostPolynomial R A Λ M) (x : M)
    (a : A) : P.ψ x * P.ι a - P.ι a * P.ψ x ∈ P.F 0 := by
  have hι : P.ι a ∈ P.F 0 := (P.mem_zero_iff _).2 ⟨a, rfl⟩
  have h1 : P.symbol 1 ⟨P.ψ x * P.ι a, P.mul_mem (P.ψ_mem x) hι⟩ =
      P.symbol 1 ⟨P.ψ x, P.ψ_mem x⟩ * P.symbol 0 ⟨P.ι a, hι⟩ :=
    P.symbol_mul (m := 1) (n := 0) ⟨P.ψ x, P.ψ_mem x⟩ ⟨P.ι a, hι⟩
  have h2 : P.symbol 1 ⟨P.ι a * P.ψ x, P.mul_mem hι (P.ψ_mem x)⟩ =
      P.symbol 0 ⟨P.ι a, hι⟩ * P.symbol 1 ⟨P.ψ x, P.ψ_mem x⟩ :=
    P.symbol_mul (m := 0) (n := 1) ⟨P.ι a, hι⟩ ⟨P.ψ x, P.ψ_mem x⟩
  have h0 : P.symbol 1 (⟨P.ψ x * P.ι a, P.mul_mem (P.ψ_mem x) hι⟩ -
      ⟨P.ι a * P.ψ x, P.mul_mem hι (P.ψ_mem x)⟩) = 0 := by
    rw [map_sub, h1, h2, mul_comm, sub_self]
  rcases (P.symbol_eq_zero_iff 1 _).1 h0 with h | ⟨j, hj, hmem⟩
  · rw [show P.ψ x * P.ι a - P.ι a * P.ψ x = 0 from h]
    exact zero_mem _
  · obtain rfl := Nat.lt_one_iff.1 hj
    exact hmem

variable {E : Type*} [AddCommGroup E] [Module Λ E] [Module A E]

/-- Leibniz rule for `φ`: `φ(ae)(x) - aφ(e)(x) = [ψ(x), ι(a)] e`. -/
theorem SplitAlmostPolynomial.actionMap_smul_sub (P : SplitAlmostPolynomial R A Λ M)
    (hE : ∀ (a : A) (e : E), P.ι a • e = a • e) (a : A) (e : E) (x : M) :
    P.actionMap E hE (a • e) x - a • P.actionMap E hE e x =
      (P.ψ x * P.ι a - P.ι a * P.ψ x) • e := by
  simp only [SplitAlmostPolynomial.actionMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, sub_smul, mul_smul, hE]

/-- `φ''` is the action of `Λ_1`: `φ''((x, a) ⊗ e) = (ψ(x) + ι(a)) e`. -/
theorem SplitAlmostPolynomial.firstOrderAction_eq (P : SplitAlmostPolynomial R A Λ M)
    (hE : ∀ (a : A) (e : E), P.ι a • e = a • e) (x : M) (a : A) (e : E) :
    P.firstOrderAction hE (x, a) e = (P.ψ x + P.ι a) • e := by
  simp [SplitAlmostPolynomial.firstOrderAction, SplitAlmostPolynomial.actionMap, add_smul, hE]

/-- `ι : 𝒪_X → Λ` is injective (`σ_0 ∘ ι` is the unit of `Sym(M)`). -/
theorem SplitAlmostPolynomial.ι_injective (P : SplitAlmostPolynomial R A Λ M) :
    Function.Injective P.ι := by
  refine (injective_iff_map_eq_zero P.ι).2 fun a ha => ?_
  have h1 := P.symbol_ι a
  have h0 : P.symbol 0 ⟨P.ι a, (P.mem_zero_iff _).2 ⟨a, rfl⟩⟩ = 0 := by
    have : (⟨P.ι a, (P.mem_zero_iff _).2 ⟨a, rfl⟩⟩ : P.F 0) = 0 := Subtype.ext ha
    rw [this, map_zero]
  rw [h0, eq_comm, SymmetricAlgebra.algebraMap_eq_zero_iff] at h1
  exact h1

/-- Leibniz rule for `φ` with respect to a derivation `δ : 𝒪_X → H = M^*`:
`φ(ae) = aφ(e) + δ(a) ⊗ e`, where `δ(a)(x) = ι⁻¹[ψ(x), ι(a)]`. -/
theorem SplitAlmostPolynomial.exists_derivation_actionMap_leibniz
    (P : SplitAlmostPolynomial R A Λ M) (hE : ∀ (a : A) (e : E), P.ι a • e = a • e) :
    ∃ δ : Derivation R A (Module.Dual A M),
      (∀ (a : A) (x : M), P.ι (δ a x) = P.ψ x * P.ι a - P.ι a * P.ψ x) ∧
      ∀ (a : A) (e : E), P.actionMap E hE (a • e) =
        a • P.actionMap E hE e + (δ a).smulRight e := by
  have hc : ∀ (a : A) (x : M), ∃ c, P.ι c = P.ψ x * P.ι a - P.ι a * P.ψ x := fun a x =>
    (P.mem_zero_iff _).1 (Algebra.SplitAlmostPolynomial.commutator_mem_zero P x a)
  choose d hd using hc
  have hinj := Algebra.SplitAlmostPolynomial.ι_injective P
  let δ : Derivation R A (Module.Dual A M) :=
    { toFun := fun a =>
        { toFun := d a
          map_add' := fun x y => hinj (by
            simp only [hd, map_add, add_mul, mul_add]; abel)
          map_smul' := fun b x => hinj (by
            simp only [hd, P.ψ_smul, smul_eq_mul, map_mul, RingHom.id_apply, mul_sub,
              mul_assoc]
            rw [← mul_assoc (P.ι a), ← map_mul, mul_comm a b, map_mul, mul_assoc]) }
      map_add' := fun a b => LinearMap.ext fun x => hinj (by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hd, map_add, mul_add,
          add_mul]; abel)
      map_smul' := fun r a => LinearMap.ext fun x => hinj (by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, hd, RingHom.id_apply,
          map_smul, mul_smul_comm, smul_mul_assoc, smul_sub])
      map_one_eq_zero' := LinearMap.ext fun x => hinj (by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, hd, map_one, mul_one, one_mul, sub_self,
          LinearMap.zero_apply, map_zero])
      leibniz' := fun a b => LinearMap.ext fun x => hinj (by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul]
        rw [mul_comm b, map_add, map_mul, map_mul, hd, hd, hd, map_mul]
        simp only [mul_sub, sub_mul, mul_assoc]
        abel) }
  refine ⟨δ, fun a x => hd a x, fun a e => LinearMap.ext fun x => ?_⟩
  have h := Algebra.SplitAlmostPolynomial.actionMap_smul_sub P hE a e x
  rw [sub_eq_iff_eq_add'] at h
  rw [LinearMap.add_apply, LinearMap.smul_apply, h, LinearMap.smulRight_apply, ← hd, hE]
  rfl

/-- `φ(e) ∈ Hom_A(M, E)` is the image of a unique element of `M^* ⊗_A E = H ⊗ E` under the
canonical map (`M` f.g. projective): the printed `φ : E → H ⊗ E` corresponds to `actionMap`.
True of every element of `Hom_A(M, E)` (`dualTensorHom_bijective`); it does not test the value
of `actionMap`. -/
theorem SplitAlmostPolynomial.existsUnique_dualTensorHom_eq_actionMap
    (P : SplitAlmostPolynomial R A Λ M) (hE : ∀ (a : A) (e : E), P.ι a • e = a • e) (e : E) :
    ∃! t : TensorProduct A (Module.Dual A M) E, dualTensorHom A M E t = P.actionMap E hE e :=
  (dualTensorHom_bijective (R := A) (M := M) (N := E)).existsUnique _

/-- For `M` f.g. projective the canonical map `M^* ⊗_A E → Hom_A(M, E)` (`dualTensorHom`) is an
`A`-linear equivalence, and it carries the printed `φ : E → H ⊗ E = M^* ⊗_A E` to `actionMap`. -/
theorem SplitAlmostPolynomial.exists_dualTensorHom_equiv_actionMap
    (P : SplitAlmostPolynomial R A Λ M) (hE : ∀ (a : A) (e : E), P.ι a • e = a • e) :
    ∃ (eqv : TensorProduct A (Module.Dual A M) E ≃ₗ[A] (M →ₗ[A] E))
      (φ : E →+ TensorProduct A (Module.Dual A M) E),
      (∀ t, eqv t = dualTensorHom A M E t) ∧ ∀ e, eqv (φ e) = P.actionMap E hE e := by
  let eqv := LinearEquiv.ofBijective (dualTensorHom A M E)
    (dualTensorHom_bijective (R := A) (M := M) (N := E))
  exact ⟨eqv, eqv.symm.toLinearMap.toAddMonoidHom.comp (P.actionMap E hE), fun _ => rfl,
    fun e => eqv.apply_symm_apply _⟩

/-- `φ` commutes with localisation `A → A_f`: for `Λ → Λ'` over `A → A' = A_f` (the restriction
of `Λ` to `D(f) = Spec A_f`, split by `ψ'` with `ψ'(x/1) = ψ(x)`), `M → M' = M_f`, and a map
`E → E'` of `Λ`-modules to a `Λ'`-module, `φ_{E'}(e|_{D(f)})(x/1) = (φ_E(e)(x))|_{D(f)}`; so the
`φ` of the affine charts `D(f)` agree on overlaps and glue. -/
theorem SplitAlmostPolynomial.actionMap_localization {A' Λ' M' E' : Type*} [CommRing A']
    [Algebra R A'] [Algebra A A'] (f : A) [IsLocalization.Away f A'] [Ring Λ'] [Algebra R Λ']
    [AddCommGroup M'] [Module A' M'] [Module A M'] [IsScalarTower A A' M']
    [Module.Projective A' M'] [Module.Finite A' M'] [AddCommGroup E'] [Module Λ' E']
    [Module A' E'] (P : SplitAlmostPolynomial R A Λ M) (P' : SplitAlmostPolynomial R A' Λ' M')
    (hE : ∀ (a : A) (e : E), P.ι a • e = a • e) (hE' : ∀ (a : A') (e : E'), P'.ι a • e = a • e)
    (lΛ : Λ →ₐ[R] Λ') (_hι : ∀ a : A, lΛ (P.ι a) = P'.ι (algebraMap A A' a))
    (lM : M →ₗ[A] M') [IsLocalizedModule (Submonoid.powers f) lM]
    (hψ : ∀ x : M, lΛ (P.ψ x) = P'.ψ (lM x))
    (lE : E →+ E') (hlE : ∀ (l : Λ) (e : E), lE (l • e) = lΛ l • lE e) (e : E) (x : M) :
    P'.actionMap E' hE' (lE e) (lM x) = lE (P.actionMap E hE e x) := by
  change P'.ψ (lM x) • lE e = lE (P.ψ x • e)
  rw [hlE, hψ]

/-- Right multiplication by `ι(b)` on `Λ_1 = ψ(M) ⊕ ι(A)` is the twisted right structure:
`(ψ(x) + ι(a)) ι(b) = ψ(bx) + ι(ab + c)`, where `ι(c) = [ψ(x), ι(b)]`. -/
theorem SplitAlmostPolynomial.ψ_add_ι_mul_ι (P : SplitAlmostPolynomial R A Λ M) (x : M)
    (a b c : A) (hc : P.ι c = P.ψ x * P.ι b - P.ι b * P.ψ x) :
    (P.ψ x + P.ι a) * P.ι b = P.ψ (b • x) + P.ι (a * b + c) := by
  rw [P.ψ_smul, map_add, map_mul, hc, add_mul]
  abel

/-- `φ''` is balanced for the twisted right `𝒪_X`-structure of `Λ_1`:
`φ''((x, a)·b, e) = φ''((x, a), be)`, `(x, a)·b = (bx, ab + c)`, where `ι(c) = [ψ(x), ι(b)]`. -/
theorem SplitAlmostPolynomial.firstOrderAction_balanced (P : SplitAlmostPolynomial R A Λ M)
    (hE : ∀ (a : A) (e : E), P.ι a • e = a • e) (x : M) (a b c : A)
    (hc : P.ι c = P.ψ x * P.ι b - P.ι b * P.ψ x) (e : E) :
    P.firstOrderAction hE (b • x, a * b + c) e = P.firstOrderAction hE (x, a) (b • e) := by
  rw [Algebra.SplitAlmostPolynomial.firstOrderAction_eq,
    Algebra.SplitAlmostPolynomial.firstOrderAction_eq,
    ← Algebra.SplitAlmostPolynomial.ψ_add_ι_mul_ι P x a b c hc, mul_smul, hE]

end AlmostPolynomial

section Leibniz

variable {A M E : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup E] [Module A E]

/-- For any additive `φ : E → Hom_A(M, E)` with the Leibniz rule `φ(ae) = aφ(e) + δ(a) ⊗ e`
(no `Λ`-module structure on `E`), `((x, a), e) ↦ φ(e)(x) + ae` is balanced for the twisted right
structure `(x, a)·b = (bx, ab + δ(b)(x))` of `Λ_1`. -/
theorem firstOrder_balanced_of_leibniz (φ : E →+ (M →ₗ[A] E)) (δ : A → Module.Dual A M)
    (hφ : ∀ (a : A) (e : E), φ (a • e) = a • φ e + (δ a).smulRight e) (x : M) (a b : A) (e : E) :
    φ e (b • x) + (a * b + δ b x) • e = φ (b • e) x + a • b • e := by
  rw [hφ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, map_smul,
    add_smul, mul_smul]
  abel

end Leibniz

section Triple

variable {R A H : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup H] [Module A H]
  [Module R H]

/-- Leibniz formula (2.10.7): `{a, cb}_γ = a(δc) b + c{a, b}_γ`. -/
theorem bracketOf_smul_right (δ : Derivation R A H) (γK : H →+ ⋀[A]^2 H)
    (hγK : ∀ (c : A) (u : H), γK (c • u) = c • γK u + ιMulti A 2 ![u, δ c])
    (a b : Module.Dual A H) (c : A) :
    bracketOf δ γK hγK a (c • b) = a (δ c) • b + c • bracketOf δ γK hγK a b := by
  have hv : ![a, c • b] = fun i => ![1, c] i • ![a, b] i := by
    funext i; fin_cases i <;> simp
  refine LinearMap.ext fun u => ?_
  simp only [bracketOf, LinearMap.coe_mk, AddHom.coe_mk, hv, AlternatingMap.map_smul_univ,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, map_smul,
    LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, Derivation.leibniz, map_add]
  ring

omit [Module R H] in
/-- In rank one (`H = 𝒪_X`), `⋀²H = 0`. -/
theorem ιMulti_two_rankOne (u v : A) : ιMulti A 2 ![u, v] = 0 := by
  have hv : ![u, v] = fun i => ![u, v] i • (fun _ : Fin 2 => (1 : A)) i := by
    funext i; fin_cases i <;> simp
  rw [hv, AlternatingMap.map_smul_univ,
    (ιMulti A 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide), smul_zero]

/-- Check on the main example (rank one): for `H = Ω¹ = 𝒪_X dx`, `δ = D` (so `df = D(f) dx`)
and `γ_K = 0`, the bracket is `[f∂, g∂] = (f D g - g D f) ∂`. -/
theorem bracketOf_rankOne (D : Derivation R A A) (a b : Module.Dual A A) :
    bracketOf D 0 (fun c u => by simp [ιMulti_two_rankOne]) a b 1 =
      a 1 * D (b 1) - b 1 * D (a 1) := by
  obtain ⟨f, rfl⟩ : ∃ f : A, a = f • LinearMap.id := ⟨a 1, LinearMap.ext_ring (by simp)⟩
  obtain ⟨g, rfl⟩ : ∃ g : A, b = g • LinearMap.id := ⟨b 1, LinearMap.ext_ring (by simp)⟩
  simp only [bracketOf, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.zero_apply, map_zero,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  ring

omit [Module R H] in
/-- Jacobi for the rank-one bracket with `γ_K = 0`: `{f∂, g∂} = (f Dg - g Df)∂` satisfies 2.10.8. -/
theorem jacobi_rankOne (D : Derivation R A A) (γK : A →+ ⋀[A]^2 A) (hK : ∀ u, γK u = 0)
    (hγ : ∀ (c u : A), γK (c • u) = c • γK u + ιMulti A 2 ![u, D c]) (a b c : Module.Dual A A) :
    bracketOf D γK hγ (bracketOf D γK hγ a b) c + bracketOf D γK hγ (bracketOf D γK hγ b c) a +
      bracketOf D γK hγ (bracketOf D γK hγ c a) b = 0 := by
  have hL : ∀ x y : A, D (x * y) = x * D y + y * D x := fun x y => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hbr : ∀ x y : A, bracketOf D γK hγ (x • LinearMap.id) (y • LinearMap.id) =
      (x * D y - y * D x) • LinearMap.id := fun x y => LinearMap.ext_ring (by
    simp only [bracketOf, LinearMap.coe_mk, AddHom.coe_mk, hK, map_zero, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul]; ring_nf)
  obtain ⟨f, rfl⟩ : ∃ f : A, a = f • LinearMap.id := ⟨a 1, LinearMap.ext_ring (by simp)⟩
  obtain ⟨g, rfl⟩ : ∃ g : A, b = g • LinearMap.id := ⟨b 1, LinearMap.ext_ring (by simp)⟩
  obtain ⟨h, rfl⟩ : ∃ h : A, c = h • LinearMap.id := ⟨c 1, LinearMap.ext_ring (by simp)⟩
  simp only [hbr]
  refine LinearMap.ext_ring ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
    LinearMap.zero_apply, map_sub, hL]
  ring

/-- Test (2.10.8 for the main example): the rank-one triple `(Ω¹ = 𝒪_X dx, δ = D,
γ = (u ↦ u ∧ -, 0))` of a vector field `D` satisfies 2.10.1-2.10.8, in particular Jacobi. -/
theorem exists_rankOneTriple (D : Derivation R A A) :
    ∃ T : AlmostPolynomialTriple R A A, T.δ = D :=
  ⟨{ δ := D
     γ := 0
     γ_fst := fun u h => by rw [ιMulti_two_rankOne]; rfl
     γ_smul := fun b u => by simp [Prod.mk_zero_zero]
     jacobi := fun a b c => jacobi_rankOne D _ (fun u => by simp) _ a b c }, rfl⟩

/-- Model (the main example of 2.10 on the affine line `X = 𝔸¹_ℚ = Spec ℚ[x]`): the rank-one triple
`(H = Ω¹ = ℚ[x] dx, δ = d, γ = (u ↦ u ∧ -, 0))`, `δ(f) = f' dx`; its `Λ^{H,δ}` is `D_{𝔸¹}`. -/
def affineLineTriple : AlmostPolynomialTriple ℚ (Polynomial ℚ) (Polynomial ℚ) where
  δ := Polynomial.derivative'
  γ := 0
  γ_fst u h := by rw [ιMulti_two_rankOne]; rfl
  γ_smul b u := by simp [Prod.mk_zero_zero]
  jacobi a b c := jacobi_rankOne Polynomial.derivative' _ (fun u => by simp) _ a b c

end Triple

section Tdo

/-- Non-instance: on `X̃ = G_m = Spec ℚ[t, t⁻¹]` (`L` trivial on a point), multiplication by `t` is
a differential operator but not `G_m`-invariant, so not in `D_L^h`. -/
theorem mulLeft_single_one_not_mem_gmInvariantDiffOp :
    LinearMap.mulLeft ℚ (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) ∈
        diffOp ℚ (AddMonoidAlgebra ℚ ℤ) ∧
      LinearMap.mulLeft ℚ (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) ∉
        gmInvariantDiffOp (AddMonoidAlgebra.grade ℚ : ℤ → Submodule ℚ (AddMonoidAlgebra ℚ ℤ)) := by
  refine ⟨?_, fun h => ?_⟩
  · refine Submodule.mem_iSup_of_mem 1 ((mem_diffOpOrderLT_succ _ _ _).2 fun b => ?_)
    rw [diffOpOrderLT_zero, Submodule.mem_bot]
    refine LinearMap.ext fun x => ?_
    simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, LinearMap.zero_apply]
    ring
  · have h1 := (show _ ∧ ∀ n, ∀ b ∈ AddMonoidAlgebra.grade ℚ n, _ ∈ AddMonoidAlgebra.grade ℚ n
      from h).2 0 1 (SetLike.one_mem_graded _)
    rw [LinearMap.mulLeft_apply, mul_one, AddMonoidAlgebra.mem_grade_iff,
      AddMonoidAlgebra.coeff_single] at h1
    simp at h1

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B] (𝒜 : ℤ → Submodule k B)
  [GradedAlgebra 𝒜]

/-- `h = -t d/dt` acts on `B_n` (weight `n`) by `-n`. -/
theorem gradingOperator_of_mem {n : ℤ} {b : B} (hb : b ∈ 𝒜 n) :
    gradingOperator 𝒜 b = -((n : k) • b) := by
  simp only [gradingOperator, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem 𝒜 hb]
  rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
  simp

/-- `h` is a derivation of `B`: `h(xy) = x h(y) + h(x) y` (the grading is multiplicative). -/
theorem gradingOperator_mul (x y : B) :
    gradingOperator 𝒜 (x * y) = x * gradingOperator 𝒜 y + gradingOperator 𝒜 x * y := by
  refine DirectSum.Decomposition.inductionOn 𝒜 (motive := fun x => gradingOperator 𝒜 (x * y) =
    x * gradingOperator 𝒜 y + gradingOperator 𝒜 x * y) ?_ (fun {i} x => ?_)
    (fun x x' hx hx' => ?_) x
  · simp only [zero_mul, map_zero, add_zero]
  · refine DirectSum.Decomposition.inductionOn 𝒜 (motive := fun y =>
      gradingOperator 𝒜 (x * y) = x * gradingOperator 𝒜 y + gradingOperator 𝒜 x * y) ?_
      (fun {j} y => ?_) (fun y y' hy hy' => ?_) y
    · simp only [mul_zero, map_zero, add_zero]
    · rw [gradingOperator_of_mem 𝒜 (SetLike.GradedMul.mul_mem x.2 y.2),
        gradingOperator_of_mem 𝒜 x.2, gradingOperator_of_mem 𝒜 y.2]
      simp only [Int.cast_add, add_smul, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul]
      abel
    · rw [mul_add, map_add, hy, hy', map_add, mul_add, mul_add]
      abel
  · rw [add_mul, map_add, hx, hx', map_add, add_mul, add_mul]
    abel

/-- Characterisation (`h ∈ D_L^h`): `h = -t d/dt` is a `G_m`-invariant differential operator; it
is a derivation (`[h, b]` is multiplication by `h(b)`, so `h` has order `≤ 1`) preserving every
`B_n`: the global section `h` of `D_L^h` on affine `X = Spec B_0`. -/
theorem gradingOperator_mem_gmInvariantDiffOp : gradingOperator 𝒜 ∈ gmInvariantDiffOp 𝒜 := by
  have hc (b : B) : diffOpCommutator (AlgHom.id k B) (gradingOperator 𝒜) b =
      LinearMap.mulLeft k (gradingOperator 𝒜 b) := LinearMap.ext fun x => by
    simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, gradingOperator_mul]
    ring
  refine (show _ ∧ ∀ n, ∀ b ∈ 𝒜 n, _ ∈ 𝒜 n from ⟨?_, fun n b hb => ?_⟩)
  · refine Submodule.mem_iSup_of_mem 2 ((mem_diffOpOrderLT_succ _ _ _).2 fun b => ?_)
    rw [hc]
    refine (mem_diffOpOrderLT_succ _ _ _).2 fun c => ?_
    rw [diffOpOrderLT_zero, Submodule.mem_bot]
    refine LinearMap.ext fun x => ?_
    simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, LinearMap.zero_apply]
    ring
  · rw [gradingOperator_of_mem 𝒜 hb]
    exact neg_mem ((𝒜 n).smul_mem _ hb)

/-- Characterisation (one inclusion of `D_L^h = Z_{D̃}(h)`): operators in `D_L^h` commute with
`h`. Affine only: `X = Spec B_0`, `X̃ = Spec B`, global sections; `𝒜 n` is the weight-`n` part,
`Γ(X, L^{⊗ -n})`. This inclusion holds over any `k`; the other one needs characteristic `0`
(`mem_gmInvariantDiffOp_iff_commute`, `k` a `ℚ`-algebra). -/
theorem commute_gradingOperator (P : Module.End k B) (hP : P ∈ gmInvariantDiffOp 𝒜) :
    P * gradingOperator 𝒜 = gradingOperator 𝒜 * P := by
  have hP' := (show P ∈ diffOp k B ∧ ∀ n, ∀ b ∈ 𝒜 n, P b ∈ 𝒜 n from hP).2
  refine LinearMap.ext fun b => ?_
  refine DirectSum.Decomposition.inductionOn 𝒜 (motive := fun b =>
    (P * gradingOperator 𝒜) b = (gradingOperator 𝒜 * P) b) ?_ (fun {i} m => ?_)
    (fun x y hx hy => ?_) b
  · simp
  · rw [Module.End.mul_apply, Module.End.mul_apply, gradingOperator_of_mem 𝒜 m.2,
      gradingOperator_of_mem 𝒜 (hP' i _ m.2), map_neg, map_smul]
  · rw [map_add, hx, hy, ← map_add]

/-- Dictionary against Remark (i): `𝒜 n` is the weight-`n` part, so the page's summand `L^{⊗ m}`
of `π_* 𝒪_{X̃} = ⊕ L^{⊗ n}` is `𝒜 (-m)`, and there `h` acts by `m`. -/
theorem gradingOperator_of_mem_neg {m : ℤ} {b : B} (hb : b ∈ 𝒜 (-m)) :
    gradingOperator 𝒜 b = (m : k) • b := by
  rw [gradingOperator_of_mem 𝒜 hb, Int.cast_neg, neg_smul, neg_neg]

/-- Edge of the dictionary: `h` kills `𝒜 0 = 𝒪_X` (`L^{⊗ 0}`). -/
theorem gradingOperator_of_mem_zero {b : B} (hb : b ∈ 𝒜 0) : gradingOperator 𝒜 b = 0 := by
  rw [gradingOperator_of_mem 𝒜 hb, Int.cast_zero, zero_smul, neg_zero]

/-- The `m`-th component of `h(y)` is `-m` times that of `y`. -/
theorem decompose_gradingOperator (y : B) (m : ℤ) :
    (DirectSum.decompose 𝒜 (gradingOperator 𝒜 y) m : B) =
      -((m : k) • (DirectSum.decompose 𝒜 y m : B)) := by
  refine DirectSum.Decomposition.inductionOn 𝒜 (motive := fun y =>
    (DirectSum.decompose 𝒜 (gradingOperator 𝒜 y) m : B) =
      -((m : k) • (DirectSum.decompose 𝒜 y m : B))) ?_ (fun {i} x => ?_) (fun x y hx hy => ?_) y
  · simp
  · rw [Algebra.gradingOperator_of_mem 𝒜 x.2]
    by_cases h : i = m
    · subst h
      rw [DirectSum.decompose_of_mem_same 𝒜 x.2,
        DirectSum.decompose_of_mem_same 𝒜 (neg_mem ((𝒜 i).smul_mem _ x.2))]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 x.2 h,
        DirectSum.decompose_of_mem_ne 𝒜 (neg_mem ((𝒜 i).smul_mem _ x.2)) h, smul_zero, neg_zero]
  · rw [map_add, DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply,
      DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add, hx, hy, smul_add, neg_add]

/-- Characterisation (`D_L^h` is the centralizer of `h` in `π_* D_{X̃} = diffOp k B`), over a
`ℚ`-algebra `k` (characteristic `0`: `ℤ → k` injective): the other inclusion is
`commute_gradingOperator`. Affine only: `X = Spec B_0`, `X̃ = Spec B`, global sections; `𝒜 n` is
the weight-`n` part, `Γ(X, L^{⊗ -n})`, so the page's `L^{⊗ m}` is `𝒜 (-m)`. -/
theorem mem_gmInvariantDiffOp_iff_commute [Algebra ℚ k] (P : Module.End k B) :
    P ∈ gmInvariantDiffOp 𝒜 ↔ P ∈ diffOp k B ∧ P * gradingOperator 𝒜 = gradingOperator 𝒜 * P := by
  refine ⟨fun hP => ⟨hP.1, Algebra.commute_gradingOperator 𝒜 P hP⟩,
    fun ⟨hD, hC⟩ => ⟨hD, fun n b hb => ?_⟩⟩
  set y := P b
  have hy : gradingOperator 𝒜 y = -((n : k) • y) := by
    have := congrArg (fun f => f b) hC
    simp only [Module.End.mul_apply, Algebra.gradingOperator_of_mem 𝒜 hb, map_neg,
      map_smul] at this
    exact this.symm
  have hcomp : ∀ m, m ≠ n → (DirectSum.decompose 𝒜 y m : B) = 0 := by
    intro m hmn
    have h1 := Algebra.decompose_gradingOperator 𝒜 y m
    rw [hy, ← neg_smul, DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul,
      neg_smul, neg_inj] at h1
    have h2 : ((m - n : ℤ) : k) • (DirectSum.decompose 𝒜 y m : B) = 0 := by
      rw [Int.cast_sub, sub_smul, h1, sub_self]
    have hu : IsUnit ((m - n : ℤ) : k) := by
      rw [← map_intCast (algebraMap ℚ k)]
      exact (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 (sub_ne_zero.2 hmn))).map _
    exact (hu.smul_eq_zero).1 h2
  have : y = (DirectSum.decompose 𝒜 y n : B) := by
    refine (DirectSum.decompose 𝒜).injective (DFinsupp.ext fun m => Subtype.ext ?_)
    by_cases h : m = n
    · subst h; rw [DirectSum.decompose_of_mem_same 𝒜 (SetLike.coe_mem _)]
    · rw [hcomp m h, DirectSum.decompose_of_mem_ne 𝒜 (SetLike.coe_mem _) (Ne.symm h)]
  rw [this]
  exact SetLike.coe_mem _

/-- Dictionary, closed (trivial `L` on a point, `X̃ = G_m = Spec ℚ[t, t⁻¹]`): `t⁻²` spans the
summand `L^{⊗ 2}` (weight `-2`), and `h = -t d/dt` acts on it by `2`. -/
theorem gradingOperator_single_neg_two :
    gradingOperator (AddMonoidAlgebra.grade ℚ : ℤ → Submodule ℚ (AddMonoidAlgebra ℚ ℤ))
        (AddMonoidAlgebra.single (-2 : ℤ) (1 : ℚ)) =
      (2 : ℚ) • AddMonoidAlgebra.single (-2 : ℤ) (1 : ℚ) := by
  have h := Algebra.gradingOperator_of_mem_neg
    (AddMonoidAlgebra.grade ℚ : ℤ → Submodule ℚ (AddMonoidAlgebra ℚ ℤ)) (m := 2)
    (AddMonoidAlgebra.single_mem_grade (-2 : ℤ) (1 : ℚ))
  rw [h]
  norm_num

end Tdo

section HiggsWitness

open Polynomial

namespace HiggsPrep

variable (A : Type*) [CommRing A]

/-- `Λ_n`: polynomials in `Y` of degree `≤ n`. -/
def filtration (n : ℕ) : AddSubgroup A[X] :=
  (degreeLE A n).toAddSubgroup

variable {A} in
theorem mem_filtration {n : ℕ} {p : A[X]} : p ∈ filtration A n ↔ p.natDegree ≤ n := by
  rw [filtration, Submodule.mem_toAddSubgroup, mem_degreeLE, natDegree_le_iff_degree_le]

/-- The symbol `σ_n(p) = coeff_n(p) ∂^n ∈ Sym^n(𝒪_X ∂)`. -/
def symbol (n : ℕ) : filtration A n →+ SymmetricAlgebra A A :=
  AddMonoidHom.mk' (fun p => algebraMap A _ ((p : A[X]).coeff n) * SymmetricAlgebra.ι A A 1 ^ n)
    fun p q => by simp [add_mul]

/-- `Sym(𝒪_X ∂) → A[Y]`, `∂ ↦ Y`, detecting the coefficients. -/
def eval : SymmetricAlgebra A A →ₐ[A] A[X] :=
  SymmetricAlgebra.lift (LinearMap.toSpanSingleton A A[X] X)

variable {A} in
theorem eval_symbol (n : ℕ) (c : A) :
    eval A (algebraMap A _ c * SymmetricAlgebra.ι A A 1 ^ n) = C c * X ^ n := by
  simp [eval, SymmetricAlgebra.lift_ι_apply, Polynomial.algebraMap_eq]

variable {A} in
theorem symbol_eq_zero_iff_coeff (n : ℕ) (c : A) :
    algebraMap A (SymmetricAlgebra A A) c * SymmetricAlgebra.ι A A 1 ^ n = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have := congrArg (fun s => (eval A s).coeff n) h
  simpa [eval_symbol] using this

variable {A} in
theorem range_ι_pow (n : ℕ) :
    LinearMap.range (SymmetricAlgebra.ι A A) ^ n =
      Submodule.span A {SymmetricAlgebra.ι A A 1 ^ n} := by
  have : LinearMap.range (SymmetricAlgebra.ι A A) =
      Submodule.span A {SymmetricAlgebra.ι A A 1} := by
    rw [LinearMap.span_singleton_eq_range]
    congr 1
    exact LinearMap.ext_ring (by simp)
  rw [this, Submodule.span_pow, Set.singleton_pow]

end HiggsPrep

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

open HiggsPrep in
/-- The Higgs ring `Λ = Sym_A(A ∂) = A[Y]` as a split almost polynomial ring of differential
operators on `Spec A` over `Spec R`, split by `ψ(m) = mY`.
Catalogue: rt-def-split-almost-polynomial-sheaf-rings-differential-operators. -/
def higgsSplitAlmostPolynomial_prepWitness : SplitAlmostPolynomial R A A[X] A where
  ι := (Algebra.ofId A A[X]).restrictScalars R
  F := filtration A
  mono i j hij p hp := mem_filtration.2 ((mem_filtration.1 hp).trans hij)
  mul_mem hx hy :=
    mem_filtration.2 (natDegree_mul_le_of_le (mem_filtration.1 hx) (mem_filtration.1 hy))
  exhaustive x := ⟨x.natDegree, mem_filtration.2 le_rfl⟩
  mem_zero_iff x := by
    rw [mem_filtration, Nat.le_zero, natDegree_eq_zero]
    simp [Polynomial.algebraMap_eq, eq_comm]
  symbol := HiggsPrep.symbol A
  symbol_ι a := by simp [HiggsPrep.symbol, Polynomial.algebraMap_eq]
  symbol_mul x y := by
    simp only [HiggsPrep.symbol, AddMonoidHom.mk'_apply,
      coeff_mul_add_eq_of_natDegree_le (mem_filtration.1 x.2) (mem_filtration.1 y.2),
      map_mul, pow_add]
    ring
  symbol_eq_zero_iff n x := by
    simp only [HiggsPrep.symbol, AddMonoidHom.mk'_apply, symbol_eq_zero_iff_coeff]
    obtain ⟨x, hx⟩ := x
    have hx' := mem_filtration.1 hx
    simp only [mem_filtration]
    constructor
    · intro h
      rcases n with _ | n
      · left
        rw [eq_C_of_natDegree_le_zero hx', h, C_0]
      · exact Or.inr ⟨n, n.lt_succ_self, natDegree_le_pred hx' h⟩
    · rintro (rfl | ⟨m, hm, hxm⟩)
      · exact coeff_zero n
      · exact coeff_eq_zero_of_natDegree_lt (hxm.trans_lt hm)
  mem_pow_iff n s := by
    rw [range_ι_pow, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨⟨C c * X ^ n, mem_filtration.2 ?_⟩, ?_⟩
      · exact (natDegree_C_mul_X_pow_le c n)
      · simp [HiggsPrep.symbol, Algebra.smul_def]
    · rintro ⟨x, rfl⟩
      exact ⟨(x : A[X]).coeff n, by simp [HiggsPrep.symbol, Algebra.smul_def]⟩
  ψ := (LinearMap.toSpanSingleton A A[X] X).toAddMonoidHom
  ψ_mem m := mem_filtration.2 <| (natDegree_smul_le m (X : A[X])).trans natDegree_X_le
  ψ_smul a m := by simp [Polynomial.algebraMap_eq, mul_smul, smul_eq_C_mul]
  symbol_ψ m := by
    simp only [HiggsPrep.symbol, AddMonoidHom.mk'_apply, LinearMap.toAddMonoidHom_coe,
      LinearMap.toSpanSingleton_apply, smul_eq_C_mul, coeff_C_mul_X, pow_one]
    rw [← Algebra.smul_def, ← map_smul, smul_eq_mul, mul_one, if_true]

/-- Model: Simpson's `Λ^{Higgs} = Sym(T_X)` on the affine line `X = 𝔸¹_ℚ = Spec ℚ[x]`:
`Λ = ℚ[x][∂]` (commuting `∂`), filtered by order in `∂`, `Gr(Λ) = Sym(T_X)`, `ψ(f ∂) = f ∂`.
Catalogue: rt-def-split-almost-polynomial-sheaf-rings-differential-operators. -/
def affineLineHiggs_prepWitness : SplitAlmostPolynomial ℚ ℚ[X] (ℚ[X])[X] ℚ[X] :=
  higgsSplitAlmostPolynomial_prepWitness ℚ ℚ[X]

/-- Model: the underlying almost polynomial ring of `Λ^{Higgs}` on `𝔸¹_ℚ` (`Λ_1 ≠ Λ_0`,
`Gr(Λ) = ℚ[x][∂]`).
Catalogue: rt-def-split-almost-polynomial-sheaf-rings-differential-operators. -/
def affineLineHiggsAlmostPolynomial_prepWitness : AlmostPolynomial ℚ ℚ[X] (ℚ[X])[X] ℚ[X] :=
  affineLineHiggs_prepWitness.toAlmostPolynomial

end HiggsWitness

end Algebra
