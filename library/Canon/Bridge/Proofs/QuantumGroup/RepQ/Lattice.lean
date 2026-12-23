/-
Modules of Lusztig's integral form from operators on a lattice.
-/
import Canon.QuantumGroup.LusztigRep
import Canon.Lemmas.QuantumGroup.LusztigRep.BraidMap
import Canon.Lemmas.QuantumGroup.IdempotentedCommutation

/-!
# Modules of the integral form from operators on a lattice

Let `V` be a free module of finite rank over a domain `k` with a grading by weights and operators
`e i`, `g i` that satisfy the relations of the quantum group and have divided powers.  If `ℚ(X)`
maps to a field over `k` with `X` going to `q`, these operators are the first divided powers of
an action of Lusztig's integral form on `V`.

The quantum group over `ℚ(X)` acts on the extension of scalars of `V`, and its integral form
preserves `V`.

## Main statement

* `QuantumGroup.LusztigRep.exists_of_operators`
-/

open scoped TensorProduct

noncomputable section

namespace QuantumGroup

namespace KBinomial

/-- A semilinear ring map carries the binomial elements to the binomial elements. -/
theorem map_kBinom_semilinear {K L U U' : Type*} [Field K] [Field L] [Ring U] [Algebra K U]
    [Ring U'] [Algebra L U'] (f : K →+* L) (ψ : U →+* U')
    (hψ : ∀ (c : K) (x : U), ψ (c • x) = f c • ψ x) (v : Kˣ) (x x' : U) (c : ℤ) (t : ℕ) :
    ψ (kBinom v x x' c t) = kBinom (Units.map (f : K →* L) v) (ψ x) (ψ x') c t := by
  induction t with
  | zero => simp [kBinom]
  | succ t ih =>
    simp only [kBinom, kBracket, map_mul, map_sub, hψ, ih, map_inv₀, map_zpow₀, map_qInt,
      Units.coe_map, MonoidHom.coe_coe]

end KBinomial

/-- A ring map out of `ℚ(X)` agrees on `ℤ[X, X⁻¹]` with the specialisation at the image of
`X`. -/
theorem apply_eq_algebraMap_specializationHom {k L : Type*} [CommRing k] [Field L] [Algebra k L]
    {q : kˣ} (f : RatFunc ℚ →+* L)
    (hf : f (genericParameter ℚ : RatFunc ℚ) = algebraMap k L q) (a : laurentSubalgebra ℤ ℚ) :
    f a = algebraMap k L (RestrictedUq.specializationHom k q a) := by
  have hu : ∀ n : ℤ, f ((genericParameter ℚ ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      algebraMap k L ((q ^ n : kˣ) : k) := fun n => by
    have h : Units.map (f : RatFunc ℚ →* L) (genericParameter ℚ) =
        Units.map (algebraMap k L : k →* L) q := Units.ext hf
    have h' := congrArg (fun u : Lˣ => ((u ^ n : Lˣ) : L)) h
    simpa only [← map_zpow, Units.coe_map, MonoidHom.coe_coe] using h'
  obtain ⟨a, ha⟩ := a
  have hsp : ∀ (n : ℤ) (h), RestrictedUq.specializationHom k q
      ⟨((genericParameter ℚ ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ), h⟩ = ((q ^ n : kˣ) : k) := by
    intro n h
    rw [← RestrictedUq.specializationHom_parameterUnit_zpow k q n]
    congr 1
    apply Subtype.ext
    exact (coe_unitOfMem_zpow _ _ _ _ n).symm
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · have h1 := hu 1
      have h2 := hsp 1
      simp only [zpow_one] at h1 h2
      exact h1.trans (congrArg (algebraMap k L) (h2 (Algebra.subset_adjoin (by simp)))).symm
    · have h1 := hu (-1)
      have h2 := hsp (-1)
      simp only [zpow_neg_one] at h1 h2
      exact h1.trans (congrArg (algebraMap k L) (h2 (Algebra.subset_adjoin (by simp)))).symm
  | algebraMap r =>
    show f (algebraMap ℤ (RatFunc ℚ) r) =
      algebraMap k L (RestrictedUq.specializationHom k q (algebraMap ℤ (laurentSubalgebra ℤ ℚ) r))
    simp
  | add x y hx hy h1 h2 =>
    show f (x + y) = algebraMap k L (RestrictedUq.specializationHom k q
      ((⟨x, hx⟩ : laurentSubalgebra ℤ ℚ) + ⟨y, hy⟩))
    rw [map_add, map_add, map_add, h1, h2]
  | mul x y hx hy h1 h2 =>
    show f (x * y) = algebraMap k L (RestrictedUq.specializationHom k q
      ((⟨x, hx⟩ : laurentSubalgebra ℤ ℚ) * ⟨y, hy⟩))
    rw [map_mul, map_mul, map_mul, h1, h2]

namespace LusztigRep

universe u

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

omit [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- A scalar operator on each piece of a grading. -/
theorem exists_weightOperator {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {weight : Λ → Submodule k V} (hind : iSupIndep weight) (hsup : ⨆ x, weight x = ⊤)
    (c : Λ → k) : ∃ κ : Module.End k V, ∀ x, ∀ v ∈ weight x, κ v = c x • v := by
  classical
  have h : DirectSum.IsInternal weight :=
    DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _ |>.2 ⟨hind, hsup⟩
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap weight) h
  refine ⟨(DirectSum.toModule k Λ V fun x => c x • (weight x).subtype).comp e.symm.toLinearMap,
    fun x v hv => ?_⟩
  have h' : e.symm v = DirectSum.lof k Λ (fun y => weight y) x ⟨v, hv⟩ :=
    (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_of weight x ⟨v, hv⟩).symm
  simp [h']

variable {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  {L : Type*} [Field L] [Algebra k L] {f : RatFunc ℚ →+* L}
  (hf : f (genericParameter ℚ : RatFunc ℚ) = algebraMap k L q)
  {V : Type u} [AddCommGroup V] [Module k V]

include hf in
theorem map_genericParameter_zpow (n : ℤ) :
    f ((genericParameter ℚ ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      algebraMap k L ((q ^ n : kˣ) : k) := by
  have h : Units.map (f : RatFunc ℚ →* L) (genericParameter ℚ) =
      Units.map (algebraMap k L : k →* L) q := Units.ext hf
  have h' := congrArg (fun u : Lˣ => ((u ^ n : Lˣ) : L)) h
  simpa only [← map_zpow, Units.coe_map, MonoidHom.coe_coe] using h'

include hf in
theorem map_genericParameter_pow (d : ℕ) :
    Units.map (f : RatFunc ℚ →* L) (genericParameter ℚ ^ d) =
      Units.map (algebraMap k L : k →* L) (q ^ d) := by
  rw [map_pow, map_pow]
  exact congrArg (· ^ d) (Units.ext hf)

include hf in
/-- The quantum factorials at `q ^ d i` do not vanish. -/
theorem qFactorial_ne_zero_of_map (i : I) (n : ℕ) : qFactorial (q ^ G.cartan.d i) n ≠ 0 :=
  fun h => by
  have h' := congrArg (algebraMap k L) h
  rw [map_zero, map_qFactorial, ← map_genericParameter_pow hf, ← map_qFactorial] at h'
  exact qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
    (G.cartan.d_pos i).ne') n ((map_eq_zero f).1 h')

/-- The relations of the quantum group for operators on a module. -/
structure OperatorRelations (e g : I → Module.End k V) (κ : (Λ →+ ℤ) → Module.End k V)
    (A B : I → ℕ → Module.End k V) : Prop where
  zero : κ 0 = 1
  add : ∀ μ ν, κ μ * κ ν = κ (μ + ν)
  comm_e : ∀ μ i, κ μ * e i = ((q ^ μ (G.root i) : kˣ) : k) • (e i * κ μ)
  comm_g : ∀ μ i, κ μ * g i = ((q ^ (-μ (G.root i)) : kˣ) : k) • (g i * κ μ)
  commutator : ∀ i, (((q ^ G.cartan.d i : kˣ) : k) - (((q ^ G.cartan.d i)⁻¹ : kˣ) : k)) •
    (e i * g i - g i * e i) = κ (G.latticeDatum.root i) - κ (-G.latticeDatum.root i)
  comm : ∀ i j, i ≠ j → e i * g j = g j * e i
  serre_e : ∀ i j, i ≠ j → qSerre k (q ^ G.cartan.d i) (G.cartan.serreExp i j) (e i) (e j) = 0
  serre_g : ∀ i j, i ≠ j → qSerre k (q ^ G.cartan.d i) (G.cartan.serreExp i j) (g i) (g j) = 0
  power_e : ∀ i n, e i ^ n = qFactorial (q ^ G.cartan.d i) n • A i n
  power_g : ∀ i n, g i ^ n = qFactorial (q ^ G.cartan.d i) n • B i n

variable {e g : I → Module.End k V} {κ : (Λ →+ ℤ) → Module.End k V}
  {A B : I → ℕ → Module.End k V}

include hf in
/-- The quantum group over `ℚ(X)` acts on the extension of scalars. -/
theorem exists_genericAction (h : OperatorRelations (G := G) (q := q) e g κ A B) :
    ∃ Ψ : Uq (RatFunc ℚ) (genericParameter ℚ) G.latticeDatum →+* Module.End L (L ⊗[k] V),
      (∀ c x, Ψ (c • x) = f c • Ψ x) ∧
      (∀ i, Ψ (Uq.E _ _ G.latticeDatum i) = (e i).baseChange L) ∧
      (∀ i, Ψ (Uq.F _ _ G.latticeDatum i) = (g i).baseChange L) ∧
      ∀ μ, Ψ (Uq.K _ _ G.latticeDatum μ) = (κ μ).baseChange L := by
  let b : Module.End k V →ₐ[k] Module.End L (L ⊗[k] V) := Module.End.baseChangeHom k L V
  let algT : Algebra (RatFunc ℚ) (Module.End L (L ⊗[k] V)) :=
    ((algebraMap L (Module.End L (L ⊗[k] V))).comp f).toAlgebra' fun c x =>
      Algebra.commutes (f c) x
  have hsmul : ∀ (c : RatFunc ℚ) (x : Module.End L (L ⊗[k] V)), c • x = f c • x := fun c x => by
    rw [Algebra.smul_def, Algebra.smul_def]
    rfl
  have hbsmul : ∀ (c : k) (x : Module.End k V), b (c • x) = algebraMap k L c • b x := fun c x => by
    rw [map_smul, algebraMap_smul]
  refine ⟨(Uq.lift (fun i => b (e i)) (fun i => b (g i)) (fun μ => b (κ μ))
      (by rw [h.zero, map_one]) (fun μ ν => by rw [← map_mul, h.add])
      (fun μ i => by
        rw [hsmul, map_genericParameter_zpow hf, ← map_mul, ← map_mul, ← hbsmul, h.comm_e]
        rfl)
      (fun μ i => by
        rw [hsmul, map_genericParameter_zpow hf, ← map_mul, ← map_mul, ← hbsmul, h.comm_g]
        rfl)
      (fun i => by
        have hne := val_sub_val_inv_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ)
          ratFuncX_zpow_eq_one (G.cartan.d_pos i).ne')
        rw [eq_inv_smul_iff₀ hne, hsmul]
        have h' := congrArg b (h.commutator i)
        rw [hbsmul, map_sub b, map_sub b, map_mul, map_mul] at h'
        rw [← h']
        congr 1
        have h₁ := map_genericParameter_zpow hf (G.cartan.d i)
        have h₂ := map_genericParameter_zpow hf (-(G.cartan.d i : ℤ))
        simp only [zpow_natCast, zpow_neg] at h₁ h₂
        rw [map_sub f, map_sub (algebraMap k L), h₁, h₂])
      (fun i j hij => by rw [← map_mul, ← map_mul, h.comm i j hij])
      (fun i j hij => by
        have h' := congrArg b (h.serre_e i j hij)
        rw [map_zero] at h'
        simp only [qSerre, map_sum, hsmul, hbsmul, map_mul, map_pow, map_neg, map_one,
          map_qBinomial, map_genericParameter_pow hf] at h' ⊢
        exact h')
      (fun i j hij => by
        have h' := congrArg b (h.serre_g i j hij)
        rw [map_zero] at h'
        simp only [qSerre, map_sum, hsmul, hbsmul, map_mul, map_pow, map_neg, map_one,
          map_qBinomial, map_genericParameter_pow hf] at h' ⊢
        exact h')).toRingHom, fun c x => ?_, Uq.lift_E _ _ _ _ _ _ _ _ _ _ _,
      Uq.lift_F _ _ _ _ _ _ _ _ _ _ _, Uq.lift_K _ _ _ _ _ _ _ _ _ _ _⟩
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, hsmul]

variable [FaithfulSMul k L] [Module.Free k V]

theorem baseChange_injective : Function.Injective (LinearMap.baseChange L : (V →ₗ[k] V) → _) :=
  fun _ _ h => LinearMap.ext fun v => Module.Flat.tensorProduct_mk_injective k V L
    (LinearMap.congr_fun h ((1 : L) ⊗ₜ[k] v))

include hf in
/-- The integral form preserves the lattice. -/
theorem exists_rho (h : OperatorRelations (G := G) (q := q) e g κ A B) :
    ∃ ρ : RestrictedUq G.latticeDatum k q →ₐ[k] Module.End k V,
      (∀ i n, ρ (RestrictedUq.E G.latticeDatum k q i n) = A i n) ∧
      (∀ i n, ρ (RestrictedUq.F G.latticeDatum k q i n) = B i n) ∧
      (∀ μ, ρ (RestrictedUq.K G.latticeDatum k q μ) = κ μ) ∧
      ∀ i c t x v, (∀ μ, κ μ v = ((q ^ μ x : kˣ) : k) • v) →
        ρ (RestrictedUq.kBinomial G.latticeDatum k q i c t) v =
          qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • v := by
  obtain ⟨Ψ, hΨs, hΨE, hΨF, hΨK⟩ := exists_genericAction hf h
  let b : Module.End k V →ₐ[k] Module.End L (L ⊗[k] V) := Module.End.baseChangeHom k L V
  have hb : Function.Injective b := baseChange_injective
  have hdiv : ∀ (i : I) (n : ℕ) x (s C : Module.End k V), Ψ x = b s →
      s ^ n = qFactorial (q ^ G.cartan.d i) n • C →
        Ψ (dividedPowerB (genericParameter ℚ ^ G.cartan.d i) x n) = b C := by
    intro i n x s C hx hs
    have hne : qFactorial (genericParameter ℚ ^ G.cartan.d i) n ≠ 0 :=
      qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
        (G.cartan.d_pos i).ne') n
    have hq' : f (qFactorial (genericParameter ℚ ^ G.cartan.d i) n) =
        algebraMap k L (qFactorial (q ^ G.cartan.d i) n) := by
      rw [map_qFactorial, map_qFactorial, map_genericParameter_pow hf]
    rw [dividedPowerB, hΨs, map_pow, hx, ← map_pow, hs, map_smul,
      ← algebraMap_smul L (qFactorial (q ^ G.cartan.d i) n),
      smul_smul, ← hq', ← map_mul, Ring.inverse_eq_inv', inv_mul_cancel₀ hne, map_one, one_smul]
  have hscalar : ∀ a : laurentSubalgebra ℤ ℚ,
      Ψ ((algebraMap (laurentSubalgebra ℤ ℚ) (Uq.lusztigForm ℤ ℚ G.latticeDatum) a :
          Uq.lusztigForm ℤ ℚ G.latticeDatum) : Uq (RatFunc ℚ) (genericParameter ℚ) G.latticeDatum) =
        b (algebraMap k _ (RestrictedUq.specializationHom k q a)) := fun a => by
    rw [AlgHom.commutes, Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one]
    show Ψ ((a : RatFunc ℚ) • 1) = _
    rw [hΨs, map_one, apply_eq_algebraMap_specializationHom f hf a, algebraMap_smul,
      Algebra.algebraMap_eq_smul_one]
  have hlift : ∀ u : Uq.lusztigForm ℤ ℚ G.latticeDatum, ∃ s, b s = Ψ u := by
    rintro ⟨u, hu⟩
    induction hu using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩
      · exact ⟨_, (hdiv i n _ _ _ (hΨE i) (h.power_e i n)).symm⟩
      · exact ⟨_, (hdiv i n _ _ _ (hΨF i) (h.power_g i n)).symm⟩
      · exact ⟨κ μ, (hΨK μ).symm⟩
    | algebraMap a => exact ⟨_, (hscalar a).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      exact ⟨s + t, by rw [map_add b, hs, ht, ← map_add Ψ]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      exact ⟨s * t, by rw [map_mul b, hs, ht, ← map_mul Ψ]⟩
  choose low hlow using hlift
  let := specializationAlgebra k q
  let algE : Algebra (laurentSubalgebra ℤ ℚ) (Module.End k V) :=
    ((algebraMap k (Module.End k V)).comp (RestrictedUq.specializationHom k q)).toAlgebra'
      fun c x => Algebra.commutes (RestrictedUq.specializationHom k q c) x
  have : IsScalarTower (laurentSubalgebra ℤ ℚ) k (Module.End k V) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ρA : Uq.lusztigForm ℤ ℚ G.latticeDatum →ₐ[laurentSubalgebra ℤ ℚ] Module.End k V :=
    { toFun := low
      map_one' := hb ((hlow _).trans ((map_one Ψ).trans (map_one b).symm))
      map_mul' := fun u v => hb (by
        rw [map_mul b, hlow, hlow, hlow, ← map_mul Ψ]
        rfl)
      map_zero' := hb ((hlow _).trans ((map_zero Ψ).trans (map_zero b).symm))
      map_add' := fun u v => hb (by
        rw [map_add b, hlow, hlow, hlow, ← map_add Ψ]
        rfl)
      commutes' := fun a => hb (by rw [hlow]; exact hscalar a) }
  let ρ : RestrictedUq G.latticeDatum k q →ₐ[k] Module.End k V :=
    Algebra.TensorProduct.lift (Algebra.ofId k (Module.End k V)) ρA
      fun c _ => Algebra.commute_algebraMap_left c _
  have hρ : ∀ u : Uq.lusztigForm ℤ ℚ G.latticeDatum,
      b (ρ ((1 : k) ⊗ₜ[laurentSubalgebra ℤ ℚ] u)) = Ψ u := fun u => by
    refine Eq.trans (congrArg b ?_) (hlow u)
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    rw [map_one, one_mul]
    rfl
  refine ⟨ρ, fun i n => hb ?_, fun i n => hb ?_, fun μ => hb ((hρ _).trans (hΨK μ)),
    fun i c t x v hv => ?_⟩
  · exact (hρ _).trans (hdiv i n _ _ _ (hΨE i) (h.power_e i n))
  · exact (hρ _).trans (hdiv i n _ _ _ (hΨF i) (h.power_g i n))
  refine Module.Flat.tensorProduct_mk_injective k V L ?_
  show b (ρ (RestrictedUq.kBinomial G.latticeDatum k q i c t)) ((1 : L) ⊗ₜ[k] v) =
    (1 : L) ⊗ₜ[k] _
  have hb' : b (ρ (RestrictedUq.kBinomial G.latticeDatum k q i c t)) =
      Ψ (kBinom (genericParameter ℚ ^ G.cartan.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) G.latticeDatum (G.latticeDatum.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) G.latticeDatum (-G.latticeDatum.root i)) c t) :=
    hρ _
  have hb'' := KBinomial.map_kBinom_semilinear (U' := Module.End L (L ⊗[k] V)) f Ψ hΨs
    (genericParameter ℚ ^ G.cartan.d i)
    (Uq.K (RatFunc ℚ) (genericParameter ℚ) G.latticeDatum (G.latticeDatum.root i))
    (Uq.K (RatFunc ℚ) (genericParameter ℚ) G.latticeDatum (-G.latticeDatum.root i)) c t
  rw [hb', hb'']
  have hv' : ∀ n : ℕ, n ≠ 0 →
      Units.map (f : RatFunc ℚ →* L) (genericParameter ℚ ^ G.cartan.d i) ^ n ≠ 1 := by
    intro n hn h'
    rw [← map_pow, ← map_one (Units.map (f : RatFunc ℚ →* L))] at h'
    exact Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (G.cartan.d_pos i).ne' n hn
      (Units.map_injective f.injective h')
  have hK : ∀ (μ : Λ →+ ℤ) (m : ℤ), μ x = (G.cartan.d i : ℤ) * m →
      Ψ (Uq.K (RatFunc ℚ) (genericParameter ℚ) G.latticeDatum μ) • ((1 : L) ⊗ₜ[k] v) =
        ((Units.map (f : RatFunc ℚ →* L) (genericParameter ℚ ^ G.cartan.d i) : Lˣ) : L) ^ m •
          ((1 : L) ⊗ₜ[k] v) := fun μ m hμ => by
    rw [hΨK]
    show (1 : L) ⊗ₜ[k] κ μ v = _
    rw [hv μ, map_genericParameter_pow hf, TensorProduct.tmul_smul, ← algebraMap_smul L, hμ,
      zpow_mul, zpow_natCast, ← Units.val_zpow_eq_zpow_val, ← map_zpow]
    rfl
  show kBinom _ (Ψ (Uq.K (RatFunc ℚ) (genericParameter ℚ) G.latticeDatum (G.latticeDatum.root i)))
    (Ψ (Uq.K (RatFunc ℚ) (genericParameter ℚ) G.latticeDatum (-G.latticeDatum.root i))) c t •
      ((1 : L) ⊗ₜ[k] v) = _
  rw [KBinomial.kBinom_smul_eq hv' (G.coroot i x) (hK _ _ rfl) (hK _ _ (by simp)) c t,
    KBinomial.prod_qInt_eq_ite hv', TensorProduct.tmul_smul,
    ← algebraMap_smul L (qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t),
    map_qBinomialInt, ← map_genericParameter_pow hf]
  rfl

variable [IsDomain k] [IsNoetherianRing k] [Module.Finite k V]

include hf in
/-- **An object of `Rep_q(G)` from operators on a lattice.**  A grading of a free module of
finite rank and operators that shift it by the simple roots, satisfy the relations of the
quantum group and have divided powers come from an object of `Rep_q(G)`, when `ℚ(X)` maps to a
field over `k` with `X` going to `q`. -/
theorem exists_of_operators (weight : Λ → Submodule k V) (hind : iSupIndep weight)
    (hsup : ⨆ x, weight x = ⊤) (e g : I → Module.End k V)
    (he : ∀ i x, ∀ v ∈ weight x, e i v ∈ weight (x + G.root i))
    (hg : ∀ i x, ∀ v ∈ weight x, g i v ∈ weight (x - G.root i))
    (hEF : ∀ i x, ∀ v ∈ weight x,
      e i (g i v) - g i (e i v) = qInt (q ^ G.cartan.d i) (G.coroot i x) • v)
    (hEF' : ∀ i j, i ≠ j → e i * g j = g j * e i)
    (hSE : ∀ i j, i ≠ j → qSerre k (q ^ G.cartan.d i) (G.cartan.serreExp i j) (e i) (e j) = 0)
    (hSF : ∀ i j, i ≠ j → qSerre k (q ^ G.cartan.d i) (G.cartan.serreExp i j) (g i) (g j) = 0)
    (hdE : ∀ i n, ∃ A, e i ^ n = qFactorial (q ^ G.cartan.d i) n • A)
    (hdF : ∀ i n, ∃ A, g i ^ n = qFactorial (q ^ G.cartan.d i) n • A) :
    ∃ (W : LusztigRep G k q) (φ : V ≃ₗ[k] W.V),
      (∀ x v, φ v ∈ W.weight x ↔ v ∈ weight x) ∧
      (∀ i v, W.ρ (RestrictedUq.E G.latticeDatum k q i 1) (φ v) = φ (e i v)) ∧
      ∀ i v, W.ρ (RestrictedUq.F G.latticeDatum k q i 1) (φ v) = φ (g i v) := by
  classical
  choose κ hκ using fun μ : Λ →+ ℤ =>
    exists_weightOperator hind hsup (fun x => ((q ^ μ x : kˣ) : k))
  choose A hA using hdE
  choose B hB using hdF
  have hext : ∀ {s t : Module.End k V}, (∀ x, ∀ v ∈ weight x, s v = t v) → s = t := by
    intro s t h
    have hle : (⨆ x, weight x) ≤ LinearMap.eqLocus s t := iSup_le h
    rw [hsup] at hle
    exact LinearMap.ext fun v => hle Submodule.mem_top
  have hrel : OperatorRelations (G := G) (q := q) e g κ A B :=
    { zero := hext fun x v hv => by simp [hκ 0 x v hv]
      add := fun μ ν => hext fun x v hv => by
        rw [Module.End.mul_apply, hκ ν x v hv, map_smul, hκ μ x v hv, hκ _ x v hv, smul_smul,
          AddMonoidHom.add_apply, zpow_add, Units.val_mul, mul_comm]
      comm_e := fun μ i => hext fun x v hv => by
        rw [Module.End.mul_apply, hκ μ _ _ (he i x v hv), LinearMap.smul_apply,
          Module.End.mul_apply, hκ μ x v hv, map_smul, smul_smul, ← Units.val_mul, ← zpow_add,
          map_add, add_comm]
      comm_g := fun μ i => hext fun x v hv => by
        rw [Module.End.mul_apply, hκ μ _ _ (hg i x v hv), LinearMap.smul_apply,
          Module.End.mul_apply, hκ μ x v hv, map_smul, smul_smul, ← Units.val_mul, ← zpow_add,
          map_sub, sub_eq_neg_add]
      commutator := fun i => hext fun x v hv => by
        rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sub_apply, Module.End.mul_apply,
          Module.End.mul_apply, hEF i x v hv, hκ _ x v hv, hκ _ x v hv, smul_smul,
          sub_inv_mul_qInt, sub_smul, G.latticeDatum_root, AddMonoidHom.neg_apply,
          AddMonoidHom.smul_apply, smul_eq_mul, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← mul_neg]
      comm := hEF'
      serre_e := hSE
      serre_g := hSF
      power_e := hA
      power_g := hB }
  obtain ⟨ρ, hρE, hρF, hρK, hρB⟩ := exists_rho hf hrel
  -- the degrees of the divided powers
  have hmem : ∀ (s : Module.End k V) (a : Λ) (i : I) (n : ℕ) (C : Module.End k V),
      (∀ x, ∀ v ∈ weight x, s v ∈ weight (x + a)) →
      s ^ n = qFactorial (q ^ G.cartan.d i) n • C →
      ∀ x, ∀ v ∈ weight x, C v ∈ weight (x + n • a) := by
    intro s a i n C hs hC x v hv
    have hpow : ∀ m, (s ^ m) v ∈ weight (x + m • a) := fun m => by
      induction m with
      | zero => simpa using hv
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← add_assoc]
        exact hs _ _ ih
    obtain ⟨π, hπ⟩ := exists_weightOperator hind hsup
      (fun y => if y = x + n • a then (1 : k) else 0)
    have hπm : ∀ w, π w ∈ weight (x + n • a) := fun w => by
      have hle : (⨆ y, weight y) ≤ (weight (x + n • a)).comap π := iSup_le fun y u hu => by
        rw [Submodule.mem_comap, hπ y u hu]
        split_ifs with hy
        · rw [one_smul, ← hy]; exact hu
        · rw [zero_smul]; exact zero_mem _
      rw [hsup] at hle
      exact hle Submodule.mem_top
    have h1 : qFactorial (q ^ G.cartan.d i) n • (π (C v) - C v) = 0 := by
      have h2 := hpow n
      rw [hC, LinearMap.smul_apply] at h2
      rw [smul_sub, ← map_smul, hπ _ _ h2, if_pos rfl, one_smul, sub_self]
    rw [← sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left (qFactorial_ne_zero_of_map hf i n))]
    exact hπm _
  have hE' := fun i n => hmem (e i) (G.root i) i n _ (he i) (hA i n)
  have hF' := fun i n => hmem (g i) (-G.root i) i n _
    (fun x v hv => by rw [← sub_eq_add_neg]; exact hg i x v hv) (hB i n)
  have : IsNoetherian k V := isNoetherian_of_isNoetherianRing_of_finite k V
  have hfin : {x | weight x ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  have hα : ∀ i, G.root i ≠ 0 := fun i h => by
    have h' := G.coroot_root i i
    rw [h, map_zero, G.cartan.cartan_diag] at h'
    exact absurd h' (by norm_num)
  have hfinite : ∀ (C : ℕ → Module.End k V) (a : Λ), a ≠ 0 →
      (∀ n, ∀ x, ∀ v ∈ weight x, C n v ∈ weight (x + n • a)) →
      ∀ v, {n : ℕ | C n v ≠ 0}.Finite := fun C a ha hC v => by
    have hv : v ∈ ⨆ x, weight x := hsup ▸ Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun v => {n : ℕ | C n v ≠ 0}.Finite) weight hv
      (fun x w hw => ?_) (by simp) (fun w w' hw hw' => ?_)
    · have hinj : Function.Injective fun n : ℕ => x + n • a := fun m n h => by
        have h' := add_left_cancel h
        simp only [← natCast_zsmul] at h'
        exact_mod_cast smul_left_injective ℤ ha h'
      refine (hfin.preimage hinj.injOn).subset fun n hn hbot => hn ?_
      exact (Submodule.mem_bot k).1 (hbot ▸ hC n x w hw)
    · refine (hw.union hw').subset fun n hn => ?_
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hn (by rw [map_add, h.1, h.2, add_zero])
  refine ⟨{ V := V
            ρ := ρ
            weight := weight
            iSupIndep_weight := hind
            iSup_weight := hsup
            K_apply := fun μ x v hv => by rw [hρK]; exact hκ μ x v hv
            kBinomial_apply := fun i c t x v hv => hρB i c t x v fun μ => hκ μ x v hv
            E_mem := fun i n x v hv => by rw [hρE]; exact hE' i n x v hv
            F_mem := fun i n x v hv => by
              rw [hρF, sub_eq_add_neg, ← smul_neg]; exact hF' i n x v hv
            finite_E := fun i v => by
              simp only [hρE]; exact hfinite (A i) _ (hα i) (hE' i) v
            finite_F := fun i v => by
              simp only [hρF]; exact hfinite (B i) _ (neg_ne_zero.2 (hα i)) (hF' i) v },
    LinearEquiv.refl k V, fun x v => Iff.rfl, fun i v => ?_, fun i v => ?_⟩
  · show ρ _ v = e i v
    rw [hρE]
    have h1 := hA i 1
    rw [pow_one, show qFactorial (q ^ G.cartan.d i) 1 = 1 by simp [qFactorial, qInt_one],
      one_smul] at h1
    rw [h1]
  · show ρ _ v = g i v
    rw [hρF]
    have h1 := hB i 1
    rw [pow_one, show qFactorial (q ^ G.cartan.d i) 1 = 1 by simp [qFactorial, qInt_one],
      one_smul] at h1
    rw [h1]

end LusztigRep

end QuantumGroup

end
