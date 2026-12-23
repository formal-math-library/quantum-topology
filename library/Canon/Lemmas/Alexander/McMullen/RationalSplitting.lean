/-
The rational specialisation of a universal target of crossed homomorphisms splits off the
Alexander module in one variable.
-/
import Canon.Lemmas.Alexander.CrossedHom
import Canon.Lemmas.LaurentPolynomial.SummandBreadth
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Specialising a relative Alexander module along an integral class

Let `G` be a group with a homomorphism `pr` to a commutative group `H`, and let the module `A`
over `ℤ[H]` receive a universal crossed homomorphism of `G` over `pr`.  For `φ : H → ℤ` let
`ψ = φ ∘ pr`, taken onto.  A relation matrix of `A`, read in `ℚ[T;T⁻¹]` along `φ`, presents the
product of `ℚ ⊗ Alexander.Module ψ` with one copy of `ℚ[T;T⁻¹]`.  So, when its first elementary
ideal is not zero, the kernel of `ψ` has finite rational rank and every common divisor of the
first elementary ideal of `A` specialises to a polynomial of breadth at most that rank.

* `Alexander.McMullen.specialize φ`: the ring homomorphism along `φ`.
* `Alexander.McMullen.exists_rational_presentation`: the presentation of the product.
* `Alexander.McMullen.finiteDimensional_and_breadth_le`: the bound, with the dual space
  `Hom(ker ψ, ℚ)` as the rational rank.
-/

open LaurentPolynomial TensorProduct

universe u

namespace Alexander.McMullen

variable {H : Type*} [AddCommGroup H]

/-- The ring homomorphism `ℤ[H] → ℚ[T;T⁻¹]` that sends `h` to `T ^ φ h`. -/
noncomputable def specialize (φ : H →+ ℤ) : AddMonoidAlgebra ℤ H →+* ℚ[T;T⁻¹] :=
  (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)).comp
    (AddMonoidAlgebra.mapDomainRingHom ℤ φ)

/-- The specialisation of a monomial. -/
theorem specialize_single (φ : H →+ ℤ) (h : H) (a : ℤ) :
    specialize φ (AddMonoidAlgebra.single h a) = C (a : ℚ) * T (φ h) := by
  rw [specialize, RingHom.comp_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, single_eq_C_mul_T, map_mul, mapRingHom_C, mapRingHom_T]
  rfl

/-- The sums `1 + T + ⋯ + T ^ (a - 1)`, continued to negative `a`, form a crossed homomorphism
of `ℤ` with value `1` at `1`. -/
theorem exists_geomCocycle :
    ∃ u : ℤ → ℚ[T;T⁻¹], u 0 = 0 ∧ u 1 = 1 ∧ ∀ a b, u (a + b) = u a + T a * u b := by
  have hne : (T 1 - 1 : ℚ[T;T⁻¹]) ≠ 0 := fun h => by
    have h1 := congrArg (fun f : ℚ[T;T⁻¹] => f.coeff 1) (sub_eq_zero.1 h)
    simp [← T_zero, T_apply] at h1
  have hnat : ∀ n : ℕ, (T 1 - 1 : ℚ[T;T⁻¹]) ∣ T (n : ℤ) - 1 := fun n => by
    have h := sub_one_dvd_pow_sub_one (T 1 : ℚ[T;T⁻¹]) n
    rwa [T_pow, mul_one] at h
  have hdvd : ∀ a : ℤ, (T 1 - 1 : ℚ[T;T⁻¹]) ∣ T a - 1 := fun a => by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
    · exact hnat n
    · have h : (T (-(n : ℤ)) - 1 : ℚ[T;T⁻¹]) = -T (-(n : ℤ)) * (T (n : ℤ) - 1) := by
        rw [neg_mul, mul_sub, ← T_add, neg_add_cancel, T_zero]
        ring
      rw [h]
      exact (hnat n).mul_left _
  choose u hu using hdvd
  refine ⟨u, mul_left_cancel₀ hne ?_, mul_left_cancel₀ hne ?_,
    fun a b => mul_left_cancel₀ hne ?_⟩
  · rw [← hu, T_zero, sub_self, mul_zero]
  · rw [← hu, mul_one]
  · rw [← hu, mul_add, mul_left_comm, ← hu, ← hu, T_add]
    ring

section Rational

variable {G : Type u} [Group G] (ψ : G →* Multiplicative ℤ) (hψ : Function.Surjective ψ)

/-- The deck action on the rationalised Alexander module. -/
noncomputable def rationalAction :
    Multiplicative ℤ →* Module.End ℚ (ℚ ⊗[ℤ] Alexander.Module ψ hψ) where
  toFun n := LinearMap.baseChange ℚ
    (DistribSMul.toAddMonoidHom (Alexander.Module ψ hψ)
      (T n.toAdd : ℤ[T;T⁻¹])).toIntLinearMap
  map_one' := by
    ext x
    simp
  map_mul' a b := by
    ext x
    change (1 : ℚ) ⊗ₜ[ℤ] ((T (a * b).toAdd : ℤ[T;T⁻¹]) • x) =
      (1 : ℚ) ⊗ₜ[ℤ] ((T a.toAdd : ℤ[T;T⁻¹]) • (T b.toAdd : ℤ[T;T⁻¹]) • x)
    rw [toAdd_mul, T_add, mul_smul]

/-- The module structure over `ℚ[T;T⁻¹]` on the rationalised Alexander module. -/
noncomputable abbrev rationalStructure :
    _root_.Module ℚ[T;T⁻¹] (ℚ ⊗[ℤ] Alexander.Module ψ hψ) :=
  Module.compHom _ (AddMonoidAlgebra.lift ℚ (Module.End ℚ (ℚ ⊗[ℤ] Alexander.Module ψ hψ)) ℤ
    (rationalAction ψ hψ)).toRingHom

/-- A power of `T` acts on a pure tensor through the module. -/
theorem T_smul_tmul (n : ℤ) (q : ℚ) (x : Alexander.Module ψ hψ) :
    letI := rationalStructure ψ hψ
    (T n : ℚ[T;T⁻¹]) • (q ⊗ₜ[ℤ] x) = q ⊗ₜ[ℤ] ((T n : ℤ[T;T⁻¹]) • x) := by
  change (AddMonoidAlgebra.lift ℚ _ ℤ (rationalAction ψ hψ))
    (AddMonoidAlgebra.single n (1 : ℚ)) (q ⊗ₜ[ℤ] x) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- Rational constants act as scalars. -/
theorem isScalarTower_rationalStructure :
    letI := rationalStructure ψ hψ
    IsScalarTower ℚ ℚ[T;T⁻¹] (ℚ ⊗[ℤ] Alexander.Module ψ hψ) := by
  let _ := rationalStructure ψ hψ
  refine ⟨fun q a v => ?_⟩
  change (AddMonoidAlgebra.lift ℚ _ ℤ (rationalAction ψ hψ)) (q • a) v =
    q • (AddMonoidAlgebra.lift ℚ _ ℤ (rationalAction ψ hψ)) a v
  rw [map_smul, LinearMap.smul_apply]

variable {A : Type*} [AddCommGroup A] [_root_.Module (AddMonoidAlgebra ℤ H) A]
  {pr : G →* Multiplicative H} {φ : H →+ ℤ} {c : G → A}

/-- **The specialised module splits.**  The relations of a universal target of crossed
homomorphisms, specialised along `φ`, present the product of the rational Alexander module in
one variable with one free summand. -/
theorem exists_rational_presentation (hψpr : ∀ g, (ψ g).toAdd = φ (pr g).toAdd)
    (hc : ∀ g h, c (g * h) = c g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • c h)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ H) (Set.range c) = ⊤)
    (huniv : ∀ (M : Type u) [AddCommGroup M] [_root_.Module (AddMonoidAlgebra ℤ H) M] (f : G → M),
      (∀ g h, f (g * h) = f g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • f h) →
      ∃ L : A →ₗ[AddMonoidAlgebra ℤ H] M, ∀ g, L (c g) = f g)
    {s : ℕ} {ι : Type*} (B : Matrix ι (Fin s) (AddMonoidAlgebra ℤ H))
    (p : (Fin s → AddMonoidAlgebra ℤ H) →ₗ[AddMonoidAlgebra ℤ H] A) (hp : Function.Surjective p)
    (hker : LinearMap.ker p = Submodule.span (AddMonoidAlgebra ℤ H) (Set.range B)) :
    letI := rationalStructure ψ hψ
    ∃ π : (Fin s → ℚ[T;T⁻¹]) →ₗ[ℚ[T;T⁻¹]] (ℚ ⊗[ℤ] Alexander.Module ψ hψ) × ℚ[T;T⁻¹],
      Function.Surjective π ∧
        LinearMap.ker π = Submodule.span ℚ[T;T⁻¹] (Set.range (B.map (specialize φ))) := by
  let _ := rationalStructure ψ hψ
  have := isScalarTower_rationalStructure ψ hψ
  obtain ⟨m, hm⟩ := hψ (Multiplicative.ofAdd 1)
  obtain ⟨u, hu0, hu1, hu⟩ := exists_geomCocycle
  set ε := specialize φ with hε
  have hεT : ∀ g : G, ε (AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ)) = T (ψ g).toAdd :=
    fun g => by rw [hε, specialize_single, hψpr]; simp
  -- the map to the product
  let f : G → (ℚ ⊗[ℤ] Alexander.Module ψ hψ) × ℚ[T;T⁻¹] := fun g =>
    ((1 : ℚ) ⊗ₜ[ℤ] crossClass ψ hψ m hm g, u (ψ g).toAdd)
  have hf : ∀ g h, f (g * h) = f g + (T (ψ g).toAdd : ℚ[T;T⁻¹]) • f h := fun g h => by
    refine Prod.ext ?_ ?_
    · change _ ⊗ₜ[ℤ] crossClass ψ hψ m hm (g * h) = _
      rw [crossClass_mul, tmul_add]
      exact congrArg _ (T_smul_tmul ψ hψ _ _ _).symm
    · change u (ψ (g * h)).toAdd = _
      rw [map_mul, toAdd_mul, hu]
      rfl
  obtain ⟨L, hLsmul, hLc⟩ :
      ∃ L : A →+ (ℚ ⊗[ℤ] Alexander.Module ψ hψ) × ℚ[T;T⁻¹],
        (∀ r a, L (r • a) = ε r • L a) ∧ ∀ g, L (c g) = f g := by
    let _ : _root_.Module (AddMonoidAlgebra ℤ H)
        ((ℚ ⊗[ℤ] Alexander.Module ψ hψ) × ℚ[T;T⁻¹]) := Module.compHom _ ε
    obtain ⟨L, hL⟩ := huniv _ f fun g h => by
      rw [hf, ← hεT]
      rfl
    exact ⟨L.toAddMonoidHom, fun r a => L.map_smul r a, hL⟩
  let π : (Fin s → ℚ[T;T⁻¹]) →ₗ[ℚ[T;T⁻¹]] (ℚ ⊗[ℤ] Alexander.Module ψ hψ) × ℚ[T;T⁻¹] :=
    Fintype.linearCombination ℚ[T;T⁻¹] fun j => L (p (Pi.single j 1))
  have hπ : ∀ x : Fin s → AddMonoidAlgebra ℤ H, π (fun j => ε (x j)) = L (p x) := fun x => by
    conv_rhs => rw [pi_eq_sum_univ' x]
    simp only [π, Fintype.linearCombination_apply, map_sum, map_smul, hLsmul]
  refine ⟨π, ?_, ?_⟩
  · -- surjectivity
    have hL : ∀ a, L a ∈ LinearMap.range π := fun a => by
      obtain ⟨x, rfl⟩ := hp a
      exact ⟨_, hπ x⟩
    have h01 : ((0 : ℚ ⊗[ℤ] Alexander.Module ψ hψ), (1 : ℚ[T;T⁻¹])) ∈ LinearMap.range π := by
      have h := hL (c m)
      rw [hLc] at h
      simpa [f, hm, crossClass_self, hu1] using h
    have h10 : ∀ v : ℚ ⊗[ℤ] Alexander.Module ψ hψ,
        (v, (0 : ℚ[T;T⁻¹])) ∈ LinearMap.range π := fun v => by
      induction v using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | add v w hv hw => simpa using add_mem hv hw
      | tmul q x =>
        induction x using Module.induction_on with
        | h k =>
          have h := hL (c k)
          rw [hLc] at h
          have h' : f k = ((1 : ℚ) ⊗ₜ[ℤ] Module.mk ψ hψ k, 0) := by
            simp [f, crossClass_of_mem_ker, MonoidHom.mem_ker.1 k.2, hu0]
          rw [h'] at h
          have h'' := (LinearMap.range π).smul_mem (C q : ℚ[T;T⁻¹]) h
          rwa [Prod.smul_mk, C_smul_eq_smul, smul_tmul', smul_zero, smul_eq_mul, mul_one] at h''
    rintro ⟨v, a⟩
    have h := add_mem (h10 v) ((LinearMap.range π).smul_mem a h01)
    simpa using h
  · -- exactness
    set N := Submodule.span ℚ[T;T⁻¹] (Set.range (B.map ε)) with hN
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    swap
    · rintro _ ⟨i, rfl⟩
      change π (fun j => ε (B i j)) = 0
      rw [hπ, LinearMap.mem_ker.1 (hker.ge (Submodule.subset_span ⟨i, rfl⟩)), map_zero]
    -- the map back to the specialised quotient
    obtain ⟨j, hjsmul, hjp⟩ : ∃ j : A →+ (Fin s → ℚ[T;T⁻¹]) ⧸ N,
        (∀ r a, j (r • a) = ε r • j a) ∧
          ∀ x : Fin s → AddMonoidAlgebra ℤ H, j (p x) = N.mkQ fun i => ε (x i) := by
      let _ : _root_.Module (AddMonoidAlgebra ℤ H) ((Fin s → ℚ[T;T⁻¹]) ⧸ N) :=
        Module.compHom _ ε
      let e : (Fin s → AddMonoidAlgebra ℤ H) →ₗ[AddMonoidAlgebra ℤ H]
          (Fin s → ℚ[T;T⁻¹]) ⧸ N :=
        { toFun := fun x => N.mkQ fun i => ε (x i)
          map_add' := fun x y => by
            rw [← map_add]
            exact congrArg N.mkQ (funext fun i => map_add ε (x i) (y i))
          map_smul' := fun r x => by
            change _ = ε r • N.mkQ _
            rw [← map_smul]
            exact congrArg N.mkQ (funext fun i => map_mul ε r (x i)) }
      have he : LinearMap.ker p ≤ LinearMap.ker e := by
        rw [hker, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span ⟨i, rfl⟩)
      let j := (LinearMap.ker p).liftQ e he ∘ₗ
        (LinearMap.quotKerEquivOfSurjective p hp).symm.toLinearMap
      refine ⟨j.toAddMonoidHom, fun r a => j.map_smul r a, fun x => ?_⟩
      change (LinearMap.ker p).liftQ e he
        ((LinearMap.quotKerEquivOfSurjective p hp).symm (p x)) = _
      rw [← LinearMap.quotKerEquivOfSurjective_apply_mk p hp x, LinearEquiv.symm_apply_apply]
      rfl
    let d : G → (Fin s → ℚ[T;T⁻¹]) ⧸ N := fun g => j (c g)
    have hd : ∀ g h, d (g * h) = d g + (T (ψ g).toAdd : ℚ[T;T⁻¹]) • d h := fun g h => by
      simp only [d, hc, map_add, hjsmul, hεT]
    have hd1 : d 1 = 0 := by
      have h := hd 1 1
      rw [mul_one, map_one, toAdd_one, T_zero, one_smul] at h
      simpa using h
    have hdpow : ∀ a : ℤ, d (m ^ a) = u a • d m := by
      have hstep : ∀ a : ℤ, d (m ^ (a + 1)) = d (m ^ a) + (T a : ℚ[T;T⁻¹]) • d m := fun a => by
        rw [zpow_add, zpow_one, hd, map_zpow, hm, Int.toAdd_zpow]
        simp
      intro a
      induction a using Int.induction_on with
      | zero => rw [zpow_zero, hd1, hu0, zero_smul]
      | succ i ih => rw [hstep, ih, hu, hu1, mul_one, add_smul]
      | pred i ih =>
        have h := hstep (-(i : ℤ) - 1)
        rw [sub_add_cancel, ih] at h
        have h' := hu (-(i : ℤ) - 1) 1
        rw [sub_add_cancel, hu1, mul_one] at h'
        rw [h', add_smul] at h
        exact (add_right_cancel h).symm
    let d₀ : ψ.ker →* Multiplicative ((Fin s → ℚ[T;T⁻¹]) ⧸ N) :=
      { toFun := fun k => Multiplicative.ofAdd (d k)
        map_one' := congrArg Multiplicative.ofAdd hd1
        map_mul' := fun k l => by
          refine congrArg Multiplicative.ofAdd ((hd k l).trans ?_)
          rw [MonoidHom.mem_ker.1 k.2, toAdd_one, T_zero, one_smul]
          rfl }
    let D : Alexander.Module ψ hψ →+ (Fin s → ℚ[T;T⁻¹]) ⧸ N := Module.lift ψ hψ d₀
    have hDT : ∀ (n : ℤ) (v : Alexander.Module ψ hψ),
        D ((T n : ℤ[T;T⁻¹]) • v) = (T n : ℚ[T;T⁻¹]) • D v := fun n v => by
      induction v using Module.induction_on with
      | h k =>
        obtain ⟨g, hg⟩ := hψ (Multiplicative.ofAdd n)
        have h1 := T_smul_mk ψ hψ g k
        rw [hg, toAdd_ofAdd] at h1
        rw [h1]
        change d (g * k * g⁻¹) = (T n : ℚ[T;T⁻¹]) • d k
        have h2 := hd (g * k * g⁻¹) g
        have h3 : ψ (g * k * g⁻¹) = 1 := by simp [MonoidHom.mem_ker.1 k.2]
        rw [inv_mul_cancel_right, h3, toAdd_one, T_zero, one_smul, hd g k, hg, toAdd_ofAdd,
          add_comm] at h2
        exact (add_right_cancel h2).symm
    let D₁ : ℚ ⊗[ℤ] Alexander.Module ψ hψ →ₗ[ℚ] (Fin s → ℚ[T;T⁻¹]) ⧸ N :=
      LinearMap.liftBaseChange ℚ D.toIntLinearMap
    have hD₁T : ∀ (n : ℤ) (v : ℚ ⊗[ℤ] Alexander.Module ψ hψ),
        D₁ ((T n : ℚ[T;T⁻¹]) • v) = (T n : ℚ[T;T⁻¹]) • D₁ v := fun n v => by
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v w hv hw => simp only [smul_add, map_add, hv, hw]
      | tmul q x =>
        rw [T_smul_tmul, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul]
        change q • D _ = (T n : ℚ[T;T⁻¹]) • q • D x
        rw [hDT, smul_comm]
    have hD₁ : ∀ (a : ℚ[T;T⁻¹]) (v : ℚ ⊗[ℤ] Alexander.Module ψ hψ),
        D₁ (a • v) = a • D₁ v := fun a v => by
      induction a using LaurentPolynomial.induction_on' with
      | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
      | C_mul_T n q => rw [mul_smul, C_smul_eq_smul, map_smul, hD₁T, mul_smul, C_smul_eq_smul]
    let Ψ : (ℚ ⊗[ℤ] Alexander.Module ψ hψ) × ℚ[T;T⁻¹] →ₗ[ℚ[T;T⁻¹]]
        (Fin s → ℚ[T;T⁻¹]) ⧸ N :=
      { toFun := fun y => D₁ y.1 + y.2 • d m
        map_add' := fun y z => by
          simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
          abel
        map_smul' := fun a y => by
          simp only [Prod.smul_fst, Prod.smul_snd, hD₁, RingHom.id_apply, smul_add, smul_eq_mul,
            mul_smul] }
    have hΨc : ∀ g, Ψ (L (c g)) = j (c g) := fun g => by
      rw [hLc]
      change D₁ ((1 : ℚ) ⊗ₜ[ℤ] crossClass ψ hψ m hm g) + u (ψ g).toAdd • d m = d g
      rw [LinearMap.liftBaseChange_tmul, one_smul]
      change d (g * m ^ (-(ψ g).toAdd)) + _ = d g
      rw [hd, hdpow, ← mul_smul, add_assoc, ← add_smul, add_comm (_ * _)]
      have h := hu (ψ g).toAdd (-(ψ g).toAdd)
      rw [add_neg_cancel, hu0] at h
      rw [← h, zero_smul, add_zero]
    have hΨ : ∀ a, Ψ (L a) = j a := fun a => by
      have ha : a ∈ Submodule.span (AddMonoidAlgebra ℤ H) (Set.range c) := by
        rw [hspan]; trivial
      induction ha using Submodule.span_induction with
      | mem a ha => obtain ⟨g, rfl⟩ := ha; exact hΨc g
      | zero => simp
      | add a b _ _ ha hb => simp only [map_add, ha, hb]
      | smul r a _ ha => rw [hLsmul, map_smul, ha, hjsmul]
    have hall : Ψ ∘ₗ π = N.mkQ := by
      refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
      change Ψ (π (Pi.single i 1)) = N.mkQ (Pi.single i 1)
      have h : (fun l => ε ((Pi.single i 1 : Fin s → AddMonoidAlgebra ℤ H) l)) =
          Pi.single i 1 := funext fun l => by
        rcases eq_or_ne l i with rfl | hl
        · simp
        · simp [Pi.single_eq_of_ne hl]
      rw [← h, hπ, hΨ, hjp]
    have hzero : N.mkQ x = 0 := by
      rw [← hall, LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero]
    exact (Submodule.Quotient.mk_eq_zero N).1 hzero

end Rational

/-- The first elementary ideal commutes with a change of rings. -/
theorem elementaryIdeal_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m n : Type*}
    [Fintype n] (k : ℕ) (B : Matrix m n R) :
    (B.map f).elementaryIdeal k = (B.elementaryIdeal k).map f := by
  rw [Matrix.elementaryIdeal, Matrix.elementaryIdeal, Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, ⟨a, b, rfl⟩, by rw [RingHom.map_det]; rfl⟩
  · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
    exact ⟨a, b, by rw [RingHom.map_det]; rfl⟩

/-- The rational functionals of an abelian group are the dual of its rationalisation. -/
noncomputable def dualTensorEquiv (M : Type*) [AddCommGroup M] :
    Module.Dual ℚ (ℚ ⊗[ℤ] M) ≃ₗ[ℚ] (M →+ ℚ) where
  toFun f := (f.restrictScalars ℤ).toAddMonoidHom.comp (TensorProduct.mk ℤ ℚ M 1).toAddMonoidHom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := LinearMap.liftBaseChange ℚ f.toIntLinearMap
  left_inv f := by
    ext x
    simp
  right_inv f := by
    ext x
    simp

/-- **The breadth bound.**  If the first elementary ideal of a universal target of crossed
homomorphisms does not specialise to zero along `φ`, then `Hom(ker ψ, ℚ)` is finite dimensional
and the specialisation of every common divisor of that ideal has breadth at most its dimension. -/
theorem finiteDimensional_and_breadth_le {G : Type u} [Group G] (ψ : G →* Multiplicative ℤ)
    (hψ : Function.Surjective ψ) {A : Type*} [AddCommGroup A]
    [_root_.Module (AddMonoidAlgebra ℤ H) A] {pr : G →* Multiplicative H} {φ : H →+ ℤ}
    {c : G → A} (hψpr : ∀ g, (ψ g).toAdd = φ (pr g).toAdd)
    (hc : ∀ g h, c (g * h) = c g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • c h)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ H) (Set.range c) = ⊤)
    (huniv : ∀ (M : Type u) [AddCommGroup M] [_root_.Module (AddMonoidAlgebra ℤ H) M] (f : G → M),
      (∀ g h, f (g * h) = f g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • f h) →
      ∃ L : A →ₗ[AddMonoidAlgebra ℤ H] M, ∀ g, L (c g) = f g)
    {s : ℕ} {ι : Type*} (B : Matrix ι (Fin s) (AddMonoidAlgebra ℤ H))
    (p : (Fin s → AddMonoidAlgebra ℤ H) →ₗ[AddMonoidAlgebra ℤ H] A) (hp : Function.Surjective p)
    (hker : LinearMap.ker p = Submodule.span (AddMonoidAlgebra ℤ H) (Set.range B))
    {x : AddMonoidAlgebra ℤ H} (hx : x ∈ B.elementaryIdeal 1) (hx0 : specialize φ x ≠ 0) :
    FiniteDimensional ℚ (Alexander.Module ψ hψ →+ ℚ) ∧
      ∀ Δ : AddMonoidAlgebra ℤ H, B.elementaryIdeal 1 ≤ Ideal.span {Δ} →
        breadth (specialize φ Δ) ≤
          (Module.finrank ℚ (Alexander.Module ψ hψ →+ ℚ) : WithBot ℕ) := by
  let _ := rationalStructure ψ hψ
  have := isScalarTower_rationalStructure ψ hψ
  obtain ⟨π, hπ, hπker⟩ := exists_rational_presentation ψ hψ hψpr hc hspan huniv B p hp hker
  have h0 : (B.map (specialize φ)).elementaryIdeal 1 ≠ ⊥ := by
    rw [elementaryIdeal_map]
    exact fun h => hx0 ((Ideal.map_eq_bot_iff_le_ker _).1 h hx)
  obtain ⟨hfin, hb⟩ :=
    LaurentPolynomial.finite_and_breadth_le_of_summand _ π hπ hπker h0
  let e := dualTensorEquiv (Alexander.Module ψ hψ)
  refine ⟨Module.Finite.equiv e, fun Δ hΔ => ?_⟩
  rw [← e.finrank_eq, Subspace.dual_finrank_eq]
  refine hb _ ?_
  rw [elementaryIdeal_map]
  refine (Ideal.map_mono hΔ).trans ?_
  rw [Ideal.map_span, Set.image_singleton]

end Alexander.McMullen
