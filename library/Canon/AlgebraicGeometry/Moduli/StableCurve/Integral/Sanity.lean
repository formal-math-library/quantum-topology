/-
Tests for integration and the cotangent line classes on the Deligne–Mumford spaces.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Integral
import Canon.Lemmas.FurtherTheory.DeligneMumford.Data
import Canon.Lemmas.FurtherTheory.LocalFamily.Torus
import Canon.Lemmas.GromovWitten.ChernClass.CurveBundle
import Canon.Lemmas.GromovWitten.CurveBundle.EulerLaws
import Canon.Lemmas.GromovWitten.ELSV.Geometry
import Canon.Lemmas.GromovWitten.Main
import Canon.Lemmas.GromovWitten.Tangent.Euler
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaZero

/-!
# Tests for the intersection theory of the Deligne–Mumford spaces

* the integral over the point `M̄_{0,3}` is the value there, a point of `M̄_{1,1}` near a general
  elliptic curve counts one half, and only classes of the top degree have an integral
  (`integral_one`, `exists_countsPoint_two`, `integral_of_ne`);
* Poincaré duality, and what relabelling and forgetting do to integrals
  (`existsUnique_integral_mul`, `integral_relabel`, `integral_pullback_forget`);
* `ψ_i` is the first Chern class of the cotangent lines at the `i`-th marked point
  (`isChernClasses_cotangentLines`);
* the integral of `ψ_i^k` over `M̄_{0,k+3}` is one, those of `ψ_1` over `M̄_{1,1}` and of `ψ_1^4`
  over `M̄_{2,1}` are `1/24` and `1/1152`, and the dilaton equation holds in all genera
  (`integral_psi_pow`, `integral_psi_one_two`, `integral_psi_last_mul`);
* the projection formula, push-forward along a composition and an integral over a product
  (`pushforward_mul_pullback`, `pushforward_comp`, `productIntegral_psi`);
* the sections of the forgetful map and the relations of the classes `ψ_i` and `κ_j`
  (`sectionClass_mul_psi`, `psi_castSucc_pow`, `kappa_succ`, `kappa_primitive`);
* the classes `ψ_i` follow the marked points under relabelling and gluing
  (`pullback_psi`, `pullback_glueSep_psi`).
-/

noncomputable section

namespace FurtherTheory.DeligneMumford.Sanity

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open StableNodalCurve (Moduli)

variable {g n : ℕ}

/-! ### Integration -/

/-- **The integral over the point `M̄_{0,3}`** is the value of the class there. -/
theorem integral_one : integral 0 3 1 = 1 := by
  obtain ⟨B, -⟩ := exists_threePointedSphere
  exact apply_of_countsPoint_zero_three (existsUnique_integral 0 3).choose_spec.1.2 (.mk B)
    (constantCocycle ℂ _ (1 : ℂ))

/-- **The integral is over the orbifold**: near a general elliptic curve, which has two
automorphisms, a point of `M̄_{1,1}` counts one half. -/
theorem exists_countsPoint_two : ∃ φ C, StableNodalCurve.IsLocalFamily (g := 1) (n := 1) 1 φ C ∧
    (∀ b, (C b).automorphismCount = 2) ∧ CountsPoint φ 2 (integral 1 1) := by
  obtain ⟨τ, hτ, hgen⟩ := dense_isGenericModulus.inter_open_nonempty {τ : ℂ | 0 < τ.im}
    (isOpen_lt continuous_const Complex.continuous_im) ⟨Complex.I, by simp⟩
  obtain ⟨φ, C, hφ, -, hC⟩ := exists_isLocalFamily_tori hτ hgen
  exact ⟨φ, C, hφ, hC, hC _ ▸ (existsUnique_integral 1 1).choose_spec.1.2 φ C hφ⟩

/-- Only classes of the top degree have an integral. -/
theorem integral_of_ne : ∀ (g n k : ℕ) (a : singularCohomologyB ℂ (Moduli g n) ℂ k),
    k ≠ 2 * (3 * g + n - 3) → integral g n (ComplexCohomology.of k a) = 0 :=
  fun g n => (existsUnique_integral g n).choose_spec.1.1

/-- **Poincaré duality**: every functional is the integral against exactly one class. -/
theorem existsUnique_integral_mul : ∀ (g n : ℕ) (L : ComplexCohomology (Moduli g n) →ₗ[ℂ] ℂ),
    ∃! β, ∀ γ, integral g n (β * γ) = L γ :=
  fun g n => existsUnique_dual (existsUnique_integral g n).choose_spec.1

/-- The integral does not see the labels of the marked points. -/
theorem integral_relabel : ∀ (g n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : ComplexCohomology (Moduli g n)),
      integral g n (ComplexCohomology.pullback (relabel σ) x) = integral g n x := by
  intro g n σ x
  by_cases h : 2 < 2 * g + n
  · exact (relabelFacts_of_isDeligneMumford isDeligneMumford_data).integral_relabel g n h σ x
  · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 h)
    have := subsingleton_cohomology_of_isEmpty (X := Moduli g n)
    exact congrArg _ (Subsingleton.elim _ _)

/-- A class pulled back from curves with one point less has no integral. -/
theorem integral_pullback_forget : ∀ (g n : ℕ) (h : 2 < 2 * g + n)
    (x : ComplexCohomology (Moduli g n)),
      integral g (n + 1) (ComplexCohomology.pullback (forget h) x) = 0 :=
  fun _ _ h => StableMappingClass.Recon.integral_pullback_forget isDeligneMumford_data h

/-! ### The classes `ψ_i` as Chern classes -/

/-- The **cotangent lines** of the stable curves at the `i`-th marked point: the pairs of a curve and
a covector there, up to isomorphism. -/
abbrev CotangentLines (g : ℕ) (i : Fin n) : Type 1 :=
  (GromovWitten.tangentBundle (g := g) i).dual.Total

/-- Covectors are multiplied by complex numbers. -/
local instance (i : Fin n) : MulAction ℂ (CotangentLines g i) where
  one_smul x := by
    obtain ⟨C, v, rfl⟩ := GromovWitten.CurveBundle.Total.exists_mk x
    exact congrArg GromovWitten.CurveBundle.Total.mk (LinearMap.ext fun u =>
      congrArg (show Module.Dual ℂ ℂ from v) (one_smul ℂ (show ℂ from u)))
  mul_smul a b x := by
    obtain ⟨C, v, rfl⟩ := GromovWitten.CurveBundle.Total.exists_mk x
    exact congrArg GromovWitten.CurveBundle.Total.mk (LinearMap.ext fun u =>
      congrArg (show Module.Dual ℂ ℂ from v) ((mul_comm a b ▸ mul_smul b a (show ℂ from u) :)))

/-- **The class `ψ_i` is the first Chern class of the cotangent lines** at the `i`-th marked point. -/
theorem isChernClasses_cotangentLines (h : 2 < 2 * g + n) (i : Fin n)
    (c : ℕ → ComplexCohomology (Moduli g n)) :
    IsChernClasses ⟨fun x : CotangentLines g i => x.proj,
        (GromovWitten.tangentBundle i).dual.continuous_proj⟩ 1 c ↔
      c 0 = 1 ∧ c 1 = psi i ∧ ∀ j, 1 < j → c j = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  have h1 := (GromovWitten.tangentBundle (g := g) i).dual.isChernClasses_iff (fun _ => rfl)
    (fun _ => one_pos) h (.refl _) (fun _ _ => rfl)
    (p := ⟨_, (GromovWitten.tangentBundle i).dual.continuous_proj⟩) (fun _ => rfl) (c := c)
  have e : ∀ j, ((GromovWitten.tangentBundle (g := g) i).dual.eulerPolynomial
      (fun _ => one_pos) h).coeff j =
        (-1 : ℂ) ^ (1 + j) • (Polynomial.X - Polynomial.C (psi i)).coeff j := fun j => by
    rw [GromovWitten.CurveBundle.coeff_eulerPolynomial_dual,
      GromovWitten.eulerPolynomial_tangentBundle, Fintype.card_unit]
  rw [Fintype.card_unit] at h1
  rw [h1, Polynomial.ext_iff]
  constructor
  · rintro ⟨h2, h3⟩
    have a0 := h3 0
    have a1 := h3 1
    rw [e] at a0 a1
    simp [Finset.sum_range_succ, Polynomial.coeff_X] at a0 a1
    exact ⟨a1.symm, a0.symm, h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h2, fun j => ?_⟩
    rw [e]
    match j with
    | 0 => simp [Finset.sum_range_succ, h0, h1]
    | 1 => simp [Finset.sum_range_succ, h0, h1]
    | j + 2 => simp [Finset.sum_range_succ, h0, h1, Polynomial.coeff_X]

/-! ### Values of the classes `ψ_i` -/

/-- **The integral of `ψ_i^k` over `M̄_{0,k+3}` is one.** -/
theorem integral_psi_pow : ∀ (k : ℕ) (i : Fin (k + 3)), integral 0 (k + 3) (psi i ^ k) = 1 := by
  intro k i
  obtain ⟨B, -⟩ := exists_threePointedSphere
  have hM := isDeligneMumford_data
  have h := (relabelFacts_of_isDeligneMumford hM).integral_relabel 0 (k + 3) (by omega)
    (Equiv.swap 0 i) (data.psiClass 0 ^ k)
  rw [map_pow, (psiGluingFacts_of_isDeligneMumford hM).relabel 0 (k + 3) (by omega),
    Equiv.symm_swap, Equiv.swap_apply_left, psiClass_data] at h
  exact h.trans (integral_psiClass_zero_pow hM (forgetFacts_of_isDeligneMumford hM) (.mk B) k)

/-- **The integrals of powers of `ψ_1`** over `M̄_{1,1}` and `M̄_{2,1}`. -/
theorem integral_psi_one_two :
    integral 1 1 (psi 0) = 1 / 24 ∧ integral 2 1 (psi 0 ^ 4) = 1 / 1152 := by
  have e : ∀ g k : ℕ, 2 < 2 * g + 1 → integral g 1 (psi 0 ^ k) = GromovWitten.psiNumber g {k} :=
    fun g k h => by
      have := GromovWitten.integral_psiProduct_eq isDeligneMumford_data
        GromovWitten.isHodgeFamily_hodgeClass GromovWitten.satisfiesElsv_hodgeClass h
        fun _ : Fin 1 => k
      rwa [psiProduct, List.ofFn_succ, List.ofFn_zero, List.prod_singleton, psiClass_data] at this
  have h1 : GromovWitten.psiNumber 1 {1} = 1 / 24 := by decide +kernel
  have h2 : GromovWitten.psiNumber 2 {4} = 1 / 1152 := by decide +kernel
  constructor
  · rw [← pow_one (psi 0), e 1 1 (by norm_num), h1]
    norm_num
  · rw [e 2 4 (by norm_num), h2]
    norm_num

/-- **The dilaton equation.** -/
theorem integral_psi_last_mul : ∀ (g n : ℕ) (h : 2 < 2 * g + n)
    (x : ComplexCohomology (Moduli g n)),
      integral g (n + 1) (psi (Fin.last n) * ComplexCohomology.pullback (forget h) x) =
        (2 * (g : ℂ) - 2 + n) * integral g n x := by
  intro g n h
  have hM := isDeligneMumford_data
  have e : ∀ x : ComplexCohomology (data.space g n), data.integral g (n + 1)
      (data.psiClass (Fin.last n) * ComplexCohomology.pullback (data.forget h) x) =
        (2 * (g : ℂ) - 2 + n) * data.integral g n x := fun x => by
    have e := isPushforward_kappaClass (j := 0) data h (exists_isPushforward_space hM h _ _ _) x
    rwa [kappaClass_zero_eq hM (psiGluingFacts_of_isDeligneMumford hM)
      (forgetFacts_of_isDeligneMumford hM) (gluingBaseChange_of_isDeligneMumford hM) h, pow_one,
      smul_mul_assoc, one_mul, map_smul, smul_eq_mul, eq_comm] at e
  rwa [psiClass_data] at e

/-! ### Push-forward -/

/-- The projection formula. -/
theorem pushforward_mul_pullback : ∀ (g n : ℕ) (X : Type 1) [TopologicalSpace X]
    (f : C(X, Moduli g n)) (I : ComplexCohomology X →ₗ[ℂ] ℂ) (α : ComplexCohomology X)
    (β : ComplexCohomology (Moduli g n)), pushforward f I (α * ComplexCohomology.pullback f β) =
      pushforward f I α * β := by
  intro g n X _ f I α β
  refine (isPushforward_iff.1 fun γ => ?_).symm
  rw [mul_assoc, isPushforward_iff.2 rfl, map_mul (ComplexCohomology.pullback f), mul_assoc]

/-- Push-forward is functorial. -/
theorem pushforward_comp : ∀ (g n g' n' : ℕ) (X : Type 1) [TopologicalSpace X]
    (f : C(X, Moduli g' n')) (h : C(Moduli g' n', Moduli g n)) (I : ComplexCohomology X →ₗ[ℂ] ℂ),
      pushforward (h.comp f) I = pushforward h (integral g' n') ∘ₗ pushforward f I := by
  intro g n g' n' X _ f h I
  refine LinearMap.ext fun α => (isPushforward_iff.1 fun γ => ?_).symm
  rw [LinearMap.comp_apply, isPushforward_iff.2 rfl, isPushforward_iff.2 rfl,
    singularCohomologyRingMap_map]

/-- The integral over a product of two spaces is the product of the integrals. -/
theorem productIntegral_psi : productIntegral (fun _ : Fin 2 => 0) (fun _ => 4)
    (ComplexCohomology.pullback
        (ContinuousMap.eval 0 : C(Fin 2 → Moduli 0 4, Moduli 0 4)) (psi (0 : Fin 4)) *
      ComplexCohomology.pullback
        (ContinuousMap.eval 1 : C(Fin 2 → Moduli 0 4, Moduli 0 4)) (psi (0 : Fin 4))) = 1 := by
  have h := (existsUnique_productIntegral (fun _ : Fin 2 => 0) (fun _ => 4)).choose_spec.1
    fun _ => psi (0 : Fin 4)
  have h1 := integral_psi_pow 1 0
  rw [pow_one] at h1
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons, List.prod_nil,
    mul_one, Fin.prod_univ_two, h1, mul_one] at h
  exact h

/-! ### The relations of the classes `ψ_i` and `κ_j` -/

/-- The class `κ_j`: the push-forward of `ψ_{n+1}^{j+1}` by the forgetful map. -/
def kappa (j : ℕ) {g n : ℕ} (h : 2 < 2 * g + n) : ComplexCohomology (Moduli g n) :=
  pushforward (forget h) (integral g (n + 1)) (psi (Fin.last n) ^ (j + 1))

/-- The section is that of the data. -/
theorem sectionMap_data {m : ℕ} (i : Fin (m + 1)) (pt : Moduli 0 3) :
    sectionMap data (g := g) i pt = pointSection i :=
  ContinuousMap.ext fun x => (pointSection_apply i pt x).symm

/-- The class `κ_j` is that of the data. -/
theorem kappaClass_data (j : ℕ) (h : 2 < 2 * g + n) : kappaClass data j g n = kappa j h := by
  refine (eq_kappaClass data h (fun _ => eq_zero_of_integral_mul isDeligneMumford_data h) ?_).symm
  rw [psiClass_data]
  exact isPushforward_iff.2 rfl

/-- The class of a section is a push-forward for the data. -/
theorem isPushforward_sectionClass {m : ℕ} (i : Fin (m + 1)) (pt : Moduli 0 3) :
    IsPushforward (sectionMap data (g := g) i pt) (data.integral g (m + 1))
      (data.integral g (m + 2)) 1 (pushforward (pointSection i) (integral g (m + 1)) 1) := by
  rw [sectionMap_data]
  exact isPushforward_iff.2 rfl

/-- **The sections `σ_i` of the forgetful map `φ` and their classes**: `φσ_i` is the identity and
`[σ_i]ψ_i = [σ_i]ψ_{n+1} = 0`. -/
theorem sectionClass_mul_psi : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (i : Fin n),
    (forget h).comp (pointSection i) = ContinuousMap.id _ ∧
      pushforward (pointSection i) (integral g n) 1 * psi i.castSucc = 0 ∧
      pushforward (pointSection i) (integral g n) 1 * psi (Fin.last n) = 0 := by
  intro g n h i
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  obtain ⟨B, -⟩ := exists_threePointedSphere
  have hM := isDeligneMumford_data
  have := subsingleton_space_zero_three hM
  have h0 := psiClass_mul_eq_zero (psiGluingFacts_of_isDeligneMumford hM) h
    (fun _ => eq_zero_of_integral_mul hM (by omega)) i _ (isPushforward_sectionClass i (.mk B))
  rw [psiClass_data, psiClass_data] at h0
  exact ⟨sectionMap_data (g := g) i (.mk B) ▸ forget_comp_sectionMap hM h i (.mk B),
    (commute_psi _ _).eq.symm.trans h0.1, (commute_psi _ _).eq.symm.trans h0.2⟩

/-- **Forgetting changes the powers of `ψ_i` by a class on the section**:
`ψ_i^k = φ^*ψ_i^k + σ_{i*}ψ_i^{k-1}`. -/
theorem psi_castSucc_pow : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (i : Fin n) (k : ℕ),
    psi i.castSucc ^ (k + 1) = ComplexCohomology.pullback (forget h) (psi i ^ (k + 1)) +
      pushforward (pointSection i) (integral g n) (psi i ^ k) := by
  intro g n h i k
  obtain ⟨hs, h0, -⟩ := sectionClass_mul_psi g n h i
  set D := pushforward (pointSection i) (integral g n) 1 with hD1
  have hD : pushforward (pointSection i) (integral g n) (psi i ^ k) =
      D * ComplexCohomology.pullback (forget h) (psi i) ^ k := by
    rw [hD1, ← pushforward_mul_pullback, ← map_pow, singularCohomologyRingMap_map, hs,
      singularCohomologyRingMap_id, one_mul]
    rfl
  have hψ : psi i.castSucc = ComplexCohomology.pullback (forget h) (psi i) + D := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
    obtain ⟨B, -⟩ := exists_threePointedSphere
    have := (forgetFacts_of_isDeligneMumford isDeligneMumford_data).psiClass_castSucc g m h i
      (.mk B) _ (isPushforward_sectionClass i (.mk B))
    rwa [psiClass_data, psiClass_data] at this
  have h1 : psi i.castSucc * D = 0 := (commute_psi _ _).eq.trans h0
  rw [hD, map_pow]
  clear hD
  induction k with
  | zero => rw [pow_one, pow_one, pow_zero, mul_one, hψ]
  | succ k ih =>
    rw [pow_succ' (psi i.castSucc), ih, mul_add, ← mul_assoc (psi _) D, h1, zero_mul, add_zero,
      hψ, add_mul, ← pow_succ']

/-- **Forgetting changes `κ_j` by a power of `ψ`**: `κ_j = φ^*κ_j + ψ_{n+1}^j`. -/
theorem kappa_succ : ∀ (g n j : ℕ) (h : 2 < 2 * g + n) (h' : 2 < 2 * g + (n + 1)),
    kappa j h' = ComplexCohomology.pullback (forget h) (kappa j h) + psi (Fin.last n) ^ j := by
  intro g n j h h'
  obtain ⟨B, -⟩ := exists_threePointedSphere
  have hM := isDeligneMumford_data
  have := subsingleton_space_zero_three hM
  have e := pullback_forget_kappaClass hM (psiGluingFacts_of_isDeligneMumford hM)
    (forgetFacts_of_isDeligneMumford hM) (.mk B) h
    (fun _ _ h α => exists_isPushforward_space hM h _ _ α)
    (fun _ _ h _ => eq_zero_of_integral_mul hM h) j
  rw [kappaClass_data j h, kappaClass_data j h', psiClass_data] at e
  exact (sub_eq_iff_eq_add.1 e.symm)

/-- **The classes `κ_j` are primitive**: they are additive under separating gluing and pull back to
themselves under non-separating gluing. -/
theorem kappa_primitive : ∀ (j g n : ℕ) (h : 2 < 2 * g + n),
    (∀ (g₁ n₁ g₂ n₂ : ℕ) (hg : g₁ + g₂ = g) (hn : n₁ + n₂ = n) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
      (h₂ : 2 < 2 * g₂ + (n₂ + 1)),
      ComplexCohomology.pullback (glueSep hg hn) (kappa j h) =
        ComplexCohomology.pullback
            (ContinuousMap.fst : C(Moduli g₁ (n₁ + 1) × Moduli g₂ (n₂ + 1), Moduli g₁ (n₁ + 1)))
            (kappa j h₁) +
          ComplexCohomology.pullback
            (ContinuousMap.snd : C(Moduli g₁ (n₁ + 1) × Moduli g₂ (n₂ + 1), Moduli g₂ (n₂ + 1)))
            (kappa j h₂)) ∧
    ∀ (g' : ℕ) (hg : g' + 1 = g) (h' : 2 < 2 * g' + (n + 2)),
      ComplexCohomology.pullback (glueNonsep hg) (kappa j h) = kappa j h' := by
  intro j g n h
  have hM := isDeligneMumford_data
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  have hB := gluingBaseChange_of_isDeligneMumford hM
  refine ⟨fun g₁ n₁ g₂ n₂ hg hn h₁ h₂ => ?_, fun g' hg h' => ?_⟩
  · rw [← kappaClass_data, ← kappaClass_data, ← kappaClass_data]
    exact pullback_glueSep_kappaClass (fun _ _ h α => exists_isPushforward_space hM h _ _ α) hψ hB j
      hg hn h₁ h₂
  · rw [← kappaClass_data, ← kappaClass_data]
    exact pullback_glueNonsep_kappaClass (fun _ _ h α => exists_isPushforward_space hM h _ _ α)
      (fun _ _ h _ => eq_zero_of_integral_mul hM h) hψ hB j hg h'

/-- The classes `ψ_i` follow the marked points under relabelling and non-separating gluing. -/
theorem pullback_psi : ∀ (g n : ℕ), 2 < 2 * g + n → ∀ i : Fin n,
    (∀ σ : Equiv.Perm (Fin n), ComplexCohomology.pullback (relabel σ) (psi (g := g) i) =
      psi (σ.symm i)) ∧
    ∀ (g' : ℕ) (hg : g' + 1 = g), ComplexCohomology.pullback (glueNonsep hg) (psi i) =
      psi i.castSucc.castSucc := by
  intro g n h i
  have hψ := psiGluingFacts_of_isDeligneMumford isDeligneMumford_data
  refine ⟨fun σ => ?_, fun g' hg => ?_⟩
  · have e := hψ.relabel g n h σ i
    rwa [psiClass_data, psiClass_data] at e
  · have e := hψ.glueNonsep g g' n hg (by omega) i
    rwa [psiClass_data, psiClass_data] at e

/-- Under separating gluing the classes `ψ_i` are those of the two curves. -/
theorem pullback_glueSep_psi : ∀ (g₁ n₁ g₂ n₂ : ℕ), 2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
    (∀ i : Fin n₁, ComplexCohomology.pullback (glueSep rfl rfl) (psi (Fin.castAdd n₂ i)) =
      ComplexCohomology.pullback
        (ContinuousMap.fst : C(Moduli g₁ (n₁ + 1) × Moduli g₂ (n₂ + 1), Moduli g₁ (n₁ + 1)))
        (psi i.castSucc)) ∧
    ∀ i : Fin n₂, ComplexCohomology.pullback (glueSep rfl rfl) (psi (Fin.natAdd n₁ i)) =
      ComplexCohomology.pullback
        (ContinuousMap.snd : C(Moduli g₁ (n₁ + 1) × Moduli g₂ (n₂ + 1), Moduli g₂ (n₂ + 1)))
        (psi i.castSucc) := by
  intro g₁ n₁ g₂ n₂ h₁ h₂
  have hψ := psiGluingFacts_of_isDeligneMumford isDeligneMumford_data
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have e := hψ.glueSep_left _ _ g₁ n₁ g₂ n₂ rfl rfl h₁ h₂ i
    rwa [psiClass_data, psiClass_data] at e
  · have e := hψ.glueSep_right _ _ g₁ n₁ g₂ n₂ rfl rfl h₁ h₂ i
    rwa [psiClass_data, psiClass_data] at e

end FurtherTheory.DeligneMumford.Sanity

end
