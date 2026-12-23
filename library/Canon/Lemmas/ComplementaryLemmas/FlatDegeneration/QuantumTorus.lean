import Canon.Skein.PoissonOrder.Basic
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The quantum torus at a root of unity as a flat degeneration

Let `K` be a field of characteristic zero, `ζ ∈ K` an element with `ζ ^ N = 1` and `R = K[T;T⁻¹]`.
For an additive commutative group `E` on which multiplication by `N` is injective and a skew
integer form `ω` on `E`, the quantum torus over `R` with parameter `T` degenerates at `T = ζ`. Its
fibre at `T = 1` is the group algebra of `E` over `K`, which embeds in the centre of the quotient
by `T ^ N - 1` by `a ↦ e (N a)`. Dividing commutators of lifts by `N (T ^ N - 1)` gives the Poisson
bracket `{a, b} = 2 ω(a, b) (a + b)` on the group algebra.

## Main results

* `ComplementaryLemmas.FlatDegeneration.exists_quantumTorus`: this flat degeneration, with its values on
  the generators.
-/

open LaurentPolynomial Skein Skein.QuantumTorus

namespace ComplementaryLemmas.FlatDegeneration

/-- The derivation of a flat degeneration is computed by dividing the commutator of the lifts by
`t`. -/
theorem derivation_eq {R Aq Z : Type*} [CommRing R] [Ring Aq] [Algebra R Aq] [CommRing Z]
    (F : _root_.FlatDegeneration R Aq Z) {x : Z}
    {y : Aq ⧸ (TwoSidedIdeal.span {algebraMap R Aq F.t}).asIdeal} {c : Aq}
    (hc : F.lift (F.toQuotient x) * F.lift y - F.lift y * F.lift (F.toQuotient x) = F.t • c) :
    F.derivation x y = Ideal.Quotient.mk _ c := by
  have h : ∃ d : Aq, F.t • d = F.lift (F.toQuotient x) * F.lift y -
      F.lift y * F.lift (F.toQuotient x) := ⟨c, hc.symm⟩
  rw [_root_.FlatDegeneration.derivation, dif_pos h, F.smul_injective (h.choose_spec.trans hc)]

/-- The bracket of a flat degeneration is computed by dividing the commutator of the lifts by
`t`. -/
theorem bracket_eq {R Aq Z : Type*} [CommRing R] [Ring Aq] [Algebra R Aq] [CommRing Z]
    (F : _root_.FlatDegeneration R Aq Z) {x y z : Z} {c : Aq}
    (hc : F.lift (F.toQuotient x) * F.lift (F.toQuotient y) -
      F.lift (F.toQuotient y) * F.lift (F.toQuotient x) = F.t • c)
    (hz : Ideal.Quotient.mk _ c = F.toQuotient z) : F.bracket x y = z := by
  rw [_root_.FlatDegeneration.bracket, derivation_eq F hc, hz,
    Function.leftInverse_invFun F.injective]

/-- For a unit `u` and an integer `n`, the element `u ^ n - 1` is a multiple of `u - 1`, by a
factor which is `n` modulo `u - 1`. -/
theorem exists_zpow_sub_one_eq {A : Type*} [CommRing A] (u : Aˣ) (n : ℤ) :
    ∃ g : A, ((u ^ n : Aˣ) : A) - 1 = ((u : A) - 1) * g ∧ ((u : A) - 1) ∣ g - n := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨g, hg, s, hs⟩ := ih
    refine ⟨u * g + 1, ?_, u * s + n, ?_⟩
    · rw [zpow_add, zpow_one, Units.val_mul]
      linear_combination (u : A) * hg
    · push_cast at hs ⊢
      linear_combination (u : A) * hs
  | pred n ih =>
    obtain ⟨g, hg, s, hs⟩ := ih
    refine ⟨((u⁻¹ : Aˣ) : A) * g - ((u⁻¹ : Aˣ) : A), ?_, ((u⁻¹ : Aˣ) : A) * (s + n + 1), ?_⟩
    · rw [zpow_sub, zpow_one, Units.val_mul]
      linear_combination ((u⁻¹ : Aˣ) : A) * hg + u.mul_inv
    · push_cast at hs ⊢
      linear_combination ((u⁻¹ : Aˣ) : A) * hs - (n + 1 : A) * u.mul_inv

section Laurent

variable {K : Type*} [Field K]

/-- The powers of a unit `q` of `K[T;T⁻¹]` with value `T`. -/
theorem val_zpow {q : K[T;T⁻¹]ˣ} (hq : (q : K[T;T⁻¹]) = T 1) (n : ℤ) :
    ((q ^ n : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) = T n := by
  have hq' : ((q⁻¹ : K[T;T⁻¹]ˣ) : K[T;T⁻¹]) = T (-1) := by
    rw [← one_mul (T (-1)), ← q.inv_mul, mul_assoc, hq, ← T_add, add_neg_cancel, T_zero, mul_one]
  induction n with
  | zero => rw [zpow_zero, Units.val_one, T_zero]
  | succ n ih => rw [zpow_add, zpow_one, Units.val_mul, ih, hq, ← T_add]
  | pred n ih => rw [zpow_sub, zpow_one, Units.val_mul, ih, hq', ← T_add, sub_eq_add_neg]

/-- For integers `m` and `n`, the Laurent polynomial `T ^ (m * n) - 1` is a multiple of
`T ^ m - 1`. -/
theorem T_sub_one_dvd (m n : ℤ) : (T m - 1 : K[T;T⁻¹]) ∣ T (m * n) - 1 := by
  obtain ⟨q, hq⟩ := isUnit_T (R := K) 1
  obtain ⟨g, hg, -⟩ := exists_zpow_sub_one_eq (q ^ m) n
  rw [← zpow_mul, val_zpow hq, val_zpow hq] at hg
  exact ⟨g, hg⟩

/-- A Laurent polynomial vanishes at `1` if and only if it is a multiple of `T - 1`. -/
theorem eval₂_one_eq_zero_iff (r : K[T;T⁻¹]) :
    eval₂ (RingHom.id K) 1 r = 0 ↔ (T 1 - 1 : K[T;T⁻¹]) ∣ r := by
  constructor
  · intro h
    suffices (T 1 - 1 : K[T;T⁻¹]) ∣ r - C (eval₂ (RingHom.id K) 1 r) by
      rwa [h, map_zero, sub_zero] at this
    clear h
    induction r using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      have h := dvd_add hp hq
      rwa [sub_add_sub_comm, ← map_add, ← map_add] at h
    | C_mul_T n a =>
      rw [eval₂_C_mul_T, one_zpow, Units.val_one, mul_one, RingHom.id_apply, ← mul_sub_one]
      have h := T_sub_one_dvd (K := K) 1 n
      rw [one_mul] at h
      exact h.mul_left _
  · rintro ⟨s, rfl⟩
    rw [map_mul, map_sub, eval₂_T, one_zpow, Units.val_one, map_one, sub_self, zero_mul]

/-- Reducing exponents modulo `N` chooses a Laurent polynomial in each class modulo `T ^ N - 1`. -/
theorem exists_section (N : ℤ) : ∃ σ : K[T;T⁻¹] →+ K[T;T⁻¹],
    (∀ r, σ ((T N - 1) * r) = 0) ∧ (∀ r, (T N - 1) ∣ σ r - r) ∧
      ∀ c n, σ (C c * T n) = C c * T (n % N) := by
  let σ : K[T;T⁻¹] →+ K[T;T⁻¹] :=
    { toFun := AddMonoidAlgebra.mapDomain (· % N)
      map_zero' := AddMonoidAlgebra.mapDomain_zero _
      map_add' := AddMonoidAlgebra.mapDomain_add _ }
  have hσ (a : K) (n : ℤ) : σ (C a * T n) = C a * T (n % N) := by
    rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
    exact AddMonoidAlgebra.mapDomain_single
  refine ⟨σ, fun r => ?_, fun r => ?_, hσ⟩
  · induction r using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
    | C_mul_T n a =>
      rw [sub_one_mul, mul_left_comm, ← T_add, map_sub, hσ, hσ, Int.add_emod_left, sub_self]
  · induction r using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, add_sub_add_comm]; exact dvd_add hp hq
    | C_mul_T n a =>
      have h : C a * T (n % N) - C a * T n =
          -(C a * T (n % N) * (T (N * (n / N)) - 1)) := by
        rw [mul_sub_one, mul_assoc, ← T_add, Int.emod_add_mul_ediv, neg_sub]
      rw [hσ, h, dvd_neg]
      exact (T_sub_one_dvd N _).mul_left _

end Laurent

section Torus

variable {R : Type*} [CommRing R] {q : Rˣ} {E : Type*} [AddCommGroup E] {ω : E →+ E →+ ℤ}

/-- A property of elements of the quantum torus that is additive and holds for multiples of the
generators `e a` holds throughout. -/
theorem induction_smul_e {p : QuantumTorus R q ω → Prop} (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) (smul_e : ∀ (r : R) (a : E), p (r • e q ω a))
    (x : QuantumTorus R q ω) : p x := by
  obtain ⟨l, rfl⟩ := (basis q ω).repr.symm.surjective x
  induction l using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add f g hf hg => rw [map_add]; exact add _ _ hf hg
  | single a r =>
    rw [Module.Basis.repr_symm_single, basis_apply]
    exact smul_e r a

/-- An additive map `σ` of the coefficient ring acts on the quantum torus coefficientwise. -/
theorem exists_mapCoeff (σ : R →+ R) : ∃ L : QuantumTorus R q ω →+ QuantumTorus R q ω,
    ∀ (r : R) (a : E), L (r • e q ω a) = σ r • e q ω a := by
  refine ⟨(basis q ω).repr.symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom σ).comp (basis q ω).repr.toAddMonoidHom), fun r a => ?_⟩
  simp [← basis_apply]

/-- The two-sided ideal spanned by the image of a scalar `t` consists of the multiples of `t`. -/
theorem mem_span_algebraMap {A : Type*} [Ring A] [Algebra R A] {t : R} {x : A} :
    x ∈ (TwoSidedIdeal.span {algebraMap R A t}).asIdeal ↔ ∃ c : A, x = t • c := by
  rw [TwoSidedIdeal.mem_asIdeal]
  constructor
  · intro hx
    have h : TwoSidedIdeal.span {algebraMap R A t} ≤
        TwoSidedIdeal.mk' {x : A | ∃ c : A, x = t • c} ⟨0, (smul_zero t).symm⟩
          (by rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩; exact ⟨c + d, (smul_add t c d).symm⟩)
          (by rintro _ ⟨c, rfl⟩; exact ⟨-c, (smul_neg t c).symm⟩)
          (by rintro y _ ⟨c, rfl⟩; exact ⟨y * c, mul_smul_comm t y c⟩)
          (by rintro _ y ⟨c, rfl⟩; exact ⟨c * y, smul_mul_assoc t c y⟩) := by
      refine TwoSidedIdeal.span_le.mpr ?_
      rintro _ rfl
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
      exact ⟨1, Algebra.algebraMap_eq_smul_one t⟩
    have := h hx
    rwa [TwoSidedIdeal.mem_mk'] at this
  · rintro ⟨c, rfl⟩
    rw [Algebra.smul_def]
    exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span rfl)

/-- A ring map sending `q` to `1` reduces the quantum torus to a group algebra. -/
theorem exists_reduceOne {K : Type*} [CommRing K] (f : R →+* K) (hf : f q = 1) :
    ∃ ρ : QuantumTorus R q ω →+* AddMonoidAlgebra K E,
      ∀ (r : R) (a : E), ρ (r • e q ω a) = .single a (f r) := by
  let _ : Algebra R (AddMonoidAlgebra K E) :=
    ((algebraMap K (AddMonoidAlgebra K E)).comp f).toAlgebra
  have hsmul (r : R) (x : AddMonoidAlgebra K E) : r • x = f r • x := by
    rw [Algebra.smul_def, Algebra.smul_def]
    rfl
  have hfz (n : ℤ) : f ((q ^ n : Rˣ) : R) = 1 := by
    have h : Units.map f.toMonoidHom q = 1 := Units.ext hf
    have h' := congrArg Units.val (congrArg (· ^ n) h)
    simp only [← map_zpow, one_zpow, Units.val_one] at h'
    exact h'
  refine ⟨(lift (fun a => AddMonoidAlgebra.single a (1 : K)) (fun a b => ?_) rfl).toRingHom,
    fun r a => ?_⟩
  · rw [AddMonoidAlgebra.single_mul_single, hsmul, hfz, one_smul, one_mul]
  · change lift _ _ _ (r • e q ω a) = _
    rw [map_smul, lift_e, hsmul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- The quantum torus over `R` degenerates at an `N`-th root of unity `ζ ∈ R` if `R` has a subring
`K` meeting the ideal of `q - ζ` in zero, and an additive map `σ` which chooses an element in each
class modulo `q ^ N - 1`, and which is the identity on `K`. The commutative limit is the group
algebra over `K`, which is the fibre at `q = 1`. -/
theorem exists_of_section {K : Type*} [CommRing K] (hω : ∀ a b, ω b a = -ω a b) {N : ℕ}
    (hN : 1 ≤ N) (hNR : IsUnit (N : R)) (hE : Function.Injective fun a : E => N • a) (ι : K →+* R)
    (σ : R →+ R) (hreg : ∀ r, ((q : R) ^ N - 1) * r = 0 → r = 0)
    (hσt : ∀ r, σ (((q : R) ^ N - 1) * r) = 0) (hσ : ∀ r, ((q : R) ^ N - 1) ∣ σ r - r)
    (hσι : ∀ c, σ (ι c) = ι c) {ζ : R} (hζ : ζ ^ N = 1) (hιζ : ∀ c, ((q : R) - ζ) ∣ ι c → c = 0)
    (ev₁ : R →+* K) (hevι : ∀ c, ev₁ (ι c) = c) (hev₁ : ∀ r, ev₁ r = 0 ↔ ((q : R) - 1) ∣ r) :
    ∃ F : _root_.FlatDegenerationAt R (QuantumTorus R q ω) (AddMonoidAlgebra K E),
      F.q = q ∧ F.N = N ∧ F.ζ = ζ ∧ (∀ r a, F.reduceOne (r • e q ω a) = .single a (ev₁ r)) ∧
      (∀ c a, F.toQuotient (.single a c) = Ideal.Quotient.mk _ (ι c • e q ω (N • a))) ∧
      (∀ (a b : E) (c d : K), F.bracket (.single a c) (.single b d) =
        .single (a + b) (2 * (ω a b : K) * (c * d))) ∧
      ∀ r a, F.lift (Ideal.Quotient.mk _ (r • e q ω a)) = σ r • e q ω a := by
  obtain ⟨ρ, hρ⟩ := exists_reduceOne (q := q) (ω := ω) ev₁
    (sub_eq_zero.mp (by rw [← map_one ev₁, ← map_sub, hev₁]))
  obtain ⟨L, hL⟩ := exists_mapCoeff (q := q) (ω := ω) σ
  obtain ⟨t, ht⟩ : ∃ t : R, t = N • ((q : R) ^ N - 1) := ⟨_, rfl⟩
  have htdvd (r : R) : t ∣ r ↔ ((q : R) ^ N - 1) ∣ r := by
    rw [ht, nsmul_eq_mul, hNR.mul_left_dvd]
  -- multiples of `t` act by zero on the quotient
  have hmk (r : R) (x : QuantumTorus R q ω) (hr : t ∣ r) :
      r • x ∈ (TwoSidedIdeal.span {algebraMap R (QuantumTorus R q ω) t}).asIdeal := by
    obtain ⟨s, rfl⟩ := hr
    exact mem_span_algebraMap.mpr ⟨s • x, mul_smul t s x⟩
  have hinj : Function.Injective fun x : QuantumTorus R q ω => t • x := by
    intro x y h
    refine (basis q ω).repr.injective (Finsupp.ext fun a => sub_eq_zero.mp (hreg _ ?_))
    have h' := DFunLike.congr_fun (congrArg (basis q ω).repr h) a
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, ht, nsmul_eq_mul, mul_assoc] at h'
    rw [mul_sub, hNR.mul_left_cancel h', sub_self]
  have hLt (x : QuantumTorus R q ω) : L (t • x) = 0 := by
    induction x using induction_smul_e with
    | zero => rw [smul_zero, map_zero]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, add_zero]
    | smul_e r a => rw [← mul_smul, hL, ht, smul_mul_assoc, ← mul_smul_comm, hσt, zero_smul]
  have hLI : ∀ x ∈ (TwoSidedIdeal.span {algebraMap R (QuantumTorus R q ω) t}).asIdeal,
      L x = 0 := by
    intro x hx
    obtain ⟨c, rfl⟩ := mem_span_algebraMap.mp hx
    exact hLt c
  have hmkL (x : QuantumTorus R q ω) :
      L x - x ∈ (TwoSidedIdeal.span {algebraMap R (QuantumTorus R q ω) t}).asIdeal := by
    induction x using induction_smul_e with
    | zero => rw [map_zero, sub_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add, add_sub_add_comm]; exact add_mem hx hy
    | smul_e r a => rw [hL, ← sub_smul]; exact hmk _ _ ((htdvd _).mpr (hσ r))
  -- the group algebra inside the quantum torus
  let J : AddMonoidAlgebra K E →+ QuantumTorus R q ω := AddMonoidAlgebra.liftNC
    ((algebraMap R (QuantumTorus R q ω)).comp ι : K →+* QuantumTorus R q ω)
    (fun a => e q ω (N • a.toAdd))
  have hJ (a : E) (c : K) : J (.single a c) = ι c • e q ω (N • a) := by
    rw [Algebra.smul_def]
    exact AddMonoidAlgebra.liftNC_single _ _ _ _
  have hLJ (z : AddMonoidAlgebra K E) : L (J z) = J z := by
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single a c => rw [hJ, hL, hσι]
  have hJcoeff (z : AddMonoidAlgebra K E) (a : E) :
      (basis q ω).repr (J z) (N • a) = ι (z.coeff a) := by
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single b c =>
      classical
      rw [hJ, ← basis_apply, LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_single,
        smul_eq_mul, mul_one, Finsupp.single_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, apply_ite ι, map_zero]
      exact if_congr hE.eq_iff rfl rfl
  have hJinj (z : AddMonoidAlgebra K E)
      (hz : J z ∈ (TwoSidedIdeal.span {algebraMap R (QuantumTorus R q ω) (q - ζ)}).asIdeal) :
      z = 0 := by
    obtain ⟨x, hx⟩ := mem_span_algebraMap.mp hz
    refine AddMonoidAlgebra.ext (Finsupp.ext fun a => hιζ _ ⟨(basis q ω).repr x (N • a), ?_⟩)
    rw [← hJcoeff, hx, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  -- commutators of generators
  have hqN (m : ℤ) : t ∣ ((q ^ (N * m) : Rˣ) : R) - 1 := by
    rw [htdvd, zpow_mul, zpow_natCast, ← Units.val_pow_eq_pow_val]
    obtain ⟨g, hg, -⟩ := exists_zpow_sub_one_eq (q ^ N) m
    exact ⟨g, hg⟩
  have hJmul (a b : E) : e q ω (N • a) * e q ω (N • b) =
      ((q ^ (N * (N * ω a b)) : Rˣ) : R) • e q ω (N • (a + b)) := by
    rw [e_mul_e, ← smul_add]
    simp
  -- the Frobenius map at the root of unity
  let g : Multiplicative E →* QuantumTorus R q ω ⧸
      (TwoSidedIdeal.span {algebraMap R (QuantumTorus R q ω) t}).asIdeal :=
    { toFun := fun a => Ideal.Quotient.mk _ (e q ω (N • a.toAdd))
      map_one' := by rw [toAdd_one, smul_zero, e_zero, map_one]
      map_mul' := fun a b => by
        rw [← map_mul, hJmul, toAdd_mul, eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
        nth_rw 2 [← one_smul R (e q ω (N • (a.toAdd + b.toAdd)))]
        rw [← sub_smul]
        exact hmk _ _ (hqN _) }
  have hgc (c : K) (a : Multiplicative E) : Commute
      (((Ideal.Quotient.mk (TwoSidedIdeal.span {algebraMap R (QuantumTorus R q ω) t}).asIdeal).comp
        ((algebraMap R (QuantumTorus R q ω)).comp ι)) c) (g a) :=
    (Algebra.commute_algebraMap_left (ι c) (e q ω (N • a.toAdd))).map (Ideal.Quotient.mk _)
  let Φ : AddMonoidAlgebra K E →+* QuantumTorus R q ω ⧸
      (TwoSidedIdeal.span {algebraMap R (QuantumTorus R q ω) t}).asIdeal :=
    AddMonoidAlgebra.liftNCRingHom _ g hgc
  have hΦ (z : AddMonoidAlgebra K E) : Φ z = Ideal.Quotient.mk _ (J z) := by
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single a c =>
      rw [hJ, Algebra.smul_def, map_mul]
      exact AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _
  let M : (QuantumTorus R q ω ⧸
      (TwoSidedIdeal.span {algebraMap R (QuantumTorus R q ω) t}).asIdeal) →+ QuantumTorus R q ω :=
    QuotientAddGroup.lift (Submodule.toAddSubgroup
      (TwoSidedIdeal.span {algebraMap R (QuantumTorus R q ω) t}).asIdeal) L hLI
  have hM (x : QuantumTorus R q ω) : M (Ideal.Quotient.mk _ x) = L x := rfl
  have hMΦ (z : AddMonoidAlgebra K E) : M (Φ z) = J z := by rw [hΦ, hM, hLJ]
  -- commutators of generators
  have hdiff (n : ℤ) : ∃ s : R, ((q ^ (N * (N * n)) : Rˣ) : R) - ((q ^ (N * (N * -n)) : Rˣ) : R) =
      t * s ∧ t ∣ s - ι (2 * n) := by
    obtain ⟨v, hv⟩ := hNR.exists_right_inv
    obtain ⟨x, hx, x', hx'⟩ := exists_zpow_sub_one_eq (q ^ N) (N * n)
    obtain ⟨y, hy, y', hy'⟩ := exists_zpow_sub_one_eq (q ^ N) (N * -n)
    rw [Units.val_pow_eq_pow_val] at hx hx' hy hy'
    refine ⟨v * (x - y), ?_, (htdvd _).mpr ⟨v * (x' - y'), ?_⟩⟩
    · rw [zpow_mul q N (N * n), zpow_mul q N (N * -n), zpow_natCast, ht, nsmul_eq_mul]
      linear_combination hx - hy - ((q : R) ^ N - 1) * (x - y) * hv
    · push_cast at hx' hy'
      rw [map_mul, map_ofNat, map_intCast]
      linear_combination v * hx' - v * hy' + 2 * n * hv
  have hmem (a b : E) (c d : K) (s : R) (hs : t ∣ s - ι (2 * ω a b)) : Ideal.Quotient.mk
      (TwoSidedIdeal.span {algebraMap R (QuantumTorus R q ω) t}).asIdeal
        ((ι c * ι d * s) • e q ω (N • (a + b))) =
          Φ (.single (a + b) (2 * (ω a b : K) * (c * d))) := by
    rw [hΦ, hJ, Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← sub_smul]
    refine hmk _ _ ?_
    rw [map_mul, map_mul ι c d, mul_comm (ι (2 * _)), ← mul_sub]
    exact hs.mul_left _
  have hJJ (a b : E) (c d : K) (s : R) (hs : ((q ^ (N * (N * ω a b)) : Rˣ) : R) -
      ((q ^ (N * (N * -ω a b)) : Rˣ) : R) = t * s) :
      J (.single a c) * J (.single b d) - J (.single b d) * J (.single a c) =
        t • (ι c * ι d * s) • e q ω (N • (a + b)) := by
    rw [hJ, hJ, smul_mul_smul_comm, smul_mul_smul_comm, hJmul, hJmul, hω a b, add_comm b a,
      ← mul_smul, ← mul_smul, ← mul_smul, ← sub_smul]
    congr 1
    linear_combination (ι c * ι d) * hs
  have hcomm (x y : AddMonoidAlgebra K E) : ∃ (c : QuantumTorus R q ω) (z : AddMonoidAlgebra K E),
      J x * J y - J y * J x = t • c ∧ Ideal.Quotient.mk _ c = Φ z := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, by simp, by simp⟩
    | add x x' hx hx' =>
      obtain ⟨c, z, hc, hz⟩ := hx
      obtain ⟨c', z', hc', hz'⟩ := hx'
      refine ⟨c + c', z + z', ?_, by rw [map_add, map_add, hz, hz']⟩
      rw [map_add, add_mul, mul_add, add_sub_add_comm, hc, hc', smul_add]
    | single a c =>
      induction y using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨0, 0, by simp, by simp⟩
      | add y y' hy hy' =>
        obtain ⟨d, z, hd, hz⟩ := hy
        obtain ⟨d', z', hd', hz'⟩ := hy'
        refine ⟨d + d', z + z', ?_, by rw [map_add, map_add, hz, hz']⟩
        rw [map_add, add_mul, mul_add, add_sub_add_comm, hd, hd', smul_add]
      | single b d =>
        obtain ⟨s, hs, hs'⟩ := hdiff (ω a b)
        exact ⟨_, _, hJJ a b c d s hs, hmem a b c d s hs'⟩
  have hcentral (z : AddMonoidAlgebra K E) (x : QuantumTorus R q ω) :
      Commute (Φ z) (Ideal.Quotient.mk _ x) := by
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact Commute.zero_left _
    | add z z' hz hz' => rw [map_add]; exact hz.add_left hz'
    | single a c =>
      induction x using induction_smul_e with
      | zero => rw [map_zero]; exact Commute.zero_right _
      | add x x' hx hx' => rw [map_add]; exact hx.add_right hx'
      | smul_e r b =>
        rw [hΦ, hJ, commute_iff_eq, ← map_mul, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem,
          smul_mul_smul_comm, smul_mul_smul_comm, e_mul_e, e_mul_e, add_comm b, ← mul_smul,
          ← mul_smul, ← sub_smul]
        refine hmk _ _ ?_
        have h1 : ω (N • a) b = N * ω a b := by simp
        have h2 : ω b (N • a) = N * -ω a b := by simp [hω a b]
        rw [h1, h2, mul_comm r (ι c), ← mul_sub, ← sub_sub_sub_cancel_right _ _ 1]
        exact (dvd_sub (hqN _) (hqN _)).mul_left _
  refine ⟨{ t := t
            smul_injective := hinj
            q₁ := q - 1
            reduceOne := ρ
            reduceOne_surjective := ?_
            ker_reduceOne := ?_
            toQuotient := Φ
            injective := ?_
            commute := fun z y => ?_
            lift := M
            mk_lift := fun y => ?_
            commutator_mem_range := fun x y c h => ?_
            q := q
            isUnit_q := q.isUnit
            N := N
            one_le_N := hN
            t_eq := ht
            q₁_eq := rfl
            ζ := ζ
            ζ_pow := hζ
            eq_zero_of_mem_span := fun z x h hx => hJinj z ?_ }, rfl, rfl, rfl, hρ, ?_, ?_,
          fun r a => (hM _).trans (hL r a)⟩
  · intro z
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero ρ⟩
    | add z z' hz hz' =>
      obtain ⟨x, rfl⟩ := hz
      obtain ⟨x', rfl⟩ := hz'
      exact ⟨x + x', map_add ρ x x'⟩
    | single a c => exact ⟨ι c • e q ω a, by rw [hρ, hevι]⟩
  · have hcoeff (x : QuantumTorus R q ω) (a : E) :
        (ρ x).coeff a = ev₁ ((basis q ω).repr x a) := by
      induction x using induction_smul_e with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | smul_e r b =>
        classical
        rw [hρ, ← basis_apply, LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_single,
          smul_eq_mul, mul_one, Finsupp.single_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply, apply_ite ev₁, map_zero]
    refine le_antisymm (fun x hx => ?_) ?_
    · rw [← (basis q ω).linearCombination_repr x, Finsupp.linearCombination_apply]
      refine Submodule.sum_mem _ fun a _ => ?_
      obtain ⟨s, hs⟩ := (hev₁ ((basis q ω).repr x a)).mp (by
        rw [← hcoeff, (RingHom.mem_ker.mp hx)]
        rfl)
      refine Ideal.mem_span_singleton'.mpr ⟨s • basis q ω a, ?_⟩
      change _ = (basis q ω).repr x a • basis q ω a
      rw [hs, mul_smul, ← Algebra.commutes, ← Algebra.smul_def]
    · refine (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ?_)
      rw [Algebra.algebraMap_eq_smul_one, ← e_zero (q := q) (ω := ω), hρ, (hev₁ _).mpr dvd_rfl,
        AddMonoidAlgebra.single_zero]
  · refine (injective_iff_map_eq_zero Φ).mpr fun z hz => hJinj z ?_
    rw [← hMΦ, hz, map_zero]
    exact zero_mem _
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact hcentral z x
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hM, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact hmkL x
  · obtain ⟨c', z, hc', hz⟩ := hcomm x y
    rw [hMΦ, hMΦ, hc'] at h
    exact ⟨z, by rw [← hz, hinj h]⟩
  · obtain ⟨y, hy⟩ := mem_span_algebraMap.mp
      ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (h.trans (hΦ z)))
    obtain ⟨s, hs⟩ := sub_dvd_pow_sub_pow (q : R) ζ N
    rw [← sub_sub_cancel x (J z), hy, ht, ← hζ, hs, nsmul_eq_mul, mul_left_comm, mul_smul]
    exact sub_mem hx (mem_span_algebraMap.mpr ⟨_, rfl⟩)
  · intro c a
    exact (hΦ _).trans (congrArg _ (hJ a c))
  · intro a b c d
    obtain ⟨s, hs, hs'⟩ := hdiff (ω a b)
    refine bracket_eq _ (c := (ι c * ι d * s) • e q ω (N • (a + b))) ?_ (hmem a b c d s hs')
    exact (congrArg₂ (fun x y => x * y - y * x) (hMΦ _) (hMΦ _)).trans (hJJ a b c d s hs)

end Torus

/-- The quantum torus over `K[T;T⁻¹]` degenerates at `ζ` as in `exists_quantumTorus`, where a class
modulo `T ^ N - 1` is lifted by reducing the exponents of `T` modulo `N`. -/
theorem exists_quantumTorus_lift {K : Type*} [Field K] [CharZero K] {N : ℕ} (hN : N ≠ 0) {ζ : K}
    (hζ : ζ ^ N = 1) {E : Type*} [AddCommGroup E] (hE : Function.Injective fun a : E => N • a)
    {ω : E →+ E →+ ℤ} (hω : ∀ a b, ω b a = -ω a b) {q : K[T;T⁻¹]ˣ} (hq : (q : K[T;T⁻¹]) = T 1) :
    ∃ F : _root_.FlatDegenerationAt K[T;T⁻¹] (QuantumTorus K[T;T⁻¹] q ω) (AddMonoidAlgebra K E),
      F.q = T 1 ∧ F.N = N ∧ F.ζ = C ζ ∧ (∀ a, F.reduceOne (e q ω a) = .single a 1) ∧
      (∀ (c : K) (a : E), F.toQuotient (.single a c) =
        Ideal.Quotient.mk _ ((C c : K[T;T⁻¹]) • e q ω (N • a))) ∧
      (∀ (a b : E) (c d : K), F.bracket (.single a c) (.single b d) =
        .single (a + b) (2 * (ω a b : K) * (c * d))) ∧
      ∀ (c : K) (n : ℤ) (a : E),
        F.lift (Ideal.Quotient.mk _ ((C c * T n : K[T;T⁻¹]) • e q ω a)) =
          (C c * T (n % N) : K[T;T⁻¹]) • e q ω a := by
  obtain ⟨z, hz⟩ : ∃ z : Kˣ, (z : K) = ζ :=
    ⟨Units.mk0 ζ fun h => by rw [h, zero_pow hN] at hζ; exact zero_ne_one hζ, rfl⟩
  have hqN : (q : K[T;T⁻¹]) ^ N = T N := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, val_zpow hq]
  have hNK : IsUnit (N : K[T;T⁻¹]) := by
    have h := (IsUnit.mk0 (N : K) (Nat.cast_ne_zero.mpr hN)).map (C : K →+* K[T;T⁻¹])
    rwa [map_natCast] at h
  have hreg : (T N - 1 : K[T;T⁻¹]) ≠ 0 := by
    rw [← T_zero, sub_ne_zero]
    exact fun h => hN (Nat.cast_eq_zero.mp (AddMonoidAlgebra.single_left_injective one_ne_zero h))
  have hCζ (c : K) (hc : (q - C ζ : K[T;T⁻¹]) ∣ C c) : c = 0 := by
    obtain ⟨s, hs⟩ := hc
    have h := congrArg (eval₂ (RingHom.id K) z) hs
    rwa [map_mul, map_sub, hq, eval₂_T, eval₂_C, eval₂_C, zpow_one, hz, RingHom.id_apply,
      RingHom.id_apply, sub_self, zero_mul] at h
  obtain ⟨σ, hσt, hσ, hσC⟩ := exists_section (K := K) N
  obtain ⟨F, hFq, hFN, hFζ, hF₁, hFquot, hFbr, hFl⟩ := exists_of_section (q := q) (ζ := C ζ) hω
    (Nat.one_le_iff_ne_zero.mpr hN) hNK hE (C : K →+* K[T;T⁻¹]) σ
    (fun r hr => (mul_eq_zero.mp hr).resolve_left (hqN ▸ hreg)) (hqN ▸ hσt) (hqN ▸ hσ)
    (fun c => by simpa using hσC c 0)
    (by rw [← map_pow, hζ, map_one]) hCζ (eval₂ (RingHom.id K) 1) (fun c => eval₂_C _ _ c)
    (hq ▸ eval₂_one_eq_zero_iff)
  exact ⟨F, hFq.trans hq, hFN, hFζ, fun a => by rw [← one_smul K[T;T⁻¹] (e q ω a), hF₁, map_one],
    hFquot, hFbr, fun c n a => by rw [hFl, hσC]⟩

/-- The quantum torus over `K[T;T⁻¹]` degenerates at every `ζ ∈ K` with `ζ ^ N = 1`, with the group
algebra over `K` as commutative limit, and the Poisson bracket of two generators `a` and `b` of the
group algebra is `2 ω(a, b) (a + b)`. -/
theorem exists_quantumTorus {K : Type*} [Field K] [CharZero K] {N : ℕ} (hN : N ≠ 0) {ζ : K}
    (hζ : ζ ^ N = 1) {E : Type*} [AddCommGroup E] (hE : Function.Injective fun a : E => N • a)
    {ω : E →+ E →+ ℤ} (hω : ∀ a b, ω b a = -ω a b) {q : K[T;T⁻¹]ˣ} (hq : (q : K[T;T⁻¹]) = T 1) :
    ∃ F : _root_.FlatDegenerationAt K[T;T⁻¹] (QuantumTorus K[T;T⁻¹] q ω) (AddMonoidAlgebra K E),
      F.q = T 1 ∧ F.N = N ∧ F.ζ = C ζ ∧ (∀ a, F.reduceOne (e q ω a) = .single a 1) ∧
      (∀ (c : K) (a : E), F.toQuotient (.single a c) =
        Ideal.Quotient.mk _ ((C c : K[T;T⁻¹]) • e q ω (N • a))) ∧
      ∀ (a b : E) (c d : K), F.bracket (.single a c) (.single b d) =
        .single (a + b) (2 * (ω a b : K) * (c * d)) := by
  obtain ⟨F, h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := exists_quantumTorus_lift hN hζ hE hω hq
  exact ⟨F, h₁, h₂, h₃, h₄, h₅, h₆⟩

end ComplementaryLemmas.FlatDegeneration
