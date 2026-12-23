import Canon.RepresentationTheory.GeometricLanglands.Oper.SturmLiouville

/-! Conjugation of operators of order at most 2 by square roots, and line bundles with trivial
square. -/

open scoped TensorProduct

namespace ComplementaryLemmas.SturmLiouville

section Operator

variable {R A G : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup G] [Module R G]

variable (R) in
/-- The map `f` between `R`-modules has vanishing third commutators with the elements of `R`: an
additive such map is a differential operator of order at most 2. -/
def IsOrderTwo (f : A → G) : Prop :=
  ∀ (r s t : R) (a : A), f ((r * s * t) • a) = r • f ((s * t) • a) + s • f ((r * t) • a) +
    t • f ((r * s) • a) - (r * s) • f (t • a) - (r * t) • f (s • a) - (s * t) • f (r • a) +
    (r * s * t) • f a

variable [Invertible (2 : R)]

/-- Conjugation by `√u` and then by `√v` is conjugation by `√(uv)`. -/
theorem IsOrderTwo.sqrtConjugate_sqrtConjugate {f : A → G} (hf : IsOrderTwo R f) (u v : R) :
    sqrtConjugate v (sqrtConjugate u f) = sqrtConjugate (u * v) f := by
  funext a
  let T (w : R) (g : A → G) (x : A) : G := (3 * w ^ 2) • g x + (6 * w) • g (w • x) - g (w ^ 2 • x)
  have key : T v (T u f) a = (8 : R) • T (u * v) f a := by
    have h1 := hf u u v a
    have h2 := hf v v u a
    have h3 := hf u u (v * v) a
    have e1 : v * u = u * v := mul_comm _ _
    have e2 : u ^ 2 * v = u * u * v := by ring
    have e3 : u * v ^ 2 = v * v * u := by ring
    have e4 : u ^ 2 * v ^ 2 = u * u * (v * v) := by ring
    have e5 : (u * v) ^ 2 = u * u * (v * v) := by ring
    have e6 : u * (v * v) = v * v * u := by ring
    rw [e6, h2] at h3
    simp only [T, smul_smul]
    rw [e2, e3, e4, e5, h1, h2, h3]
    simp only [e1, sq]
    module
  have e : (⅟2 ^ 3 * ⅟2 ^ 3 * 8 : R) = ⅟2 ^ 3 := by
    calc (⅟2 ^ 3 * ⅟2 ^ 3 * 8 : R) = ⅟2 ^ 3 * (⅟2 * 2) ^ 3 := by ring
      _ = ⅟2 ^ 3 := by rw [invOf_mul_self, one_pow, mul_one]
  calc sqrtConjugate v (sqrtConjugate u f) a = (⅟2 ^ 3 * ⅟2 ^ 3 : R) • T v (T u f) a := by
        simp only [sqrtConjugate, T]; module
    _ = sqrtConjugate (u * v) f a := by rw [key, smul_smul, e]; rfl

/-- Conjugation by the square root of `r²` is conjugation by `r`. -/
theorem IsOrderTwo.sqrtConjugate_sq {f : A → G} (hf : IsOrderTwo R f) (r : R) (a : A) :
    sqrtConjugate (r ^ 2) f a = r ^ 3 • f (r • a) := by
  have h1 := hf r r (r ^ 2) a
  have h2 := hf r r r a
  have e1 : (r ^ 2) ^ 2 = r * r * r ^ 2 := by ring
  have e2 : r * r ^ 2 = r * r * r := by ring
  have e3 : r * r = r ^ 2 := by ring
  have e4 : (⅟2 ^ 3 * (8 * r ^ 3) : R) = r ^ 3 := by
    calc (⅟2 ^ 3 * (8 * r ^ 3) : R) = (⅟2 * 2) ^ 3 * r ^ 3 := by ring
      _ = r ^ 3 := by rw [invOf_mul_self, one_pow, one_mul]
  rw [e2, h2] at h1
  rw [← e4, mul_smul, sqrtConjugate]
  congr 1
  rw [e1, h1, e3]
  module

/-- The conjugate by a square root is again of order at most 2. -/
theorem IsOrderTwo.sqrtConjugate {f : A → G} (hf : IsOrderTwo R f) (u : R) :
    IsOrderTwo R (sqrtConjugate u f) := by
  intro r s t a
  have h0 := hf r s t a
  have h1 := hf r s t (u • a)
  have h2 := hf r s t (u ^ 2 • a)
  simp only [ComplementaryLemmas.sqrtConjugate]
  have e (x : R) (n : ℕ) : u ^ n • x • a = x • u ^ n • a := smul_comm _ _ _
  have e' (x : R) : u • x • a = x • u • a := smul_comm _ _ _
  simp only [e, e', h0, h1, h2]
  module

omit [Invertible (2 : R)] in
/-- If `u^k f` vanishes on the multiples of `u`, then `u^(k + 3) f = 0`. -/
theorem IsOrderTwo.pow_smul_eq_zero {f : A → G} (hf : IsOrderTwo R f) {u : R} {k : ℕ}
    (h : ∀ a, u ^ k • f (u • a) = 0) (a : A) : u ^ (k + 3) • f a = 0 := by
  have h1 := congrArg (u ^ k • ·) (hf u u u a)
  have e2 : (u * u) • a = u • u • a := mul_smul _ _ _
  have e3 : (u * u * u) • a = u • u • u • a := by rw [mul_smul, mul_smul]
  simp only [e2, e3, smul_add, smul_sub, smul_comm (u ^ k), h, smul_zero] at h1
  rw [pow_add, mul_comm, mul_smul]
  simpa [pow_succ] using h1.symm

end Operator

section LineBundle

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (q : M ⊗[R] M ≃ₗ[R] R)

include q in
/-- In a line bundle with trivial square `q`, `q(m ⊗ n) p = q(m ⊗ p) n`. -/
theorem square_smul_comm (m n p : M) : q (m ⊗ₜ n) • p = q (m ⊗ₜ p) • n := by
  have : Module.Invertible R M := .left q
  let f : M ⊗[R] M →ₗ[R] M := TensorProduct.lift
    (LinearMap.lsmul R M ∘ₗ q.toLinearMap ∘ₗ TensorProduct.mk R M M m)
  have hf (x y : M) : f (x ⊗ₜ y) = q (m ⊗ₜ x) • y := rfl
  rw [← hf, ← hf, Module.Invertible.tmul_comm]

/-- The pairing `q` is symmetric. -/
theorem square_comm (m n : M) : q (m ⊗ₜ n) = q (n ⊗ₜ m) := by
  have : Module.Invertible R M := .left q
  rw [Module.Invertible.tmul_comm]

/-- `q(m ⊗ n)² = q(m ⊗ m) q(n ⊗ n)`. -/
theorem square_sq (m n : M) : q (m ⊗ₜ n) ^ 2 = q (m ⊗ₜ m) * q (n ⊗ₜ n) := by
  calc q (m ⊗ₜ n) ^ 2 = q (n ⊗ₜ (q (m ⊗ₜ n) • m)) := by
        rw [TensorProduct.tmul_smul, map_smul, smul_eq_mul, square_comm q n m, sq]
    _ = q (m ⊗ₜ m) * q (n ⊗ₜ n) := by
        rw [square_smul_comm q m n m, TensorProduct.tmul_smul, map_smul, smul_eq_mul]

/-- The squares of the sections generate the unit ideal. -/
theorem span_square [Invertible (2 : R)] : Ideal.span (Set.range fun m => q (m ⊗ₜ m)) = ⊤ := by
  set I := Ideal.span (Set.range fun m => q (m ⊗ₜ m))
  have hI (m : M) : q (m ⊗ₜ m) ∈ I := Ideal.subset_span ⟨m, rfl⟩
  have h (z : M ⊗[R] M) : q z ∈ I := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact I.zero_mem
    | add z z' h h' => rw [map_add]; exact I.add_mem h h'
    | tmul m n =>
      have e : q (m ⊗ₜ n) = ⅟2 * (q ((m + n) ⊗ₜ (m + n)) - q (m ⊗ₜ m) - q (n ⊗ₜ n)) := by
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
        rw [square_comm q n m]
        calc q (m ⊗ₜ n) = ⅟2 * 2 * q (m ⊗ₜ n) := by rw [invOf_mul_self, one_mul]
          _ = _ := by ring
      rw [e]
      exact I.mul_mem_left _ (I.sub_mem (I.sub_mem (hI _) (hI _)) (hI _))
  rw [Ideal.eq_top_iff_one, ← q.apply_symm_apply 1]
  exact h _

/-- An element killed by a fixed power of the square of every section is zero. -/
theorem eq_zero_of_square_pow_smul [Invertible (2 : R)] {G : Type*} [AddCommGroup G] [Module R G]
    {x : G} (N : ℕ) (h : ∀ m, q (m ⊗ₜ m) ^ N • x = 0) : x = 0 := by
  refine (Submodule.mem_bot R).1
    (Submodule.mem_of_span_eq_top_of_smul_pow_mem ⊥ _ (span_square q) x ?_)
  rintro ⟨_, m, rfl⟩
  exact ⟨N, (Submodule.mem_bot R).2 (h m)⟩

variable {A A' H : Type*} [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup H] [Module R H] (φ : A ⊗[R] M ≃ₗ[R] A')

/-- Tensoring twice with `M`: the isomorphism `A' ⊗ M ≅ A` for `A' ≅ A ⊗ M`. -/
noncomputable def untwist : A' ⊗[R] M ≃ₗ[R] A :=
  TensorProduct.congr φ.symm (.refl R M) ≪≫ₗ TensorProduct.assoc R A M M ≪≫ₗ
    TensorProduct.congr (.refl R A) q ≪≫ₗ TensorProduct.rid R A

theorem untwist_apply (a : A) (m n : M) : untwist q φ (φ (a ⊗ₜ m) ⊗ₜ n) = q (m ⊗ₜ n) • a := by
  simp [untwist]

theorem twist_untwist (a : A') (m : M) : φ (untwist q φ (a ⊗ₜ m) ⊗ₜ m) = q (m ⊗ₜ m) • a := by
  obtain ⟨z, rfl⟩ := φ.surjective a
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' h h' => simp only [map_add, TensorProduct.add_tmul, smul_add, h, h']
  | tmul a n =>
    rw [untwist_apply, TensorProduct.smul_tmul, square_comm q n m, square_smul_comm q m n m,
      TensorProduct.tmul_smul, map_smul]

/-- If `β'` is the twist of `β` by `(M, q)`, then `β` is the twist of `β'`. -/
theorem twist_symm [Invertible (2 : R)] {β : A → A →ₗ[R] H} {β' : A' → A' →ₗ[R] H}
    (hβ : IsOrderTwo R β) (hβ' : IsOrderTwo R β')
    (h : ∀ (m : M) (a b : A), q (m ⊗ₜ m) • β' (φ (a ⊗ₜ m)) (φ (b ⊗ₜ m)) =
      sqrtConjugate (q (m ⊗ₜ m)) β a b) (n : M) (a' b' : A') :
    q (n ⊗ₜ n) • β (untwist q φ (a' ⊗ₜ n)) (untwist q φ (b' ⊗ₜ n)) =
      sqrtConjugate (q (n ⊗ₜ n)) β' a' b' := by
  set v := q (n ⊗ₜ n) with hv
  let U : A' →ₗ[R] A := (untwist q φ).toLinearMap ∘ₗ (TensorProduct.mk R A' M).flip n
  let F (a : A') : A' →ₗ[R] H := v • (β (U a) ∘ₗ U) - sqrtConjugate v β' a
  have hF : IsOrderTwo R F := by
    intro r s t a
    have h1 := hβ'.sqrtConjugate v r s t a
    have h2 := hβ r s t (U a)
    simp only [F, h1, map_smul, h2]
    ext b
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    module
  have hpure (m : M) (a b : A) : q (m ⊗ₜ m) • F (φ (a ⊗ₜ m)) (φ (b ⊗ₜ m)) = 0 := by
    set u := q (m ⊗ₜ m) with hu
    set w := q (m ⊗ₜ n) with hw
    have hw2 : w ^ 2 = u * v := square_sq q m n
    have hU (x : A) : U (φ (x ⊗ₜ m)) = w • x := untwist_apply q φ x m n
    have h1 : u • sqrtConjugate v β' (φ (a ⊗ₜ m)) (φ (b ⊗ₜ m)) =
        sqrtConjugate v (sqrtConjugate u β) a b := by
      have e (r : R) : r • φ (a ⊗ₜ m) = φ ((r • a) ⊗ₜ m) := by
        rw [← TensorProduct.smul_tmul', map_smul]
      have hm (x : A) : sqrtConjugate u β x b = u • β' (φ (x ⊗ₜ m)) (φ (b ⊗ₜ m)) := (h m x b).symm
      rw [sqrtConjugate.eq_def v β', sqrtConjugate.eq_def v (sqrtConjugate u β)]
      simp only [e, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, hm]
      module
    have h2 : sqrtConjugate v (sqrtConjugate u β) a = w ^ 3 • β (w • a) := by
      rw [hβ.sqrtConjugate_sqrtConjugate, ← hw2, hβ.sqrtConjugate_sq]
    change u • (v • β (U (φ (a ⊗ₜ m))) (U (φ (b ⊗ₜ m))) -
      sqrtConjugate v β' (φ (a ⊗ₜ m)) (φ (b ⊗ₜ m))) = 0
    rw [smul_sub, h1, h2, hU, hU, map_smul, smul_smul, smul_smul, ← hw2, LinearMap.smul_apply,
      ← pow_succ, sub_self]
  have hzero : F a' = 0 := by
    refine eq_zero_of_square_pow_smul q 5 fun m => hF.pow_smul_eq_zero (k := 2) (fun a => ?_) a'
    ext b
    have := hpure m (untwist q φ (a ⊗ₜ m)) (untwist q φ (b ⊗ₜ m))
    rw [twist_untwist, twist_untwist, map_smul, smul_smul, ← sq] at this
    exact this
  exact sub_eq_zero.1 (LinearMap.congr_fun hzero b')

variable {N A'' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup A''] [Module R A'']
  (r : N ⊗[R] N ≃ₗ[R] R) (ψ : A' ⊗[R] N ≃ₗ[R] A'')

/-- The trivial square of `M ⊗ N`. -/
noncomputable def tensorSquare : (M ⊗[R] N) ⊗[R] (M ⊗[R] N) ≃ₗ[R] R :=
  TensorProduct.tensorTensorTensorComm R M N M N ≪≫ₗ TensorProduct.congr q r ≪≫ₗ
    TensorProduct.lid R R

theorem tensorSquare_apply (m m' : M) (n n' : N) :
    tensorSquare q r ((m ⊗ₜ n) ⊗ₜ (m' ⊗ₜ n')) = q (m ⊗ₜ m') * r (n ⊗ₜ n') := by
  simp [tensorSquare]

/-- Tensoring with `M` and then with `N`. -/
noncomputable def twistTwist : A ⊗[R] (M ⊗[R] N) ≃ₗ[R] A'' :=
  (TensorProduct.assoc R A M N).symm ≪≫ₗ TensorProduct.congr φ (.refl R N) ≪≫ₗ ψ

theorem twistTwist_apply (a : A) (m : M) (n : N) :
    twistTwist φ ψ (a ⊗ₜ (m ⊗ₜ n)) = ψ (φ (a ⊗ₜ m) ⊗ₜ n) := by
  simp [twistTwist]

/-- The twist by `(N, r)` of the twist by `(M, q)` is the twist by `M ⊗ N`. -/
theorem twist_trans [Invertible (2 : R)] {β : A → A →ₗ[R] H} {β' : A' → A' →ₗ[R] H}
    {β'' : A'' → A'' →ₗ[R] H} (hβ : IsOrderTwo R β) (hβ'' : IsOrderTwo R β'')
    (h : ∀ (m : M) (a b : A), q (m ⊗ₜ m) • β' (φ (a ⊗ₜ m)) (φ (b ⊗ₜ m)) =
      sqrtConjugate (q (m ⊗ₜ m)) β a b)
    (h' : ∀ (n : N) (a b : A'), r (n ⊗ₜ n) • β'' (ψ (a ⊗ₜ n)) (ψ (b ⊗ₜ n)) =
      sqrtConjugate (r (n ⊗ₜ n)) β' a b) (x : M ⊗[R] N) (a b : A) :
    tensorSquare q r (x ⊗ₜ x) • β'' (twistTwist φ ψ (a ⊗ₜ x)) (twistTwist φ ψ (b ⊗ₜ x)) =
      sqrtConjugate (tensorSquare q r (x ⊗ₜ x)) β a b := by
  set Q := tensorSquare q r with hQ
  set χ := twistTwist φ ψ with hχ
  -- the case of a pure tensor
  have hpure (m : M) (n : N) (a b : A) :
      Q ((m ⊗ₜ n) ⊗ₜ (m ⊗ₜ n)) • β'' (χ (a ⊗ₜ (m ⊗ₜ n))) (χ (b ⊗ₜ (m ⊗ₜ n))) =
        sqrtConjugate (Q ((m ⊗ₜ n) ⊗ₜ (m ⊗ₜ n))) β a b := by
    rw [hQ, hχ, tensorSquare_apply, twistTwist_apply, twistTwist_apply, mul_smul, h' n,
      ← hβ.sqrtConjugate_sqrtConjugate]
    have e (s : R) : s • φ (a ⊗ₜ m) = φ ((s • a) ⊗ₜ m) := by
      rw [← TensorProduct.smul_tmul', map_smul]
    have hm (x : A) : sqrtConjugate (q (m ⊗ₜ m)) β x b =
      q (m ⊗ₜ m) • β' (φ (x ⊗ₜ m)) (φ (b ⊗ₜ m)) := (h m x b).symm
    rw [sqrtConjugate.eq_def _ β', sqrtConjugate.eq_def _ (sqrtConjugate _ β)]
    simp only [e, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, hm]
    module
  -- multiples
  have hmul (y : M ⊗[R] N) (s : R) (hy : ∀ a b, Q (y ⊗ₜ y) • β'' (χ (a ⊗ₜ y)) (χ (b ⊗ₜ y)) =
      sqrtConjugate (Q (y ⊗ₜ y)) β a b) (a b : A) :
      Q ((s • y) ⊗ₜ (s • y)) • β'' (χ (a ⊗ₜ (s • y))) (χ (b ⊗ₜ (s • y))) =
        sqrtConjugate (Q ((s • y) ⊗ₜ (s • y))) β a b := by
    have e1 : Q ((s • y) ⊗ₜ (s • y)) = Q (y ⊗ₜ y) * s ^ 2 := by
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, map_smul, smul_eq_mul]
      ring
    have e2 (c : A) : χ (c ⊗ₜ (s • y)) = χ ((s • c) ⊗ₜ y) := by rw [TensorProduct.smul_tmul]
    rw [e1, ← hβ.sqrtConjugate_sqrtConjugate, (hβ.sqrtConjugate _).sqrtConjugate_sq,
      LinearMap.smul_apply, ← hy, e2, e2, ← TensorProduct.smul_tmul' s b, map_smul, map_smul]
    module
  let F (a : A) : A →ₗ[R] H := Q (x ⊗ₜ x) • (β'' (χ (a ⊗ₜ x)) ∘ₗ χ.toLinearMap ∘ₗ
    (TensorProduct.mk R A (M ⊗[R] N)).flip x) - sqrtConjugate (Q (x ⊗ₜ x)) β a
  have hF : IsOrderTwo R F := by
    intro r s t a
    have h1 := hβ.sqrtConjugate (Q (x ⊗ₜ x)) r s t a
    have h2 := hβ'' r s t (χ (a ⊗ₜ x))
    have e (s : R) : χ ((s • a) ⊗ₜ x) = s • χ (a ⊗ₜ x) := by
      rw [← TensorProduct.smul_tmul', map_smul]
    simp only [F, h1, e, h2]
    ext b
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    module
  have hzero : F a = 0 := by
    refine eq_zero_of_square_pow_smul q 6 fun m => eq_zero_of_square_pow_smul r 6 fun n => ?_
    rw [smul_smul, ← mul_pow, mul_comm, ← tensorSquare_apply]
    refine hF.pow_smul_eq_zero (k := 3) (fun a => ?_) a
    ext b
    set y := m ⊗ₜ[R] n
    set p := tensorSquare q r (y ⊗ₜ y) with hp
    have hpx : p • x = Q (y ⊗ₜ x) • y := square_smul_comm Q y y x
    have h1 := hmul y (Q (y ⊗ₜ x)) (hpure m n) a b
    have e1 : Q ((p • x) ⊗ₜ (p • x)) = Q (x ⊗ₜ x) * p ^ 2 := by
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, map_smul, smul_eq_mul]
      ring
    have e2 (c : A) : χ (c ⊗ₜ (p • x)) = χ ((p • c) ⊗ₜ x) := by rw [TensorProduct.smul_tmul]
    rw [← hpx, e1, ← hβ.sqrtConjugate_sqrtConjugate, (hβ.sqrtConjugate _).sqrtConjugate_sq,
      LinearMap.smul_apply, e2, e2, ← TensorProduct.smul_tmul' p b, map_smul, map_smul] at h1
    change p ^ 3 • (Q (x ⊗ₜ x) • β'' (χ ((p • a) ⊗ₜ x)) (χ (b ⊗ₜ x)) -
      sqrtConjugate (Q (x ⊗ₜ x)) β (p • a) b) = 0
    rw [smul_sub, ← h1, sub_eq_zero]
    module
  exact sub_eq_zero.1 (LinearMap.congr_fun hzero b)

end LineBundle

end ComplementaryLemmas.SturmLiouville
