import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.Gluing
import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.Taylor
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# Horizontal sections along the graph of a point of the line

Let `X` be the affine line over an algebra `k` over `ℚ` and `Spec A` an affine scheme over `X` with
a flat connection.  A horizontal section over the formal completion of `X × Spec B` along the graph
of a point `b` of `X` with values in `B` is given by its value at the point: the Taylor series of a
value exists and is unique.

## Main results

* `ComplementaryLemmas.HorizontalSection.bijective_toFun_graph`
-/

universe u

open TensorProduct Polynomial

noncomputable section

namespace ComplementaryLemmas.HorizontalSection

variable {k : Type u} [CommRing k] {B : Type u} [CommRing B] [Algebra k B]

variable (k) in
/-- The function `X - b` on `X × Spec B`, for a point `b` of the line `X` with values in `B`. -/
def graphFun (b : B) : k[X] ⊗[k] B := X ⊗ₜ 1 - 1 ⊗ₜ b

/-- It is not a zero divisor. -/
theorem graphFun_mem_nonZeroDivisors (b : B) : graphFun k b ∈ nonZeroDivisors (k[X] ⊗[k] B) := by
  let e : k[X] ⊗[k] B ≃ₐ[k] B[X] :=
    (Algebra.TensorProduct.comm k k[X] B).trans (polyEquivTensor k B).symm
  have he : e (graphFun k b) = X - C b := by
    change (polyEquivTensor k B).symm (Algebra.TensorProduct.comm k k[X] B (X ⊗ₜ 1 - 1 ⊗ₜ b)) = _
    rw [map_sub, map_sub, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul,
      polyEquivTensor_symm_apply_tmul_eq_smul, polyEquivTensor_symm_apply_tmul_eq_smul]
    simp [smul_eq_C_mul]
  refine mem_nonZeroDivisors_of_injective e.injective ?_
  rw [he]
  exact (monic_X_sub_C b).mem_nonZeroDivisors

/-- Its derivative is `1`. -/
theorem derivative_graphFun (b : B) :
    ((derivative' : Derivation k k[X] k[X]) : k[X] →ₗ[k] k[X]).rTensor B (graphFun k b) = 1 := by
  simp [graphFun, Algebra.TensorProduct.one_def]

variable (k) in
/-- The value of a function on `X × Spec B` at the point `b`. -/
def evalPoint (b : B) : k[X] ⊗[k] B →ₐ[k] B :=
  Algebra.TensorProduct.productMap (aeval b) (AlgHom.id k B)

/-- A function differs from its value at `b` by a multiple of `X - b`. -/
theorem graphFun_dvd_sub (b : B) (y : k[X] ⊗[k] B) :
    graphFun k b ∣ y - (1 : k[X]) ⊗ₜ[k] evalPoint k b y := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  have h : Ideal.Quotient.mkₐ k (Ideal.span {graphFun k b}) =
      (Ideal.Quotient.mkₐ k (Ideal.span {graphFun k b})).comp
        (Algebra.TensorProduct.includeRight.comp (evalPoint k b)) := by
    refine Algebra.TensorProduct.ext (Polynomial.algHom_ext ?_) (AlgHom.ext fun c => ?_)
    · refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)
      simp [evalPoint, graphFun]
    · simp [evalPoint]
  exact AlgHom.congr_fun h y

/-- The functions that vanish at the point `b` are the multiples of `X - b`. -/
theorem ker_evalPoint (b : B) :
    RingHom.ker (evalPoint k b) = Ideal.span {graphFun k b} := by
  ext y
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  refine ⟨fun h => by simpa [h] using graphFun_dvd_sub b y, fun ⟨x, hx⟩ => ?_⟩
  rw [hx, map_mul, show evalPoint k b (graphFun k b) = 0 by simp [evalPoint, graphFun],
    zero_mul]

/-- Every function is the derivative of a multiple of `X - b`. -/
theorem exists_integral [Algebra ℚ k] (b : B) (f : k[X] ⊗[k] B) : ∃ F, graphFun k b ∣ F ∧
    ((derivative' : Derivation k k[X] k[X]) : k[X] →ₗ[k] k[X]).rTensor B F = f := by
  suffices ∃ F, ((derivative' : Derivation k k[X] k[X]) : k[X] →ₗ[k] k[X]).rTensor B F = f by
    obtain ⟨F, hF⟩ := this
    exact ⟨_, graphFun_dvd_sub b F, by rw [map_sub, hF]; simp⟩
  induction f with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨F, rfl⟩ := hf
    obtain ⟨G, rfl⟩ := hg
    exact ⟨F + G, map_add _ _ _⟩
  | tmul p c =>
    suffices ∃ q : k[X], derivative q = p by
      obtain ⟨q, rfl⟩ := this
      exact ⟨q ⊗ₜ c, by simp⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨P, rfl⟩ := hp
      obtain ⟨Q, rfl⟩ := hq
      exact ⟨P + Q, derivative_add⟩
    | monomial n a =>
      refine ⟨monomial (n + 1) (algebraMap ℚ k (n + 1 : ℚ)⁻¹ * a), ?_⟩
      rw [derivative_monomial]
      congr 1
      have h : algebraMap ℚ k (n + 1 : ℚ)⁻¹ * ((n + 1 : ℕ) : k) = 1 := by
        rw [← map_natCast (algebraMap ℚ k), ← map_mul, ← map_one (algebraMap ℚ k)]
        congr 1
        push_cast
        exact inv_mul_cancel₀ (by positivity)
      rw [mul_right_comm, h, one_mul]

variable {A : Type u} [CommRing A] [Algebra k[X] A] {nabla : Derivation k k[X] k[X] → A → A}
  {b : B} {I : Ideal (k[X] ⊗[k] B)}

variable (k B) in
/-- The derivative in the direction of the line, as a map of groups. -/
def lineDer : k[X] ⊗[k] B →+ k[X] ⊗[k] B :=
  (((derivative' : Derivation k k[X] k[X]) : k[X] →ₗ[k] k[X]).rTensor B).toAddMonoidHom

/-- It satisfies the rule of Leibniz. -/
theorem lineDer_mul (x y : k[X] ⊗[k] B) :
    lineDer k B (x * y) = x * lineDer k B y + y * lineDer k B x :=
  HorizontalFamily.rTensor_mul derivative' x y

variable (k) in
/-- Positive integers are units in algebras over `ℚ`. -/
theorem isUnit_natCast [Algebra ℚ k] (S : Type*) [CommRing S] [Algebra k S] (n : ℕ) :
    IsUnit ((n + 1 : ℕ) : S) := by
  have h : IsUnit ((n + 1 : ℕ) : ℚ) := IsUnit.mk0 _ (Nat.cast_ne_zero.2 n.succ_ne_zero)
  simpa using (h.map (algebraMap ℚ k)).map (algebraMap k S)

/-- A function that vanishes at `b`, and whose derivative vanishes to the order `n`, vanishes to the
order `n + 1`. -/
theorem graphFun_pow_dvd [Algebra ℚ k] {b : B} {e : k[X] ⊗[k] B} {n : ℕ} (he : graphFun k b ∣ e)
    (h : graphFun k b ^ n ∣ lineDer k B e) : graphFun k b ^ (n + 1) ∣ e :=
  HorizontalFamily.pow_dvd_of_dvd (isUnit_natCast k (k[X] ⊗[k] B)) (d := lineDer k B) lineDer_mul
    (t := graphFun k b) (graphFun_mem_nonZeroDivisors b) (derivative_graphFun b) he h

/-- **Uniqueness of Taylor series**: a horizontal section along the graph of a point is determined
by its value at the point. -/
theorem injective_toFun_graph [Algebra ℚ k] (h : I ≤ (Ideal.span {graphFun k b}).radical)
    (h' : graphFun k b ∈ I.radical) : Function.Injective fun s : HorizontalSection nabla B I =>
      s.toFun (Ideal.span {graphFun k b}) h := by
  intro s s' hs
  have key (n : ℕ) {J : Ideal (k[X] ⊗[k] B)} (hJ : I ≤ J.radical) (hn : graphFun k b ^ (n + 1) ∈ J)
      (a : A) : s.toFun J hJ a = s'.toFun J hJ a := by
    induction n generalizing J a with
    | zero =>
      have hle : Ideal.span {graphFun k b} ≤ J :=
        (Ideal.span_singleton_le_iff_mem _).2 (by simpa using hn)
      rw [← s.compatible h hJ hle, ← s'.compatible h hJ hle]
      exact congrArg (fun f => Ideal.Quotient.factor hle (f a)) hs
    | succ n ih =>
      let K : Ideal (k[X] ⊗[k] B) := Ideal.span {graphFun k b ^ (n + 1)}
      have hK : I ≤ K.radical := by
        change I ≤ (Ideal.span {graphFun k b ^ (n + 1)}).radical
        rwa [← Ideal.span_singleton_pow, Ideal.radical_pow _ n.succ_ne_zero]
      have hK₂ : I ≤ (K ^ 2).radical := by rwa [Ideal.radical_pow _ two_ne_zero]
      obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (s.toFun _ hK₂ a)
      obtain ⟨f', hf'⟩ := Ideal.Quotient.mk_surjective (s'.toFun _ hK₂ a)
      have hle : K ^ 2 ≤ J := by
        rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, ← pow_mul]
        exact J.mem_of_dvd (pow_dvd_pow _ (by omega)) hn
      have hle' : K ^ 2 ≤ Ideal.span {graphFun k b} := by
        rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, ← pow_mul,
          Ideal.mem_span_singleton]
        exact dvd_pow_self _ (by omega)
      rw [s.toFun_eq_mk hK₂ hJ hle hf.symm, s'.toFun_eq_mk hK₂ hJ hle hf'.symm, Ideal.Quotient.eq]
      refine J.mem_of_dvd (graphFun_pow_dvd ?_ ?_) hn
      · have e := congrArg (fun f => f a) hs
        dsimp only at e
        rw [s.toFun_eq_mk hK₂ h hle' hf.symm, s'.toFun_eq_mk hK₂ h hle' hf'.symm] at e
        exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)
      · have e := ih hK (Ideal.mem_span_singleton_self _) (nabla derivative' a)
        rw [s.horizontal _ hK hK₂ a f hf.symm, s'.horizontal _ hK hK₂ a f' hf'.symm] at e
        rw [map_sub]
        exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)
  refine HorizontalSection.ext (funext₂ fun J hJ => AlgHom.ext fun a => ?_)
  obtain ⟨n, hn⟩ := (Ideal.radical_mono hJ).trans (Ideal.radical_idem J).le h'
  exact key n hJ (J.mem_of_dvd (pow_dvd_pow _ n.le_succ) hn) a

/-- A vector field on the line is a multiple of the derivative. -/
theorem rTensor_eq_mul (θ : Derivation k k[X] k[X]) (f : k[X] ⊗[k] B) :
    (θ : k[X] →ₗ[k] k[X]).rTensor B f = algebraMap k[X] _ (θ X) * lineDer k B f := by
  have hθ (r : k[X]) : θ r = θ X * derivative r := by
    have h : θ = mkDerivation k (θ X) := derivation_ext (by simp)
    rw [h, mkDerivation_apply, mkDerivation_X, smul_eq_mul, mul_comm]
  induction f with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, map_add, mul_add]
  | tmul r c =>
    change θ r ⊗ₜ c = (θ X ⊗ₜ 1) * (derivative r ⊗ₜ c)
    rw [hθ, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- **Existence of Taylor series**: every value at a point of the line belongs to a horizontal
section along the graph of the point. -/
theorem surjective_toFun_graph [Algebra ℚ k] (h : I ≤ (Ideal.span {graphFun k b}).radical)
    (h' : graphFun k b ∈ I.radical)
    (hadd : ∀ a a', nabla derivative' (a + a') = nabla derivative' a + nabla derivative' a')
    (hmul : ∀ a a', nabla derivative' (a * a') =
      a * nabla derivative' a' + a' * nabla derivative' a)
    (halg : ∀ r, nabla derivative' (algebraMap k[X] A r) = algebraMap k[X] A (derivative r))
    (hsmul : ∀ θ a, nabla θ a = θ X • nabla derivative' a) :
    Function.Surjective fun s : HorizontalSection nabla B I =>
      s.toFun (Ideal.span {graphFun k b}) h := by
  intro s₀
  let D : A →+ A := AddMonoidHom.mk' (nabla derivative') hadd
  let σ : A →+* k[X] ⊗[k] B := (Algebra.TensorProduct.includeRight.toRingHom.comp
    (Ideal.Quotient.lift (Ideal.span {graphFun k b}) (evalPoint k b).toRingHom fun y hy => by
      rw [← ker_evalPoint] at hy; exact hy)).comp s₀.toRingHom
  have hσ₀ (a : A) : lineDer k B (σ a) = 0 := by
    change (LinearMap.rTensor B _) ((1 : k[X]) ⊗ₜ[k] _) = 0
    simp
  have hσs (a : A) : Ideal.Quotient.mk (Ideal.span {graphFun k b}) (σ a) = s₀ a := by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (s₀ a)
    have e : σ a = 1 ⊗ₜ evalPoint k b y := congrArg (fun z => (1 : k[X]) ⊗ₜ[k] z)
      ((congrArg (Ideal.Quotient.lift _ _ _) hy.symm).trans (Ideal.Quotient.lift_mk _ _ _))
    rw [e, ← hy]
    exact (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (graphFun_dvd_sub b y))).symm
  choose F hF hF' using exists_integral (k := k) b
  let P : ℕ → A → k[X] ⊗[k] B := fun n => n.rec (fun _ => 0) fun _ P a => σ a + F (P (D a))
  have hP (n : ℕ) (a : A) : lineDer k B (P (n + 1) a) = P n (D a) := by
    change lineDer k B (σ a + F (P n (D a))) = _
    rw [map_add, hσ₀, zero_add]
    exact hF' _
  have hσ (n : ℕ) (a : A) : graphFun k b ∣ P (n + 1) a - σ a := by
    change graphFun k b ∣ σ a + F (P n (D a)) - σ a
    rw [add_sub_cancel_left]
    exact hF _
  have hu := isUnit_natCast k (k[X] ⊗[k] B)
  have ht := graphFun_mem_nonZeroDivisors (k := k) b
  have hd := derivative_graphFun (k := k) b
  have hle {n m : ℕ} (h : n ≤ m) (a : A) : graphFun k b ^ n ∣ P m a - P n a :=
    HorizontalFamily.taylor_le hu lineDer_mul ht hd hP hσ h a
  have hPadd (n : ℕ) (a a' : A) : graphFun k b ^ n ∣ P n (a + a') - (P n a + P n a') :=
    HorizontalFamily.taylor_add hu lineDer_mul ht hd hP hσ n a a'
  have hPmul (n : ℕ) (a a' : A) : graphFun k b ^ n ∣ P n (a * a') - P n a * P n a' :=
    HorizontalFamily.taylor_mul hu lineDer_mul ht hd hmul hP hσ n a a'
  have hPalg (n : ℕ) (r : k[X]) : graphFun k b ^ n ∣
      P n (algebraMap k[X] A r) - algebraMap k[X] (k[X] ⊗[k] B) r :=
    HorizontalFamily.taylor_map hu lineDer_mul ht hd hP hσ (ρ := algebraMap k[X] (k[X] ⊗[k] B))
      halg (fun r => LinearMap.rTensor_tmul _ _ _ _) (fun r => Ideal.mem_span_singleton.1
        (Ideal.Quotient.eq.1 ((hσs _).trans (s₀.commutes r)))) n r
  have hN (J : Ideal (k[X] ⊗[k] B)) (hJ : I ≤ J.radical) : ∃ n, graphFun k b ^ n ∈ J :=
    (Ideal.radical_mono hJ).trans (Ideal.radical_idem J).le h'
  choose N hN using hN
  have hmk {J : Ideal (k[X] ⊗[k] B)} {n m : ℕ} (hn : graphFun k b ^ n ∈ J)
      (hm : graphFun k b ^ m ∈ J) (a : A) :
      Ideal.Quotient.mk J (P n a) = Ideal.Quotient.mk J (P m a) := by
    rcases le_total n m with h | h
    · exact (Ideal.Quotient.eq.2 (J.mem_of_dvd (hle h a) hn)).symm
    · exact Ideal.Quotient.eq.2 (J.mem_of_dvd (hle h a) hm)
  let T (J : Ideal (k[X] ⊗[k] B)) (hJ : I ≤ J.radical) : A →ₐ[k[X]] (k[X] ⊗[k] B) ⧸ J :=
    have hc (r : k[X]) : Ideal.Quotient.mk J (P (N J hJ) (algebraMap k[X] A r)) =
      algebraMap k[X] _ r := Ideal.Quotient.eq.2 (J.mem_of_dvd (hPalg _ r) (hN J hJ))
    { toFun := fun a => Ideal.Quotient.mk J (P (N J hJ) a)
      map_one' := by simpa using hc 1
      map_mul' := fun a a' => by
        rw [← map_mul]
        exact Ideal.Quotient.eq.2 (J.mem_of_dvd (hPmul _ a a') (hN J hJ))
      map_zero' := by simpa using hc 0
      map_add' := fun a a' => by
        rw [← map_add]
        exact Ideal.Quotient.eq.2 (J.mem_of_dvd (hPadd _ a a') (hN J hJ))
      commutes' := hc }
  have hT {J : Ideal (k[X] ⊗[k] B)} (hJ : I ≤ J.radical) {n : ℕ} (hn : graphFun k b ^ n ∈ J)
      (a : A) : T J hJ a = Ideal.Quotient.mk J (P n a) := hmk (hN J hJ) hn a
  refine ⟨⟨T, fun {J J'} hJ hJ' h a => ?_, fun θ J hJ hJ' a f hf => ?_⟩, AlgHom.ext fun a => ?_⟩
  · rw [hT hJ' (h (hN J hJ))]
    rfl
  · have hM := Ideal.pow_le_self two_ne_zero (hN _ hJ')
    rw [hT hJ' ((J ^ 2).mem_of_dvd (pow_dvd_pow _ (Nat.le_succ _)) (hN _ hJ'))] at hf
    have hf' := HorizontalFamily.rTensor_mem derivative' (Ideal.Quotient.eq.1 hf)
    rw [map_sub] at hf'
    rw [hsmul, map_smul, hT hJ hM, rTensor_eq_mul, map_mul]
    refine (Algebra.smul_def (A := (k[X] ⊗[k] B) ⧸ J) (θ X) _).trans
      (congrArg (algebraMap k[X] ((k[X] ⊗[k] B) ⧸ J) (θ X) * ·) (Ideal.Quotient.eq.2 ?_))
    exact (congrArg (· - lineDer k B f ∈ J) (hP _ a)).mp hf'
  · change T _ h a = s₀ a
    rw [hT h (n := 0 + 1) (by simp), ← hσs,
      Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact hσ 0 a

/-- **The horizontal sections along the graph of a point** of the line are the values at the point:
restricted to the line, the space of horizontal sections is the scheme itself. -/
theorem bijective_toFun_graph [Algebra ℚ k] (h : I ≤ (Ideal.span {graphFun k b}).radical)
    (h' : graphFun k b ∈ I.radical)
    (hadd : ∀ a a', nabla derivative' (a + a') = nabla derivative' a + nabla derivative' a')
    (hmul : ∀ a a', nabla derivative' (a * a') =
      a * nabla derivative' a' + a' * nabla derivative' a)
    (halg : ∀ r, nabla derivative' (algebraMap k[X] A r) = algebraMap k[X] A (derivative r))
    (hsmul : ∀ θ a, nabla θ a = θ X • nabla derivative' a) :
    Function.Bijective fun s : HorizontalSection nabla B I =>
      s.toFun (Ideal.span {graphFun k b}) h :=
  ⟨injective_toFun_graph h h', surjective_toFun_graph h h' hadd hmul halg hsmul⟩

end ComplementaryLemmas.HorizontalSection
