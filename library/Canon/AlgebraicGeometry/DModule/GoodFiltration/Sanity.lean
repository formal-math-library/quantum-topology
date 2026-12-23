import Canon.AlgebraicGeometry.DModule.GoodFiltration
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Derivation.Lie

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [CommRing k] (X : Scheme.{u}) (ι : k →+* Γ(X, ⊤))

/-- `O_X ⊆ D_X(0)`: multiplication by a section of `O_X` is a section of `D_X` of order `≤ 0`.
Catalogue: rt-con-sheaf-differential-operators. -/
theorem toDiffOpPresheaf_mem_diffOpFamiliesOrderLE_zero (U : X.Opens) (s : Γ(X, U)) :
    ((toDiffOpPresheaf X ι).app (op U)).hom s ∈ diffOpFamiliesOrderLE X ι U 0 := by
  intro W
  let := sectionsAlgebra X ι W.1.1
  refine ⟨LinearMap.mulLeft k ((X.presheaf.map (homOfLE W.2).op).hom s), ?_, fun _ => rfl⟩
  refine (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => ?_
  rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
  refine LinearMap.ext fun x => ?_
  simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, LinearMap.zero_apply]
  ring

/-- The order filtration is multiplicative: `D_X(m) · D_X(n) ⊆ D_X(m + n)`.
Catalogue: rt-con-sheaf-differential-operators. -/
theorem mul_mem_diffOpFamiliesOrderLE {U : X.Opens} {m n : ℕ} {P P' : diffOpFamilies X ι U}
    (hP : P ∈ diffOpFamiliesOrderLE X ι U m) (hP' : P' ∈ diffOpFamiliesOrderLE X ι U n) :
    P * P' ∈ diffOpFamiliesOrderLE X ι U (m + n) := by
  intro W
  let := sectionsAlgebra X ι W.1.1
  obtain ⟨Q, hQ, eQ⟩ := hP W
  obtain ⟨Q', hQ', eQ'⟩ := hP' W
  have h := SetLike.GradedMul.mul_mem (A := Algebra.diffOpOrderFiltration k Γ(X, W.1.1))
    (gi := (⟨Q, Submodule.mem_iSup_of_mem (m + 1) hQ⟩ : Algebra.diffOp k Γ(X, W.1.1)))
    (gj := (⟨Q', Submodule.mem_iSup_of_mem (n + 1) hQ'⟩ : Algebra.diffOp k Γ(X, W.1.1))) hQ hQ'
  exact ⟨Q * Q', h, fun f => by rw [Module.End.mul_apply, eQ', eQ]; rfl⟩

/-- `D_X(0) ⊆ O_X` locally: a section of `D_X(0)` is `O`-linear on every affine component,
`P(a f) = a P(f)`. With `toDiffOpPresheaf_mem_diffOpFamiliesOrderLE_zero` this is
`D_X(0) = O_X`; it fails for all of `D_X` as soon as some `Γ(X, W)` has a nonzero derivation.
Catalogue: rt-con-sheaf-differential-operators. -/
theorem mul_apply_of_mem_diffOpFamiliesOrderLE_zero {U : X.Opens} {P : diffOpFamilies X ι U}
    (hP : P ∈ diffOpFamiliesOrderLE X ι U 0) (W : {W : X.affineOpens // W.1 ≤ U})
    (a f : Γ(X, W.1.1)) :
    P.1 W (a * f) = a * P.1 W f := by
  let := sectionsAlgebra X ι W.1.1
  obtain ⟨Q, hQ, eQ⟩ := hP W
  have h := (Submodule.mem_bot _).1 ((Algebra.mem_diffOpOrderLT_succ _ _ _).1 hQ a)
  have := LinearMap.congr_fun h f
  simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq,
    LinearMap.zero_apply, sub_eq_zero] at this
  rw [← eQ, ← eQ, this]

end AlgebraicGeometry.Scheme

namespace Algebra

section Gamma

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- Multiplication by `a ∈ O_X` on `D_{X→Y}` is a differential endomorphism (of order `0`).
Catalogue: rt-con-morphism-c-dx-sheaves-filtered-rings. -/
theorem smul_mem_diffOp_diffOpAlong (φ : B →ₐ[k] A) (a : A) :
    (DistribSMul.toLinearMap k (diffOpAlong φ) a : Module.End k (diffOpAlong φ)) ∈
      Module.diffOp k A (diffOpAlong φ) :=
  ⟨1, fun b => (Submodule.mem_bot k).2 <| LinearMap.ext fun P => by
    change a • b • P - b • a • P = 0
    exact sub_eq_zero.2 (smul_comm a b P)⟩

/-- `γ` is the identity on `O_X ⊆ C`: `γ(a) = a` for multiplication by `a ∈ O_X`.
Catalogue: rt-con-morphism-c-dx-sheaves-filtered-rings. -/
theorem transferEndToDiffOp_smul (φ : B →ₐ[k] A) (a : A) :
    (transferEndToDiffOp φ ⟨_, smul_mem_diffOp_diffOpAlong φ a⟩ : Module.End k A) =
      LinearMap.mulLeft k a := by
  ext f
  simp [transferEndToDiffOp, transferEval]

/-- Left composition `P ↦ Q ∘ P` with `Q ∈ D_X` on `D_{X→X} = D_X` (a test endomorphism). -/
def leftComp (Q : A →ₗ[k] A) {n : ℕ} (hQ : Q ∈ diffOpOrderLT (AlgHom.id k A) n) :
    Module.End k (diffOpAlong (AlgHom.id k A)) where
  toFun P := ⟨Q ∘ₗ P.1,
    (diffOpAlongComp (fun _ => rfl) ⟨Q, Submodule.mem_iSup_of_mem n hQ⟩ P).2⟩
  map_add' _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  map_smul' c P := Subtype.ext (LinearMap.ext fun x => map_smul Q c (P.1 x))

/-- Left composition with an operator of order `< n` is a differential endomorphism of
`D_{X→X}` of order `< n` (`[Q ∘ -, a] = [Q, a] ∘ -`).
Catalogue: rt-con-morphism-c-dx-sheaves-filtered-rings. -/
theorem leftComp_mem (n : ℕ) : ∀ (Q : A →ₗ[k] A) (hQ : Q ∈ diffOpOrderLT (AlgHom.id k A) n),
    leftComp Q hQ ∈
      Module.diffOpOrderLT k A (diffOpAlong (AlgHom.id k A)) n := by
  induction n with
  | zero =>
    intro Q hQ
    rw [diffOpOrderLT_zero, Submodule.mem_bot] at hQ
    subst hQ
    exact (Submodule.mem_bot k).2 (LinearMap.ext fun P => Subtype.ext (LinearMap.zero_comp _))
  | succ n ih =>
    intro Q hQ a
    convert ih _ ((mem_diffOpOrderLT_succ _ _ _).1 hQ a) using 1
    refine LinearMap.ext fun P => Subtype.ext (LinearMap.ext fun x => ?_)
    rfl

/-- For `X = Y`, `φ = id`: `γ(Q ∘ -) = Q` for every differential operator `Q` on `X`, so `γ`
evaluates `S` on `f ⊗ 1`, not `f · S(1 ⊗ 1)`.
Catalogue: rt-con-morphism-c-dx-sheaves-filtered-rings. -/
theorem transferEndToDiffOp_leftComp (n : ℕ) (Q : A →ₗ[k] A)
    (hQ : Q ∈ diffOpOrderLT (AlgHom.id k A) n) :
    (transferEndToDiffOp (AlgHom.id k A) ⟨_, n, leftComp_mem n Q hQ⟩ : Module.End k A) = Q := by
  ext f
  simp [transferEndToDiffOp, transferEval, leftComp]

end Gamma

section Euler

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Degenerate case: `D_{(0)} = D_X` (every operator preserves `0 = (0)^n`, `n > 0`).
Catalogue: rt-con-filtration-preserving-subsheaf-d-i-euler-vector-field. -/
theorem diffOpPreservingPowers_bot : diffOpPreservingPowers k (⊥ : Ideal A) = diffOp k A := by
  ext P
  refine ⟨fun h => h.1, fun h => ⟨h, fun n hn x hx => ?_⟩⟩
  rw [Ideal.bot_pow hn.ne', Submodule.mem_bot] at hx
  rw [hx, map_zero]
  exact zero_mem _

open Polynomial in
/-- Non-instance: `y ∂²` maps `(y)` into `(y)` but `y²` to `2y ∉ (y)²`, so it is not in `D_{(y)}`.
Catalogue: rt-con-filtration-preserving-subsheaf-d-i-euler-vector-field. -/
theorem X_mul_derivative_sq_notMem :
    (LinearMap.mulLeft ℚ (X : ℚ[X]) ∘ₗ derivative ∘ₗ derivative : Module.End ℚ ℚ[X]) ∉
      diffOpPreservingPowers ℚ (Ideal.span {(X : ℚ[X])}) := by
  intro h
  have h2 := h.2 2 two_pos (X ^ 2) (by
    rw [Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
  have e : (LinearMap.mulLeft ℚ (X : ℚ[X]) ∘ₗ derivative ∘ₗ derivative : Module.End ℚ ℚ[X])
      (X ^ 2) = X * C 2 := by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, derivative_X_sq, derivative_C_mul_X]
  rw [e, pow_two, mul_dvd_mul_iff_left X_ne_zero, X_dvd_iff, coeff_C_zero] at h2
  norm_num at h2

/-- A derivation is a differential operator (of order `≤ 1`).
Catalogue: rt-con-filtration-preserving-subsheaf-d-i-euler-vector-field. -/
theorem goodFiltration_derivation_mem_diffOp (D : Derivation k A A) :
    (D : Module.End k A) ∈ diffOp k A :=
  Submodule.mem_iSup_of_mem 2 <| (mem_diffOpOrderLT_succ _ _ _).2 fun b =>
    (mem_diffOpOrderLT_succ _ _ _).2 fun c => by
      rw [diffOpOrderLT_zero, Submodule.mem_bot]
      ext x
      simp [diffOpCommutator, Derivation.leibniz]
      ring

variable {t ι : Type*} [AddCommGroup t] [Module k t] {J : ι → Ideal A} {α : ι → Module.Dual k t}

/-- Characterisation: if `α_i(ρ̌) = 1` for all `i`, the Euler field `E = e(ρ̌)` acts on the
conormal bundle `I/I²` as the identity: `E v - v ∈ I²` for `v ∈ I`.
Catalogue: rt-con-filtration-preserving-subsheaf-d-i-euler-vector-field. -/
theorem ConormalWeightEmbedding.eulerField_sub_mem (e : ConormalWeightEmbedding k t J α) (ρ : t)
    (hρ : ∀ i, α i ρ = 1) {v : A} (hv : v ∈ ⨆ i, J i) :
    (e.eulerField ρ : Module.End k A) v - v ∈ (⨆ i, J i) ^ 2 := by
  refine Submodule.iSup_induction (fun i => J i)
    (motive := fun v => (e.eulerField ρ : Module.End k A) v - v ∈ (⨆ i, J i) ^ 2) hv
    (fun i v hv => ?_) (by rw [map_zero, sub_zero]; exact zero_mem _) fun v w hv hw => ?_
  · simpa [ConormalWeightEmbedding.eulerField, hρ i] using e.sub_smul_mem ρ i hv
  · rw [map_add, add_sub_add_comm]; exact add_mem hv hw

open Polynomial in
/-- Non-instance: on `ℚ[y]` with `J = (y)` and `α = id`, `e(1)` is never `y ∂ + y² ∂²`. That
operator preserves every `(y)^n`, and `(y ∂ + y² ∂²)(y q) - y q ∈ (y)²`, but it is not a vector
field: it sends `y ↦ y` and `y² ↦ 4 y²`, whereas a derivation `D` with `D y = y` has
`D(y²) = 2 y²` (its Euler field would act on `I^n/I^{n+1}` by `n²`, not `n`).
Catalogue: rt-con-filtration-preserving-subsheaf-d-i-euler-vector-field. -/
theorem ConormalWeightEmbedding.toLinearMap_one_ne_eulerSq
    (e : ConormalWeightEmbedding ℚ ℚ (fun _ : Unit => Ideal.span {(X : ℚ[X])})
      (fun _ => LinearMap.id)) :
    (e.toLinearMap 1 : Module.End ℚ ℚ[X]) ≠
      LinearMap.mulLeft ℚ (X : ℚ[X]) ∘ₗ derivative +
        LinearMap.mulLeft ℚ (X ^ 2 : ℚ[X]) ∘ₗ derivative ∘ₗ derivative := by
  intro h
  obtain ⟨D, hD⟩ := e.isDerivation 1
  rw [hD] at h
  have h1 : D X = X := by
    simpa using LinearMap.congr_fun h X
  have h2 : D (X ^ 2) = C 4 * X ^ 2 := by
    have := LinearMap.congr_fun h (X ^ 2)
    simp only [Derivation.coeFn_coe] at this
    rw [this]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      derivative_X_sq, derivative_C_mul_X]
    simp only [map_ofNat]
    ring
  rw [Derivation.leibniz_pow, h1, nsmul_eq_mul, smul_eq_mul,
    show ((2 : ℕ) : ℚ[X]) * (X ^ (2 - 1) * X) = C 2 * X ^ 2 by simp only [map_ofNat]; ring] at h2
  have h3 := congrArg (coeff · 2) h2
  simp only [coeff_C_mul_X_pow, if_true] at h3
  norm_num at h3

end Euler

section AffineLine

open MvPolynomial

/-- The Euler operator `y ∂/∂y` maps every polynomial into `(y)`.
Catalogue: rt-con-filtration-preserving-subsheaf-d-i-euler-vector-field. -/
theorem X_dvd_eulerOperator (q : MvPolynomial Unit ℚ) : X () ∣ eulerOperator Unit ℚ q := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [derivation_C]; exact dvd_zero _
  | add p q hp hq => rw [map_add]; exact dvd_add hp hq
  | mul_X p i _ =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, eulerOperator, mkDerivation_X]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)

/-- The Euler operator `y ∂/∂y` lies in `D_{(y)}` on the affine line.
Catalogue: rt-con-filtration-preserving-subsheaf-d-i-euler-vector-field. -/
theorem eulerOperator_mem_diffOpPreservingPowers :
    (eulerOperator Unit ℚ : Module.End ℚ (MvPolynomial Unit ℚ)) ∈
      diffOpPreservingPowers ℚ (⨆ _ : Unit, Ideal.span {(X () : MvPolynomial Unit ℚ)}) := by
  refine ⟨goodFiltration_derivation_mem_diffOp _, fun n hn x hx => ?_⟩
  rw [iSup_const, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx ⊢
  obtain ⟨q, rfl⟩ := hx
  rw [Derivation.coeFn_coe, Derivation.leibniz, Derivation.leibniz_pow, eulerOperator,
    mkDerivation_X, smul_eq_mul, smul_eq_mul, smul_eq_mul, pow_sub_one_mul hn.ne', nsmul_eq_mul]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

/-- The affine line `k[y]` with the divisor `y = 0`, `t = ℚ`, `α = id`: `e(c) = c · y ∂/∂y`. -/
def eulerLine :
    ConormalWeightEmbedding ℚ ℚ (fun _ : Unit => Ideal.span {(X () : MvPolynomial Unit ℚ)})
    (fun _ => LinearMap.id) where
  toLinearMap := LinearMap.toSpanSingleton ℚ _ ⟨_, eulerOperator_mem_diffOpPreservingPowers⟩
  isDerivation x := ⟨x • eulerOperator Unit ℚ, LinearMap.ext fun _ => rfl⟩
  commute x y := ((Commute.refl _).smul_left x).smul_right y
  sub_smul_mem x i v hv := by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hv
    obtain ⟨r, hr⟩ := X_dvd_eulerOperator q
    change x • eulerOperator Unit ℚ (X () * q) - LinearMap.id x • (X () * q) ∈
      (⨆ _ : Unit, Ideal.span {(X () : MvPolynomial Unit ℚ)}) ^ 2
    have hX : eulerOperator Unit ℚ (X ()) = X () := mkDerivation_X ℚ X ()
    rw [iSup_const, Ideal.span_singleton_pow, Ideal.mem_span_singleton, Derivation.leibniz, hr, hX,
      LinearMap.id_apply, smul_eq_mul, smul_eq_mul, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.smul_eq_C_mul]
    exact ⟨C x * r, by ring⟩

/-- The affine line carries an embedding `e` of this kind (the structure is inhabited by the
classical Euler operator).
Catalogue: rt-con-filtration-preserving-subsheaf-d-i-euler-vector-field. -/
theorem nonempty_conormalWeightEmbedding_line :
    Nonempty (ConormalWeightEmbedding ℚ ℚ
      (fun _ : Unit => Ideal.span {(X () : MvPolynomial Unit ℚ)}) (fun _ => LinearMap.id)) :=
  ⟨eulerLine⟩

/-- On the affine line, the Euler field `E = e(1)` (`α(1) = 1`) is `y ∂/∂y`: `E(y) = y`.
Catalogue: rt-con-filtration-preserving-subsheaf-d-i-euler-vector-field. -/
theorem eulerLine_eulerField_X :
    (eulerLine.eulerField 1 : Module.End ℚ (MvPolynomial Unit ℚ)) (X ()) = X () := by
  simp [ConormalWeightEmbedding.eulerField, eulerLine, eulerOperator]

end AffineLine

section TransversalChart

open MvPolynomial

variable (k : Type*) [CommRing k] (σ : Type*)

/-- The weighted Euler derivation `Σ_i x_i y_i ∂/∂y_i` of `k[y_i | i ∈ σ]`. -/
def transversalEuler (x : σ → k) : Derivation k (MvPolynomial σ k) (MvPolynomial σ k) :=
  mkDerivation k fun i => x i • X i

/-- The ideal `I = ⨆ i, (y_i)` of the origin, the transversal intersection of the `Z_i`. -/
abbrev transversalIdeal : Ideal (MvPolynomial σ k) :=
  ⨆ i : σ, Ideal.span {(X i : MvPolynomial σ k)}

variable {k σ}

theorem transversalEuler_X (x : σ → k) (i : σ) : transversalEuler k σ x (X i) = x i • X i :=
  mkDerivation_X k _ i

theorem transversalEuler_add (x y : σ → k) :
    transversalEuler k σ (x + y) = transversalEuler k σ x + transversalEuler k σ y :=
  derivation_ext fun i => by
    rw [Derivation.add_apply, transversalEuler_X, transversalEuler_X, transversalEuler_X,
      Pi.add_apply, add_smul]

theorem transversalEuler_smul (c : k) (x : σ → k) :
    transversalEuler k σ (c • x) = c • transversalEuler k σ x :=
  derivation_ext fun i => by
    rw [Derivation.smul_apply, transversalEuler_X, transversalEuler_X, Pi.smul_apply, smul_eq_mul,
      mul_smul]

/-- The weighted Euler derivations commute: `[y_i ∂_i, y_j ∂_j] = 0`. -/
theorem transversalEuler_comm (x y : σ → k) (q : MvPolynomial σ k) :
    transversalEuler k σ x (transversalEuler k σ y q) =
      transversalEuler k σ y (transversalEuler k σ x q) := by
  have h : ⁅transversalEuler k σ x, transversalEuler k σ y⁆ = 0 := derivation_ext fun i => by
    rw [Derivation.commutator_apply, transversalEuler_X, transversalEuler_X, Derivation.map_smul,
      Derivation.map_smul, transversalEuler_X, transversalEuler_X, smul_comm (x i) (y i), sub_self,
      Derivation.zero_apply]
  have hq := congrArg (fun D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k) => D q) h
  simpa only [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] using hq

theorem X_mem_transversalIdeal (i : σ) : (X i : MvPolynomial σ k) ∈ transversalIdeal k σ :=
  Ideal.mem_iSup_of_mem i (Ideal.mem_span_singleton_self _)

/-- Every weighted Euler derivation takes values in `I`. -/
theorem transversalEuler_mem_transversalIdeal (x : σ → k) (q : MvPolynomial σ k) :
    transversalEuler k σ x q ∈ transversalIdeal k σ := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [derivation_C]; exact zero_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, transversalEuler_X, smul_eq_C_mul]
    exact add_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (X_mem_transversalIdeal i)))
      (Ideal.mul_mem_left _ _ hp)

/-- A derivation mapping `I` into `I` maps every power `I^n` into `I^n`. -/
theorem derivation_mem_ideal_pow {A : Type*} [CommRing A] [Algebra k A] (D : Derivation k A A)
    (I : Ideal A) (hD : ∀ a ∈ I, D a ∈ I) (n : ℕ) : ∀ a ∈ I ^ n, D a ∈ I ^ n := by
  induction n with
  | zero => intro a _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha ⊢
    refine Submodule.mul_induction_on (C := fun a => D a ∈ I ^ n * I) ha
      (fun b hb c hc => ?_) (fun b c hb hc => ?_)
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_mul hb (hD c hc)) ?_
      rw [mul_comm c]
      exact Ideal.mul_mem_mul (ih b hb) hc
    · rw [map_add]; exact add_mem hb hc

/-- `y_i ∂_i`-combinations are differential operators preserving every power of `I`. -/
theorem transversalEuler_mem_diffOpPreservingPowers (x : σ → k) :
    (transversalEuler k σ x : Module.End k (MvPolynomial σ k)) ∈
      diffOpPreservingPowers k (transversalIdeal k σ) :=
  ⟨goodFiltration_derivation_mem_diffOp _, fun n _ =>
    derivation_mem_ideal_pow _ _ (fun a _ => transversalEuler_mem_transversalIdeal x a) n⟩

variable (k σ)

/-- The embedding `e : t → Γ(D_I)`, `e(x) = Σ_i x_i y_i ∂/∂y_i`, of the transversal chart. -/
def transversalEmbedding : (σ → k) →ₗ[k] diffOpPreservingPowers k (transversalIdeal k σ) where
  toFun x := ⟨transversalEuler k σ x, transversalEuler_mem_diffOpPreservingPowers x⟩
  map_add' x y := Subtype.ext <| LinearMap.ext fun q => by
    change transversalEuler k σ (x + y) q = transversalEuler k σ x q + transversalEuler k σ y q
    rw [transversalEuler_add]; rfl
  map_smul' c x := Subtype.ext <| LinearMap.ext fun q => by
    change transversalEuler k σ (c • x) q = c • transversalEuler k σ x q
    rw [transversalEuler_smul]; rfl

/-- The transversal chart of `Ḡ_ad` at the closed orbit, for a Dynkin diagram with vertex set `σ`:
`A = k[y_i]`, `J_i = (y_i)`, `t = k^σ` in the coordinates dual to the simple roots,
`α_i = ` the `i`-th coordinate, and `e(x) = Σ_i x_i y_i ∂/∂y_i`.
Catalogue: rt-con-filtration-preserving-subsheaf-d-i-euler-vector-field. -/
def transversalChart : ConormalWeightEmbedding k (σ → k)
    (fun i : σ => Ideal.span {(X i : MvPolynomial σ k)}) (fun i => LinearMap.proj i) where
  toLinearMap := transversalEmbedding k σ
  isDerivation x := ⟨transversalEuler k σ x, rfl⟩
  commute x y := Subtype.ext <| LinearMap.ext fun q => transversalEuler_comm x y q
  sub_smul_mem x i v hv := by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hv
    change transversalEuler k σ x (q * X i) - x i • (q * X i) ∈ transversalIdeal k σ ^ 2
    have e : transversalEuler k σ x (q * X i) - x i • (q * X i) =
        X i * transversalEuler k σ x q := by
      rw [Derivation.leibniz, transversalEuler_X, smul_eq_mul, smul_eq_mul, smul_eq_C_mul,
        smul_eq_C_mul]
      ring
    rw [e, pow_two]
    exact Ideal.mul_mem_mul (X_mem_transversalIdeal i) (transversalEuler_mem_transversalIdeal x q)

/-- Rank two: the transversal chart `ℚ[y₁, y₂]` of `Ḡ_ad` at the closed orbit, with the two
boundary divisors `y₁ = 0`, `y₂ = 0` and `e(x₁, x₂) = x₁ y₁ ∂₁ + x₂ y₂ ∂₂`.
Catalogue: rt-con-filtration-preserving-subsheaf-d-i-euler-vector-field. -/
def transversalChartRankTwo : ConormalWeightEmbedding ℚ (Fin 2 → ℚ)
    (fun i : Fin 2 => Ideal.span {(X i : MvPolynomial (Fin 2) ℚ)}) (fun i => LinearMap.proj i) :=
  transversalChart ℚ (Fin 2)

/-- The Euler field `E = e(ρ̌)`, `ρ̌ = (1, …, 1)`, is `Σ_i y_i ∂/∂y_i`: `E(y_i) = y_i`. -/
theorem transversalChart_eulerField_X (i : σ) :
    ((transversalChart k σ).eulerField 1 : Module.End k (MvPolynomial σ k)) (X i) = X i := by
  change transversalEuler k σ 1 (X i) = X i
  rw [transversalEuler_X, Pi.one_apply, one_smul]

/-- `e(x)(y_i) = x_i y_i`: `e(x)` scales the `i`-th coordinate by `α_i(x) = x_i`. -/
theorem transversalChart_apply_X (x : σ → k) (i : σ) :
    ((transversalChart k σ).toLinearMap x : Module.End k (MvPolynomial σ k)) (X i) = x i • X i :=
  transversalEuler_X x i

end TransversalChart

end Algebra

