import Canon.AlgebraicGeometry.DModule.Kashiwara
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section

open MulOpposite TensorProduct

namespace Algebra

section Transfer

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- `α` splits the embedding `O_X → D_{X→Y}`, `α(a · (1 ⊗ 1)) = a`.
Catalogue: rt-con-projection-d-x-y-ox. -/
theorem transferProjection_smul_diffOpAlongUnit (φ : B →ₐ[k] A) (a : A) :
    transferProjection φ (a • diffOpAlongUnit φ) = a := by
  change a * φ 1 = a
  rw [map_one, mul_one]

/-- `α` kills `φ*(J_Y)`: `α(P ∘ R) = 0` when `R(1) = 0`.
Catalogue: rt-con-projection-d-x-y-ox. -/
theorem transferProjection_smul_op_eq_zero (φ : B →ₐ[k] A) (P : diffOpAlong φ) (R : diffOp k B)
    (hR : (R : Module.End k B) 1 = 0) : transferProjection φ (op R • P) = 0 := by
  change P.1 ((R : Module.End k B) 1) = 0
  rw [hR, map_zero]

/-- `O_X ⊆ F_0 C`: multiplication by `a ∈ O_X` lies in `C`, with order `< 1`.
Catalogue: rt-def-sheaf-c-local-differential-endomorphisms-d-x-y-commuting-rig. -/
theorem smul_mem_transferDiffEnd (φ : B →ₐ[k] A) (a : A) :
    DistribSMul.toLinearMap k (diffOpAlong φ) a ∈ transferDiffEnd φ ∧
      DistribSMul.toLinearMap k (diffOpAlong φ) a ∈
        Module.diffOpOrderLT k A (diffOpAlong φ) 1 := by
  have h1 : DistribSMul.toLinearMap k (diffOpAlong φ) a ∈
      Module.diffOpOrderLT k A (diffOpAlong φ) 1 :=
    fun b => (Submodule.mem_bot k).2 <| LinearMap.ext fun P => by
      change a • b • P - b • a • P = 0
      exact sub_eq_zero.2 (smul_comm a b P)
  exact ⟨⟨⟨1, h1⟩, fun R P => Subtype.ext (LinearMap.ext fun _ => rfl)⟩, h1⟩

/-- Left composition `P ↦ Q ∘ P` with `Q ∈ D_X` on `D_{X→Y}` (a test endomorphism). -/
def leftCompEnd (φ : B →ₐ[k] A) (Q : A →ₗ[k] A) {n : ℕ}
    (hQ : Q ∈ diffOpOrderLT (AlgHom.id k A) n) : Module.End k (diffOpAlong φ) where
  toFun P := ⟨Q ∘ₗ P.1,
    (diffOpAlongComp (fun _ => rfl) ⟨Q, Submodule.mem_iSup_of_mem n hQ⟩ P).2⟩
  map_add' _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  map_smul' c P := Subtype.ext (LinearMap.ext fun x => map_smul Q c (P.1 x))

/-- Left composition with an operator of order `< n` has order `< n` (`[Q ∘ -, a] = [Q, a] ∘ -`). -/
theorem leftCompEnd_mem (φ : B →ₐ[k] A) (n : ℕ) :
    ∀ (Q : A →ₗ[k] A) (hQ : Q ∈ diffOpOrderLT (AlgHom.id k A) n),
      leftCompEnd φ Q hQ ∈ Module.diffOpOrderLT k A (diffOpAlong φ) n := by
  induction n with
  | zero =>
    intro Q hQ
    rw [diffOpOrderLT_zero, Submodule.mem_bot] at hQ
    subst hQ
    exact (Submodule.mem_bot k).2 (LinearMap.ext fun P => Subtype.ext (LinearMap.zero_comp _))
  | succ n ih =>
    intro Q hQ a
    convert ih _ ((mem_diffOpOrderLT_succ _ _ _).1 hQ a) using 1
    exact LinearMap.ext fun P => Subtype.ext (LinearMap.ext fun x => rfl)

/-- `D_X ⊆ C`: left composition with a differential operator `Q` on `X` lies in `C` (it is
differential and commutes with the right `D_Y`-action), but is not `O_X`-linear in general.
Catalogue: rt-def-sheaf-c-local-differential-endomorphisms-d-x-y-commuting-rig. -/
theorem leftCompEnd_mem_transferDiffEnd (φ : B →ₐ[k] A) (n : ℕ) (Q : A →ₗ[k] A)
    (hQ : Q ∈ diffOpOrderLT (AlgHom.id k A) n) : leftCompEnd φ Q hQ ∈ transferDiffEnd φ :=
  ⟨⟨n, leftCompEnd_mem φ n Q hQ⟩, fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl)⟩

end Transfer

section Point

open Polynomial

variable {K : Type*} [Field K]

/-- Every `K`-linear `K → K[X]` is an operator along `K → K[X]` (of order `0`). -/
theorem mem_diffOpAlong_ofId (T : K →ₗ[K] K[X]) : T ∈ diffOpAlong (Algebra.ofId K K[X]) :=
  Submodule.mem_iSup_of_mem 1 <| (mem_diffOpOrderLT_succ _ _ _).2 fun b => by
    rw [diffOpOrderLT_zero, Submodule.mem_bot]
    refine LinearMap.ext fun x => ?_
    change T (b * x) - algebraMap K K[X] b * T x = 0
    rw [← smul_eq_mul b x, map_smul, ← Algebra.smul_def, sub_self]

variable (K) in
/-- On `D_{𝔸¹→pt}`: `P ↦ (c ↦ c · P(1)(0))`, right-`D_pt`-linear but not differential. -/
def evalZeroEnd : Module.End K (diffOpAlong (Algebra.ofId K K[X])) where
  toFun P := ⟨LinearMap.toSpanSingleton K K[X] (C ((P.1 1).eval 0)), mem_diffOpAlong_ofId _⟩
  map_add' P Q := Subtype.ext <| LinearMap.ext_ring <| by simp
  map_smul' r P := Subtype.ext <| LinearMap.ext_ring <| by simp [Polynomial.smul_eq_C_mul]

/-- `evalZeroEnd` at `1`. -/
theorem evalZeroEnd_apply (P : diffOpAlong (Algebra.ofId K K[X])) :
    (evalZeroEnd K P).1 1 = C ((P.1 1).eval 0) :=
  LinearMap.toSpanSingleton_apply_one _ _ _

/-- `evalZeroEnd` commutes with the right `D_pt`-action. -/
theorem evalZeroEnd_smul_op (R : (diffOp K K)ᵐᵒᵖ) (P : diffOpAlong (Algebra.ofId K K[X])) :
    evalZeroEnd K (R • P) = R • evalZeroEnd K P := by
  refine Subtype.ext (LinearMap.ext_ring ?_)
  have hP : P.1 ((R.unop : Module.End K K) 1) = (R.unop : Module.End K K) 1 • P.1 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  have hR : (R • evalZeroEnd K P).1 1 = (evalZeroEnd K P).1 ((R.unop : Module.End K K) 1) := rfl
  have hR' : (R • P).1 1 = P.1 ((R.unop : Module.End K K) 1) := rfl
  have hS : (evalZeroEnd K P).1 ((R.unop : Module.End K K) 1) =
      (R.unop : Module.End K K) 1 • C ((P.1 1).eval 0) := rfl
  rw [hR, hS, evalZeroEnd_apply, hR', hP, eval_smul, smul_eq_mul, Polynomial.smul_eq_C_mul,
    map_mul]

/-- `evalZeroEnd` has no finite order: `ad(y)^n` of it is `(-y)^n` times it. -/
theorem evalZeroEnd_notMem_diffOp :
    evalZeroEnd K ∉ Module.diffOp K K[X] (diffOpAlong (Algebra.ofId K K[X])) := by
  have key : ∀ (n : ℕ) (T : Module.End K (diffOpAlong (Algebra.ofId K K[X]))),
      T ∈ Module.diffOpOrderLT K K[X] (diffOpAlong (Algebra.ofId K K[X])) n →
      ∀ (s : K) (m : ℕ), (∀ P : diffOpAlong (Algebra.ofId K K[X]),
        (T P).1 1 = C s * X ^ m * C ((P.1 1).eval 0)) → s = 0 := by
    intro n
    induction n with
    | zero =>
      intro T hT s m hs
      obtain rfl := (Submodule.mem_bot K).1 hT
      simpa [diffOpAlongUnit] using (hs (diffOpAlongUnit _)).symm
    | succ n ih =>
      intro T hT s m hs
      refine neg_eq_zero.1 (ih _ (hT X) (-s) (m + 1) fun P => ?_)
      change (T ((X : K[X]) • P) - (X : K[X]) • T P).1 1 = _
      simp only [Submodule.coe_sub, LinearMap.sub_apply, Submodule.coe_smul, LinearMap.smul_apply]
      rw [hs, hs]
      simp only [Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul, eval_mul, eval_X,
        zero_mul, map_zero, mul_zero, map_neg]
      ring
  rintro ⟨n, hn⟩
  exact one_ne_zero (key n _ hn 1 0 fun P => by rw [evalZeroEnd_apply]; simp)

/-- Non-instance: on `D_{𝔸¹→pt}` over any field some endomorphism commutes with the right
`D_pt`-action but is not in `C`: the differential condition is not implied by `D_Y`-linearity.
Catalogue: rt-def-sheaf-c-local-differential-endomorphisms-d-x-y-commuting-rig. -/
theorem exists_rightLinear_notMem_transferDiffEnd :
    ∃ S : Module.End K (diffOpAlong (Algebra.ofId K K[X])),
      (∀ (R : (diffOp K K)ᵐᵒᵖ) (P : diffOpAlong (Algebra.ofId K K[X])), S (R • P) = R • S P) ∧
        S ∉ transferDiffEnd (Algebra.ofId K K[X]) :=
  ⟨evalZeroEnd K, evalZeroEnd_smul_op, fun h => evalZeroEnd_notMem_diffOp h.1⟩

end Point

section Euler

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {ι κ : Type*}

/-- A finite sum of derivations, evaluated. -/
theorem derivation_sum_apply {σ : Type*} (s : Finset σ) (D : σ → Derivation k A A) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | cons i s hi ih => rw [Finset.sum_cons, Derivation.add_apply, ih, Finset.sum_cons]

namespace AdaptedCoordinates

/-- `D_i f_i = 1`, read off the underlying `CoordinateSystem` through the split. -/
theorem deriv_coord_self (c : AdaptedCoordinates k A ι κ) (i : ι ⊕ κ) :
    c.deriv i (c.coord i) = 1 := by
  rw [deriv, coord, c.toCoordinateSystem.vectorField_coord, if_pos rfl]

/-- `D_i f_j = 0` for `i ≠ j`. -/
theorem deriv_coord_of_ne (c : AdaptedCoordinates k A ι κ) {i j : ι ⊕ κ} (h : i ≠ j) :
    c.deriv i (c.coord j) = 0 := by
  rw [deriv, coord, c.toCoordinateSystem.vectorField_coord, if_neg (c.split.injective.ne h)]

variable [Fintype ι] [Fintype κ]

/-- The `D_i` span the vector fields: `ξ = Σ_i ξ(f_i) D_i`, summed over `ι ⊕ κ`. -/
theorem eq_sum (c : AdaptedCoordinates k A ι κ) (ξ : Derivation k A A) :
    ξ = ∑ i, ξ (c.coord i) • c.deriv i := by
  conv_lhs => rw [c.toCoordinateSystem.eq_sum ξ]
  exact (Equiv.sum_comp c.split fun l =>
    ξ (c.toCoordinateSystem.coord l) • c.toCoordinateSystem.vectorField l).symm

/-- The `D_i` commute: `[D_i, D_j] = 0` follows from `D_i f_j = δ_ij` and `eq_sum`, so the
carrier needs no commutation law of its own. -/
theorem deriv_comm (c : AdaptedCoordinates k A ι κ) (i j : ι ⊕ κ) :
    ⁅c.deriv i, c.deriv j⁆ = 0 := by
  rw [c.eq_sum ⁅c.deriv i, c.deriv j⁆]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Derivation.commutator_apply]
  by_cases hjl : j = l <;> by_cases hil : i = l <;>
    simp [c.deriv_coord_self, c.deriv_coord_of_ne, *]

end AdaptedCoordinates

variable [Fintype ι] [Fintype κ]

omit [Fintype ι] in
/-- `E` is the identity on the normal coordinates: `E f_j = f_j`.
Catalogue: rt-con-operator-e-f-j-d-j-attached-coordinates-vanishing-y. -/
theorem normalEuler_coord_inr (c : AdaptedCoordinates k A ι κ) (j : κ) :
    c.normalEuler (c.coord (.inr j)) = c.coord (.inr j) := by
  rw [AdaptedCoordinates.normalEuler, derivation_sum_apply, Finset.sum_eq_single j]
  · rw [Derivation.smul_apply, c.deriv_coord_self, smul_eq_mul, mul_one]
  · intro j' _ hj'
    rw [Derivation.smul_apply, c.deriv_coord_of_ne (Sum.inr_injective.ne hj'), smul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

omit [Fintype ι] in
/-- `E` kills the tangential coordinates: `E f_i = 0`.
Catalogue: rt-con-operator-e-f-j-d-j-attached-coordinates-vanishing-y. -/
theorem normalEuler_coord_inl (c : AdaptedCoordinates k A ι κ) (i : ι) :
    c.normalEuler (c.coord (.inl i)) = 0 := by
  rw [AdaptedCoordinates.normalEuler, derivation_sum_apply]
  exact Finset.sum_eq_zero fun j _ => by
    rw [Derivation.smul_apply, c.deriv_coord_of_ne Sum.inr_ne_inl, smul_zero]

omit [Fintype ι] [Fintype κ] in
/-- The normal coordinates vanish on `Y`: they lie in `normalIdeal`.
Catalogue: rt-con-operator-e-f-j-d-j-attached-coordinates-vanishing-y. -/
theorem coord_inr_mem_normalIdeal (c : AdaptedCoordinates k A ι κ) (j : κ) :
    c.coord (.inr j) ∈ c.normalIdeal :=
  Ideal.subset_span ⟨j, rfl⟩

open MvPolynomial in
/-- The coordinate `y` on `𝔸¹_ℚ`, adapted to the origin (no tangential coordinate). -/
def lineCoordinates : AdaptedCoordinates ℚ (MvPolynomial Unit ℚ) Empty Unit where
  dim := 1
  toCoordinateSystem :=
    { coord := fun _ => X ()
      vectorField := fun _ => pderiv ()
      vectorField_coord := fun i j => by
        rw [Subsingleton.elim i j, if_pos rfl]
        exact pderiv_X_self ()
      eq_sum := fun ξ => derivation_ext fun i => by
        cases i
        rw [derivation_sum_apply, Fin.sum_univ_one]
        simp }
  split := (Equiv.emptySum Empty Unit).trans (Equiv.ofUnique Unit (Fin 1))

/-- Agreement: for the origin in `𝔸¹_ℚ`, `E = y ∂/∂y` is the library's Euler operator.
Catalogue: rt-con-operator-e-f-j-d-j-attached-coordinates-vanishing-y. -/
theorem lineCoordinates_normalEuler :
    lineCoordinates.normalEuler = MvPolynomial.eulerOperator Unit ℚ :=
  MvPolynomial.derivation_ext fun i => by
    cases i
    rw [MvPolynomial.eulerOperator, MvPolynomial.mkDerivation_X]
    exact normalEuler_coord_inr lineCoordinates ()

open MvPolynomial in
/-- The plane `𝔸²_ℚ = Spec ℚ[x, y]` with the coordinate system `(x, y; ∂/∂x, ∂/∂y)` adapted to
the line `Y = {y = 0}`: `x` is the tangential coordinate (`ι = Fin 1`), `y` the normal one
(`κ = Fin 1`, index `Fin.natAdd 1 0` of the system), so `normalIdeal = (y)` and `E = y ∂/∂y`. -/
def planeCoordinates : AdaptedCoordinates ℚ (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ) (Fin 1) (Fin 1) where
  dim := 2
  toCoordinateSystem :=
    { coord := fun l => X (finSumFinEquiv.symm l)
      vectorField := fun l => pderiv (finSumFinEquiv.symm l)
      vectorField_coord := fun i j => by
        by_cases h : i = j
        · rw [h, if_pos rfl]
          exact pderiv_X_self _
        · rw [if_neg h]
          exact pderiv_X_of_ne (finSumFinEquiv.symm.injective.ne (Ne.symm h))
      eq_sum := fun ξ => derivation_ext fun i => by
        classical
        have h0 : (finSumFinEquiv.symm 0 : Fin 1 ⊕ Fin 1) = .inl 0 := by decide
        have h1 : (finSumFinEquiv.symm 1 : Fin 1 ⊕ Fin 1) = .inr 0 := by decide
        rw [derivation_sum_apply, Fin.sum_univ_two, h0, h1]
        rcases i with i | i <;> fin_cases i <;> simp [pderiv_X] }
  split := finSumFinEquiv

end Euler

section Order

universe u

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- The easy direction `v ∈ N ⇒ ord(v) = 0` of the characterisation, for any `f`:
`ord(v ⊗ (1 ⊗ 1)) = 0` (the full statement, for `f` surjective, is
`rightDirectImageOrd_eq_zero_iff`). -/
theorem rightDirectImageOrd_mk_unit (f : B →ₐ[k] A) (N : ModuleCat.{u} (diffOp k A)ᵐᵒᵖ)
    (v : N) : rightDirectImageOrd f N (rightDirectImageMk f N (diffOpAlongUnit f) v) = 0 :=
  Nat.sInf_eq_zero.2 <| Or.inl <|
    show _ ∈ rightDirectImageOrderLE f N 0 from AddSubgroup.subset_closure
      ⟨diffOpAlongUnit f, fun g hg => by
        change f g = 0
        simpa using hg, v, rfl⟩

open Polynomial

variable {K : Type u} [Field K]

variable (K) in
/-- `g ↦ g'(0)`, an operator along `ev_0 : K[X] → K` (`0 ↪ 𝔸¹`) of order `< 2`. -/
def evalDeriv : diffOpAlong (aeval (R := K) (0 : K)) :=
  ⟨(aeval (R := K) (0 : K)).toLinearMap ∘ₗ derivative, Submodule.mem_iSup_of_mem 2 <|
    (mem_diffOpOrderLT_succ _ _ _).2 fun b => (mem_diffOpOrderLT_succ _ _ _).2 fun c => by
      rw [diffOpOrderLT_zero, Submodule.mem_bot]
      refine LinearMap.ext fun x => ?_
      simp [diffOpCommutator, derivative_mul]
      ring⟩

/-- `g ↦ g'(0)` kills `I^2`, `I = (y)`: it lies in `F_1 D_{0→𝔸¹}`. -/
theorem evalDeriv_mem_one :
    evalDeriv K ∈ diffOpAlongNormalOrderLE (aeval (R := K) (0 : K)) 1 := by
  intro g hg
  rw [pow_succ, pow_one] at hg
  refine Submodule.mul_induction_on hg (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · rw [RingHom.mem_ker, coe_aeval_eq_eval] at ha hb
    change aeval (R := K) (0 : K) (derivative (a * b)) = 0
    simp [derivative_mul, ha, hb]
  · rw [map_add, hx, hy, add_zero]

/-- Concrete normal order: `g ↦ g'(0)` lies in `F_1 D_{0→𝔸¹}` but not in `F_0` (it does not
kill `y`), as `1 · ∂` with `|I| = 1` should.
Catalogue: rt-con-order-function-stalks-direct-image-i. -/
theorem evalDeriv_mem_one_notMem_zero :
    evalDeriv K ∈ diffOpAlongNormalOrderLE (aeval (R := K) (0 : K)) 1 ∧
      evalDeriv K ∉ diffOpAlongNormalOrderLE (aeval (R := K) (0 : K)) 0 := by
  refine ⟨evalDeriv_mem_one, fun h => ?_⟩
  have h2 := h X (by simp)
  change aeval (R := K) (0 : K) (derivative X) = 0 at h2
  simp at h2

/-- The filtration `F_n i_+(N)` is increasing (an operator killing `I^{m+1}` kills `I^{n+1}`). -/
theorem rightDirectImageOrderLE_mono (f : B →ₐ[k] A) (N : ModuleCat.{u} (diffOp k A)ᵐᵒᵖ)
    {m n : ℕ} (h : m ≤ n) : rightDirectImageOrderLE f N m ≤ rightDirectImageOrderLE f N n :=
  AddSubgroup.closure_mono fun _ ⟨P, hP, v, hv⟩ =>
    ⟨P, fun g hg => hP g (Ideal.pow_le_pow_right (by omega) hg), v, hv⟩

/-- Characterisation: for `v` in some `F_m`, `ord(v) ≤ n` exactly when `v ∈ F_n i_+(N)`; so
`ord(v)` is the least such `n`, not a bound that any larger `n` also satisfies.
Catalogue: rt-con-order-function-stalks-direct-image-i. -/
theorem rightDirectImageOrd_le_iff (f : B →ₐ[k] A) (N : ModuleCat.{u} (diffOp k A)ᵐᵒᵖ)
    {v : (rightDirectImage f).obj N} {m : ℕ} (hv : v ∈ rightDirectImageOrderLE f N m) (n : ℕ) :
    rightDirectImageOrd f N v ≤ n ↔ v ∈ rightDirectImageOrderLE f N n :=
  ⟨fun h => rightDirectImageOrderLE_mono f N h
    (Nat.sInf_mem (s := {n | v ∈ rightDirectImageOrderLE f N n}) ⟨m, hv⟩), fun h => Nat.sInf_le h⟩

/-- An operator along `f` of order `< n` kills `(ker f)^n`:
`P(b a) = [P, b](a) + f(b) P(a)` with `b ∈ ker f`, `a ∈ (ker f)^(n - 1)`. -/
theorem diffOpOrderLT_apply_eq_zero (f : B →ₐ[k] A) (n : ℕ) :
    ∀ P ∈ diffOpOrderLT f n, ∀ g ∈ RingHom.ker f ^ n, P g = 0 := by
  induction n with
  | zero =>
    intro P hP g _
    rw [diffOpOrderLT_zero, Submodule.mem_bot] at hP
    rw [hP, LinearMap.zero_apply]
  | succ n ih =>
    intro P hP g hg
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · have hc := ih _ (hP b) a ha
      rw [RingHom.mem_ker] at hb
      simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.mulLeft_apply, hb, zero_mul, sub_zero] at hc
      rwa [mul_comm]
    · rw [map_add, hx, hy, add_zero]

/-- Every operator along `f` lies in some `F_n D_{Y→X}`. -/
theorem exists_mem_diffOpAlongNormalOrderLE (f : B →ₐ[k] A) (P : diffOpAlong f) :
    ∃ n, P ∈ diffOpAlongNormalOrderLE f n := by
  obtain ⟨P, hP⟩ := P
  have key : ∃ n, ∀ g ∈ RingHom.ker f ^ n, P g = 0 := by
    refine Submodule.iSup_induction (motive := fun P => ∃ n, ∀ g ∈ RingHom.ker f ^ n, P g = 0)
      _ hP (fun n P hP => ⟨n, diffOpOrderLT_apply_eq_zero f n P hP⟩) ⟨0, fun _ _ => rfl⟩ ?_
    rintro P Q ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨max m n, fun g hg => ?_⟩
    rw [LinearMap.add_apply, hm g (Ideal.pow_le_pow_right (le_max_left m n) hg),
      hn g (Ideal.pow_le_pow_right (le_max_right m n) hg), add_zero]
  obtain ⟨n, hn⟩ := key
  exact ⟨n, fun g hg => hn g (Ideal.pow_le_pow_right (Nat.le_succ n) hg)⟩

/-- Exhaustiveness: every `v ∈ i_+(N)` lies in some `F_n i_+(N)`, so `ord(v)` is a genuine
minimum and the value `sInf ∅ = 0` never occurs.
Catalogue: rt-con-order-function-stalks-direct-image-i. -/
theorem exists_mem_rightDirectImageOrderLE (f : B →ₐ[k] A) (N : ModuleCat.{u} (diffOp k A)ᵐᵒᵖ)
    (v : (rightDirectImage f).obj N) : ∃ n, v ∈ rightDirectImageOrderLE f N n := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_mem _⟩
  | tmul P w =>
    obtain ⟨n, hn⟩ := exists_mem_diffOpAlongNormalOrderLE f P
    exact ⟨n, AddSubgroup.subset_closure ⟨P, hn, w, rfl⟩⟩
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨max m n, ?_⟩
    rw [Submodule.Quotient.mk_add]
    exact add_mem (rightDirectImageOrderLE_mono f N (le_max_left m n) hm)
      (rightDirectImageOrderLE_mono f N (le_max_right m n) hn)

/-- The operators along `f` of order `< n` form an increasing sequence. -/
theorem diffOpOrderLT_le_add_one (f : B →ₐ[k] A) :
    ∀ n, diffOpOrderLT f n ≤ diffOpOrderLT f (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro P hP
    rw [diffOpOrderLT_zero, Submodule.mem_bot] at hP
    exact hP ▸ zero_mem _
  | succ n ih => exact fun P hP b => ih (hP b)

/-- An operator along `f` has some finite order `< n`. -/
theorem exists_mem_diffOpOrderLT (f : B →ₐ[k] A) {P : B →ₗ[k] A} (hP : P ∈ diffOpAlong f) :
    ∃ n, P ∈ diffOpOrderLT f n :=
  (Submodule.mem_iSup_of_directed _
    (monotone_nat_of_le_succ (diffOpOrderLT_le_add_one f)).directed_le).1 hP

/-- For `f` surjective, if `Q ∘ f` has order `< n` along `f` then `Q` has order `< n` on `A`:
`[Q, f b] ∘ f = [Q ∘ f, b]`. -/
theorem mem_diffOpOrderLT_id_of_comp (f : B →ₐ[k] A) (hf : Function.Surjective f) (n : ℕ) :
    ∀ Q : A →ₗ[k] A, Q ∘ₗ f.toLinearMap ∈ diffOpOrderLT f n →
      Q ∈ diffOpOrderLT (AlgHom.id k A) n := by
  induction n with
  | zero =>
    intro Q hQ
    rw [diffOpOrderLT_zero, Submodule.mem_bot] at hQ ⊢
    refine LinearMap.ext fun a => ?_
    obtain ⟨b, rfl⟩ := hf a
    exact LinearMap.congr_fun hQ b
  | succ n ih =>
    intro Q hQ a
    obtain ⟨b, rfl⟩ := hf a
    refine ih _ ?_
    convert hQ b using 1
    refine LinearMap.ext fun x => ?_
    simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, AlgHom.coe_id, id_eq, map_mul]

/-- For `f` surjective, a `k`-linear `P : B → A` killing `ker f` factors through `f`:
`a ↦ P(b)` for any `b` with `f b = a`. -/
def diffOpAlongFactor (f : B →ₐ[k] A) (hf : Function.Surjective f) (P : B →ₗ[k] A)
    (hP : ∀ g ∈ RingHom.ker f, P g = 0) : A →ₗ[k] A where
  toFun a := P (Function.surjInv hf a)
  map_add' a a' := by
    rw [← map_add, ← sub_eq_zero, ← map_sub]
    exact hP _ (by simp [RingHom.mem_ker, Function.surjInv_eq hf])
  map_smul' c a := by
    rw [RingHom.id_apply, ← map_smul, ← sub_eq_zero, ← map_sub]
    exact hP _ (by simp [RingHom.mem_ker, Function.surjInv_eq hf, map_smul])

/-- `diffOpAlongFactor` is a factorisation: `Q ∘ f = P`. -/
theorem diffOpAlongFactor_comp (f : B →ₐ[k] A) (hf : Function.Surjective f) (P : B →ₗ[k] A)
    (hP : ∀ g ∈ RingHom.ker f, P g = 0) : diffOpAlongFactor f hf P hP ∘ₗ f.toLinearMap = P := by
  refine LinearMap.ext fun b => ?_
  change P (Function.surjInv hf (f b)) = P b
  rw [← sub_eq_zero, ← map_sub]
  exact hP _ (by simp [RingHom.mem_ker, Function.surjInv_eq hf])

/-- For `f` surjective, the class of `w ⊗ P` with `P ∈ F_0 D_{Y→X}` is that of
`(w · Q) ⊗ (1 ⊗ 1)`, where `P = Q ∘ f` with `Q ∈ D_Y` (the balancing relation). -/
theorem exists_rightDirectImageMk_unit_eq (f : B →ₐ[k] A) (hf : Function.Surjective f)
    (N : ModuleCat.{u} (diffOp k A)ᵐᵒᵖ) {P : diffOpAlong f}
    (hP : P ∈ diffOpAlongNormalOrderLE f 0) (w : N) :
    ∃ w' : N, rightDirectImageMk f N (diffOpAlongUnit f) w' = rightDirectImageMk f N P w := by
  have hP' : ∀ g ∈ RingHom.ker f, P.1 g = 0 := fun g hg => hP g (by rwa [zero_add, pow_one])
  set Q := diffOpAlongFactor f hf P.1 hP'
  have hQf := diffOpAlongFactor_comp f hf P.1 hP'
  obtain ⟨n, hn⟩ := exists_mem_diffOpOrderLT f P.2
  have hQ : Q ∈ diffOp k A :=
    Submodule.mem_iSup_of_mem n (mem_diffOpOrderLT_id_of_comp f hf n Q (hQf ▸ hn))
  refine ⟨op (⟨Q, hQ⟩ : diffOp k A) • w, ?_⟩
  have hrel : op (op (⟨Q, hQ⟩ : diffOp k A)) • diffOpAlongUnit f = P := Subtype.ext hQf
  symm
  refine (Submodule.Quotient.eq _).2
    (Submodule.subset_span ⟨⟨op ⟨Q, hQ⟩, diffOpAlongUnit f, w⟩, ?_⟩)
  simp only [hrel]

/-- Test, for a closed immersion (`f` surjective): `ord(v) = 0` exactly when
`v ∈ N ⊗ (1 ⊗ 1)`, i.e. `v` is the class of some `w ⊗ (1 ⊗ 1)`.
Catalogue: rt-con-order-function-stalks-direct-image-i. -/
theorem rightDirectImageOrd_eq_zero_iff (f : B →ₐ[k] A) (hf : Function.Surjective f)
    (N : ModuleCat.{u} (diffOp k A)ᵐᵒᵖ) (v : (rightDirectImage f).obj N) :
    rightDirectImageOrd f N v = 0 ↔ ∃ w, rightDirectImageMk f N (diffOpAlongUnit f) w = v := by
  refine ⟨fun h => ?_, fun ⟨w, hw⟩ => hw ▸ rightDirectImageOrd_mk_unit f N w⟩
  obtain ⟨m, hm⟩ := exists_mem_rightDirectImageOrderLE f N v
  have h0 := (rightDirectImageOrd_le_iff f N hm 0).1 h.le
  clear h hm
  induction h0 using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨P, hP, w, rfl⟩ := hx
    exact exists_rightDirectImageMk_unit_eq f hf N hP w
  | zero =>
    exact ⟨0, by simp only [rightDirectImageMk, tmul_zero, Submodule.Quotient.mk_zero]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨w', rfl⟩ := hy
    exact ⟨w + w', by simp only [rightDirectImageMk, tmul_add, Submodule.Quotient.mk_add]; rfl⟩
  | neg x _ hx =>
    obtain ⟨w, rfl⟩ := hx
    exact ⟨-w, by simp only [rightDirectImageMk, tmul_neg, Submodule.Quotient.mk_neg]; rfl⟩

section Balanced

variable {D E T M G : Type u} [Ring D] [Ring E] [AddCommGroup T] [Module E T] [Module Dᵐᵒᵖ T]
  [SMulCommClass E Dᵐᵒᵖ T] [AddCommGroup M] [Module D M] [AddCommGroup G]

/-- An additive map out of `T ⊗_ℤ M` that is balanced, `Φ((t·d) ⊗ m) = Φ(t ⊗ d·m)`, vanishes on
`balancedRel`, the `E`-span of the balancing relations (`E` only changes `t`). -/
theorem balancedRel_apply_eq_zero (Φ : T ⊗[ℤ] M →+ G)
    (hΦ : ∀ (d : D) (t : T) (m : M), Φ ((op d • t) ⊗ₜ m) = Φ (t ⊗ₜ (d • m)))
    (x : T ⊗[ℤ] M) (hx : x ∈ ModuleCat.balancedRel (D := D) (E := E) T M) : Φ x = 0 := by
  suffices h : ∀ e : E, Φ (e • x) = 0 by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨d, t, m⟩, rfl⟩ := hx
    intro e
    rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_comm e (op d) t,
      map_sub, hΦ, sub_self]
  | zero => intro e; rw [smul_zero, map_zero]
  | add x y _ _ hx hy => intro e; rw [smul_add, map_add, hx, hy, add_zero]
  | smul a x _ hx => intro e; rw [smul_smul, hx]

variable (D E) in
/-- The additive map `T ⊗_D M → G`, `t ⊗ m ↦ Φ(t, m)`, induced by a balanced biadditive `Φ`
(`Φ(t·d, m) = Φ(t, d·m)`); only `ℤ`-linear, so no `E`-module structure on `G` is needed. -/
def balancedLift (Φ : T →+ M →+ G) (hΦ : ∀ (d : D) (t : T) (m : M), Φ (op d • t) m = Φ t (d • m)) :
    T ⊗[ℤ] M ⧸ ModuleCat.balancedRel (D := D) (E := E) T M →+ G :=
  QuotientAddGroup.lift _ (TensorProduct.liftAddHom Φ fun r t m => by
      rw [map_zsmul, AddMonoidHom.coe_smul, Pi.smul_apply, map_zsmul])
    fun x hx => balancedRel_apply_eq_zero (D := D) (E := E) _ (fun d t m => hΦ d t m) x hx

/-- `balancedLift` on the class of `t ⊗ m`. -/
theorem balancedLift_mk (Φ : T →+ M →+ G)
    (hΦ : ∀ (d : D) (t : T) (m : M), Φ (op d • t) m = Φ t (d • m)) (t : T) (m : M) :
    balancedLift D E Φ hΦ (Submodule.Quotient.mk (t ⊗ₜ[ℤ] m)) = Φ t m :=
  rfl

end Balanced

variable (K) in
/-- The biadditive map `(P, R) ↦ R(P(y))` on `D_{0→𝔸¹} × D_pt`, `y` the coordinate of `𝔸¹`. -/
def evalXBil : diffOpAlong (aeval (R := K) (0 : K)) →+ (diffOp K K)ᵐᵒᵖ →+ K :=
  AddMonoidHom.mk' (fun P => AddMonoidHom.mk' (fun R => (R.unop : Module.End K K) (P.1 X))
    fun _ _ => rfl) fun P Q => AddMonoidHom.ext fun R => by
      change (R.unop : Module.End K K) (P.1 X + Q.1 X) = _
      exact map_add _ _ _

variable (K) in
/-- The additive map `i_+(D_pt) → K`, `P ⊗ R ↦ R(P(y))`, for `0 ↪ 𝔸¹`: the action map
`P ⊗ R ↦ R ∘ P` evaluated at the coordinate `y`; balanced since both `(d ∘ P) ⊗ R` and
`P ⊗ (R ∘ d)` go to `R(d(P(y)))`. -/
def evalXDirectImage : (rightDirectImage (aeval (R := K) (0 : K))).obj
    (ModuleCat.of _ (diffOp K K)ᵐᵒᵖ) →+ K :=
  balancedLift (diffOp K K)ᵐᵒᵖ (diffOp K K[X])ᵐᵒᵖ (evalXBil K) fun _ _ _ => rfl

/-- Non-degeneracy of `F_0`: the class of `1 ⊗ (g ↦ g'(0))` in `i_+(D_pt)` for `0 ↪ 𝔸¹` is not
in `F_0 i_+(D_pt)`; every generator of `F_0` kills `y`, so `evalXDirectImage` vanishes on `F_0`,
while it takes the value `1` on this class.
Catalogue: rt-con-order-function-stalks-direct-image-i. -/
theorem rightDirectImageMk_evalDeriv_notMem_zero :
    rightDirectImageMk _ (ModuleCat.of _ (diffOp K K)ᵐᵒᵖ) (evalDeriv K) 1 ∉
      rightDirectImageOrderLE (aeval (R := K) (0 : K)) (ModuleCat.of _ (diffOp K K)ᵐᵒᵖ) 0 := by
  intro h
  have hle : rightDirectImageOrderLE (aeval (R := K) (0 : K))
      (ModuleCat.of _ (diffOp K K)ᵐᵒᵖ) 0 ≤ (evalXDirectImage K).ker := by
    refine AddSubgroup.closure_le _ |>.2 ?_
    rintro _ ⟨P, hP, v, rfl⟩
    have hX : P.1 X = 0 := hP X (by simp)
    change (v.unop : Module.End K K) (P.1 X) = 0
    rw [hX, map_zero]
  have h1 := hle h
  rw [AddMonoidHom.mem_ker] at h1
  change aeval (R := K) (0 : K) (derivative X) = 0 at h1
  simp at h1

/-- Test (non-degeneracy of `ord`): for `0 ↪ 𝔸¹` and `N = D_pt`, the class of `g ↦ g'(0)` in
`i_+(N)` has `ord` exactly `1`, so `ord` is not identically `0` on `i_+(N)`.
Catalogue: rt-con-order-function-stalks-direct-image-i. -/
theorem rightDirectImageOrd_evalDeriv :
    rightDirectImageOrd (aeval (R := K) (0 : K)) (ModuleCat.of _ (diffOp K K)ᵐᵒᵖ)
      (rightDirectImageMk _ (ModuleCat.of _ (diffOp K K)ᵐᵒᵖ) (evalDeriv K) 1) = 1 := by
  have h1 : rightDirectImageMk _ (ModuleCat.of _ (diffOp K K)ᵐᵒᵖ) (evalDeriv K) 1 ∈
      rightDirectImageOrderLE (aeval (R := K) (0 : K)) (ModuleCat.of _ (diffOp K K)ᵐᵒᵖ) 1 :=
    AddSubgroup.subset_closure ⟨evalDeriv K, evalDeriv_mem_one, 1, rfl⟩
  have hle := (rightDirectImageOrd_le_iff _ _ h1 1).2 h1
  have hne : rightDirectImageOrd (aeval (R := K) (0 : K)) (ModuleCat.of _ (diffOp K K)ᵐᵒᵖ)
      (rightDirectImageMk _ (ModuleCat.of _ (diffOp K K)ᵐᵒᵖ) (evalDeriv K) 1) ≠ 0 :=
    fun h0 => rightDirectImageMk_evalDeriv_notMem_zero
      ((rightDirectImageOrd_le_iff _ _ h1 0).1 h0.le)
  omega

end Order

section Concrete

open Polynomial

/-- On `id : ℚ → ℚ`: `α(1 ⊗ 1) = 1`; a sign-flipped `α(P) = -P(1)` gives `-1`.
Catalogue: rt-con-projection-d-x-y-ox. -/
theorem transferProjection_id_diffOpAlongUnit :
    transferProjection (AlgHom.id ℚ ℚ) (diffOpAlongUnit (AlgHom.id ℚ ℚ)) = 1 := by
  simpa using transferProjection_smul_diffOpAlongUnit (AlgHom.id ℚ ℚ) (1 : ℚ)

/-- On `D_{𝔸¹→pt}`, multiplication by the coordinate `y` lies in `C`; a `C` that commuted with the
left `D_X`-action instead would exclude it (`∂ ∘ y ≠ y ∘ ∂`).
Catalogue: rt-def-sheaf-c-local-differential-endomorphisms-d-x-y-commuting-rig. -/
theorem smul_X_mem_transferDiffEnd_ofId :
    DistribSMul.toLinearMap ℚ (diffOpAlong (Algebra.ofId ℚ ℚ[X])) (X : ℚ[X]) ∈
      transferDiffEnd (Algebra.ofId ℚ ℚ[X]) :=
  (smul_mem_transferDiffEnd (Algebra.ofId ℚ ℚ[X]) X).1

/-- Non-instance over `ℚ`: some right-`D_pt`-linear endomorphism of `D_{𝔸¹→pt}` is not in `C`;
a `C` without the differential condition contains every one.
Catalogue: rt-def-sheaf-c-local-differential-endomorphisms-d-x-y-commuting-rig. -/
theorem exists_rightLinear_notMem_transferDiffEnd_rat :
    ∃ S : Module.End ℚ (diffOpAlong (Algebra.ofId ℚ ℚ[X])),
      (∀ (R : (diffOp ℚ ℚ)ᵐᵒᵖ) (P : diffOpAlong (Algebra.ofId ℚ ℚ[X])), S (R • P) = R • S P) ∧
        S ∉ transferDiffEnd (Algebra.ofId ℚ ℚ[X]) :=
  exists_rightLinear_notMem_transferDiffEnd

/-- For every coordinate system on `𝔸¹_ℚ` with its one coordinate normal, `E f = f`; an `E`
summed over the (absent) tangential coordinates is `0`.
Catalogue: rt-con-operator-e-f-j-d-j-attached-coordinates-vanishing-y. -/
theorem normalEuler_coord_inr_line :
    ∀ c : AdaptedCoordinates ℚ (MvPolynomial Unit ℚ) Empty Unit,
      c.normalEuler (c.coord (.inr ())) = c.coord (.inr ()) :=
  fun c => normalEuler_coord_inr c ()

/-- For `id : ℚ → ℚ` (`I_Y = 0`), `1 ⊗ 1 ∈ F_0 D_{Y→X}`; an `F_n` killing `I_Y^n` instead of
`I_Y^{n+1}` would require `1 ⊗ 1` to kill `I_Y^0 = (1)`.
Catalogue: rt-con-order-function-stalks-direct-image-i. -/
theorem diffOpAlongUnit_id_mem_diffOpAlongNormalOrderLE_zero :
    diffOpAlongUnit (AlgHom.id ℚ ℚ) ∈ diffOpAlongNormalOrderLE (AlgHom.id ℚ ℚ) 0 :=
  fun g hg => by
    change AlgHom.id ℚ ℚ g = 0
    simpa using hg

/-- Over `ℚ`, with `g ↦ g'(0)` written out: its class in `i_+(D_pt)` for `0 ↪ 𝔸¹` has
`ord = 1`; an `ord` taken as `sSup` of the upward-closed `{n | v ∈ F_n}` is `0`.
Catalogue: rt-con-order-function-stalks-direct-image-i. -/
theorem rightDirectImageOrd_aeval_derivative_rat
    (h : (aeval (R := ℚ) (0 : ℚ)).toLinearMap ∘ₗ derivative ∈
      diffOpAlong (aeval (R := ℚ) (0 : ℚ))) :
    rightDirectImageOrd (aeval (R := ℚ) (0 : ℚ)) (ModuleCat.of _ (diffOp ℚ ℚ)ᵐᵒᵖ)
      (rightDirectImageMk _ (ModuleCat.of _ (diffOp ℚ ℚ)ᵐᵒᵖ) ⟨_, h⟩ 1) = 1 :=
  rightDirectImageOrd_evalDeriv

end Concrete

end Algebra
