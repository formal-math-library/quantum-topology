import Canon.Lemmas.ComplementaryLemmas.WeakHopf.Counital

/-!
# The antipode of a weak Hopf algebra

The antipode reverses products: both `S(gh)` and `S(h)S(g)` are inverse to the multiplication for
the convolution product of maps from `A ⊗ A` to `A`. On the source base it is the target counital
map, and the other way round.
-/

open Coalgebra TensorProduct WithConv WeakHopfAlgebra

namespace ComplementaryLemmas.WeakHopf

variable {R A : Type*} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]

/-- The first projection of a tensor square of coalgebras. -/
noncomputable def proj₁ (R A : Type*) [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A] :
    A ⊗[R] A →ₗc[R] A :=
  (Coalgebra.TensorProduct.rid R R A).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (CoalgHom.id R A) (counitCoalgHom R A))

/-- The second projection of a tensor square of coalgebras. -/
noncomputable def proj₂ (R A : Type*) [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A] :
    A ⊗[R] A →ₗc[R] A :=
  (Coalgebra.TensorProduct.lid R A).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (counitCoalgHom R A) (CoalgHom.id R A))

theorem proj₁_tmul (a b : A) : proj₁ R A (a ⊗ₜ b) = counit (R := R) b • a := rfl

theorem proj₂_tmul (a b : A) : proj₂ R A (a ⊗ₜ b) = counit (R := R) a • b := rfl

/-- A linear map read on the first factor. -/
noncomputable def onFst (u : WithConv (A →ₗ[R] A)) : WithConv (A ⊗[R] A →ₗ[R] A) :=
  toConv (u.ofConv ∘ₗ (proj₁ R A).toLinearMap)

/-- A linear map read on the second factor. -/
noncomputable def onSnd (u : WithConv (A →ₗ[R] A)) : WithConv (A ⊗[R] A →ₗ[R] A) :=
  toConv (u.ofConv ∘ₗ (proj₂ R A).toLinearMap)

theorem onFst_mul (u v : WithConv (A →ₗ[R] A)) : onFst (u * v) = onFst u * onFst v :=
  congrArg toConv (LinearMap.convMul_comp_coalgHom_distrib u v (proj₁ R A))

theorem onSnd_mul (u v : WithConv (A →ₗ[R] A)) : onSnd (u * v) = onSnd u * onSnd v :=
  congrArg toConv (LinearMap.convMul_comp_coalgHom_distrib u v (proj₂ R A))

theorem onFst_mul_onSnd_apply (u v : WithConv (A →ₗ[R] A)) (g h : A) :
    (onFst u * onSnd v) (g ⊗ₜ[R] h) = u g * v h := by
  have key : ∀ s t : A ⊗[R] A, LinearMap.mul' R A (TensorProduct.map
      (u.ofConv ∘ₗ (proj₁ R A).toLinearMap) (v.ofConv ∘ₗ (proj₂ R A).toLinearMap)
      (AlgebraTensorModule.tensorTensorTensorComm R R R R A A A A (s ⊗ₜ t))) =
      u.ofConv (TensorProduct.rid R A ((counit (R := R) (A := A)).lTensor A s)) *
        v.ofConv (TensorProduct.lid R A ((counit (R := R) (A := A)).rTensor A t)) := by
    intro s t
    induction s with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, add_mul, hx, hy]
    | tmul a b =>
      induction t with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, mul_add, hx, hy]
      | tmul c d => simp [proj₁_tmul, proj₂_tmul, smul_smul, mul_comm]
  refine (key _ _).trans ?_
  simp

theorem onSnd_mul_onFst_apply (u v : WithConv (A →ₗ[R] A)) (g h : A) :
    (onSnd v * onFst u) (g ⊗ₜ[R] h) = v h * u g := by
  have key : ∀ s t : A ⊗[R] A, LinearMap.mul' R A (TensorProduct.map
      (v.ofConv ∘ₗ (proj₂ R A).toLinearMap) (u.ofConv ∘ₗ (proj₁ R A).toLinearMap)
      (AlgebraTensorModule.tensorTensorTensorComm R R R R A A A A (s ⊗ₜ t))) =
      v.ofConv (TensorProduct.rid R A ((counit (R := R) (A := A)).lTensor A t)) *
        u.ofConv (TensorProduct.lid R A ((counit (R := R) (A := A)).rTensor A s)) := by
    intro s t
    induction s with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, mul_add, hx, hy]
    | tmul a b =>
      induction t with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, add_mul, hx, hy]
      | tmul c d => simp [proj₁_tmul, proj₂_tmul, smul_smul, mul_comm]
  refine (key _ _).trans ?_
  simp

theorem mul_onFst_apply (F : WithConv (A ⊗[R] A →ₗ[R] A)) (w : WithConv (A →ₗ[R] A)) (g h : A) :
    (F * onFst w) (g ⊗ₜ[R] h) = LinearMap.mul' R A (TensorProduct.map
      (F.ofConv ∘ₗ (TensorProduct.mk R A A).flip h) w.ofConv (comul g)) := by
  have key : ∀ s t : A ⊗[R] A, LinearMap.mul' R A (TensorProduct.map F.ofConv
      (w.ofConv ∘ₗ (proj₁ R A).toLinearMap)
      (AlgebraTensorModule.tensorTensorTensorComm R R R R A A A A (s ⊗ₜ t))) =
      LinearMap.mul' R A (TensorProduct.map (F.ofConv ∘ₗ (TensorProduct.mk R A A).flip
        (TensorProduct.rid R A ((counit (R := R) (A := A)).lTensor A t))) w.ofConv s) := by
    intro s t
    induction s with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul a b =>
      induction t with
      | zero => simp
      | add x y hx hy => simp_all [tmul_add, add_mul]
      | tmul c d => simp [proj₁_tmul]
  refine (key _ _).trans ?_
  simp

theorem onSnd_mul_apply (F : WithConv (A ⊗[R] A →ₗ[R] A)) (w : WithConv (A →ₗ[R] A)) (g h : A) :
    (onSnd w * F) (g ⊗ₜ[R] h) = LinearMap.mul' R A (TensorProduct.map
      w.ofConv (F.ofConv ∘ₗ TensorProduct.mk R A A g) (comul h)) := by
  have key : ∀ s t : A ⊗[R] A, LinearMap.mul' R A (TensorProduct.map
      (w.ofConv ∘ₗ (proj₂ R A).toLinearMap) F.ofConv
      (AlgebraTensorModule.tensorTensorTensorComm R R R R A A A A (s ⊗ₜ t))) =
      LinearMap.mul' R A (TensorProduct.map w.ofConv (F.ofConv ∘ₗ TensorProduct.mk R A A
        (TensorProduct.lid R A ((counit (R := R) (A := A)).rTensor A s))) t) := by
    intro s t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul c d =>
      induction s with
      | zero => simp
      | add x y hx hy => simp_all [add_tmul, mul_add]
      | tmul a b => simp [proj₂_tmul, ← TensorProduct.smul_tmul']
  refine (key _ _).trans ?_
  simp

/-- The multiplication respects the comultiplication. -/
theorem comp_mul'_mul (u v : WithConv (A →ₗ[R] A)) :
    toConv (u.ofConv ∘ₗ LinearMap.mul' R A) * toConv (v.ofConv ∘ₗ LinearMap.mul' R A) =
      toConv ((u * v).ofConv ∘ₗ LinearMap.mul' R A) := by
  have key : ∀ s t : A ⊗[R] A, TensorProduct.map
      (u.ofConv ∘ₗ LinearMap.mul' R A) (v.ofConv ∘ₗ LinearMap.mul' R A)
      (AlgebraTensorModule.tensorTensorTensorComm R R R R A A A A (s ⊗ₜ t)) =
      TensorProduct.map u.ofConv v.ofConv (s * t) := by
    intro s t
    induction s with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, add_mul, hx, hy]
    | tmul a b =>
      induction t with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, mul_add, hx, hy]
      | tmul c d => simp
  refine congrArg toConv (TensorProduct.ext' fun g h => ?_)
  refine (congrArg (LinearMap.mul' R A) (key _ _)).trans ?_
  rw [← comul_mul]
  rfl

section Antipode

variable (R A)

theorem conv_id_mul_antipode :
    toConv LinearMap.id * toConv (antipode R (A := A)) = toConv (targetCounitalMap R A) :=
  congrArg toConv (LinearMap.ext fun h => mul_antipode_lTensor_comul h)

theorem conv_antipode_mul_id :
    toConv (antipode R (A := A)) * toConv LinearMap.id = toConv (sourceCounitalMap R A) :=
  congrArg toConv (LinearMap.ext fun h => mul_antipode_rTensor_comul h)

theorem conv_antipode_mul_id_mul_antipode :
    toConv (antipode R (A := A)) * toConv LinearMap.id * toConv (antipode R) =
      toConv (antipode R) := by
  refine congrArg toConv (LinearMap.ext fun h => ?_)
  refine Eq.trans ?_ (antipode_mul_antipode (R := R) h)
  have key : ∀ s : A ⊗[R] A, TensorProduct.map
      (toConv (antipode R (A := A)) * toConv LinearMap.id).ofConv (antipode R) s =
      TensorProduct.map (LinearMap.mul' R A ∘ₗ (antipode R).rTensor A) (antipode R)
        ((comul (R := R)).rTensor A s) := by
    intro s
    induction s with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => rfl
  exact congrArg (LinearMap.mul' R A) (key _)

/-- `a₁ z S(a₂) = ε_t(a z)` for `z` in the target base. -/
theorem mul_antipode_of_mem_target {R A : Type*} [CommSemiring R] [Semiring A]
    [WeakHopfAlgebra R A] (a : A) {z : A} (hz : z ∈ LinearMap.range (targetCounitalMap R A)) :
    LinearMap.mul' R A (TensorProduct.map (LinearMap.mulRight R z) (antipode R) (comul a)) =
      targetCounitalMap R A (a * z) := by
  rw [← mul_antipode_lTensor_comul, comul_mul, comul_of_mem_target' hz, ← mul_assoc,
    comul_mul_comul_one]
  generalize comul (R := R) a = t
  induction t with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | tmul a b => simp

/-- `S(a₁) y a₂ = ε_s(y a)` for `y` in the source base. -/
theorem antipode_mul_of_mem_source {R A : Type*} [CommSemiring R] [Semiring A]
    [WeakHopfAlgebra R A] {y : A} (hy : y ∈ LinearMap.range (sourceCounitalMap R A)) (a : A) :
    LinearMap.mul' R A (TensorProduct.map (antipode R) (LinearMap.mulLeft R y) (comul a)) =
      sourceCounitalMap R A (y * a) := by
  rw [← mul_antipode_rTensor_comul, comul_mul, comul_of_mem_source hy, mul_assoc,
    comul_one_mul_comul]
  generalize comul (R := R) a = t
  induction t with
  | zero => simp
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | tmul a b => simp

/-- The antipode of a weak Hopf algebra reverses products. -/
theorem antipode_mul {R A : Type*} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A] (g h : A) :
    antipode R (g * h) = antipode R h * antipode R g := by
  let I : WithConv (A →ₗ[R] A) := toConv LinearMap.id
  let S : WithConv (A →ₗ[R] A) := toConv (antipode R)
  let Et : WithConv (A →ₗ[R] A) := toConv (targetCounitalMap R A)
  let Es : WithConv (A →ₗ[R] A) := toConv (sourceCounitalMap R A)
  let M : WithConv (A ⊗[R] A →ₗ[R] A) := toConv (LinearMap.mul' R A)
  let P : WithConv (A ⊗[R] A →ₗ[R] A) := toConv (antipode R ∘ₗ LinearMap.mul' R A)
  let Q : WithConv (A ⊗[R] A →ₗ[R] A) := onSnd S * onFst S
  have hIS : I * S = Et := conv_id_mul_antipode R A
  have hSI : S * I = Es := conv_antipode_mul_id R A
  have hSIS : S * I * S = S := conv_antipode_mul_id_mul_antipode R A
  have hM : M = onFst I * onSnd I := by
    refine congrArg toConv (TensorProduct.ext' fun a b => ?_)
    exact (onFst_mul_onSnd_apply I I a b).symm
  have hMP : M * P = toConv (targetCounitalMap R A ∘ₗ LinearMap.mul' R A) :=
    (comp_mul'_mul I S).trans (by rw [hIS])
  have hPM : P * M = toConv (sourceCounitalMap R A ∘ₗ LinearMap.mul' R A) :=
    (comp_mul'_mul S I).trans (by rw [hSI])
  have hPMP : P * M * P = P := by
    have h1 : P * M = toConv ((S * I).ofConv ∘ₗ LinearMap.mul' R A) := comp_mul'_mul S I
    rw [h1]
    refine (comp_mul'_mul (S * I) S).trans ?_
    rw [hSIS]
  have hMQ : M * Q = toConv (targetCounitalMap R A ∘ₗ LinearMap.mul' R A) := by
    have h1 : M * Q = onFst I * onSnd Et * onFst S := by
      rw [hM, ← hIS, onSnd_mul]
      simp only [Q, mul_assoc]
    rw [h1]
    refine congrArg toConv (TensorProduct.ext' fun a b => ?_)
    refine (mul_onFst_apply (onFst I * onSnd Et) S a b).trans ?_
    have h2 : (onFst I * onSnd Et).ofConv ∘ₗ (TensorProduct.mk R A A).flip b =
        LinearMap.mulRight R (targetCounitalMap R A b) :=
      LinearMap.ext fun c => onFst_mul_onSnd_apply I Et c b
    rw [h2]
    refine (mul_antipode_of_mem_target a (LinearMap.mem_range_self _ b)).trans ?_
    rw [targetCounitalMap_mul_targetCounitalMap]
    rfl
  have hQM : Q * M = toConv (sourceCounitalMap R A ∘ₗ LinearMap.mul' R A) := by
    have h1 : Q * M = onSnd S * (onFst Es * onSnd I) := by
      rw [hM, ← hSI, onFst_mul]
      simp only [Q, mul_assoc]
    rw [h1]
    refine congrArg toConv (TensorProduct.ext' fun a b => ?_)
    refine (onSnd_mul_apply (onFst Es * onSnd I) S a b).trans ?_
    have h2 : (onFst Es * onSnd I).ofConv ∘ₗ TensorProduct.mk R A A a =
        LinearMap.mulLeft R (sourceCounitalMap R A a) :=
      LinearMap.ext fun c => onFst_mul_onSnd_apply Es I a c
    rw [h2]
    refine (antipode_mul_of_mem_source (LinearMap.mem_range_self _ a) b).trans ?_
    rw [sourceCounitalMap_sourceCounitalMap_mul]
    rfl
  have hcomm : onFst Es * onSnd Et = onSnd Et * onFst Es := by
    refine congrArg toConv (TensorProduct.ext' fun a b => ?_)
    refine (onFst_mul_onSnd_apply Es Et a b).trans (Eq.trans ?_
      (onSnd_mul_onFst_apply Es Et a b).symm)
    exact (mul_comm_of_mem (LinearMap.mem_range_self _ b) (LinearMap.mem_range_self _ a)).symm
  have hQMQ : Q * M * Q = Q := by
    calc Q * M * Q = onSnd S * (onFst (S * I) * onSnd (I * S)) * onFst S := by
          rw [hM, onFst_mul, onSnd_mul]
          simp only [Q, mul_assoc]
      _ = onSnd (S * (I * S)) * onFst (S * I * S) := by
          rw [hIS, hSI, hcomm, onSnd_mul, onFst_mul]
          simp only [mul_assoc]
      _ = Q := by rw [← mul_assoc, hSIS]
  have key : P = Q := by
    rw [← hPMP, mul_assoc, hMP, ← hMQ, ← mul_assoc, hPM, ← hQM, hQMQ]
  have := congrArg (fun F : WithConv (A ⊗[R] A →ₗ[R] A) => F (g ⊗ₜ[R] h)) key
  exact this.trans (onSnd_mul_onFst_apply S S g h)

end Antipode

section Values

variable {y z : A}

theorem comul_one_eq_lTensor :
    (targetCounitalMap R A).lTensor A (comul 1) = comul (R := R) (1 : A) := by
  rw [lTensor_targetCounitalMap_comul, ← Algebra.TensorProduct.one_def, mul_one]

theorem comul_one_eq_rTensor :
    (sourceCounitalMap R A).rTensor A (comul 1) = comul (R := R) (1 : A) := by
  rw [rTensor_sourceCounitalMap_comul, ← Algebra.TensorProduct.one_def, one_mul]

theorem targetCounitalMap_one : targetCounitalMap R A 1 = 1 := by
  simp only [targetCounitalMap, LinearMap.comp_apply, LinearMap.flip_apply, mk_apply,
    LinearMap.mulLeft_apply, ← Algebra.TensorProduct.one_def, mul_one, rTensor_counit_comul]
  simp [Algebra.TensorProduct.one_def]

theorem sourceCounitalMap_one : sourceCounitalMap R A 1 = 1 := by
  simp only [sourceCounitalMap, LinearMap.comp_apply, mk_apply,
    LinearMap.mulRight_apply, ← Algebra.TensorProduct.one_def, one_mul, lTensor_counit_comul]
  simp [Algebra.TensorProduct.one_def]

theorem one_mem_source : (1 : A) ∈ LinearMap.range (sourceCounitalMap R A) :=
  ⟨1, sourceCounitalMap_one⟩

/-- On the source base the antipode is the target counital map. -/
theorem targetCounitalMap_of_mem_source (hy : y ∈ LinearMap.range (sourceCounitalMap R A)) :
    targetCounitalMap R A y = antipode R y := by
  have key : ∀ t : A ⊗[R] A, LinearMap.mul' R A ((antipode R).lTensor A ((1 ⊗ₜ[R] y) * t)) =
      LinearMap.mul' R A ((antipode R).lTensor A t) * antipode R y := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, add_mul, hx, hy]
    | tmul a b => simp [antipode_mul, mul_assoc]
  rw [← mul_antipode_lTensor_comul, comul_of_mem_source hy, key, mul_antipode_lTensor_comul,
    targetCounitalMap_one, one_mul]

/-- On the target base the antipode is the source counital map. -/
theorem sourceCounitalMap_of_mem_target (hz : z ∈ LinearMap.range (targetCounitalMap R A)) :
    sourceCounitalMap R A z = antipode R z := by
  have key : ∀ t : A ⊗[R] A, LinearMap.mul' R A ((antipode R).rTensor A (t * (z ⊗ₜ[R] 1))) =
      antipode R z * LinearMap.mul' R A ((antipode R).rTensor A t) := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, add_mul, hx, hy]
    | tmul a b => simp [antipode_mul, mul_assoc]
  rw [← mul_antipode_rTensor_comul, comul_of_mem_target' hz, key, mul_antipode_rTensor_comul,
    sourceCounitalMap_one, mul_one]

theorem antipode_one : antipode R (1 : A) = 1 := by
  rw [← targetCounitalMap_of_mem_source one_mem_source, targetCounitalMap_one]

/-- `h₁ ⊗ ε_s(h₂) = h 1₁ ⊗ S(1₂)`. -/
theorem lTensor_sourceCounitalMap_comul (h : A) :
    (sourceCounitalMap R A).lTensor A (comul h) =
      (h ⊗ₜ[R] 1) * (antipode R).lTensor A (comul 1) := by
  have h1 : (antipode R).lTensor A (comul (R := R) (1 : A)) =
      (sourceCounitalMap R A).lTensor A (comul 1) := by
    rw [← comul_one_eq_lTensor, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
    congr 2
    exact LinearMap.ext fun a =>
      (sourceCounitalMap_of_mem_target (LinearMap.mem_range_self _ a)).symm
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (comul (R := R) (1 : A))
  have h2 : ∀ a : A, sourceCounitalMap R A a = ∑ i ∈ S, counit (R := R) (a * i.2) • i.1 := by
    intro a
    rw [sourceCounitalMap_eq, hS, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [rightSlice_tmul]
  have h3 : ∀ t : A ⊗[R] A, (sourceCounitalMap R A).lTensor A t =
      ∑ i ∈ S, rightSlice (counit (R := R) ∘ₗ LinearMap.mulRight R i.2) t ⊗ₜ i.1 := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_tmul, Finset.sum_add_distrib, hx, hy]
    | tmul a b => simp [h2, rightSlice_tmul, tmul_sum, TensorProduct.smul_tmul']
  rw [h1, h3, h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rightSlice_comul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- `ε_t(h₁) ⊗ h₂ = S(1₁) ⊗ 1₂ h`. -/
theorem rTensor_targetCounitalMap_comul (h : A) :
    (targetCounitalMap R A).rTensor A (comul h) =
      (antipode R).rTensor A (comul 1) * (1 ⊗ₜ[R] h) := by
  have h1 : (antipode R).rTensor A (comul (R := R) (1 : A)) =
      (targetCounitalMap R A).rTensor A (comul 1) := by
    rw [← comul_one_eq_rTensor, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
    congr 2
    exact LinearMap.ext fun a =>
      (targetCounitalMap_of_mem_source (LinearMap.mem_range_self _ a)).symm
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (comul (R := R) (1 : A))
  have h2 : ∀ a : A, targetCounitalMap R A a = ∑ i ∈ S, counit (R := R) (i.1 * a) • i.2 := by
    intro a
    rw [targetCounitalMap_eq, hS, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [leftSlice_tmul]
  have h3 : ∀ t : A ⊗[R] A, (targetCounitalMap R A).rTensor A t =
      ∑ i ∈ S, i.2 ⊗ₜ leftSlice (counit (R := R) ∘ₗ LinearMap.mulLeft R i.1) t := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, tmul_add, Finset.sum_add_distrib, hx, hy]
    | tmul a b => simp [h2, leftSlice_tmul, sum_tmul, TensorProduct.smul_tmul]
  rw [h1, h3, h3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [leftSlice_comul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- `1₁ ⊗ z 1₂ = S(z) 1₁ ⊗ 1₂` for `z` in the target base. -/
theorem one_tmul_mul_comul_one (hz : z ∈ LinearMap.range (targetCounitalMap R A)) :
    (1 ⊗ₜ[R] z) * comul (R := R) (1 : A) = (antipode R z ⊗ₜ[R] 1) * comul 1 := by
  have key : ∀ t : A ⊗[R] A, (sourceCounitalMap R A).rTensor A
      ((z ⊗ₜ[R] 1) * (sourceCounitalMap R A).rTensor A t) =
        (antipode R z ⊗ₜ[R] 1) * (sourceCounitalMap R A).rTensor A t := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul a b =>
      simp [sourceCounitalMap_mul _ (LinearMap.mem_range_self _ a),
        sourceCounitalMap_of_mem_target hz]
  have h1 := key (comul 1)
  rw [comul_one_eq_rTensor, ← comul_of_mem_target hz, rTensor_sourceCounitalMap_comul] at h1
  exact h1

end Values

end ComplementaryLemmas.WeakHopf
