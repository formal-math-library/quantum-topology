import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Growth
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Lift
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The product of two differential frames

For algebras `A`, `B` over a field `k` with differential frames of rings `D`, `D'` of ranks `m`,
`n`, the ring `D ⊗ D'` has a frame of rank `m + n` over `A ⊗ B`: the derivations are those of the
factors extended by zero, and coordinates of the factors give coordinates.

## Main results

* `DifferentialFrame.prod`: the product frame.
* `DifferentialFrame.prod_coeff_algebraMap`: the ground field acts through the functions.
* `DifferentialFrame.prod_der_append`: coordinates of the factors are coordinates.
* `DifferentialFrame.adjoin_prod_eq_top`: generators of the factors generate.
-/

noncomputable section

open MvPolynomial TensorProduct

namespace DifferentialFrame

variable {k A D B E : Type*} [Field k] [CommRing A] [Algebra k A] [Ring D] [Algebra k D]
  [CommRing B] [Algebra k B] [Ring E] [Algebra k E] {m n : ℕ}
  {Φ : DifferentialFrame A D m} {Ψ : DifferentialFrame B E n}
  (hΦ : ∀ c, Φ.coeff (algebraMap k A c) = algebraMap k D c)
  (hΨ : ∀ c, Ψ.coeff (algebraMap k B c) = algebraMap k E c)

/-- Functions as operators, over the ground field. -/
def coeffAlgHom : A →ₐ[k] D :=
  { Φ.coeff with commutes' := hΦ }

@[simp]
theorem coeffAlgHom_apply (a : A) : coeffAlgHom hΦ a = Φ.coeff a :=
  rfl

include hΦ in
/-- The derivations of a frame kill the ground field. -/
theorem der_algebraMap (i : Fin m) (c : k) : Φ.der i (algebraMap k A c) = 0 := by
  refine Φ.coeff_injective ?_
  have h := Φ.op_coeff i (algebraMap k A c)
  rw [hΦ, Algebra.commutes] at h
  rw [map_zero]
  exact left_eq_add.1 h

/-- A derivation of the frame as a linear map over the ground field. -/
def derLinear (i : Fin m) : A →ₗ[k] A where
  toFun := Φ.der i
  map_add' := map_add _
  map_smul' c a := by
    rw [Algebra.smul_def, Derivation.leibniz, der_algebraMap hΦ, smul_zero, add_zero, smul_eq_mul,
      ← Algebra.smul_def, RingHom.id_apply]

/-- The derivations of the first factor, extended to the product. -/
def derLeft (i : Fin m) : Derivation ℤ (A ⊗[k] B) (A ⊗[k] B) :=
  Derivation.mk' ((derLinear hΦ i).rTensor B).toAddMonoidHom.toIntLinearMap fun x y => by
    change (derLinear hΦ i).rTensor B (x * y) =
      x * (derLinear hΦ i).rTensor B y + y * (derLinear hΦ i).rTensor B x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [add_mul, mul_add, map_add, ha, hb]; abel
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => simp only [add_mul, mul_add, map_add, hc, hd]; abel
      | tmul c d =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, derLinear,
          LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, add_tmul]
        rw [mul_comm d b]

/-- The derivations of the second factor, extended to the product. -/
def derRight (i : Fin n) : Derivation ℤ (A ⊗[k] B) (A ⊗[k] B) :=
  Derivation.mk' ((derLinear hΨ i).lTensor A).toAddMonoidHom.toIntLinearMap fun x y => by
    change (derLinear hΨ i).lTensor A (x * y) =
      x * (derLinear hΨ i).lTensor A y + y * (derLinear hΨ i).lTensor A x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [add_mul, mul_add, map_add, ha, hb]; abel
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => simp only [add_mul, mul_add, map_add, hc, hd]; abel
      | tmul c d =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, derLinear,
          LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, tmul_add]
        rw [mul_comm c a]

@[simp]
theorem derLeft_tmul (i : Fin m) (a : A) (b : B) :
    derLeft hΦ i (a ⊗ₜ[k] b) = Φ.der i a ⊗ₜ b :=
  rfl

@[simp]
theorem derRight_tmul (i : Fin n) (a : A) (b : B) :
    derRight hΨ i (a ⊗ₜ[k] b) = a ⊗ₜ Ψ.der i b :=
  rfl

variable (Φ Ψ) in
/-- The operators of the product frame. -/
def prodOp : Fin (m + n) → D ⊗[k] E :=
  Fin.append (fun i => Φ.op i ⊗ₜ 1) fun i => 1 ⊗ₜ Ψ.op i

omit [Algebra k A] [Algebra k B] in
variable (k Φ Ψ) in
theorem prodOp_commute (i j : Fin (m + n)) :
    Commute (prodOp (k := k) Φ Ψ i) (prodOp (k := k) Φ Ψ j) := by
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [prodOp, Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
      (Φ.op_commute _ _).eq, (Ψ.op_commute _ _).eq]

/-- The functions of the product frame. -/
def prodCoeff : A ⊗[k] B →ₐ[k] D ⊗[k] E :=
  Algebra.TensorProduct.map (coeffAlgHom hΦ) (coeffAlgHom hΨ)

omit [Algebra k A] [Algebra k B] in
variable (k Φ Ψ) in
theorem monomialHom_prodOp (α : Fin m →₀ ℕ) (β : Fin n →₀ ℕ) :
    monomialHom (prodOp (k := k) Φ Ψ) (prodOp_commute k Φ Ψ)
        (Multiplicative.ofAdd (α.mapDomain (Fin.castAdd n) + β.mapDomain (Fin.natAdd m))) =
      Φ.opMonomial α ⊗ₜ Ψ.opMonomial β := by
  have hl : (monomialHom (prodOp (k := k) Φ Ψ) (prodOp_commute k Φ Ψ)).comp
      (AddMonoidHom.toMultiplicative (Finsupp.mapDomain.addMonoidHom (Fin.castAdd n))) =
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := E)).toMonoidHom.comp
        (monomialHom Φ.op Φ.op_commute) := by
    refine Finsupp.mulHom_ext fun i p => ?_
    induction p with
    | zero => rw [Finsupp.single_zero, ofAdd_zero, map_one, map_one]
    | succ p ih =>
      rw [Finsupp.single_add, ofAdd_add, map_mul, map_mul, ih]
      congr 1
      simp [monomialHom_single_one, prodOp]
  have hr : (monomialHom (prodOp (k := k) Φ Ψ) (prodOp_commute k Φ Ψ)).comp
      (AddMonoidHom.toMultiplicative (Finsupp.mapDomain.addMonoidHom (Fin.natAdd m))) =
      (Algebra.TensorProduct.includeRight (R := k) (A := D)).toMonoidHom.comp
        (monomialHom Ψ.op Ψ.op_commute) := by
    refine Finsupp.mulHom_ext fun i p => ?_
    induction p with
    | zero => rw [Finsupp.single_zero, ofAdd_zero, map_one, map_one]
    | succ p ih =>
      rw [Finsupp.single_add, ofAdd_add, map_mul, map_mul, ih]
      congr 1
      simp [monomialHom_single_one, prodOp]
  have e₁ := DFunLike.congr_fun hl (Multiplicative.ofAdd α)
  have e₂ := DFunLike.congr_fun hr (Multiplicative.ofAdd β)
  simp only [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
    Finsupp.mapDomain.addMonoidHom_apply] at e₁ e₂
  rw [ofAdd_add, map_mul, e₁, e₂]
  simp [opMonomial]

variable (k A B m n) in
/-- Symbols of the two factors as symbols of the product. -/
def symbolTensor :
    MvPolynomial (Fin m) A ⊗[k] MvPolynomial (Fin n) B →ₐ[k]
      MvPolynomial (Fin (m + n)) (A ⊗[k] B) :=
  Algebra.TensorProduct.lift
    (((rename (Fin.castAdd n)).restrictScalars k).comp
      (mapAlgHom (Algebra.TensorProduct.includeLeft (S := k))))
    (((rename (Fin.natAdd m)).restrictScalars k).comp
      (mapAlgHom Algebra.TensorProduct.includeRight))
    fun _ _ => Commute.all _ _

theorem symbolTensor_monomial (α : Fin m →₀ ℕ) (β : Fin n →₀ ℕ) (a : A) (b : B) :
    symbolTensor k A B m n (monomial α a ⊗ₜ monomial β b) =
      monomial (α.mapDomain (Fin.castAdd n) + β.mapDomain (Fin.natAdd m)) (a ⊗ₜ b) := by
  simp [symbolTensor, map_monomial, rename_monomial, monomial_mul]

variable (k A B m n) in
theorem symbolTensor_surjective : Function.Surjective (symbolTensor k A B m n) := by
  rw [← AlgHom.range_eq_top, eq_top_iff]
  rintro s -
  induction s using MvPolynomial.induction_on with
  | C c =>
    induction c using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul a b => exact ⟨C a ⊗ₜ C b, by simp [symbolTensor, ← map_mul]⟩
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp =>
    refine mul_mem hp ?_
    induction i using Fin.addCases with
    | left i => exact ⟨X i ⊗ₜ 1, by simp [symbolTensor]⟩
    | right i => exact ⟨1 ⊗ₜ X i, by simp [symbolTensor]⟩

theorem prod_normalForm_bijective :
    Function.Bijective (normalFormHom (prodCoeff hΦ hΨ).toRingHom (prodOp Φ Ψ)
      (prodOp_commute k Φ Ψ)) := by
  let eΦ : MvPolynomial (Fin m) A ≃ₗ[k] D := { Φ.nf with map_smul' := nf_smul hΦ }
  let eΨ : MvPolynomial (Fin n) B ≃ₗ[k] E := { Ψ.nf with map_smul' := nf_smul hΨ }
  let e := TensorProduct.congr eΦ eΨ
  let F := normalFormHom (prodCoeff hΦ hΨ).toRingHom (prodOp Φ Ψ) (prodOp_commute k Φ Ψ)
  have key : ∀ z, F (symbolTensor k A B m n z) = e z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul p q =>
      induction p using MvPolynomial.induction_on' with
      | add p p' hp hp' => rw [add_tmul, map_add, map_add, map_add, hp, hp']
      | monomial α a =>
        induction q using MvPolynomial.induction_on' with
        | add q q' hq hq' => rw [tmul_add, map_add, map_add, map_add, hq, hq']
        | monomial β b =>
          rw [symbolTensor_monomial]
          refine (AddMonoidAlgebra.liftNC_single _ _ _ _).trans ?_
          rw [monomialHom_prodOp k Φ Ψ]
          simp [e, eΦ, eΨ, prodCoeff, Algebra.TensorProduct.tmul_mul_tmul]
  refine ⟨fun x y h => ?_, fun P => ⟨_, (key (e.symm P)).trans (e.apply_symm_apply P)⟩⟩
  obtain ⟨x, rfl⟩ := symbolTensor_surjective k A B m n x
  obtain ⟨y, rfl⟩ := symbolTensor_surjective k A B m n y
  change F _ = F _ at h
  rw [key, key] at h
  rw [e.injective h]

/-- The product of two frames. -/
def prod : DifferentialFrame (A ⊗[k] B) (D ⊗[k] E) (m + n) where
  coeff := (prodCoeff hΦ hΨ).toRingHom
  der := Fin.append (derLeft hΦ) (derRight hΨ)
  op := prodOp Φ Ψ
  op_commute := prodOp_commute k Φ Ψ
  op_coeff i f := by
    induction f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, mul_add, add_mul] at hx hy ⊢
      rw [hx, hy]
      abel
    | tmul a b =>
      induction i using Fin.addCases with
      | left i =>
        erw [Fin.append_left, derLeft_tmul]
        simp [prodOp, prodCoeff, Algebra.TensorProduct.tmul_mul_tmul, Φ.op_coeff, add_tmul]
      | right i =>
        erw [Fin.append_right, derRight_tmul]
        simp [prodOp, prodCoeff, Algebra.TensorProduct.tmul_mul_tmul, Ψ.op_coeff, tmul_add]
  normalForm_bijective := prod_normalForm_bijective hΦ hΨ

@[simp]
theorem prod_coeff_tmul (a : A) (b : B) :
    (prod hΦ hΨ).coeff (a ⊗ₜ b) = Φ.coeff a ⊗ₜ Ψ.coeff b :=
  rfl

@[simp]
theorem prod_op_castAdd (i : Fin m) : (prod hΦ hΨ).op (Fin.castAdd n i) = Φ.op i ⊗ₜ 1 := by
  simp [prod, prodOp]

@[simp]
theorem prod_op_natAdd (i : Fin n) : (prod hΦ hΨ).op (Fin.natAdd m i) = 1 ⊗ₜ Ψ.op i := by
  simp [prod, prodOp]

@[simp]
theorem prod_der_castAdd_tmul (i : Fin m) (a : A) (b : B) :
    (prod hΦ hΨ).der (Fin.castAdd n i) (a ⊗ₜ b) = Φ.der i a ⊗ₜ b := by
  simp only [prod]
  erw [Fin.append_left, derLeft_tmul]

@[simp]
theorem prod_der_natAdd_tmul (i : Fin n) (a : A) (b : B) :
    (prod hΦ hΨ).der (Fin.natAdd m i) (a ⊗ₜ b) = a ⊗ₜ Ψ.der i b := by
  simp only [prod]
  erw [Fin.append_right, derRight_tmul]

/-- The ground field acts through the functions. -/
theorem prod_coeff_algebraMap (c : k) :
    (prod hΦ hΨ).coeff (algebraMap k (A ⊗[k] B) c) = algebraMap k (D ⊗[k] E) c :=
  (prodCoeff hΦ hΨ).commutes c

/-- Coordinates of the factors are coordinates of the product. -/
theorem prod_der_append {x : Fin m → A} (hx : ∀ i j, Φ.der i (x j) = if i = j then 1 else 0)
    {y : Fin n → B} (hy : ∀ i j, Ψ.der i (y j) = if i = j then 1 else 0) (i j : Fin (m + n)) :
    (prod hΦ hΨ).der i (Fin.append (fun a => x a ⊗ₜ[k] (1 : B)) (fun b => (1 : A) ⊗ₜ[k] y b) j) =
      if i = j then 1 else 0 := by
  have h : ∀ (a : Fin m) (b : Fin n), Fin.castAdd n a ≠ Fin.natAdd m b := fun a b e => by
    have := congrArg Fin.val e
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simp [hx, Fin.castAdd_inj, ite_tmul, Algebra.TensorProduct.one_def]
    | right j => simp [h]
  | right i =>
    induction j using Fin.addCases with
    | left j => simp [(h _ _).symm]
    | right j => simp [hy, Fin.natAdd_inj, tmul_ite, Algebra.TensorProduct.one_def]

variable (k) in
/-- Generators of the factors generate the product. -/
theorem adjoin_prod_eq_top {σ τ : Type*} {g : σ → A} {h : τ → B}
    (hg : Algebra.adjoin k (Set.range g) = ⊤) (hh : Algebra.adjoin k (Set.range h) = ⊤) :
    Algebra.adjoin k (Set.range (Sum.elim (fun s => g s ⊗ₜ[k] (1 : B))
      fun t => (1 : A) ⊗ₜ[k] h t)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul a b =>
    rw [show a ⊗ₜ[k] b = (a ⊗ₜ[k] 1) * ((1 : A) ⊗ₜ[k] b) by simp]
    refine mul_mem ?_ ?_
    · have ha : a ∈ Algebra.adjoin k (Set.range g) := hg ▸ trivial
      have := (Subalgebra.mem_map (f := (Algebra.TensorProduct.includeLeft (S := k) :
        A →ₐ[k] A ⊗[k] B))).2 ⟨a, ha, rfl⟩
      rw [AlgHom.map_adjoin, ← Set.range_comp] at this
      exact Algebra.adjoin_mono (by rintro _ ⟨s, rfl⟩; exact ⟨Sum.inl s, rfl⟩) this
    · have hb : b ∈ Algebra.adjoin k (Set.range h) := hh ▸ trivial
      have := (Subalgebra.mem_map (f := (Algebra.TensorProduct.includeRight :
        B →ₐ[k] A ⊗[k] B))).2 ⟨b, hb, rfl⟩
      rw [AlgHom.map_adjoin, ← Set.range_comp] at this
      exact Algebra.adjoin_mono (by rintro _ ⟨s, rfl⟩; exact ⟨Sum.inr s, rfl⟩) this

end DifferentialFrame
