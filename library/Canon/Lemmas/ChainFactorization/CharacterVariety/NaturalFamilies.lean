import Canon.Lemmas.ChainFactorization.CharacterVariety.RMatrixLaws

/-!
# Operators on natural families of matrices

A natural family with values in an algebra `B` assigns to every object `U` a matrix on `U` with
entries in `B`, commuting with all morphisms.  A matrix `T` on a module with a slot for `U` whose
entries are operators on natural families is evaluated on a family `z` by letting the operators
act and putting the value at `U` into the slot, on the left of the scalar part.

A matrix of operators on `W` is determined by its values after multiplication by an R-matrix, and
every natural prescription of such values comes from one: twisting by the R-matrix is bijective.

## Main definitions and results

* `ChainFactorization.naturalFamilies`: the natural families.
* `ChainFactorization.bracket`: evaluation.
* `ChainFactorization.solveOp`, `ChainFactorization.bracket_solveOp`: the matrix with given
  values.
* `ChainFactorization.ext_bracket`: uniqueness.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup

universe u

noncomputable section

namespace ChainFactorization

section Contraction

variable {k : Type*} [CommRing k] {U U' W : Type*} [AddCommGroup U] [Module k U] [Module.Finite k U]
  [Module.Free k U] [AddCommGroup U'] [Module k U'] [Module.Finite k U'] [Module.Free k U']
  [AddCommGroup W] [Module k W] [Module.Finite k W] [Module.Free k W] {B : Type*} [Ring B]
  [Algebra k B]

variable (U U') in
/-- The contraction of the second factor of a map of tensor products. -/
def contractSecond (ξ : Module.Dual k (Module.End k W)) :
    (U ⊗[k] W →ₗ[k] U' ⊗[k] W) →ₗ[k] U →ₗ[k] U' :=
  (TensorProduct.rid k (U →ₗ[k] U')).toLinearMap ∘ₗ ξ.lTensor (U →ₗ[k] U') ∘ₗ
    (homTensorHomEquiv k U W U' W).symm.toLinearMap

omit [Module.Finite k U'] [Module.Free k U'] in
theorem contractSecond_map (ξ : Module.Dual k (Module.End k W)) (f : U →ₗ[k] U')
    (e : Module.End k W) : contractSecond U U' ξ (TensorProduct.map f e) = ξ e • f := by
  have h : TensorProduct.map f e = homTensorHomEquiv k U W U' W (f ⊗ₜ e) := by simp
  rw [h]
  simp only [contractSecond, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

theorem comp_contractSecond (F : U →ₗ[k] U') (ξ : Module.Dual k (Module.End k W))
    (S : Module.End k (U ⊗[k] W)) (S' : Module.End k (U' ⊗[k] W)) :
    F ∘ₗ contractSecond U U ξ S = contractSecond U U' ξ (F.rTensor W ∘ₗ S) ∧
      contractSecond U' U' ξ S' ∘ₗ F = contractSecond U U' ξ (S' ∘ₗ F.rTensor W) := by
  constructor
  · obtain ⟨x, rfl⟩ := (homTensorHomEquiv k U W U W).surjective S
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f e =>
      rw [homTensorHomEquiv_apply, homTensorHomMap_apply, contractSecond_map,
        LinearMap.rTensor, ← TensorProduct.map_comp, LinearMap.id_comp, contractSecond_map,
        LinearMap.comp_smul]
    | add x y hx hy => simp only [map_add, LinearMap.comp_add, hx, hy]
  · obtain ⟨x, rfl⟩ := (homTensorHomEquiv k U' W U' W).surjective S'
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f e =>
      rw [homTensorHomEquiv_apply, homTensorHomMap_apply, contractSecond_map,
        LinearMap.rTensor, ← TensorProduct.map_comp, LinearMap.comp_id, contractSecond_map,
        LinearMap.smul_comp]
    | add x y hx hy => simp only [map_add, LinearMap.add_comp, hx, hy]

variable (U B) in
/-- The contraction of the second factor of a matrix. -/
def contractRight (ξ : Module.Dual k (Module.End k W)) :
    Module.End k (U ⊗[k] W) ⊗[k] B →ₗ[k] Module.End k U ⊗[k] B :=
  (contractSecond U U ξ).rTensor B

theorem EndIntertwines.contractRight {F : U →ₗ[k] U'} {m : Module.End k (U ⊗[k] W) ⊗[k] B}
    {m' : Module.End k (U' ⊗[k] W) ⊗[k] B} (h : EndIntertwines (F.rTensor W) m m')
    (ξ : Module.Dual k (Module.End k W)) :
    EndIntertwines F (contractRight U B ξ m) (contractRight U' B ξ m') := by
  have h₁ : ∀ x, afterMap B F (ChainFactorization.contractRight U B ξ x) =
      (contractSecond U U' ξ).rTensor B (afterMap B (F.rTensor W) x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul S b =>
      simp [ChainFactorization.contractRight, (comp_contractSecond F ξ S 0).1]
    | add x y hx hy => simp [hx, hy]
  have h₂ : ∀ x, beforeMap B F (ChainFactorization.contractRight U' B ξ x) =
      (contractSecond U U' ξ).rTensor B (beforeMap B (F.rTensor W) x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul S b =>
      simp [ChainFactorization.contractRight, (comp_contractSecond F ξ 0 S).2]
    | add x y hx hy => simp [hx, hy]
  unfold EndIntertwines at *
  rw [h₁, h₂, h]

/-- A matrix is determined by its contractions. -/
theorem eq_of_contractRight {g g' : Module.End k (U ⊗[k] W) ⊗[k] B}
    (h : ∀ ξ : Module.Dual k (Module.End k W), contractRight U B ξ g = contractRight U B ξ g') :
    g = g' := by
  classical
  let b := Module.Free.chooseBasis k (Module.End k W)
  have e : ∀ g : Module.End k (U ⊗[k] W) ⊗[k] B, g = ∑ j,
      leftFactor W (contractRight U B (b.coord j) g) * Slot.sc B ((b j).lTensor U) := fun g => by
    induction g using TensorProduct.induction_on with
    | zero => simp
    | tmul S a =>
      obtain ⟨x, rfl⟩ := (homTensorHomEquiv k U W U W).surjective S
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul f e =>
        rw [homTensorHomEquiv_apply, homTensorHomMap_apply]
        have hj : ∀ j,
            leftFactor W (contractRight U B (b.coord j) (TensorProduct.map f e ⊗ₜ[k] a)) *
            Slot.sc B ((b j).lTensor U) = TensorProduct.map f (b.repr e j • b j) ⊗ₜ[k] a :=
                fun j => by
          rw [contractRight, LinearMap.rTensor_tmul, contractSecond_map, b.coord_apply]
          simp only [leftFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
            Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
          change ((b.repr e j • f).rTensor W ∘ₗ (b j).lTensor U) ⊗ₜ[k] a = _
          rw [LinearMap.rTensor_comp_lTensor,
            TensorProduct.map_smul_left, ← TensorProduct.map_smul_right]
        rw [Finset.sum_congr rfl fun j _ => hj j, ← TensorProduct.sum_tmul]
        conv_lhs => rw [← b.sum_repr e]
        exact congrArg (· ⊗ₜ[k] a) (map_sum (TensorProduct.mapBilinear (.id k) U W U W f) _ _)
      | add x y hx hy =>
        simp only [map_add, TensorProduct.add_tmul, add_mul, Finset.sum_add_distrib]
        rw [← hx, ← hy]
    | add x y hx hy =>
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      rw [← hx, ← hy]
  rw [e g, e g']
  exact Finset.sum_congr rfl fun j _ => by rw [h]

/-- A matrix is determined by its entries. -/
theorem eq_of_entriesOf {E : Type*} [AddCommGroup E] [Module k E] [Module.Finite k E]
    [Module.Free k E] {A : Type*} [AddCommGroup A] [Module k A] {x y : E ⊗[k] A}
        (h : ∀ ξ, entriesOf x ξ = entriesOf y ξ) : x = y := by
  classical
  let b := Module.Free.chooseBasis k E
  have e : ∀ x : E ⊗[k] A, x = ∑ j, b j ⊗ₜ[k] entriesOf x (b.coord j) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul e a =>
      simp_rw [entriesOf_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rw [← TensorProduct.sum_tmul]
      simp [b.sum_repr]
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]
      rw [← hx, ← hy]
  rw [e x, e y]
  exact Finset.sum_congr rfl fun j _ => by rw [h]

end Contraction

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type u) [CommRing k] (q : kˣ)
  (B : Type*) [Ring B] [Algebra k B]

/-- The families of matrices, one on every object, that commute with the morphisms. -/
def naturalFamilies :
    Submodule k (∀ U : FreeLusztigRep G k q, Module.End k U.obj.V ⊗[k] B) where
  carrier := {z | ∀ ⦃U U' : FreeLusztigRep G k q⦄ (f : U ⟶ U'),
    EndIntertwines f.hom.1 (z U) (z U')}
  add_mem' {z w} hz hw U U' f := by
    simp only [EndIntertwines, Pi.add_apply, map_add]
    rw [hz f, hw f]
  zero_mem' U U' f := by simp [EndIntertwines]
  smul_mem' c z hz U U' f := by
    simp only [EndIntertwines, Pi.smul_apply, map_smul]
    rw [hz f]

/-- A natural family of matrices with entries in `B`. -/
def NaturalFamily := ↥(naturalFamilies G k q B)

instance : AddCommGroup (NaturalFamily G k q B) :=
  inferInstanceAs (AddCommGroup ↥(naturalFamilies G k q B))

instance : Module k (NaturalFamily G k q B) :=
  inferInstanceAs (Module k ↥(naturalFamilies G k q B))

/-- The algebra of operators on natural families. -/
abbrev FamilyOperators : Type _ := Module.End k (NaturalFamily G k q B)

instance : Ring (FamilyOperators G k q B) :=
  inferInstance

instance : Algebra k (FamilyOperators G k q B) :=
  inferInstance

instance (F : Type*) [AddCommGroup F] [Module k F] :
    Ring (Module.End k F ⊗[k] FamilyOperators G k q B) :=
  inferInstance

instance (F : Type*) [AddCommGroup F] [Module k F] :
    Algebra k (Module.End k F ⊗[k] FamilyOperators G k q B) :=
  inferInstance

variable {G k q B}

/-- The value of a natural family. -/
def familyValue (U : FreeLusztigRep G k q) :
    NaturalFamily G k q B →ₗ[k] Module.End k U.obj.V ⊗[k] B :=
  LinearMap.proj U ∘ₗ (naturalFamilies G k q B).subtype

theorem NaturalFamily.ext {z w : NaturalFamily G k q B}
    (h : ∀ U, familyValue U z = familyValue U w) : z = w :=
  Subtype.ext (funext h)

theorem intertwines_familyValue {U U' : FreeLusztigRep G k q} (f : U ⟶ U')
    (z : NaturalFamily G k q B) :
    EndIntertwines f.hom.1 (familyValue U z) (familyValue U' z) :=
  z.2 f

variable {F : Type*} [AddCommGroup F] [Module k F] {U : FreeLusztigRep G k q}

/-- **Evaluation** of a matrix of operators, with the slot `p` for `U`. -/
def bracket (p : Module.End k U.obj.V →ₐ[k] Module.End k F) :
    Module.End k F ⊗[k] FamilyOperators G k q B →ₗ[k]
      NaturalFamily G k q B →ₗ[k] Module.End k F ⊗[k] B :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun t f => LinearMap.mulRight k (Slot.sc B t) ∘ₗ (Slot.mat B p).toLinearMap ∘ₗ
      familyValue U ∘ₗ f)
    (fun t t' f => LinearMap.ext fun z => by simp [TensorProduct.add_tmul, mul_add])
    (fun c t f => LinearMap.ext fun z => by
      simp [mul_smul_comm])
    (fun t f f' => LinearMap.ext fun z => by simp [add_mul])
    (fun c t f => LinearMap.ext fun z => by simp))

variable {p : Module.End k U.obj.V →ₐ[k] Module.End k F}

/-- A scalar matrix of operators. -/
abbrev scOp {F : Type*} [AddCommGroup F] [Module k F] :
    Module.End k F →ₐ[k] Module.End k F ⊗[k] FamilyOperators G k q B :=
  Algebra.TensorProduct.includeLeft

@[simp]
theorem bracket_tmul (t : Module.End k F) (f : FamilyOperators G k q B)
    (z : NaturalFamily G k q B) :
    bracket p (t ⊗ₜ f) z = Slot.mat B p (familyValue U (f z)) * Slot.sc B t := rfl

theorem bracket_mul_sc (T : Module.End k F ⊗[k] FamilyOperators G k q B) (t : Module.End k F)
    (z : NaturalFamily G k q B) :
    bracket p (T * scOp t) z = bracket p T z * Slot.sc B t := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul s f => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  | add x y hx hy => simp only [add_mul, map_add, LinearMap.add_apply, hx, hy]

theorem bracket_sc_mul {t : Module.End k F} (ht : ∀ e, Commute t (p e))
    (T : Module.End k F ⊗[k] FamilyOperators G k q B) (z : NaturalFamily G k q B) :
    bracket p (scOp t * T) z = Slot.sc B t * bracket p T z := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul s f =>
    rw [bracket_tmul, ← mul_assoc, (Slot.commute_sc_mat ht _).eq, mul_assoc]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [mul_add, map_add, LinearMap.add_apply, hx, hy]

/-- **Evaluation of a product**, when the first factor has values of the form `A z t`. -/
theorem bracket_mul {T : Module.End k F ⊗[k] FamilyOperators G k q B}
    {A : Module.End k F ⊗[k] B} {U' : FreeLusztigRep G k q}
    {p' : Module.End k U'.obj.V →ₐ[k] Module.End k F} {t : Module.End k F}
    (h : ∀ z, bracket p T z = A * Slot.mat B p' (familyValue U' z) * Slot.sc B t)
    (T' : Module.End k F ⊗[k] FamilyOperators G k q B) (z : NaturalFamily G k q B) :
    bracket p (T * T') z = A * bracket p' (scOp t * T') z := by
  induction T' using TensorProduct.induction_on with
  | zero => simp
  | tmul s f =>
    have e : ∀ T : Module.End k F ⊗[k] FamilyOperators G k q B,
        bracket p (T * (s ⊗ₜ f)) z = bracket p T (f z) * Slot.sc B s := fun T => by
      induction T using TensorProduct.induction_on with
      | zero => simp
      | tmul r g => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
      | add x y hx hy => simp only [add_mul, map_add, LinearMap.add_apply, hx, hy]
    rw [e, h]
    simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  | add x y hx hy => simp only [mul_add, map_add, LinearMap.add_apply, hx, hy]

variable {F' : Type*} [AddCommGroup F'] [Module k F']

/-- Evaluation commutes with maps of endomorphism algebras. -/
theorem bracket_mat (r : Module.End k F →ₐ[k] Module.End k F')
    (T : Module.End k F ⊗[k] FamilyOperators G k q B) (z : NaturalFamily G k q B) :
    bracket (r.comp p) (Slot.mat (FamilyOperators G k q B) r T) z =
        Slot.mat B r (bracket p T z) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul s f =>
    rw [bracket_tmul, map_mul, Slot.mat_sc, Slot.mat_mat]
    rfl
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

variable {R : RFamily G k q} (hR : IsRMatrixFamily R) (U W : FreeLusztigRep G k q)

/-- The slot of the first factor of a product of two objects. -/
abbrev slotLeft : Module.End k U.obj.V →ₐ[k] Module.End k (U.obj.V ⊗[k] W.obj.V) :=
  Module.End.rTensorAlgHom k U.obj.V W.obj.V

theorem rTensorAlgHom_apply {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (f : Module.End k M) :
    Module.End.rTensorAlgHom k M N f = TensorProduct.map f LinearMap.id := rfl

include hR in
/-- Twisting is undone on matrices. -/
theorem untwist_twist (m : Module.End k (U.obj.V ⊗[k] W.obj.V) ⊗[k] B) :
    (twist (IsRMatrixFamily.dualElement R U W)).rTensor B
        ((twist (IsRMatrixFamily.element R U W)).rTensor B m) = m ∧
      (twist (IsRMatrixFamily.element R U W)).rTensor B
        ((twist (IsRMatrixFamily.dualElement R U W)).rTensor B m) = m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul S b =>
    exact ⟨congrArg (· ⊗ₜ[k] b) (LinearMap.congr_fun (hR.twist_untwist U W).2 S),
      congrArg (· ⊗ₜ[k] b) (LinearMap.congr_fun (hR.twist_untwist U W).1 S)⟩
  | add x y hx hy => simp only [map_add, hx.1, hy.1, hx.2, hy.2, and_self]

/-- Multiplication by the R-matrix twists the values. -/
theorem bracket_sc_element (a : Module.End k U.obj.V ⊗[k] Module.End k W.obj.V)
    (X : Module.End k W.obj.V ⊗[k] FamilyOperators G k q B) (z : NaturalFamily G k q B) :
    bracket (slotLeft U W) (scOp (endTensor k U.obj.V W.obj.V a) * rightFactor U.obj.V X) z =
      (twist a).rTensor B (bracket (slotLeft U W) (rightFactor U.obj.V X) z) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e f =>
    have key : ∀ (m : Module.End k U.obj.V ⊗[k] B),
        Slot.mat B (slotLeft U W) m *
            Slot.sc B (endTensor k U.obj.V W.obj.V a * e.lTensor U.obj.V) =
          (twist a).rTensor B
            (Slot.mat B (slotLeft U W) m * Slot.sc B (e.lTensor U.obj.V)) := fun m => by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul s b =>
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul x y =>
          simp [Slot.mat, Algebra.TensorProduct.tmul_mul_tmul, rTensorAlgHom_apply,
            Module.End.mul_eq_comp, LinearMap.rTensor, LinearMap.lTensor,
            ← TensorProduct.map_comp]
        | add x y hx hy =>
          simp only [map_add, add_mul, mul_add, LinearMap.rTensor_add, LinearMap.add_apply,
            hx, hy]
      | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    simp only [rightFactor, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, bracket_tmul]
    exact key _
  | add x y hx hy => simp only [map_add, mul_add, LinearMap.add_apply, hx, hy]

/-- The contractions of the values are the entries. -/
theorem contractRight_bracket (ξ : Module.Dual k (Module.End k W.obj.V))
    (X : Module.End k W.obj.V ⊗[k] FamilyOperators G k q B) (z : NaturalFamily G k q B) :
    contractRight U.obj.V B ξ (bracket (slotLeft U W) (rightFactor U.obj.V X) z) =
      familyValue U (entriesOf X ξ z) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e f =>
    have key : ∀ m : Module.End k U.obj.V ⊗[k] B, contractRight U.obj.V B ξ
        (Slot.mat B (slotLeft U W) m * Slot.sc B (e.lTensor U.obj.V)) = ξ e • m := fun m => by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul s b =>
        simp [Slot.mat, contractRight, Algebra.TensorProduct.tmul_mul_tmul,
          rTensorAlgHom_apply, Module.End.mul_eq_comp, LinearMap.rTensor, LinearMap.lTensor,
          ← TensorProduct.map_comp, contractSecond_map, TensorProduct.smul_tmul']
      | add x y hx hy => simp only [map_add, add_mul, hx, hy, smul_add]
    simp only [rightFactor, Algebra.TensorProduct.map_tmul, bracket_tmul, entriesOf_tmul]
    exact key _
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]

/-- A prescription of values, natural in the first factor. -/
structure Prescription (W : FreeLusztigRep G k q) (B : Type*) [Ring B] [Algebra k B] where
  /-- The values. -/
  val : ∀ U : FreeLusztigRep G k q,
    NaturalFamily G k q B →ₗ[k] Module.End k (U.obj.V ⊗[k] W.obj.V) ⊗[k] B
  intertwines : ∀ ⦃U U' : FreeLusztigRep G k q⦄ (f : U ⟶ U') (z : NaturalFamily G k q B),
    EndIntertwines (f.hom.1.rTensor W.obj.V) (val U z) (val U' z)

variable {W}

include hR in
theorem intertwines_untwist (P : Prescription W B) {U U' : FreeLusztigRep G k q} (f : U ⟶ U')
    (z : NaturalFamily G k q B) :
    EndIntertwines (f.hom.1.rTensor W.obj.V)
      ((twist (IsRMatrixFamily.dualElement R U W)).rTensor B (P.val U z))
      ((twist (IsRMatrixFamily.dualElement R U' W)).rTensor B (P.val U' z)) :=
  twist_intertwines (hR.intertwines_dualElement W f) (P.intertwines f z)

/-- The entry of the matrix with prescribed values. -/
def solveEntry (P : Prescription W B) :
    Module.Dual k (Module.End k W.obj.V) →ₗ[k] FamilyOperators G k q B where
  toFun ξ := LinearMap.codRestrict (naturalFamilies G k q B)
    (LinearMap.pi fun U => contractRight U.obj.V B ξ ∘ₗ
      (twist (IsRMatrixFamily.dualElement R U W)).rTensor B ∘ₗ P.val U)
    fun z _ _ f => (intertwines_untwist hR P f z).contractRight ξ
  map_add' ξ η := LinearMap.ext fun z => NaturalFamily.ext fun U => by
    change contractRight U.obj.V B (ξ + η) _ = familyValue U (_ + _)
    rw [map_add]
    change _ = contractRight U.obj.V B ξ _ + contractRight U.obj.V B η _
    simp [contractRight, contractSecond, LinearMap.lTensor_add, LinearMap.add_comp,
      LinearMap.comp_add, LinearMap.rTensor_add]
  map_smul' c ξ := LinearMap.ext fun z => NaturalFamily.ext fun U => by
    change contractRight U.obj.V B (c • ξ) _ = familyValue U (c • _)
    rw [map_smul]
    change _ = c • contractRight U.obj.V B ξ _
    simp [contractRight, contractSecond, LinearMap.lTensor_smul, LinearMap.smul_comp,
      LinearMap.comp_smul, LinearMap.rTensor_smul]

/-- **The matrix of operators with prescribed values.** -/
def solveOp (P : Prescription W B) : Module.End k W.obj.V ⊗[k] FamilyOperators G k q B :=
  ofEntries (solveEntry hR P)

theorem bracket_solveOp (P : Prescription W B) (z : NaturalFamily G k q B) :
    bracket (slotLeft U W) (scOp (R U W).1 * rightFactor U.obj.V (solveOp hR P)) z =
      P.val U z := by
  have e : (R U W).1 = endTensor k U.obj.V W.obj.V (IsRMatrixFamily.element R U W) :=
    ((endTensor k U.obj.V W.obj.V).apply_symm_apply _).symm
  have h : bracket (slotLeft U W) (rightFactor U.obj.V (solveOp hR P)) z =
      (twist (IsRMatrixFamily.dualElement R U W)).rTensor B (P.val U z) :=
    eq_of_contractRight fun ξ => by
      rw [contractRight_bracket, solveOp, entriesOf_ofEntries]
      rfl
  rw [e, bracket_sc_element, h]
  exact (untwist_twist hR U W _).2

include hR in
/-- **A matrix of operators is determined by its values after the R-matrix.** -/
theorem ext_bracket {X Y : Module.End k W.obj.V ⊗[k] FamilyOperators G k q B}
    (h : ∀ (U : FreeLusztigRep G k q) (z : NaturalFamily G k q B),
      bracket (slotLeft U W) (scOp (R U W).1 * rightFactor U.obj.V X) z =
        bracket (slotLeft U W) (scOp (R U W).1 * rightFactor U.obj.V Y) z) : X = Y := by
  refine eq_of_entriesOf fun ξ => LinearMap.ext fun z => NaturalFamily.ext fun U => ?_
  have e : (R U W).1 = endTensor k U.obj.V W.obj.V (IsRMatrixFamily.element R U W) :=
    ((endTensor k U.obj.V W.obj.V).apply_symm_apply _).symm
  have hu : ∀ X, bracket (slotLeft U W) (rightFactor U.obj.V X) z =
      (twist (IsRMatrixFamily.dualElement R U W)).rTensor B
        (bracket (slotLeft U W) (scOp (R U W).1 * rightFactor U.obj.V X) z) := fun X => by
    rw [e, bracket_sc_element]
    exact ((untwist_twist hR U W _).1).symm
  rw [← contractRight_bracket, ← contractRight_bracket, hu, hu Y, h]

end ChainFactorization

end
