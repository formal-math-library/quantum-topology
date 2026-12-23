/-
The left ideal of the moment map is stable under right multiplication by invariant elements.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.MomentEquation
import Canon.Lemmas.ChainFactorization.CharacterVariety.UniversalRMatrix
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.InvariantMatrix
import Canon.Lemmas.QuantumGroup.IntegralHopfValues
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorHopf
import Canon.Lemmas.QuantumGroup.RestrictedHopf

/-!
# Right multiplication of the ideal of the moment map by invariant elements

The moment equation moves the matrix `M` of the boundary past an element `a`, as
`M φ(a) = ψ(a) M`, where `φ` and `ψ` braid `a` with the object of `M`.  Written with the
universal elements of the R-matrices, `φ(a)` and `ψ(a)` are `1 ⊗ a` up to the terms
`h · a - ε(h) a`.  So for `a` invariant modulo a left ideal `J` that has the entries of `M - 1`,
the entries of `(M - 1) (1 ⊗ a)` lie in `J`.  This is the argument of Proposition 3.12 of
Ganev–Jordan–Safronov for the moduli algebra, at every unit.

## Main results

* `ChainFactorization.entriesOf_momentMatrix_sub_one_mul_mem`: the entries of `M - 1` times an
  invariant element lie in `J`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup Coalgebra

noncomputable section

namespace ChainFactorization

section Vectors

variable {k : Type*} [CommRing k] {V W A : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [Ring A] [Algebra k A]

/-- A matrix with entries in `A` applied to a vector. -/
def applyMatrix : Module.End k V ⊗[k] A →ₗ[k] V →ₗ[k] V ⊗[k] A :=
  TensorProduct.lift <| LinearMap.mk₂ k (fun e a => (TensorProduct.mk k V A).flip a ∘ₗ e)
    (fun e e' a => by ext v; simp)
    (fun c e a => by ext v; simp [TensorProduct.smul_tmul'])
    (fun e a a' => by ext v; simp)
    (fun c e a => by ext v; simp)

@[simp]
theorem applyMatrix_tmul (e : Module.End k V) (a : A) (v : V) :
    applyMatrix (e ⊗ₜ[k] a) v = e v ⊗ₜ[k] a :=
  rfl

/-- A matrix is determined by its values at the vectors. -/
theorem matrix_ext_apply [Module.Finite k V] [Module.Free k V] {X Y : Module.End k V ⊗[k] A}
    (h : ∀ v, applyMatrix X v = applyMatrix Y v) : X = Y := by
  have e : ∀ (T : Module.End k V ⊗[k] A) (v : V) (φ : Module.Dual k V),
      coef T v φ = TensorProduct.lid k A (φ.rTensor A (applyMatrix T v)) := fun T v φ => by
    induction T using TensorProduct.induction_on with
    | zero => simp [coef]
    | tmul f a => simp [entriesOf_tmul]
    | add s t hs ht =>
      simp only [coef] at hs ht ⊢
      simp only [map_add, LinearMap.add_apply, hs, ht]
  exact eq_of_coef (Module.Free.chooseBasis k V) fun i j => by rw [e, e, h]

/-- The matrix `S` on the vectors with coefficients in `A`. -/
def applyExtend (S : Module.End k V ⊗[k] A) : V ⊗[k] A →ₗ[k] V ⊗[k] A :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun u a => (LinearMap.mulRight k a).lTensor V (applyMatrix S u))
    (fun u u' a => by simp)
    (fun c u a => by simp)
    (fun u a a' => by
      rw [show LinearMap.mulRight k (a + a') = LinearMap.mulRight k a + LinearMap.mulRight k a'
        from by ext; simp [mul_add], LinearMap.lTensor_add, LinearMap.add_apply])
    (fun c u a => by
      rw [show LinearMap.mulRight k (c • a) = c • LinearMap.mulRight k a from by ext; simp,
        LinearMap.lTensor_smul, LinearMap.smul_apply])

@[simp]
theorem applyExtend_tmul (S : Module.End k V ⊗[k] A) (u : V) (a : A) :
    applyExtend S (u ⊗ₜ[k] a) = (LinearMap.mulRight k a).lTensor V (applyMatrix S u) :=
  rfl

/-- A product of matrices on a vector. -/
theorem applyMatrix_mul (S T : Module.End k V ⊗[k] A) (v : V) :
    applyMatrix (S * T) v = applyExtend S (applyMatrix T v) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [mul_add, map_add, LinearMap.add_apply, hs, ht]
  | tmul f b =>
    rw [applyMatrix_tmul, applyExtend_tmul]
    induction S using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [add_mul, map_add, LinearMap.add_apply, hs, ht]
    | tmul e a => simp

/-- A constant matrix on a vector. -/
theorem applyMatrix_const_mul (e : Module.End k V) (T : Module.End k V ⊗[k] A) (v : V) :
    applyMatrix (e ⊗ₜ[k] 1 * T) v = e.rTensor A (applyMatrix T v) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul f b => simp
  | add s t hs ht => simp only [mul_add, map_add, LinearMap.add_apply, hs, ht]

/-- A matrix after a constant one on a vector. -/
theorem applyMatrix_mul_const (e : Module.End k V) (T : Module.End k V ⊗[k] A) (v : V) :
    applyMatrix (T * e ⊗ₜ[k] 1) v = applyMatrix T (e v) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul f b => simp
  | add s t hs ht => simp only [add_mul, map_add, LinearMap.add_apply, hs, ht]

/-- The value of a matrix on the second factor. -/
theorem applyMatrix_rightFactor (X : Module.End k W ⊗[k] A) (u : V) (w : W) :
    applyMatrix (rightFactor V X) (u ⊗ₜ[k] w) =
      (TensorProduct.assoc k V W A).symm (u ⊗ₜ[k] applyMatrix X w) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => rfl
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, TensorProduct.tmul_add]

/-- The contraction of the second factor of an operator on `V ⊗ W` by a map into `A`. -/
def contractMap [Module.Finite k V] [Module.Free k V] [Module.Finite k W] [Module.Free k W]
    (ζ : Module.End k W →ₗ[k] A) : Module.End k (V ⊗[k] W) →ₗ[k] Module.End k V ⊗[k] A :=
  ζ.lTensor _ ∘ₗ (homTensorHomEquiv k V W V W).symm.toLinearMap

variable [Module.Finite k V] [Module.Free k V] [Module.Finite k W] [Module.Free k W]

theorem applyMatrix_contractMap (ι : W →ₗ[k] A) (z : W) (S : Module.End k (V ⊗[k] W)) (v : V) :
    applyMatrix (contractMap (ι ∘ₗ LinearMap.applyₗ (R := k) z) S) v =
      ι.lTensor V (S (v ⊗ₜ[k] z)) := by
  obtain ⟨x, rfl⟩ := (homTensorHomEquiv k V W V W).surjective S
  rw [contractMap, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e f => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

theorem applyMatrix_contractRight (f : Module.Dual k W) (w : W)
    (P : Module.End k (V ⊗[k] W) ⊗[k] A) (v : V) :
    applyMatrix (contractRight V A (f ∘ₗ LinearMap.applyₗ (R := k) w) P) v =
      ((TensorProduct.rid k V).toLinearMap ∘ₗ f.lTensor V).rTensor A
        (applyMatrix P (v ⊗ₜ[k] w)) := by
  induction P using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul S a =>
    rw [contractRight, LinearMap.rTensor_tmul, applyMatrix_tmul, applyMatrix_tmul,
      LinearMap.rTensor_tmul]
    congr 1
    obtain ⟨x, rfl⟩ := (homTensorHomEquiv k V W V W).surjective S
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul e e' =>
      rw [homTensorHomEquiv_apply, homTensorHomMap_apply, contractSecond_map]
      simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- The contraction commutes with the matrices on the first factor. -/
theorem contractRight_leftFactor_mul (ξ : Module.Dual k (Module.End k W))
    (M : Module.End k V ⊗[k] A) (P : Module.End k (V ⊗[k] W) ⊗[k] A) :
    contractRight V A ξ (leftFactor W M * P) = M * contractRight V A ξ P ∧
      contractRight V A ξ (P * leftFactor W M) = contractRight V A ξ P * M := by
  induction P using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [mul_add, add_mul, map_add, hs.1, ht.1, hs.2, ht.2, and_self]
  | tmul S b =>
    induction M using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [mul_add, add_mul, map_add, hs.1, ht.1, hs.2, ht.2, and_self]
    | tmul m a =>
      constructor <;>
        simp only [contractRight, leftFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul] <;> congr 1
      · exact (comp_contractSecond m ξ S S).1.symm
      · exact (comp_contractSecond m ξ S S).2.symm

omit [Module.Finite k V] [Module.Free k V] [Module.Finite k W] [Module.Free k W] in
/-- The entries of a product with a matrix whose entries are in a left ideal. -/
theorem entriesOf_mul_mem (J : Ideal A) (S : Module.End k V ⊗[k] A)
    {T : Module.End k V ⊗[k] A} (hT : ∀ ξ, entriesOf T ξ ∈ J)
    (ξ : Module.Dual k (Module.End k V)) : entriesOf (S * T) ξ ∈ J := by
  induction S using TensorProduct.induction_on generalizing ξ with
  | zero => simp
  | add s t hs ht => rw [add_mul, map_add, LinearMap.add_apply]; exact add_mem (hs ξ) (ht ξ)
  | tmul e a =>
    have h : ∀ T : Module.End k V ⊗[k] A, entriesOf (e ⊗ₜ[k] a * T) ξ =
        a * entriesOf T (ξ ∘ₗ LinearMap.mulLeft k e) := fun T => by
      induction T using TensorProduct.induction_on with
      | zero => simp
      | tmul f b => simp [entriesOf_tmul]
      | add s t hs ht => simp only [mul_add, map_add, LinearMap.add_apply, hs, ht]
    rw [h]
    exact J.mul_mem_left a (hT _)

end Vectors

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The action on a tensor product is through the coproduct. -/
theorem tensorObj_rho_apply (X Y : LusztigRep G ℂ q) (h : RestrictedUq G.latticeDatum ℂ q) :
    (LusztigRep.tensorObj X Y).ρ h = ∑ i ∈ (ℛ ℂ h).index,
      TensorProduct.map (X.ρ ((ℛ ℂ h).left i)) (Y.ρ ((ℛ ℂ h).right i)) := by
  have e : RestrictedUq.tensorRep G.isFiniteType X.ρ Y.ρ h =
      Hopf.extTensorRep X.ρ Y.ρ (Coalgebra.comul (R := ℂ) h) := by
    rw [← RestrictedUq.comul_ofIsFiniteType_eq G.latticeDatum G.isFiniteType ℂ q h]
    let _ := RestrictedUq.hopfAlgebraOfIsFiniteType G.latticeDatum ℂ q G.isFiniteType
    exact (congrArg (fun φ => φ h) (RestrictedUq.tensorRep_eq_tensorRep_hopfAlgebraOfIsFiniteType
      G.isFiniteType X.ρ Y.ρ)).trans (Hopf.tensorRep_eq_extTensorRep _ _ h)
  change RestrictedUq.tensorRep G.isFiniteType X.ρ Y.ρ h = _
  rw [e, ← (ℛ ℂ h).eq, map_sum]
  exact Finset.sum_congr rfl fun i _ => Hopf.extTensorRep_tmul _ _ _ _

/-- The trivial object is acted on by the counit. -/
theorem trivial_rho_apply (h : RestrictedUq G.latticeDatum ℂ q) (c : ℂ) :
    (LusztigRep.trivial G ℂ q).ρ h c = Coalgebra.counit (R := ℂ) h * c := by
  have e : ∀ x, RestrictedUq.trivialRep G.latticeDatum ℂ q x =
      Coalgebra.counit (R := ℂ) x • (1 : Module.End ℂ ℂ) := fun x => by
    have hx : x ∈ Algebra.adjoin ℂ (_ : Set (RestrictedUq G.latticeDatum ℂ q)) :=
      (RestrictedUq.adjoin_generators G.latticeDatum ℂ q).ge Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩
      · rw [RestrictedUq.trivialRep_E, RestrictedUq.counit_E]
        split_ifs <;> simp
      · rw [RestrictedUq.trivialRep_F, RestrictedUq.counit_F]
        split_ifs <;> simp
      · rw [RestrictedUq.trivialRep_K, RestrictedUq.counit_K, one_smul]
    | algebraMap c =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_smul]
    | mul x y _ _ hx hy =>
      rw [map_mul, hx, hy, Bialgebra.counit_mul, smul_mul_smul_comm, one_mul]
  exact LinearMap.congr_fun (e h) c

/-- The product of the degrees in the root lattice lies there. -/
theorem rootProj_map_rootProj (Z Z' : FreeLusztigRep G ℂ q) (z : Z.obj.V) (z' : Z'.obj.V) :
    rootProj (LusztigRep.tensorObj Z.obj Z'.obj) (rootProj Z.obj z ⊗ₜ rootProj Z'.obj z') =
      rootProj Z.obj z ⊗ₜ rootProj Z'.obj z' := by
  let p : Z.obj.V ⊗[ℂ] Z'.obj.V →ₗ[ℂ] Z.obj.V ⊗[ℂ] Z'.obj.V :=
    rootProj (LusztigRep.tensorObj Z.obj Z'.obj)
  have h : p ∘ₗ TensorProduct.map (rootProj Z.obj) (rootProj Z'.obj) =
      TensorProduct.map (rootProj Z.obj) (rootProj Z'.obj) :=
    tensor_ext_homogeneous fun x a ha y b hb => by
      rw [LinearMap.comp_apply, TensorProduct.map_tmul]
      by_cases hx : x - 0 ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root)
      · by_cases hy : y - 0 ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root)
        · rw [cosetProj_of_mem _ ha hx, cosetProj_of_mem _ hb hy]
          exact cosetProj_of_mem _ (Submodule.tmul_mem_tensorGrading ha hb)
            (by simpa using add_mem hx hy)
        · rw [cosetProj_of_not_mem _ hb hy, TensorProduct.tmul_zero, map_zero]
      · rw [cosetProj_of_not_mem _ ha hx, TensorProduct.zero_tmul, map_zero]
  exact LinearMap.congr_fun h (z ⊗ₜ z')

section Braided

variable {A : Type*} [Ring A] [Algebra ℂ A]
  (act : Bialgebra.ModuleAlgebra ℂ (RestrictedUq G.latticeDatum ℂ q) A) (R : RFamily G ℂ q)
  (V : FreeLusztigRep G ℂ q)

/-- An element `ι z` of `A`, for an equivariant `ι` on an object and a vector `z` of degree in
the root lattice, together with `ι` of its braiding with `V` by the inverse of `R`. -/
def IsBraidedPair (p : (Module.End ℂ V.obj.V ⊗[ℂ] A) × A) : Prop :=
  ∃ (Z : FreeLusztigRep G ℂ q) (ι : Z.obj.V →ₗ[ℂ] A) (z : Z.obj.V),
    (∀ h x, ι (Z.obj.ρ h x) = act.act h (ι x)) ∧ rootProj Z.obj z = z ∧
      p = (contractMap (ι ∘ₗ LinearMap.applyₗ (R := ℂ) z) (R V Z)⁻¹.1, ι z)

/-- The combinations of the braided pairs. -/
def braidedPairs : Submodule ℂ ((Module.End ℂ V.obj.V ⊗[ℂ] A) × A) :=
  Submodule.span ℂ {p | IsBraidedPair act R V p}

variable {act R V} (hR : IsRMatrixFamily R)

include hR

theorem one_mem_braidedPairs : (1, 1) ∈ braidedPairs act R V := by
  refine Submodule.subset_span ⟨𝟙_ _, Algebra.linearMap ℂ A, (1 : ℂ), fun h x => ?_, ?_, ?_⟩
  · refine (congrArg (algebraMap ℂ A) (trivial_rho_apply h (show ℂ from x))).trans ?_
    change _ = act.act h (algebraMap ℂ A (show ℂ from x))
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      map_smul, act.act_one, smul_smul, mul_comm]
  · exact cosetProj_of_mem _ ((singleDegree_self ℂ ℂ (0 : Λ)).ge Submodule.mem_top) (by simp)
  · refine Prod.ext (matrix_ext_apply fun v => ?_) (map_one (algebraMap ℂ A)).symm
    refine Eq.trans ?_ (applyMatrix_contractMap _ _ _ v).symm
    rw [hR.unit_right, inv_one, Units.val_one, Module.End.one_apply,
      Algebra.TensorProduct.one_def]
    change v ⊗ₜ (1 : A) = v ⊗ₜ algebraMap ℂ A 1
    rw [map_one]

theorem isBraidedPair_mul {p p' : (Module.End ℂ V.obj.V ⊗[ℂ] A) × A}
    (hp : IsBraidedPair act R V p) (hp' : IsBraidedPair act R V p') :
    IsBraidedPair act R V (p * p') := by
  obtain ⟨Z, ι, z, hι, hz, rfl⟩ := hp
  obtain ⟨Z', ι', z', hι', hz', rfl⟩ := hp'
  refine ⟨Z ⊗ Z', LinearMap.mul' ℂ A ∘ₗ TensorProduct.map ι ι', z ⊗ₜ z', fun h x => ?_, ?_,
    Prod.ext (matrix_ext_apply fun v => ?_) rfl⟩
  · have key : ∀ y : Z.obj.V ⊗[ℂ] Z'.obj.V,
        LinearMap.mul' ℂ A (TensorProduct.map ι ι' ((∑ i ∈ (ℛ ℂ h).index, TensorProduct.map
          (Z.obj.ρ ((ℛ ℂ h).left i)) (Z'.obj.ρ ((ℛ ℂ h).right i))) y)) =
          act.act h (LinearMap.mul' ℂ A (TensorProduct.map ι ι' y)) := fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul x y =>
        simp only [LinearMap.sum_apply, map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, hι,
          hι']
        rw [act.act_mul, ← (ℛ ℂ h).eq]
        simp [TensorProduct.sum_tmul]
    exact (congrArg (LinearMap.mul' ℂ A ∘ₗ TensorProduct.map ι ι')
      (LinearMap.congr_fun (tensorObj_rho_apply Z.obj Z'.obj h) x)).trans (key x)
  · refine (congrArg (rootProj (Z ⊗ Z').obj)
      (congrArg₂ (TensorProduct.tmul ℂ) hz.symm hz'.symm)).trans ?_
    exact (rootProj_map_rootProj Z Z' z z').trans (congrArg₂ (TensorProduct.tmul ℂ) hz hz')
  · rw [Prod.fst_mul, applyMatrix_mul, applyMatrix_contractMap]
    refine Eq.trans ?_ (applyMatrix_contractMap _ _ _ v).symm
    set a := TensorProduct.assoc ℂ V.obj.V Z.obj.V Z'.obj.V
    have hinv : (R V (Z ⊗ Z'))⁻¹.1 (v ⊗ₜ (z ⊗ₜ z')) = a (Slot.p12 ℂ _ _ _ (R V Z)⁻¹.1
        (Slot.p13 ℂ _ _ _ (R V Z')⁻¹.1 ((v ⊗ₜ z) ⊗ₜ z'))) := by
      refine inv_apply_eq _ (a.symm.injective ?_)
      refine (hR.tensor_right V Z Z' _).trans ?_
      refine ((congrArg _ (map_apply_inv (Slot.p12 ℂ _ _ _) _ _)).trans
        (map_apply_inv (Slot.p13 ℂ _ _ _) _ _)).trans ?_
      exact (a.symm_apply_apply _).symm
    refine Eq.trans ?_ (congrArg _ hinv).symm
    change applyExtend _ (ι'.lTensor V.obj.V _) =
      (LinearMap.mul' ℂ A ∘ₗ TensorProduct.map ι ι').lTensor V.obj.V
        (a (Slot.p12 ℂ _ _ _ (R V Z)⁻¹.1 (Slot.exchangeLast ℂ _ _ _
          ((R V Z')⁻¹.1 (v ⊗ₜ z') ⊗ₜ z))))
    generalize (R V Z')⁻¹.1 (v ⊗ₜ z') = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
    | tmul u x =>
      rw [LinearMap.lTensor_tmul, applyExtend_tmul, applyMatrix_contractMap]
      change _ = (LinearMap.mul' ℂ A ∘ₗ TensorProduct.map ι ι').lTensor V.obj.V
        (a ((R V Z)⁻¹.1 (u ⊗ₜ z) ⊗ₜ x))
      generalize (R V Z)⁻¹.1 (u ⊗ₜ z) = y'
      induction y' using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
      | tmul u' x' => simp [a]

theorem mul_mem_braidedPairs {p p' : (Module.End ℂ V.obj.V ⊗[ℂ] A) × A}
    (hp : p ∈ braidedPairs act R V) (hp' : p' ∈ braidedPairs act R V) :
    p * p' ∈ braidedPairs act R V := by
  induction hp using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    induction hp' using Submodule.span_induction with
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
    | smul c b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hb
    | mem b hb => exact Submodule.subset_span (isBraidedPair_mul hR ha hb)

/-- A braided pair is `(1 ⊗ a, a)` up to the elements `h · a - ε(h) a`. -/
theorem entriesOf_sub_mem_of_braided
    (hU : ∀ {n : ℕ} (Z : Fin n → FreeLusztigRep G ℂ q), ∃ Ω, ∀ i,
      (R V (Z i))⁻¹.1 * (rootProj (Z i).obj).lTensor V.obj.V =
        legOperator V (Z i) Ω * (rootProj (Z i).obj).lTensor V.obj.V)
    {T : Module.End ℂ V.obj.V ⊗[ℂ] A} {a : A} (hp : (T, a) ∈ braidedPairs act R V)
    {J : Ideal A} (ha : ∀ h, act.act h a - Coalgebra.counit (R := ℂ) h • a ∈ J)
    (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) :
    entriesOf (T - (1 : Module.End ℂ V.obj.V) ⊗ₜ[ℂ] a) ξ ∈ J := by
  obtain ⟨n, c, p, hsum⟩ := Submodule.mem_span_set'.1 hp
  choose Z ι z hι hz hp' using fun i => (p i).2
  obtain ⟨Ω, hΩ⟩ := hU (Fin.cons (𝟙_ (FreeLusztigRep G ℂ q)) Z)
  let evalAt : A →ₗ[ℂ] RestrictedUq G.latticeDatum ℂ q →ₗ[ℂ] A := act.act.toLinearMap.flip
  have hT : ∀ i, contractMap (ι i ∘ₗ LinearMap.applyₗ (R := ℂ) (z i)) (R V (Z i))⁻¹.1 =
      (evalAt (ι i (z i))).lTensor _ Ω := fun i => matrix_ext_apply fun v => by
    have h : (R V (Z i))⁻¹.1 ((rootProj (Z i).obj).lTensor V.obj.V (v ⊗ₜ z i)) =
        legOperator V (Z i) Ω ((rootProj (Z i).obj).lTensor V.obj.V (v ⊗ₜ z i)) :=
      LinearMap.congr_fun (hΩ i.succ) (v ⊗ₜ z i)
    rw [LinearMap.lTensor_tmul, hz] at h
    rw [applyMatrix_contractMap, h]
    clear h hΩ
    induction Ω using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul e h => simp [legOperator_tmul, evalAt, hι]
  have hTa : T = (evalAt a).lTensor _ Ω := by
    have h1 := congrArg Prod.fst hsum
    have h2 := congrArg Prod.snd hsum
    simp only [Prod.fst_sum, Prod.snd_sum] at h1 h2
    let Ψ : A →ₗ[ℂ] Module.End ℂ V.obj.V ⊗[ℂ] A :=
      LinearMap.applyₗ (R := ℂ) Ω ∘ₗ LinearMap.lTensorHom (Module.End ℂ V.obj.V) ∘ₗ evalAt
    change T = Ψ a
    rw [← h1, ← h2, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Prod.smul_fst, Prod.smul_snd, hp' i, map_smul, hT]
      rfl
  let ω : Module.End ℂ V.obj.V := TensorProduct.rid ℂ _
    ((Coalgebra.counit (R := ℂ) (A := RestrictedUq G.latticeDatum ℂ q)).lTensor _ Ω)
  have hω : ω = 1 := LinearMap.ext fun v => by
    have h0 : rootProj (𝟙_ (FreeLusztigRep G ℂ q)).obj (1 : ℂ) = (1 : ℂ) :=
      cosetProj_of_mem _ ((singleDegree_self ℂ ℂ (0 : Λ)).ge Submodule.mem_top) (by simp)
    have h : legOperator V (𝟙_ _) Ω (v ⊗ₜ[ℂ] (1 : ℂ)) = v ⊗ₜ[ℂ] (1 : ℂ) := by
      have h : (R V (𝟙_ _))⁻¹.1 (v ⊗ₜ[ℂ] rootProj (𝟙_ (FreeLusztigRep G ℂ q)).obj (1 : ℂ)) =
          legOperator V (𝟙_ _) Ω (v ⊗ₜ[ℂ] rootProj (𝟙_ (FreeLusztigRep G ℂ q)).obj (1 : ℂ)) :=
        LinearMap.congr_fun (hΩ 0) (v ⊗ₜ[ℂ] (1 : ℂ))
      rw [hR.unit_right, inv_one, Units.val_one, Module.End.one_apply, h0] at h
      exact h.symm
    let L : Module.End ℂ V.obj.V ⊗[ℂ] RestrictedUq G.latticeDatum ℂ q →ₗ[ℂ] V.obj.V :=
      (TensorProduct.rid ℂ V.obj.V).toLinearMap ∘ₗ
        (show Module.End ℂ (V.obj.V ⊗[ℂ] (𝟙_ (FreeLusztigRep G ℂ q)).obj.V) →ₗ[ℂ]
            V.obj.V ⊗[ℂ] ℂ from LinearMap.applyₗ (R := ℂ) (v ⊗ₜ[ℂ] (1 : ℂ))) ∘ₗ
        (legOperator V (𝟙_ (FreeLusztigRep G ℂ q))).toLinearMap
    let L' : Module.End ℂ V.obj.V ⊗[ℂ] RestrictedUq G.latticeDatum ℂ q →ₗ[ℂ] V.obj.V :=
      LinearMap.applyₗ (R := ℂ) v ∘ₗ (TensorProduct.rid ℂ (Module.End ℂ V.obj.V)).toLinearMap ∘ₗ
        (Coalgebra.counit (R := ℂ) (A := RestrictedUq G.latticeDatum ℂ q)).lTensor _
    have e : L = L' := TensorProduct.ext' fun f u => by
      change TensorProduct.rid ℂ V.obj.V (f v ⊗ₜ (LusztigRep.trivial G ℂ q).ρ u (1 : ℂ)) = _
      rw [trivial_rho_apply, mul_one, TensorProduct.rid_tmul]
      simp [L']
    refine ((LinearMap.congr_fun e Ω).symm.trans ?_)
    change TensorProduct.rid ℂ V.obj.V (legOperator V (𝟙_ _) Ω (v ⊗ₜ[ℂ] (1 : ℂ))) = v
    exact (congrArg (TensorProduct.rid ℂ V.obj.V) h).trans
      ((TensorProduct.rid_tmul _ _).trans (one_smul ℂ v))
  rw [hTa, ← hω]
  change entriesOf (_ - TensorProduct.rid ℂ _ _ ⊗ₜ[ℂ] a) ξ ∈ J
  clear hω ω hT hΩ hTa
  induction Ω using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    simp only [map_add, TensorProduct.add_tmul, add_sub_add_comm, LinearMap.add_apply]
    exact add_mem hs ht
  | tmul e h =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      TensorProduct.smul_tmul, ← TensorProduct.tmul_sub, entriesOf_tmul]
    exact Submodule.smul_of_tower_mem J _ (ha h)

end Braided

section Moduli

open ModuliGenerators

variable {D : RibbonDatum G ℂ q} {g : ℕ} (V : FreeLusztigRep G ℂ q) (R : RFamily G ℂ q)

/-- The matrix of a loop, conjugated by `R`. -/
def conjugatedLoop (W : FreeLusztigRep G ℂ q) (l : SurfaceLoop g) :
    Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g :=
  (R V W).1 ⊗ₜ[ℂ] 1 * rightFactor V.obj.V (loopMatrix D g l W) * (R V W)⁻¹.1 ⊗ₜ[ℂ] 1

open Classical in
/-- The algebra map that braids the generators with `V`. -/
def braidLift :
    TensorAlgebra ℂ (Space G q g) →ₐ[ℂ] Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g :=
  TensorAlgebra.lift ℂ (DFinsupp.lsum ℕ fun j : SurfaceLoop g × FreeLusztigRep G ℂ q =>
    (LinearMap.mk₂ ℂ (fun P (ξ : Module.Dual ℂ (Module.End ℂ j.2.obj.V)) =>
        contractRight V.obj.V (moduliAlgebra D g) ξ P)
      (fun P P' ξ => map_add _ P P') (fun c P ξ => map_smul _ c P)
      (fun P ξ ξ' => by
        induction P using TensorProduct.induction_on with
        | zero => simp
        | tmul S b =>
          simp only [contractRight, LinearMap.rTensor_tmul, ← TensorProduct.add_tmul]
          congr 1
          simp [contractSecond, LinearMap.lTensor_add]
        | add s t hs ht => simp only [map_add, hs, ht]; abel)
      (fun c P ξ => by
        induction P using TensorProduct.induction_on with
        | zero => simp
        | tmul S b =>
          simp only [contractRight, LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
          congr 1
          simp [contractSecond, LinearMap.lTensor_smul]
        | add s t hs ht => simp only [map_add, hs, ht, smul_add]))
      (conjugatedLoop V R j.2 j.1))

open Classical in
theorem braidLift_ι (j : SurfaceLoop g × FreeLusztigRep G ℂ q)
    (ξ : Module.Dual ℂ (Module.End ℂ j.2.obj.V)) :
    braidLift (D := D) V R (TensorAlgebra.ι ℂ (DFinsupp.single j ξ)) =
      contractRight V.obj.V _ ξ (conjugatedLoop V R j.2 j.1) := by
  rw [braidLift, TensorAlgebra.lift_ι_apply, DFinsupp.lsum_single]
  rfl

variable {R} (hR : IsRMatrixFamily R)

include hR

omit hR in
/-- A coefficient of the matrix of a loop between two cosets of the root lattice vanishes. -/
theorem coef_loopMatrix_eq_zero (W : FreeLusztigRep G ℂ q) (l : SurfaceLoop g) {x y : Λ}
    {f : Module.Dual ℂ W.obj.V} {w : W.obj.V} (hf : f ∈ W.obj.dual.weight x)
    (hw : w ∈ W.obj.weight y)
    (hxy : x + y ∉ LinearMap.range (Finsupp.linearCombination ℤ G.root)) :
    coef (loopMatrix D g l W) w f = 0 := by
  obtain ⟨p, hp⟩ := exists_hom_cosetProj W y
  have e : ∀ t : Module.End ℂ W.obj.V ⊗[ℂ] moduliAlgebra D g,
      entriesOf (afterMap _ p.hom.1 t) (f ∘ₗ LinearMap.applyₗ (R := ℂ) w) =
        coef t w (f ∘ₗ p.hom.1) ∧
      entriesOf (beforeMap _ p.hom.1 t) (f ∘ₗ LinearMap.applyₗ (R := ℂ) w) =
        coef t (p.hom.1 w) f := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp [coef]
    | tmul e a => simp [entriesOf_tmul]
    | add s t hs ht =>
      simp only [coef] at hs ht ⊢
      simp only [map_add, LinearMap.add_apply, hs.1, hs.2, ht.1, ht.2, and_self]
  have hw' : p.hom.1 w = w := by
    rw [hp]
    exact cosetProj_of_mem _ hw (by simp)
  have hf' : f ∘ₗ p.hom.1 = 0 := by
    rw [hp]
    refine W.obj.linearMap_ext fun z v hv => ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    by_cases hz : z - y ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root)
    · rw [cosetProj_of_mem _ hv hz]
      refine W.obj.apply_eq_zero_of_mem_dualWeight (fun h0 => hxy ?_) hf hv
      have := (LinearMap.range _).neg_mem hz
      rwa [neg_sub, eq_neg_of_add_eq_zero_right h0, sub_neg_eq_add, add_comm] at this
    · rw [cosetProj_of_not_mem _ hv hz, map_zero]
  have h := congrArg (fun t => entriesOf t (f ∘ₗ LinearMap.applyₗ (R := ℂ) w))
    (intertwines_loopMatrix (D := D) l p)
  simp only [(e _).1, (e _).2, hw', hf'] at h
  exact h.symm.trans (by simp [coef])

omit hR in
/-- The coefficients only see the pairs of degrees in the root lattice. -/
theorem coefPairing_rootProj (W : FreeLusztigRep G ℂ q) (l : SurfaceLoop g)
    (t : Module.Dual ℂ W.obj.V ⊗[ℂ] W.obj.V) :
    TensorProduct.lift (coefLin (loopMatrix D g l W)).flip
        (rootProj (LusztigRep.tensorObj W.obj.dual W.obj) t) =
      TensorProduct.lift (coefLin (loopMatrix D g l W)).flip t := by
  let P : Module.End ℂ (Module.Dual ℂ W.obj.V ⊗[ℂ] W.obj.V) :=
    rootProj (LusztigRep.tensorObj W.obj.dual W.obj)
  have : Module.Finite ℂ (LusztigRep.tensorObj W.obj.dual W.obj).V :=
    inferInstanceAs (Module.Finite ℂ (Module.Dual ℂ W.obj.V ⊗[ℂ] W.obj.V))
  have h : TensorProduct.lift (coefLin (loopMatrix D g l W)).flip ∘ₗ P =
      TensorProduct.lift (coefLin (loopMatrix D g l W)).flip := by
    refine TensorProduct.ext (W.obj.dual.linearMap_ext fun x f hf =>
      W.obj.linearMap_ext fun y w hw => ?_)
    change TensorProduct.lift (coefLin (loopMatrix D g l W)).flip (P (f ⊗ₜ w)) =
      coef (loopMatrix D g l W) w f
    by_cases hxy : x + y - 0 ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root)
    · exact congrArg _ (cosetProj_of_mem _ (Submodule.tmul_mem_tensorGrading hf hw) hxy)
    · refine (congrArg _ (cosetProj_of_not_mem _ (Submodule.tmul_mem_tensorGrading hf hw)
        hxy)).trans ((map_zero _).trans ?_)
      exact (coef_loopMatrix_eq_zero W l hf hw (by simpa using hxy)).symm
  exact LinearMap.congr_fun h t

omit hR in
/-- The coefficients are equivariant. -/
theorem coefPairing_act (W : FreeLusztigRep G ℂ q) (l : SurfaceLoop g)
    (h : RestrictedUq G.latticeDatum ℂ q) (t : Module.Dual ℂ W.obj.V ⊗[ℂ] W.obj.V) :
    TensorProduct.lift (coefLin (loopMatrix D g l W)).flip
        ((LusztigRep.tensorObj W.obj.dual W.obj).ρ h t) =
      (moduliAlgebra.action D g).act h
        (TensorProduct.lift (coefLin (loopMatrix D g l W)).flip t) := by
  let ι := TensorProduct.lift (coefLin (loopMatrix D g l W)).flip
  let S : Module.End ℂ (Module.Dual ℂ W.obj.V ⊗[ℂ] W.obj.V) :=
    (LusztigRep.tensorObj W.obj.dual W.obj).ρ h
  suffices key : ι ∘ₗ S = (moduliAlgebra.action D g).act h ∘ₗ ι from LinearMap.congr_fun key t
  refine TensorProduct.ext' fun f w => ?_
  have hS : S = ∑ i ∈ (ℛ ℂ h).index, TensorProduct.map
      (RestrictedUq.contragredient W.obj.ρ ((ℛ ℂ h).left i)) (W.obj.ρ ((ℛ ℂ h).right i)) :=
    tensorObj_rho_apply W.obj.dual W.obj h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hS, LinearMap.sum_apply, map_sum]
  change ∑ i ∈ (ℛ ℂ h).index, coef (loopMatrix D g l W) (W.obj.ρ ((ℛ ℂ h).right i) w)
      (RestrictedUq.contragredient W.obj.ρ ((ℛ ℂ h).left i) f) =
    (moduliAlgebra.action D g).act h (coef (loopMatrix D g l W) w f)
  unfold coef
  rw [act_entriesOf_loopMatrix, ← map_sum]
  congr 1
  refine LinearMap.ext fun M => ?_
  rw [coadjointAction_apply, conjMap_apply _ _ _ _ (ℛ ℂ h).eq, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RestrictedUq.contragredient_eq_dualRep]
  rfl

/-- **`R₁₂` contracted with a vector of the last slot after `R₁₃` is the evaluation.** -/
theorem lTensor_evaluation_braid (W : FreeLusztigRep G ℂ q) (v : V.obj.V)
    (f : Module.Dual ℂ W.obj.V) (x : W.obj.V) :
    TensorProduct.rid ℂ V.obj.V ((contractLeft ℂ W.obj.V).lTensor V.obj.V
      (TensorProduct.assoc ℂ V.obj.V (Module.Dual ℂ W.obj.V) W.obj.V
        (Slot.p13 ℂ V.obj.V (Module.Dual ℂ W.obj.V) W.obj.V (R V W).1
          (Slot.p12 ℂ V.obj.V (Module.Dual ℂ W.obj.V) W.obj.V
            (show Module.End ℂ (V.obj.V ⊗[ℂ] Module.Dual ℂ W.obj.V) from
              (R V ⟨W.obj.dual, Module.dual_finite, Module.dual_free⟩).1)
            ((v ⊗ₜ f) ⊗ₜ x))))) = f x • v := by
  let W' : FreeLusztigRep G ℂ q := ⟨W.obj.dual, Module.dual_finite, Module.dual_free⟩
  let ev : W' ⊗ W ⟶ 𝟙_ (FreeLusztigRep G ℂ q) := ObjectProperty.homMk W.obj.evaluation
  let a := TensorProduct.assoc ℂ V.obj.V W'.obj.V W.obj.V
  have h := LinearMap.congr_fun (hR.natural (𝟙 V) ev) (a ((v ⊗ₜ f) ⊗ₜ x))
  rw [hR.unit_right, Units.val_one] at h
  have ht := (a.apply_symm_apply _).symm.trans
    (congrArg a (hR.tensor_right V W' W ((v ⊗ₜ f) ⊗ₜ x)))
  refine (congrArg (fun y => TensorProduct.rid ℂ V.obj.V
    (TensorProduct.map LinearMap.id (contractLeft ℂ W.obj.V) y)) ht).symm.trans ?_
  exact (congrArg (TensorProduct.rid ℂ V.obj.V) h).trans (TensorProduct.rid_tmul _ _)

/-- The contraction of the conjugated matrix of a loop with a pair of vectors is the coefficient,
braided by the inverse of `R`. -/
theorem contraction_braid (W : FreeLusztigRep G ℂ q) (l : SurfaceLoop g) (v : V.obj.V)
    (f : Module.Dual ℂ W.obj.V) (w : W.obj.V)
    (F : V.obj.V ⊗[ℂ] (Module.Dual ℂ W.obj.V ⊗[ℂ] W.obj.V) →ₗ[ℂ]
      V.obj.V ⊗[ℂ] moduliAlgebra D g)
    (hF : ∀ u (g' : Module.Dual ℂ W.obj.V) w', F (u ⊗ₜ (g' ⊗ₜ w')) =
      ((TensorProduct.rid ℂ V.obj.V).toLinearMap ∘ₗ g'.lTensor V.obj.V).rTensor _
        (applyMatrix (conjugatedLoop V R W l) (u ⊗ₜ w'))) :
    F (TensorProduct.assoc ℂ V.obj.V (Module.Dual ℂ W.obj.V) W.obj.V
        (Slot.p13 ℂ V.obj.V (Module.Dual ℂ W.obj.V) W.obj.V (R V W).1
          (Slot.p12 ℂ V.obj.V (Module.Dual ℂ W.obj.V) W.obj.V
            (show Module.End ℂ (V.obj.V ⊗[ℂ] Module.Dual ℂ W.obj.V) from
              (R V ⟨W.obj.dual, Module.dual_finite, Module.dual_free⟩).1)
            ((v ⊗ₜ f) ⊗ₜ w)))) =
      v ⊗ₜ coef (loopMatrix D g l W) w f := by
  let E : Module.End ℂ (V.obj.V ⊗[ℂ] Module.Dual ℂ W.obj.V) :=
    (R V ⟨W.obj.dual, Module.dual_finite, Module.dual_free⟩).1
  let a := TensorProduct.assoc ℂ V.obj.V (Module.Dual ℂ W.obj.V) W.obj.V
  let r := (R V W).1
  let Y := applyMatrix (loopMatrix D g l W) w
  -- both sides as maps of the element `E (v ⊗ f)` and of `X w`
  let G₁ : V.obj.V ⊗[ℂ] Module.Dual ℂ W.obj.V →ₗ[ℂ] W.obj.V →ₗ[ℂ] V.obj.V :=
    (TensorProduct.mk ℂ _ W.obj.V).compr₂ ((TensorProduct.rid ℂ V.obj.V).toLinearMap ∘ₗ
      (contractLeft ℂ W.obj.V).lTensor V.obj.V ∘ₗ a.toLinearMap ∘ₗ Slot.p13 ℂ _ _ _ r)
  have hG : ∀ x, G₁ (E (v ⊗ₜ f)) x = f x • v := fun x => lTensor_evaluation_braid V hR W v f x
  have h1 : ∀ y, F (a (Slot.p13 ℂ _ _ _ r (y ⊗ₜ w))) = (G₁ y).rTensor _ Y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht, LinearMap.rTensor_add,
        LinearMap.add_apply]
    | tmul u g' =>
      have hP : ∀ z, applyMatrix (conjugatedLoop V R W l) (r z) =
          r.rTensor _ (applyMatrix (rightFactor V.obj.V (loopMatrix D g l W)) z) := fun z => by
        rw [conjugatedLoop, applyMatrix_mul_const, applyMatrix_const_mul,
          ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
      have hF' : ∀ z : V.obj.V ⊗[ℂ] W.obj.V,
          F (a (Slot.exchangeLast ℂ _ _ _ (z ⊗ₜ g'))) =
            ((TensorProduct.rid ℂ V.obj.V).toLinearMap ∘ₗ g'.lTensor V.obj.V).rTensor _
              (applyMatrix (conjugatedLoop V R W l) z) := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
        | tmul u' w' => exact hF u' g' w'
      refine (hF' (r (u ⊗ₜ w))).trans ?_
      rw [hP, applyMatrix_rightFactor]
      change _ = (G₁ (u ⊗ₜ g')).rTensor _ (applyMatrix (loopMatrix D g l W) w)
      generalize applyMatrix (loopMatrix D g l W) w = T
      induction T using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
      | tmul x b =>
        simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul]
        congr 1
        change _ = TensorProduct.rid ℂ V.obj.V ((contractLeft ℂ W.obj.V).lTensor V.obj.V
          (a (Slot.exchangeLast ℂ _ _ _ (r (u ⊗ₜ x) ⊗ₜ g'))))
        generalize r (u ⊗ₜ x) = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
        | tmul u' x' => rfl
  refine (h1 (E (v ⊗ₜ f))).trans ?_
  have h2 : G₁ (E (v ⊗ₜ f)) = (LinearMap.toSpanSingleton ℂ V.obj.V v) ∘ₗ f :=
    LinearMap.ext fun x => hG x
  rw [h2]
  simp only [Y]
  generalize loopMatrix D g l W = X
  induction X using TensorProduct.induction_on with
  | zero => simp [coef]
  | add s t hs ht =>
    simp only [coef] at hs ht ⊢
    simp only [map_add, LinearMap.add_apply, hs, ht, TensorProduct.tmul_add]
  | tmul e b => simp [entriesOf_tmul, TensorProduct.smul_tmul]

/-- A coefficient of the matrix of a loop with the braiding of its pair of vectors. -/
theorem contractRight_conjugatedLoop_mem (W : FreeLusztigRep G ℂ q) (l : SurfaceLoop g)
    (f : Module.Dual ℂ W.obj.V) (w : W.obj.V) :
    (contractRight V.obj.V (moduliAlgebra D g) (f ∘ₗ LinearMap.applyₗ (R := ℂ) w)
        (conjugatedLoop V R W l), coef (loopMatrix D g l W) w f) ∈
      braidedPairs (moduliAlgebra.action D g) R V := by
  let W' : FreeLusztigRep G ℂ q := ⟨W.obj.dual, Module.dual_finite, Module.dual_free⟩
  let ι : Module.Dual ℂ W.obj.V ⊗[ℂ] W.obj.V →ₗ[ℂ] moduliAlgebra D g :=
    TensorProduct.lift (coefLin (loopMatrix D g l W)).flip
  let P : Module.End ℂ (Module.Dual ℂ W.obj.V ⊗[ℂ] W.obj.V) :=
    rootProj (LusztigRep.tensorObj W.obj.dual W.obj)
  refine Submodule.subset_span ⟨W' ⊗ W, ι, P (f ⊗ₜ w), fun h x => coefPairing_act W l h x,
    LinearMap.congr_fun (cosetProj_idem (W' ⊗ W).obj 0) _,
    Prod.ext (matrix_ext_apply fun v => ?_) (coefPairing_rootProj W l (f ⊗ₜ w)).symm⟩
  refine Eq.trans ?_ (applyMatrix_contractMap _ _ _ v).symm
  let a := TensorProduct.assoc ℂ V.obj.V (Module.Dual ℂ W.obj.V) W.obj.V
  let M : V.obj.V ⊗[ℂ] Module.Dual ℂ W.obj.V →ₗ[ℂ]
      W.obj.V →ₗ[ℂ] V.obj.V ⊗[ℂ] moduliAlgebra D g :=
    TensorProduct.lift (LinearMap.mk₂ ℂ
      (fun u (g' : Module.Dual ℂ W.obj.V) =>
        ((TensorProduct.rid ℂ V.obj.V).toLinearMap ∘ₗ g'.lTensor V.obj.V).rTensor _ ∘ₗ
          applyMatrix (conjugatedLoop V R W l) ∘ₗ TensorProduct.mk ℂ _ _ u)
      (fun u u' g' => by simp [LinearMap.comp_add])
      (fun c u g' => by simp [LinearMap.comp_smul])
      (fun u g₁ g₂ => by simp [LinearMap.lTensor_add, LinearMap.comp_add,
        LinearMap.rTensor_add, LinearMap.add_comp])
      (fun c u g' => by simp [LinearMap.lTensor_smul, LinearMap.comp_smul,
        LinearMap.rTensor_smul, LinearMap.smul_comp]))
  let F := TensorProduct.lift M ∘ₗ a.symm.toLinearMap
  let S : Module.End ℂ (V.obj.V ⊗[ℂ] (Module.Dual ℂ W.obj.V ⊗[ℂ] W.obj.V)) :=
    (R V (W' ⊗ W)).1
  let S' : Module.End ℂ (V.obj.V ⊗[ℂ] (Module.Dual ℂ W.obj.V ⊗[ℂ] W.obj.V)) :=
    (R V (W' ⊗ W))⁻¹.1
  have key : F ∘ₗ S = ι.lTensor V.obj.V := by
    refine (LinearMap.cancel_right a.surjective).1 (TensorProduct.ext_threefold fun v f w => ?_)
    have ht := congrArg a (hR.tensor_right V W' W ((v ⊗ₜ f) ⊗ₜ w))
    refine (congrArg F ((a.apply_symm_apply _).symm.trans ht)).trans ?_
    exact contraction_braid V hR W l v f w F fun u g' w' => rfl
  obtain ⟨p, hp⟩ := exists_hom_cosetProj (W' ⊗ W) 0
  have hn : S' (P.lTensor V.obj.V (v ⊗ₜ (f ⊗ₜ w))) =
      P.lTensor V.obj.V (S' (v ⊗ₜ (f ⊗ₜ w))) := by
    have h := LinearMap.congr_fun (hR.natural_inv (𝟙 V) p) (v ⊗ₜ (f ⊗ₜ w))
    rw [hp] at h
    exact h.symm
  change applyMatrix _ v = ι.lTensor V.obj.V (S' (P.lTensor V.obj.V (v ⊗ₜ (f ⊗ₜ w))))
  have hιP : ι.lTensor V.obj.V ∘ₗ P.lTensor V.obj.V = ι.lTensor V.obj.V := by
    rw [← LinearMap.lTensor_comp,
      show ι ∘ₗ P = ι from LinearMap.ext fun t => coefPairing_rootProj W l t]
  have hSS : ∀ z, ι.lTensor V.obj.V (S' z) = F z := fun z => by
    rw [← LinearMap.congr_fun key (S' z), LinearMap.comp_apply, ← Module.End.mul_apply,
      show S * S' = 1 from Units.mul_inv (R V (W' ⊗ W)), Module.End.one_apply]
  rw [hn]
  refine Eq.trans ?_ (LinearMap.congr_fun hιP (S' (v ⊗ₜ (f ⊗ₜ w)))).symm
  rw [hSS]
  exact applyMatrix_contractRight f w _ v

open Classical in
/-- Every element of the free algebra on the generators braids. -/
theorem braidLift_mem_braidedPairs (t : TensorAlgebra ℂ (Space G q g)) :
    (braidLift (D := D) V R t, moduliAlgebra.mk D g t) ∈
      braidedPairs (moduliAlgebra.action D g) R V := by
  let B := braidedPairs (moduliAlgebra.action D g) R V
  induction t using TensorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one (R := ℂ) (A := moduliAlgebra D g)]
    exact B.smul_mem c (one_mem_braidedPairs hR)
  | mul a b ha hb =>
    rw [map_mul, map_mul]
    exact mul_mem_braidedPairs hR ha hb
  | add a b ha hb =>
    rw [map_add, map_add]
    exact B.add_mem ha hb
  | ι x =>
    let Φ : Space G q g →ₗ[ℂ] (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g) × moduliAlgebra D g :=
      ((braidLift (D := D) V R).toLinearMap.prod (moduliAlgebra.mk D g).toLinearMap) ∘ₗ
        TensorAlgebra.ι ℂ
    suffices ∀ j ξ, Φ (DFinsupp.single j ξ) ∈ B by
      change Φ x ∈ B
      induction x using DFinsupp.induction with
      | h0 => rw [map_zero]; exact B.zero_mem
      | ha j ξ x _ _ hx => rw [map_add]; exact B.add_mem (this j ξ) hx
    rintro ⟨l, W⟩ ξ
    let b := Module.Free.chooseBasis ℂ W.obj.V
    have hξ : ξ = ∑ i, ∑ j, ξ ((b.coord j).smulRight (b i)) •
        (b.coord i ∘ₗ LinearMap.applyₗ (R := ℂ) (b j)) := LinearMap.ext fun M => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      have hM : M = ∑ i, ∑ j, b.coord i (M (b j)) • (b.coord j).smulRight (b i) :=
        b.ext fun k => by
          simp [LinearMap.sum_apply, Finsupp.single_apply, apply_ite, Finset.sum_ite_eq,
            b.sum_repr]
      conv_lhs => rw [hM]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hξ]
    simp only [← DFinsupp.lsingle_apply (R := ℂ), map_sum, map_smul]
    refine B.sum_mem fun i _ => B.sum_mem fun j _ => B.smul_mem _ ?_
    rw [DFinsupp.lsingle_apply]
    have h := contractRight_conjugatedLoop_mem (D := D) V hR W l (b.coord i) (b j)
    have e : Φ (DFinsupp.single (l, W) (b.coord i ∘ₗ LinearMap.applyₗ (R := ℂ) (b j))) =
        (contractRight V.obj.V _ (b.coord i ∘ₗ LinearMap.applyₗ (R := ℂ) (b j))
          (conjugatedLoop V R W l), coef (loopMatrix D g l W) (b j) (b.coord i)) := by
      refine Prod.ext (braidLift_ι V R (l, W) _) ?_
      rw [coef, loopMatrix, entriesOf_map, ModuliGenerators.matrix, universalMatrix,
        entriesOf_ofEntries]
      change moduliAlgebra.mk D g (TensorAlgebra.ι ℂ (DFinsupp.single _ _)) = _
      convert rfl
      exact (LinearMap.comp_apply _ _ _).trans
        (congrArg _ (by convert DFinsupp.lsingle_apply ..; rfl))
    rw [e]
    exact h

omit hR

variable (D)

/-- **The matrix of the boundary moves `φ` to `ψ`.** -/
theorem momentMatrix_mul_braidLift (t : TensorAlgebra ℂ (Space G q g)) :
    momentMatrix D g V * braidLift (D := D) V (rFamily D) t =
      braidLift (D := D) V (crossing (rFamily D) false) t * momentMatrix D g V := by
  classical
  induction t using TensorAlgebra.induction with
  | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]; exact (Algebra.commutes c _).symm
  | mul a b ha hb => rw [map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => rw [map_add, map_add, mul_add, add_mul, ha, hb]
  | ι x =>
    induction x using DFinsupp.induction with
    | h0 => simp only [map_zero, mul_zero, zero_mul]
    | ha j ξ x _ _ hx =>
      simp only [map_add, mul_add, add_mul, hx, add_left_inj]
      rw [braidLift_ι, braidLift_ι, ← (contractRight_leftFactor_mul ξ _ _).1,
        ← (contractRight_leftFactor_mul ξ _ _).2]
      refine congrArg _ ?_
      have h1 : conjugatedLoop (D := D) V (rFamily D) j.2 j.1 = pushed D V j.2 j.1 := rfl
      have h2 : conjugatedLoop (D := D) V (crossing (rFamily D) false) j.2 j.1 =
          pulled D V j.2 j.1 := by
        rw [conjugatedLoop, pulled]
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ rfl) ?_ <;>
          refine congrArg (· ⊗ₜ[ℂ] (1 : moduliAlgebra D g)) (TensorProduct.ext' fun v w => ?_) <;>
          rfl
      rw [h1, h2]
      exact momentMatrix_mul_loopMatrix D V j.2 j.1

/-- **The entries of `M - 1` times an element that is invariant modulo `J` lie in `J`**, for a
left ideal `J` with the entries of `M - 1`. -/
theorem entriesOf_momentMatrix_sub_one_mul_mem {J : Ideal (moduliAlgebra D g)}
    (hJ : ∀ ξ, entriesOf (momentMatrix D g V - 1) ξ ∈ J) {a : moduliAlgebra D g}
    (ha : ∀ h, (moduliAlgebra.action D g).act h a - Coalgebra.counit (R := ℂ) h • a ∈ J)
    (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) :
    entriesOf (momentMatrix D g V - 1) ξ * a ∈ J := by
  obtain ⟨t, rfl⟩ : ∃ t, moduliAlgebra.mk D g t = a := RingQuot.mkAlgHom_surjective _ _ a
  set M := momentMatrix D g V
  set φ := braidLift (D := D) V (rFamily D) t
  set ψ := braidLift (D := D) V (crossing (rFamily D) false) t
  have hR := isRMatrixFamily_rFamily D
  have hφ : ∀ ξ, entriesOf (φ - (1 : Module.End ℂ V.obj.V) ⊗ₜ moduliAlgebra.mk D g t) ξ ∈ J :=
    entriesOf_sub_mem_of_braided hR (fun Z => exists_legOperator_rMatrixInv D V Z)
      (braidLift_mem_braidedPairs V hR t) ha
  have hψ : ∀ ξ, entriesOf (ψ - (1 : Module.End ℂ V.obj.V) ⊗ₜ moduliAlgebra.mk D g t) ξ ∈ J := by
    refine entriesOf_sub_mem_of_braided hR.flip_inv (fun Z => ?_)
      (braidLift_mem_braidedPairs V hR.flip_inv t) ha
    obtain ⟨Ω, hΩ⟩ := (exists_legOperator_rMatrix D V Z).2
    refine ⟨Ω, fun i => ?_⟩
    rw [inv_inv]
    exact hΩ i
  rw [← (entriesOf_scalar_mul _ _ ξ).2]
  have e : (M - 1) * (1 : Module.End ℂ V.obj.V) ⊗ₜ moduliAlgebra.mk D g t =
      ψ * (M - 1) + (ψ - (1 : Module.End ℂ V.obj.V) ⊗ₜ moduliAlgebra.mk D g t) -
        M * (φ - (1 : Module.End ℂ V.obj.V) ⊗ₜ moduliAlgebra.mk D g t) := by
    have h : M * φ = ψ * M := momentMatrix_mul_braidLift D V t
    rw [mul_sub M, h, sub_mul, mul_sub ψ, one_mul, mul_one]
    abel
  rw [e, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
  exact sub_mem (add_mem (entriesOf_mul_mem J ψ hJ ξ) (hψ ξ)) (entriesOf_mul_mem J M hφ ξ)

end Moduli

end ChainFactorization

end
